import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458061 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 11274616849) (lf 12013838499) (lf 12013838499)) (lf 8523341855) (lf 69825498701855)) (node (node (lf 647185) (lf 3424565) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 117660227125306) (lf 58827831894059) (lf 58827831894059)) (lf 47833655337027) (lf 15772442787)) (node (node (lf 117110136316053) (lf 3277151) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 7449862223) (lf 68726792429645)) (node (node (lf 981886983952629915) (lf 1187845) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416622761) (lf 119311441748167) (lf 2023639))) (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 15301640209) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685090993) (lf 140202833862863)) (node (node (lf 927837191354318982) (lf 3277117) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 17046683720) (lf 1417261) (lf 1417261)) (lf 99135754491495030974873608) (lf 125909316706469)) (node (node (lf 87421443301523) (lf 3539301) (lf 87421443301523) (lf 87421443301523)) (lf 12550840499) (lf 12396644407632502292496) (lf 16980484269)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 136904298930391) (lf 8389500989))) (node (node (node (lf 581639) (lf 3359011) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 119856968712216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5570617411) (lf 6510338081)) (node (node (lf 5570224147) (lf 3457353) (lf 5570224147) (lf 5570224147)) (node (lf 12685025453) (lf 123159932829786) (lf 12685025453) (lf 12685025453)) (lf 129207314800843) (lf 135255903748262)) (node (node (lf 10330428900450345598984) (lf 3473779) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608667668) (lf 14430150867) (lf 17114718383)) (node (node (lf 14966595743) (lf 1105937) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 6107586587) (lf 140203773386943))) (node (node (node (lf 368645) (lf 3522857) (lf 368645) (lf 368645)) (node (lf 89464347790445215167578120) (lf 136350717116456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55531042021443) (lf 123709555343520)) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (node (lf 91277957943850287122169894) (lf 138554169589866) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14027432139) (lf 13355938164705535279146)) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973103820838) (lf 119311307415701) (lf 811091)) (node (node (lf 15100813471) (lf 14630469639) (lf 15100813471) (lf 15100813471)) (lf 139100906021021) (lf 6510256205) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 3162383) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 12482723857) (lf 12013887651) (lf 12013887651)) (lf 17114325179) (lf 69825364451407)) (node (node (lf 647199) (lf 3359031) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 128655343566906) (lf 102816082665643) (lf 102816082665643)) (lf 13893165251) (lf 59930162520101)) (node (node (lf 7822230220957683957892) (lf 3408225) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450157) (lf 14966989007) (lf 15906726117)) (node (node (lf 4093878299) (lf 10201636888) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 119311441649815) (lf 206716776947768))) (node (node (node (lf 73733) (lf 3408153) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 16643981329) (lf 99517145063587) (lf 99517145063587)) (lf 855787295642878112) (lf 140202699612367)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 125358553464916) (lf 7315234859) (lf 7315234859)) (lf 1663051) (lf 125909249589412)) (node (node (lf 711652314142883974) (lf 3457387) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824083) (lf 1008921229322190992) (lf 1957999)) (node (node (lf 2214846487) (lf 15033475168) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 123709622493337) (lf 2072764))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 136349643374616) (lf 2751782947) (lf 2751782947)) (lf 13356277955) (lf 6510223393)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398221003) (lf 57731139051561)) (node (node (lf 119307280490633) (lf 3375481) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447573) (lf 14698602707) (lf 17114718415)) (node (node (lf 12819095703) (lf 11274616839) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 122060489179290) (lf 140203706269886))) (node (node (node (lf 9887797121271134814212) (lf 3260715) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 12080185396) (lf 97318121824421) (lf 97318121824421)) (lf 55531042086981) (lf 6778806307)) (node (node (lf 83417800140907063963435012) (lf 3359063) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 139654889193596) (lf 16040468655) (lf 16040468655)) (lf 15906513101) (lf 130307900137643)) (node (node (lf 87421711769747) (lf 3359103) (lf 87421711769747) (lf 87421711769747)) (lf 1396149972701069334) (lf 117112082825364) (lf 2023651)) (node (node (lf 15100813465) (lf 15301640199) (lf 15100813465) (lf 15100813465)) (lf 16980091053) (lf 8389402653) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 14227767313) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 105784551419033653416149022)) (node (node (lf 1433745) (lf 3506487) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 14227767368) (lf 102816082649251) (lf 102816082649251)) (lf 44535120453701) (lf 57731139018789)) (node (node (lf 1677910035) (lf 3228003) (lf 1677910035) (lf 1677910035)) (lf 3959857203) (lf 16040714443) (lf 139104127639781)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 8191327264458147414166) (lf 16712122552))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 17046683665) (lf 125906229436579) (lf 125906229436579)) (lf 104465954111648) (lf 9371954918371161194702)) (node (node (lf 1450129) (lf 3227973) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 139652204838996) (lf 4094009381) (lf 4094009381)) (lf 12175256455500821782594) (lf 15235342503)) (node (node (lf 1253401) (lf 3211631) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 5704933443) (lf 1958123)) (node (node (lf 4228112411) (lf 15704563818) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 1008925627905638552) (lf 70927023726655))) (node (node (node (lf 79791760533807327459983364) (lf 3211559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745435815) (lf 102265856147496) (lf 11745435815) (lf 11745435815)) (lf 13624729795) (lf 123710025179297)) (node (node (lf 12013723795) (lf 3244369) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (lf 630859) (lf 61030211084331)) (node (node (lf 7969714099905612644488) (lf 3473785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571348) (lf 14698569875) (lf 16040730801)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 12685107381) (lf 6510305357) (lf 70927023808609))) (node (node (node (lf 1417349) (lf 3457327) (lf 1417349) (lf 1417349)) (node (lf 792726454291169416) (lf 123157382692916) (lf 792726454291169416) (lf 792726454291169416)) (lf 117111747289283) (lf 1876195)) (node (node (lf 86321931657363) (lf 3490135) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 5436465223) (lf 1062978719843958954)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 8120639541) (lf 47834326425623) (lf 1859763)) (node (node (lf 2885984291) (lf 16643981319) (lf 2885984291) (lf 2885984291)) (lf 9298010295745849426076) (lf 12839492374438240419868) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3522835) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 14630469649) (lf 29140078370853) (lf 29140078370853)) (lf 12819341473) (lf 123710025195679)) (node (node (lf 1695879) (lf 3440955) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 15301640264) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453641) (lf 13134550210374361710628)) (node (node (lf 5838675991) (lf 3391845) (lf 5838675991) (lf 5838675991)) (lf 417827) (lf 1712209) (lf 16980484325)) (node (node (lf 10537361557) (lf 1089608) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 9076798001593970114710) (lf 2072701))) (node (node (node (lf 1105927) (lf 3178785) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 102264782405656) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 9371954918370892693662)) (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 128657222615126) (lf 11611234469) (lf 11611234469)) (lf 129206375243971) (lf 135255903977670)) (node (node (lf 18143619751945) (lf 3482023) (lf 18143619751945) (lf 18143619751945)) (lf 11363464596172608782372) (lf 5839151123) (lf 2089199)) (node (node (lf 6375858207) (lf 16912523388) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 1794139) (lf 1720445434923434046))) (node (node (node (lf 237585) (lf 3408169) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 119858042454056) (lf 22542605918217) (lf 22542605918217)) (lf 8338874188302428700867) (lf 1013431976446263456)) (node (node (lf 1220629) (lf 3227987) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (lf 7315529805) (lf 61030076801067)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228325399) (lf 46734814781461) (lf 130857723101360)) (node (node (lf 10805829789) (lf 14227767303) (lf 10805829789) (lf 10805829789)) (lf 103916399665325) (lf 8389353557) (lf 3195139))) (node (node (node (lf 1679533) (lf 3260721) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 954875284410613892) (lf 1925347)) (node (node (lf 117108525670547) (lf 3440987) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 6375989323) (lf 59930565189709)) (node (node (lf 120409073901723) (lf 1105925) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 1540282755446358038) (lf 2040055)) (node (node (lf 6644129827) (lf 17046683655) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 53332690001999) (lf 3227913))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 11275477032) (lf 15235063971) (lf 15235063971)) (lf 11732696719070832476190) (lf 52232909938767)) (node (node (lf 253959) (lf 3473717) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 119859250413626) (lf 58827831861283) (lf 58827831861283)) (lf 47834058006599) (lf 1876069)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 1450159) (lf 100949364644900102929465414) (lf 68726792429613)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 122610110881991) (lf 2039929))) (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 15302008932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685090977) (lf 140202833862815)) (node (node (lf 1187857) (lf 3309885) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 117661971955796) (lf 3288703019) (lf 3288703019)) (lf 12101532526851584983048) (lf 130307497435301)) (node (node (lf 118207768879251) (lf 3359083) (lf 118207768879251) (lf 118207768879251)) (lf 12148170915) (lf 14027448525) (lf 139104127590605)) (node (node (lf 846764701413228692) (lf 14630469637) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584834533905444192282) (lf 123709622509721) (lf 1711438235534458940))) (node (node (node (lf 1122439) (lf 3391779) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 123155503644696) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6644359235) (lf 70925010329681)) (node (node (lf 5570256915) (lf 3490121) (lf 5570256915) (lf 5570256915)) (node (lf 12684992677) (lf 125358956118106) (lf 12684992677) (lf 12684992677)) (lf 129207314768067) (lf 1108016365385072806)) (node (node (lf 10330428900450345582600) (lf 3506547) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103915996995749) (lf 14698586323) (lf 17114718443)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 12765570287405265141786) (lf 140204243271902))) (node (node (node (lf 630789) (lf 3162411) (lf 630789) (lf 630789)) (node (lf 89464347826474012186542088) (lf 138549740404776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 46734412161093) (lf 1859683)) (node (node (lf 46731190542357) (lf 3473749) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 13758980293) (lf 13355929156955920744490)) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973103820822) (lf 118761551708356) (lf 811059)) (node (node (lf 10805813401) (lf 14630838362) (lf 10805813401) (lf 10805813401)) (lf 12685058221) (lf 8389402709) (lf 3293443)))) (node (node (node (node (lf 548871) (lf 3211535) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 12483436602) (lf 15235113123) (lf 15235113123)) (lf 17114325167) (lf 69825364451359)) (node (node (lf 647215) (lf 3408183) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 136351925076026) (lf 102815948431523) (lf 102815948431523)) (lf 14430036163) (lf 55531981545509)) (node (node (lf 7822230220957885309060) (lf 3440993) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1450153) (lf 16040730831) (lf 16980484331)) (node (node (lf 237595) (lf 11274616837) (lf 237595) (lf 237595)) (lf 136901614280857) (lf 135804653068487) (lf 206716307046456))) (node (node (node (lf 172037) (lf 3424537) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 16644186232) (lf 125905424130211) (lf 125905424130211)) (lf 104466222612656) (lf 140202699612319)) (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 128657088397396) (lf 3288703013) (lf 3288703013)) (lf 58829979623499) (lf 1062975421309026468)) (node (node (lf 963853893275631750) (lf 3309933) (lf 963853893275631750) (lf 963853893275631750)) (lf 837768498751226002) (lf 1728595) (lf 69826438324303)) (node (node (lf 4228128799) (lf 15301640197) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 136903762026649) (lf 16980476092))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 138548666662936) (lf 3154452519) (lf 3154452519)) (lf 13624713411) (lf 8657838113)) (node (node (lf 12013707411) (lf 3457359) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (lf 1053962173398212802) (lf 66527500509225)) (node (node (lf 119309428007061) (lf 3408249) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 14430134467) (lf 17114718383)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 11658617006051033448476) (lf 120410617757850) (lf 1148553160883421374))) (node (node (node (lf 1286289) (lf 3309867) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 116560312827956) (lf 92919941079177) (lf 92919941079177)) (lf 97926090784102505085681668) (lf 7181459523)) (node (node (lf 83418980732527781374738436) (lf 3408215) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 15906480325) (lf 1071986469458690250)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 118761551593620) (lf 2023635)) (node (node (lf 8264866511433774596240) (lf 15301927012) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16980091037) (lf 8389304397) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 14228267092) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196232862) (lf 123710025195735)) (node (node (lf 1695889) (lf 3522871) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 14362001480) (lf 129204361715875) (lf 129204361715875)) (lf 57729259987013) (lf 59930162274341)) (node (node (lf 47830433718291) (lf 3309923) (lf 47830433718291) (lf 47830433718291)) (lf 3557187619) (lf 14966972615) (lf 130307900350669)) (node (node (lf 237589) (lf 12482723845) (lf 237589) (lf 237589)) (lf 136901614182553) (lf 9076798002144061571222) (lf 136905708208312))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 17046839422) (lf 99517413531813) (lf 99517413531813)) (lf 103366442483872) (lf 8265145767599913156766)) (node (node (lf 1712273) (lf 3342661) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 119861129461846) (lf 7315234853) (lf 7315234853)) (lf 120410416455883) (lf 16577847463)) (node (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (lf 33538930286629) (lf 5704933395) (lf 17114718443)) (node (node (lf 6375596059) (lf 16643981317) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 1117012018962530456) (lf 70927023595583))) (node (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745419427) (lf 11274879016) (lf 11745419427) (lf 11745419427)) (lf 14161600707) (lf 123710025113761)) (node (node (lf 14161207443) (lf 3260753) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (lf 7315497035) (lf 59930565173291)) (node (node (lf 7969822190145161576596) (lf 3506553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828761849185206420) (lf 1744981) (lf 15906513073)) (node (node (lf 53328528793625) (lf 12483354682) (lf 53328528793625) (lf 53328528793625)) (lf 12685107373) (lf 8389402715) (lf 70926889590881))) (node (node (node (lf 1679493) (lf 3178801) (lf 1679493) (lf 1679493)) (node (lf 828755251310133384) (lf 125356405981236) (lf 828755251310133384) (lf 828755251310133384)) (lf 125907840311491) (lf 15772459235)) (node (node (lf 99516071190675) (lf 3539287) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 3825541145) (lf 52232641372183) (lf 1728691)) (node (node (lf 6644080675) (lf 16644104312) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 1826911) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 14630920282) (lf 55528357437477) (lf 55528357437477)) (lf 12819308721) (lf 123710025162959)) (node (node (lf 1433759) (lf 3522875) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 15704342600) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 57729259970569) (lf 13134568224772871192612)) (node (node (lf 5838659603) (lf 3424613) (lf 5838659603) (lf 5838659603)) (lf 417811) (lf 53331750412361) (lf 15906676941)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 123709622509781) (lf 8658067565))) (node (node (node (lf 73735) (lf 3211553) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 10201137176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5570601027) (lf 9371950412022486253726)) (node (node (lf 3422724115) (lf 3375433) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 136353804124246) (lf 12684992683) (lf 12684992683)) (lf 129207314784459) (lf 135255903977638)) (node (node (lf 10330320810210796666888) (lf 3359091) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464596172608782356) (lf 6107586627) (lf 1958095)) (node (node (lf 10805829787) (lf 17046683653) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 6376087627) (lf 1720445434923302974))) (node (node (node (lf 368657) (lf 3424553) (lf 368657) (lf 368657)) (node (lf 57727112224777) (lf 123156577386536) (lf 57727112224777) (lf 57727112224777)) (lf 1613893) (lf 123709958062240)) (node (node (lf 29138736029715) (lf 3342675) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 138553766936676) (lf 4228243495) (lf 4228243495)) (lf 630853) (lf 58830516477995)) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (lf 4228276247) (lf 5704818709) (lf 130857723101360)) (node (node (lf 123705863954589) (lf 14228185172) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 6107602973) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 3309873) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827026571307) (lf 139650057355316) (lf 58827026571307) (lf 58827026571307)) (lf 1026932878448541828) (lf 1859779)) (node (node (lf 117110136283283) (lf 3195229) (lf 117110136283283) (lf 117110136283283)) (lf 26941189365801) (lf 7449731147) (lf 59930565189677)) (node (node (lf 120409073868947) (lf 1089543) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 1540278906820018198) (lf 16712130775)) (node (node (lf 87650737709102135901454371) (lf 17046757502) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705583) (lf 69825498701911) (lf 3326217))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 12080021521) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 69825364451415)) (node (node (lf 385031) (lf 3506485) (lf 385031) (lf 385031)) (node (lf 10994520702001000833058) (lf 123157785346106) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027628456416746422278) (lf 57731139264549)) (node (node (lf 6641530511650192507012) (lf 3342687) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686313) (lf 14027448523) (lf 13429720636300764741676)) (node (node (lf 2214830107) (lf 1187973) (lf 2214830107) (lf 2214830107)) (lf 16711622837) (lf 135804653084887) (lf 206716776947816))) (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 15704342545) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12685025441) (lf 122610245099727)) (node (node (lf 139273) (lf 3162431) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 119860995244116) (lf 3020251173) (lf 3020251173)) (lf 12101532530700077023240) (lf 129757741859012)) (node (node (lf 118208171548823) (lf 3391851) (lf 118208171548823) (lf 118208171548823)) (lf 12148170899) (lf 15101206735) (lf 139104127590573)) (node (node (lf 1302559) (lf 14630821978) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 136903762043033) (lf 2072812))) (node (node (node (lf 1237127) (lf 3457315) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (lf 5570650179) (lf 53332689952801)) (node (node (lf 82814444134824463330082835) (lf 3162443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218149) (lf 128657491050586) (lf 15906218149) (lf 15906218149)) (lf 981897982156300482) (lf 66527500738633)) (node (node (lf 101715094462613) (lf 3539315) (lf 101715094462613) (lf 101715094462613)) (lf 103915996995733) (lf 14295916739) (lf 16040943823)) (node (node (lf 12819095707) (lf 10200743943) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 122060489244874) (lf 140204243271870))) (node (node (node (lf 368669) (lf 3195179) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 139649252048936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505183301) (lf 7181475939)) (node (node (lf 46732801155093) (lf 3490133) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 138555109113976) (lf 11879702695) (lf 11879702695)) (lf 15906480331) (lf 13355938164155175485482)) (node (node (lf 10404224882845128286226) (lf 3506557) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396146674166186006) (lf 118761551708308) (lf 679987)) (node (node (lf 123705863938201) (lf 15033171975) (lf 123705863938201) (lf 123705863938201)) (lf 12685058205) (lf 6510256157) (lf 3326211)))) (node (node (node (node (lf 286739) (lf 3244303) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 589841) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325151) (lf 69825364418639)) (node (node (lf 9961593105864873607174) (lf 3424567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 138550948364346) (lf 129204227498147) (lf 129204227498147)) (lf 14430101703) (lf 59930430971973)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 13893198023) (lf 15906726093)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 12416524441) (lf 122609976533143) (lf 1693423836756508728))) (node (node (node (lf 303109) (lf 3490073) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 16912449553) (lf 99517413499043) (lf 99517413499043)) (lf 104466222612640) (lf 140202699579599)) (node (node (lf 1187977) (lf 3490115) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 136353669906516) (lf 4094042157) (lf 4094042157)) (lf 58829979639883) (lf 129757741613220)) (node (node (lf 963857191877664902) (lf 3342701) (lf 963857191877664902) (lf 963857191877664902)) (lf 1482805) (lf 5839167571) (lf 69826438324271)) (node (node (lf 6375612447) (lf 15301910628) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 136904298930329) (lf 16980476092))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 10846892702916925472774) (lf 139648178307096) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14161584323) (lf 12987084341976450596896)) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 125359358771296) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 1925227)) (node (node (lf 119307817394313) (lf 3424633) (lf 119307817394313) (lf 119307817394313)) (lf 103915996881045) (lf 14430134419) (lf 16040960209)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 11658900734477227884572) (lf 999919527894007962) (lf 70927023841401))) (node (node (node (lf 1417361) (lf 3326251) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 117659824472116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 7181459491)) (node (node (lf 83418980840616371454885892) (lf 3424599) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226795) (lf 1062963875027697860) (lf 1071986469458690218)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 1761367) (lf 2023603)) (node (node (lf 1335331) (lf 15704342535) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 8389304349) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3358995) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 14362001425) (lf 29140078338083) (lf 29140078338083)) (lf 12819341497) (lf 123710025195727)) (node (node (lf 1302663) (lf 3359035) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 14630469704) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 13134568226422340206660)) (node (node (lf 2080579607) (lf 3342691) (lf 2080579607) (lf 2080579607)) (lf 3557187603) (lf 16040714439) (lf 139104127639757)) (node (node (lf 499741) (lf 12483338298) (lf 499741) (lf 499741)) (lf 1116994424494424216) (lf 9076770979996205891734) (lf 136905708208312))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 92369177608216) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 9371954918371161194654)) (node (node (lf 1204243) (lf 3162439) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 129206509478091) (lf 16040648871)) (node (node (lf 18143619768329) (lf 3309935) (lf 18143619768329) (lf 18143619768329)) (lf 33538661720085) (lf 6107619411) (lf 16040943823)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 1117015867454570648) (lf 69826438225983))) (node (node (node (lf 684626317392527492) (lf 3309863) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 783718705347707014) (lf 116559507521576) (lf 783718705347707014) (lf 783718705347707014)) (lf 15235342531) (lf 123709622460577)) (node (node (lf 12013756563) (lf 3342673) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (lf 5436448837) (lf 59930564976683)) (node (node (lf 7969822186296669536392) (lf 3539321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846776247694688404) (lf 5704933445) (lf 15973843152)) (node (node (lf 10625473221738958618640) (lf 589831) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685107357) (lf 6510305309) (lf 3162371))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (node (lf 828759099802173576) (lf 128654940913716) (lf 828759099802173576) (lf 828759099802173576)) (lf 125908377182403) (lf 15369789635)) (node (node (lf 117108257235091) (lf 3359067) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 7449747535) (lf 1941613)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 8120639529) (lf 1540282755446358086) (lf 135255098540210)) (node (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 4228341807) (lf 53332690034775) (lf 3178761)))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 15033171985) (lf 55528894308389) (lf 55528894308389)) (lf 12819308705) (lf 140202833862871)) (node (node (lf 1695903) (lf 3178813) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 16643981384) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532530700077023300) (lf 13134568226422339960868)) (node (node (lf 5838725143) (lf 3457381) (lf 5838725143) (lf 5838725143)) (lf 3959840803) (lf 53331750395977) (lf 15906676909)) (node (node (lf 10805813397) (lf 14228168788) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051482) (lf 136903762043093) (lf 70926889492541))) (node (node (node (lf 188423) (lf 3244321) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644342851) (lf 1843297)) (node (node (lf 5570207763) (lf 3408201) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 138552827412566) (lf 15906218155) (lf 15906218155)) (lf 120410416439491) (lf 130857051930790)) (node (node (lf 10330428900450345598996) (lf 3391859) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363446580124630417428) (lf 6107586579) (lf 1958063)) (node (node (lf 10805829783) (lf 17046741118) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 6376087579) (lf 14093889002892771967038))) (node (node (node (lf 630801) (lf 3457321) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 125355600674856) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530236715075) (lf 123709957996704)) (node (node (lf 46730922074131) (lf 3375445) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 139653278580836) (lf 7449468967) (lf 7449468967)) (lf 7315497029) (lf 13355938164705535475786)) (node (node (lf 32437539397651) (lf 3391869) (lf 32437539397651) (lf 32437539397651)) (lf 3422871575) (lf 1531270608053633044) (lf 15973613744)) (node (node (lf 10805829785) (lf 14362001415) (lf 10805829785) (lf 10805829785)) (lf 139100906021045) (lf 8389353549) (lf 3227907))) (node (node (node (lf 253969) (lf 3375413) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 12482838586) (lf 58827831877675) (lf 58827831877675)) (lf 1026937276964839556) (lf 1859747)) (node (node (lf 99516339658901) (lf 3277149) (lf 99516339658901) (lf 99516339658901)) (lf 1369121227842879504) (lf 6375989319) (lf 68726792478797)) (node (node (lf 837756402579759250) (lf 1106053) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 1540282755446259734) (lf 2089207)) (node (node (lf 11208532131) (lf 10200743953) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 53332690001951) (lf 3178765))))) (node (node (node (node (node (lf 155655) (lf 3326221) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 12080783412) (lf 12013854883) (lf 12013854883)) (lf 12819325087) (lf 52232909938719)) (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 125356808634426) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027664488512300269574) (lf 59930162520133)) (node (node (lf 7822122132367603810436) (lf 3375457) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686313) (lf 14027448519) (lf 13429788191944845393964)) (node (node (lf 1946378261) (lf 10200743941) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 122610110881943) (lf 1693423836756508728))) (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 15704662122) (lf 95119098552483) (lf 95119098552483)) (lf 12416589985) (lf 122610245099679)) (node (node (lf 270353) (lf 3277119) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 123159530176596) (lf 4094009387) (lf 4094009387)) (lf 12101532530700077006856) (lf 129757741858980)) (node (node (lf 118208171532435) (lf 3441003) (lf 118208171532435) (lf 118208171532435)) (lf 12550824099) (lf 15101206733) (lf 9298226494919463764140)) (node (node (lf 2214846491) (lf 15033171973) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 136904298930389) (lf 16980476092))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 128653061865496) (lf 25841275035683) (lf 25841275035683)) (lf 97322144410151951708749891) (lf 70925010329633)) (node (node (lf 10134659219) (lf 3195211) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 136354072559706) (lf 15906349229) (lf 15906349229)) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 88520954912905) (lf 3252619) (lf 88520954912905) (lf 88520954912905)) (lf 99517816152213) (lf 14295916691) (lf 16040943791)) (node (node (lf 14966579355) (lf 10201653272) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 122060489244826) (lf 140204243140798))) (node (node (node (lf 630829) (lf 3244331) (lf 630829) (lf 630829)) (node (lf 89464347826477860678565896) (lf 102266661453876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042054213) (lf 6778806339)) (node (node (lf 46732801187861) (lf 3539285) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 139654620758136) (lf 12819243183) (lf 12819243183)) (lf 14027432133) (lf 131407546245323)) (node (node (lf 10404368998033204142098) (lf 3539325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973103722518) (lf 972894631594852500) (lf 203416228479026)) (node (node (lf 15100813469) (lf 15033491552) (lf 15100813469) (lf 15100813469)) (lf 16980091061) (lf 8389402701) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3260687) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1187912) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 69825364418591)) (node (node (lf 1302673) (lf 3473719) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 139650460008506) (lf 129205167038635) (lf 129205167038635)) (lf 963883583311200390) (lf 59930430971941)) (node (node (lf 17044108140563) (lf 3514795) (lf 17044108140563) (lf 17044108140563)) (lf 434227) (lf 14966972619) (lf 15906726061)) (node (node (lf 270365) (lf 12080021509) (lf 270365) (lf 270365)) (lf 16711622825) (lf 9076798002144061571270) (lf 16712122584))) (node (node (node (lf 565253) (lf 3522841) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 16912621692) (lf 125905692565667) (lf 125905692565667)) (lf 104466222547104) (lf 140202699579551)) (node (node (lf 1319057) (lf 3195205) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 138552693194836) (lf 7315267629) (lf 7315267629)) (lf 58829979607107) (lf 16040878247)) (node (node (lf 963857191810515078) (lf 3162479) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661834789) (lf 6107603027) (lf 1648378493627121710)) (node (node (lf 2080595991) (lf 15704342533) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 1117015867454570708) (lf 2089087))) (node (node (node (lf 79790579942186610048679940) (lf 3162407) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766243) (lf 98967321215016) (lf 11342766243) (lf 11342766243)) (lf 15235326147) (lf 123710025179345)) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 128657893703776) (lf 3288719399) (lf 3288719399)) (lf 5167996997) (lf 61030211084387)) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571364) (lf 14698569923) (lf 16040960177)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658900734476825231388) (lf 6510305365) (lf 70927023841377))) (node (node (node (lf 1679505) (lf 3359023) (lf 1679505) (lf 1679505)) (node (lf 828759099802173604) (lf 119858847760436) (lf 828759099802173604) (lf 828759099802173604)) (lf 97926681115943859833552900) (lf 13060772240729089523746)) (node (node (lf 83418980840616371656237060) (lf 3473751) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 16040452267) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 3825639449) (lf 52232641470487) (lf 1859795)) (node (node (lf 2617548835) (lf 15704580202) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 12839366270349736509468) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3490067) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 14362484822) (lf 55528894275619) (lf 55528894275619)) (lf 12819341489) (lf 140202833862875)) (node (node (lf 1433735) (lf 3391803) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 15033172040) (lf 129205167022243) (lf 129205167022243)) (lf 57729796874311) (lf 13134568226422340206628)) (node (node (lf 47830836387863) (lf 3375461) (lf 47830836387863) (lf 47830836387863)) (lf 483379) (lf 16040845519) (lf 139104127639725)) (node (node (lf 10805813403) (lf 589829) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 9076798002144061472918) (lf 16711876792))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 98966247473176) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 9371954918371161129118)) (node (node (lf 1543675923) (lf 3227975) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 125358687682646) (lf 11879686315) (lf 11879686315)) (lf 120410282221763) (lf 16577519783)) (node (node (lf 31338296188951) (lf 3342703) (lf 31338296188951) (lf 31338296188951)) (lf 93089501971846011145191444) (lf 5839151171) (lf 16040943791)) (node (node (lf 6375596055) (lf 16912449541) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 1117015867454554264) (lf 1720445434923434078))) (node (node (node (lf 756683911430455428) (lf 3375401) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 15235375299) (lf 123709958062288)) (node (node (lf 7748434236364146507923) (lf 3162451) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 128658162139236) (lf 4228243499) (lf 4228243499)) (lf 663629) (lf 61030076801099)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 5704933397) (lf 15973843120)) (node (node (lf 10625756950164884652048) (lf 1105992) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16980091067) (lf 6107603021) (lf 3187075))) (node (node (node (lf 1679517) (lf 3244337) (lf 1679517) (lf 1679517)) (node (lf 828759099802157192) (lf 136351522422836) (lf 828759099802157192) (lf 828759099802157192)) (lf 125908377247941) (lf 15369789603)) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 5302214727) (lf 68726792478821)) (node (node (lf 120407194820755) (lf 57349) (lf 120407194820755) (lf 120407194820755)) (lf 8120639513) (lf 12617996332616565440534) (lf 17114800375)) (node (node (lf 3422871587) (lf 16912539772) (lf 3422871587) (lf 3422871587)) (lf 4228341791) (lf 69825498701915) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 15033573472) (lf 55528894341157) (lf 55528894341157)) (lf 12819243169) (lf 123710025162911)) (node (node (lf 1695919) (lf 3195197) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 16912449608) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101424440460528091144) (lf 130307497681093)) (node (node (lf 84023517438318590189256710) (lf 3506533) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840787) (lf 12396576851988690042896) (lf 16980484301)) (node (node (lf 12684894365) (lf 14362001413) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 119311441764505) (lf 8658067517))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 117657945423896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5033746499) (lf 6510338129)) (node (node (lf 1812127763) (lf 3424585) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 129206509461699) (lf 135255098441894)) (node (node (lf 10330428896601853558792) (lf 3424627) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464594523139899412) (lf 102157552558725185994768402) (lf 17114718415)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 6107586635) (lf 1720444884026638398))) (node (node (node (lf 237573) (lf 3506473) (lf 237573) (lf 237573)) (node (lf 89464347826477860678582308) (lf 128654135607336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55530505150531) (lf 1013431976446263456)) (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 136355146301546) (lf 7449600047) (lf 7449600047)) (lf 893005) (lf 13355938164705535475754)) (node (node (lf 50031738724379) (lf 3416479) (lf 50031738724379) (lf 50031738724379)) (lf 4228177943) (lf 119311307530437) (lf 15839396016)) (node (node (lf 123705863954585) (lf 14362402902) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021037) (lf 8389353501) (lf 3260675))) (node (node (node (lf 385041) (lf 3391797) (lf 385041) (lf 385041)) (node (lf 58827026554915) (lf 116560715481146) (lf 58827026554915) (lf 58827026554915)) (lf 1630279) (lf 15772442819)) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (lf 11879702697) (lf 7449731143) (lf 68726792478765)) (node (node (lf 981871590655615122) (lf 139269) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 12617996332616565440534) (lf 17114783959)) (node (node (lf 11476967587) (lf 10201735192) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 69825498701903) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2458061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26cc3bc8005130e0e443c847e18e662cda3edc7f312d2306a1f4c94f11d90f3e4b588e8800b0464002435d901e24cc453405f8ce61dd2002c99f000a0fa44d9837d005a00ac014830f067a21f443f88850fe61fa43f78889105222f44a588e502861e041f489b30f120454086805f137630341f98ba906c1017e0e8806300be25fc3e687d1134e075c41d87db11f60d745b7899a86bb00bc01485410b3616543308c31132d04de2798c06800b267c3c080051376267c4c089791756102c2068bef175901861c08bd6800b0fa44d9898f022a0ddc030805f12fe00ac0148c330286074400287cd0fa226dc0eb83e7107620fc3ed87e1113e21e41e7864513162dc45e0835d04960bf41af81368c8b0e045de4005805200ac1f489b306ee267c08681151866050c0e8806300be25fc017800512ee1e244a489510fe61fb44b4885d11822f9c3dc87bb0a0219140eb8839107e1f5c3f088b511a6121c2908c1297cf00b401483f306be0fe44c983d1085e10b417c838117cd30ce41687ef12a61e243e68c27136d1fc63f88954986311fc28c849e985f0c841e8834e97b30e045ec4645805e00a42f986450bee268c2a4859908fe304a5b7cb6f0be124164828813811a1f9c40943e982320fa2600c3c107392e463b886ec96b7152460043e9933e0fa41b5877b0f210fa64cf8b910b4216744d3899b16b62604017802d0056009c2f189b70f521e941dd83e707d60fa437a898f00f60d04391855d110626ac3b087ed123a1a6a616c7650ab92d6e47287ef110a1dec3c88b5b070a0c3c4c74b919722267a615c30f067930a638d807a984f0f9c3d448618fe22182612c7090eb1216e4a7885a98472e2c48b4c2190fa0cf260fc71b0ebd1c5e38f8716983b2bdc4404c1b8bf61eea60ccbff10b1305e28a875c982b18b45974c13893e265a608c2f10141303e304872b0f7d30363bf8baa981718743e34bab930225e45d54c098fa217fc3268c0789ea1eda602c3850f25300e4af887e96b700b40158b5a975309144cb878b16e21b144c58ba913553006309859297ff257c48c4bfd9606215a5fdc14317f3254c5fbc90f10592d3e3bd8b4e97eb11242b14bf38fd62532418c95710612fc63dd85010f712fbe31680a097db02340b3880b106725644194bab8f8a1f1c317862d17552fae5c687ba97d315d427f87b697cf09744c54be5805e00ac5f1c52d0ab92f863f6885c97bf1d9c43e896b12752f7623885628e4b1c9403d4bc38efe2f0a5edc7390f892f66185842897af0c2c2184bd592962f4e4af895c97a32e2c43e4bcf8b3a1e4a5b7c02f00562dba5e6c5410b292f2e581887c979310245804bc78fa217dc3dd4bc58be6164a5e1c5410b3618742c94bc1805a00a45dfcb6b04c52dfe5bf885c977b0c2c2194bbb8e521aea5dcc7e9176f252c3c44bb58fe2221a5d9c38f17092ec62d0878e975f0e3c3c84bad8e721f0a5d5c74101412ea6017802d005600a433886bf0d7611fc394899706161ce45c789bb131e0cf443e887f0fe61fa44b488bd167a127c4db8519174f1c643af4ba587d201ea5d1c94b12be21fc19e4ba18fde23925cfc55d123a24e44714b9d91ca2e6e48788849733257c46f4b9787121e525cacb2311052e4e2d08b918ef61e3a5c7c381046e09ba5c6c949171725ac4b44b89861609ba5c3cb2d0f152e161858274970725443c64b8191822dfe49c895096fb25a43f98b7b92921e22429c94710a52d6e5ad879096f30e6c44ac7f311292dde1888b75805a00ac19e4b6b96d621725adc385067a263a461c7ef1185191e38887a6866f23b44a7896e826f091409b802d005604644cf878116b62dc44d989970d9226ac33886bb0e521ce44dd864712d21fcc43e8337131e2dce1c287908c8f1ee43df86470f1e16844d34b718d96265a5adc97f005e00b4014800512ee099c42f87ef1186265c5ad84a3011a121c40688b7928e22da5b7c52f0ab92db64608b6b8fda25443c54b698e321eb25b3c7f312921e2a5b2c7390eb92d8e3c58b2b965621fa5b0c08d10121f5c43982fc96b700bc0148b5a96bf0f9c2194b5d87ce1e9a5adc4a309e2129a434c93310d12d6618883c106712d5e3e6878696ab119c34c4b538b5a1e4a5a8c4770ac20d541f283e300f52d3e2a0859d0b252d3635486a709d61c7403d4b4b8d521a9c27584789673145459c4b49852e1bca5a3c73b01412d1639886f29687237c48c855d0d320364107835496831e04228850d091d2cfe3bc8774967b1f343dc4b3b8cca1bdc36e492392d6248a59cc2f501412cde3bb87c2966b15e408c8a42966713943d24b318822103c0504b2f8e7e1f0a596c9191657257c4a54b29948603945384afb95f60042593c3b3039a171a592c17b0b8d2c8e3f6891c964304641b14b1f87661db43e24b1d8fd221fc19d4b078022087c5834b1b8dda1bcc16384e500f52c6638586ec962f202c58ac06916271f6c3ff4b1184a20bda587c7d701be2c363ea8010961719fc26186f096130044583c0690faa255c3fe4b0592922c0e4b588888e2f1c8403d47158e2e1c5403d4b0186420f441d94aff87f21ee257ec467152d2bee04687d912b2202a57cc80b01192bde3f5896095eb24ec4b5894895e7113c22586ea95e3152c2a6802495df093c35f4aed84520d4a575c033019206640be808f00f5) (q (ReplayFast.packedGroup 6 0x2c405686c704ee280a63acc8108ce2e7a5a1c0b3016231d45078457144e19945a18697123a1fb44418c9d19431de43c84c9d877603641b583490682281a5a1c6c914062bde3bc8bae91bf17ec3db47e78b4e283c509852d08ce2e7c34d445788ae28ac3f3838f070a280c10e8a068fcf083c22b8a2b0fce280c10e8a07185e02c40578091011e1e44218877708251f5e18b83628fab2bdc48d445788ae1fa44a5888b041e1f543eb8a03016202bc05687e706d60e04503830f04e209145b2836114661fbe1f983f9085e0f5c50547e7816202b413b47d7816202bc10e86c7140e0f9c3c5836b08651f563418c4e88af289c3328919127a1f9c501821d140e115c51586c711be2d0c3ea834907ce0f445178a0b0dee32ac34a852b19891f563f38a031686087450387d5070627fa3eac457145632e43f38a030d8e2d0c1b5878b12a61fbc41689490fe6222446f8553043a281c109893d041e289c33289bf130233041aa830d195214dc29c811906ca004465082590faa05043eb818d1939330622b8a2b19721f9c50186c716860dac3c589530fde20b406c8119194132be2328694995b14dc5864ca186d604fc0268a0e9687237c22b8a2b197215b43f38a030d8e0874503820f168627fc1bf878b1292254c3f987ef111220b4650834f06ae0c3406c811906ca096409f4ca187761f9c501821d140e115c515895d0f830f9c3e04b43815e02b404789c302020d4c0a78325025d1f063418a27016602c4057806f00da28bc3938cbf0fa61f3450f8a330cba10c43e0875a91bf32e43f38a03043a281c49e88df041e289c5098b43194232b25a1ca27127a1f9c501821b0426087450384571972246451586c71426329c332852d1952083c4df89810146024c037806b130a33045178caf198e0d545a1810708c2008405a80cd0192004426387d50fae1ff403485db0b96286a663ca2712321f9c501821d140e115c5158cc107ce28ba660ca130cca3302657c14b195e0d52660c6f7198132e665c8a16998b116c2b44cc38dea1eaa65fc6f70f4532f61f3835499731f9c501845714561b1c109821b1232289c33289bf1302028c65c8a2f0dee1a5422d8cbf13fe0dfc65e859b0a82283c50f804d08ca11743e985e90f1a01a44a987fd0fde15a43eb882d01b21f5409f8111002133066408a0e997f167c65eca0f1902284a65dc5310a662c2265cc7e71406087465bcc27140d32d619183250049329e33286f908d21a5222bc7e71406246422b8ca699670504658c88912d6209a656c6650a5a32a42ae80d906a5329e5138665193e1a54649c6c9141d115e5078ca708b61f9c501821d140e084c10d893d041e119c232845d14260e142d38a1f142e1a0c049808f00de01b40358c930a5614d46568a1b0e4e1ea42b483dd068a03ec0be85cb18d6131c31c84570eee1dd2649ca270cca324a657c3dd1956282a656c9bf1302028c29c80110faa1f5c3fe80690bd21e945174c938ece30bc6494cab862e1d9a654c30d0ecd1f9e10780b1015a1f9c515838f04ed329e2ce8a0f08ce284a3f3c7e7144e24643328c9f0d2a32963628a0e99471ca435c4c9f816602c463a4c8f86d6323a64dc57b092a04fa3ecc9590fb12c5e58b808c8fcf083c3488693193602c4056827104ee09141b5878d12921fcc44489690fce287c64f8ca188ce283a3f3ca2716ca28cc34989250cca02cc05887e710db1ca43ae47e78dbe1b743db87b915fe0a940f882d7050a10e426785ff0bee21b425887e71191327e509836b0b52166c4ff8a170232323e1b2830f191d327640d80ec993724645138665016202b4138827716ca09141b58a330fa2283c3c58a1f190225241c0838d14261fcc50389ff0b3622241878a1702320d9264cc30f06c5134e37286df09a612c264bc38904ed32561f38a0699270c5c5054c9181c20cea5f1c0e517c5323e1c08a0696cb02cc0588b64991b0ec45054c8b8be6171a644c7fd00d1321e05980b10ebd32162f9865c98fb17cc2fb8c7c99070df43c44c818d8a119c34a4c7f92961e1263ec5c5143531ee5cf8694961b1f5c5864c7987e631de1dd842e98eb1bd43af4c4f8162313a639c96118e31fac4a6878898df039419d4c6d811a1cbc4088903126923164ab88c498d7150c2e34c698cca1cc456f4c6792b631963f9896915fd318e19e833f06d60eec2194c1f8a4e307a630c0d102512e961f58ba498bf13a427386a498bb1cf412986ba98b71c8c3d24c598f861f1c2068b3897cf12345f34c578f023156011848b0d721afc39e825498a72b342d08ab698a31cf43ae4c4f80da01bc05987270ebd313655086c915b9312e6248721016202cc507875f0d921c645114c49806a00dc4cc86c9135a311e33886a88e431e94390871f00f631161f587a898870de4620c04d028530fe55f859d156130f60de81c9085d30ee28885050eb930e61f38350986f1ce435c4bcd8b3e2f3261ac7390ea92ef630d8656968f1cf45a3485d84c621743f68b82910f07a45de47f1910e1fc43c34c33861610aa618cb2d0f09304e1828276981b25bc603cbf30f092fbe49c88c097cf1cec35c4bb9977221fa5f2c02d00562f061878ba30f112eae4a48786975309143614b718e721aea5b7c3f9183525fe5cc894a91f71fbc4a948ed97ca267a469c36b0f21227e5c5895a90f3) (ReplayFast.packedGroup 6 0x253c4b78dc3129225ac4448951127223044ec8729115e3714324808d09fe1cac2528aab0f0219e409a8d810d7537262f387a100d20acc19c48af8f0a252c4af895d0bd225244b58889061e0dc46e28729129a253c4b78dc31216254449c88c110fe095c508899b13b23024046880b101225644ab87ff115e1fd46e386f51b921d6428c864d0f6a179c3d08dcb06c60cec099804e9b971294253843708dd3726380870300d1371e3d183c9078e179c0344dc585be0b741b04dc38802370630087ba9b7f03841e4833a9b7b0ffc58b435d9b7a17f42fc835c9b7b19342be81d309060d726ddc193067536e62e28aa49b6f07fc1d8480580d2240c4024db58c0a36ce29a85749b6319543af4daf8eae13a43ae4dad9aee29aa6d5c7770f2136a60e084309b4f0c3c08c836f06ca334c2be4d359a6a0d926d2c7cd0fa22abc5538da387ae1e9c1eb87171b43079c21747d98fb200426bfcd7f085d2cc63bf8b30962701a4589887497232e441d848b1928e22c26cfc2d1059e0d826cec3bb0761366e1dd8d9981b20cea6bdc42b1af609da6cbc959115d36561eb87a69b231ca43da8d909b2703240cc81089b2315f423f86bc9b1f07fc1204d8d840e08141d84d8b8ee219cc33b8d8985360ec25e5c30f04ee09d4107824506722f2c1b24d87823228f26c2c33718e9360e4af895d0f453606122836496b72d6c2c9854d02fd0d76046835d080535fe0f583b29a5317dc6944d7d852e0ec22c8c76b0b2135ee1dd820f067135e63bd87949aef08dc6174b318f8a1f1c3168741166107ae0dd819703d535d61dd87a29ae714d45524d7187720ec40cd8b1a98531c7461448b592ae22d26b7c6970d3a199c2354d6d862e0fe41ce4d6b8a861ea463585c5058e066c599807a9ad3100430787ba9acf123c28385150eb13596177829a9ac72cac19c4d6186a60d3c0d0810696972d2c6afc0370d512bc601a822b15e135762748528927b24f43b34d5b84561a9a6acc77b182a2d9439c8d111a4e1f1431785830d8230460238c109aaf1d0420787c49aab011c17882549aa700cc01b85669aa315042ce856496630284598862f0f8d353e0e48598999f066c2e54cab9956333c63a4d4d92ae20226a5cb950671352622584c69a8f00cc0d087169a8b1d9c66785749a8700cc01b8568925f255c4974d4186220ce269fc7770f1d32d64c289c3196934f639886b8984b02cc0588731184934ee05980b10e621d72470c94f11c134e63a187c2989f19c4627491b929e246a415c94f105522fe4a788be9a130fcc6844d3781f60d42449c8ab112534d608685989a3b1ce468e4d33811e01ac698c0d502f934be3c08021091604a42cc4d2d871a10a2694c7d11a5134ae5c687b69a5330343db4d278ef21e3a3f7c0b1015e1fba692c15113fd348e05980b10dea1bdc3ac8731144d348612786ba9a3f15042c74b9b8ce208dc35448e591ca2e6c19d4d1d8efe1f0a68dccd306c52d7e05880af070a2d7a68cc6650d2d2036406808c9a2f2f543c24d158e321a9266ac37119aa281a689c37713fd344639c877d0f852eb63bb8bac9a1f14d42fa8c749a1b0fe418b87bb19b20d8a5b3cb671111342e3be87c6960b2c143c4490d921e24323f5c02102f61faa684c10d06c52c2e3b984c316160ebc2e64d078ce2288a682c53518e9340e37a86a69a031dec5e74cff8dea1d6a67ec77b0b3a1e3a0a2c08f13860514063812899f70c841d94cf987e633de1dd842899eb02bc056836b06e20ddc50389ff0b3e33ce080815899e31f343c44cef90c2099a676c30f067133ae1f987c499d3036422d856699cf1cc43ad4ce5846e09da671c72919c302cc058875c974f02cc0588ba699bf1ca43db4cdd81ca0cf266dc36119b325bc446c94f1119335e10e8339172a2d5266ac0b1015e0dac5af4cd391e2243c4484cd199560d8449e895f1115333e475895f127933361bf88fa92d31b2c507491d879e252247dc6cb0f15238e2968c748fe723c447d878a8fdb1fcc47485788fd3115c513866514661fb450f85a7141e284c2968b55122e1fcc474893b12d21d9c05980b1015e1d7432e87290be61fa23f6ca270cca115c51985fb193e1a5c48e87ed1106245c3f98969016602c4057875d0e521efc3bc83f30f220dac4718385085e1d945038ccb87760ce265bcbcb06c531d608c857891c7115c5138665016602c464f875d0d2e1ca448b87f311d224ec4b488e312332d9451948e38bf61d9c3f4c7bf0fcf0d6c2bc434988ae289c33280d9069227fc6658a130fce169450b8a0f0a5a119c2ae88e30fda247464f869a8fcf28ac5138457069227fc6658a1301b21f9c5178665141e1b145aa89190fd2252c63a8cb6999703643f38a2f0cca16ac0808a2b140e283c3628c7512961fa448c869719931bd43d24c7586e21e2a3f3c6650dee1f9c50985ab0b5228ac50f8a0f0fa61b1461847e78fce28ac2f18a1f0b46285c507852d18e91f9e3f38cc78bc6287a1a4c6830692313a1c4c3890f2133160e9864c9983252c3c54c3198621a5a65ccb2d0d2d2bd63b38af50f150d261a487a88fcf16843f38a1699530ddc3c44b43898e17123f5c4c70b990d2664f8b4314560eec06c8457144e19941a48a0706fa0d0444187ed123a1f06652869686930eec5138665069a0d2464e869712361fac4b087c0993b))) (q (ReplayFast.packedGroup 6 0x1216020848488db00bc236446b805e11aa237c02f08dd363e33e8aee80a300a4028404f8052013a077c02b01dd148605585208a3f02ac28f40538052014a074c02b01d135de15c8d8e9abb0e146174d4d870235da6a4c0b31ab931860228c60891f012424740578086015a294c0b30a5104160198104820f00cc08341098066042202ac04300a92ce60248b3882530114094412d808a04b2095c045025509560238254825f01140974479806e11e2085c0330215090e01a824288f700dc23d447d806e11f2120c035048108f601a823c847f00d411f423b806a08ea0f5c0af03d52d1e0198d92929b138c6a4435d9a9a0c2c4a6876b06ba276c5098405080e02845a3875d187622242928aa70ba636e24a6c35d08122ac44ed8a13080a101c05083f3133a0c2c5a3875d0a4a141c2848a91154e1b0435c824f0ede19c433d8baf1552009455687d10d8a1e144a6894f12de306c55185990b1e048c2db4da3891a1b0a6c0c65d0cae07a42d94b8f8e161e9a578c1e30865222628b85090eb921fe3ab850b0ebd202e5be8c1a8fd70dbc590435d86160d74509899d0fd61df43bc8ab11b4a2ab23f5c35d142626745d78aad17b63694558435d86162a446e3880b06ba276c5098af10ed61df43bc87810d662ac45568aa30d8a2aa439d8731168e368c5c78a6b0f12252c4a6894912be253c4b5887f12de22243db85f30bf618145538aa5183e07846c081790fd60e3409581ce95e32a446e3835d13b6284c4ce8baf155a1b14554873b168e19c46d18af1070229ac18787891296257c43f8dbd07760f541e98339185201ec107875f09ce1ab26deca13133a10bc0ec81e118521d7c62f852895e3371c548835d175e2ab439c8ab10d8a2aa46d18a1313b62d1c405899d086207840e081bd03ba36f402a85b704ee2bc42c94929927224a2457c8af0f11371e405835d142626745488b3115622bdc55686c515520c2c3ab86711b461d7461483d5085e079c6de8d5d17cf1e045f34dbd954e2ab45518dad96fa237a6d1c36b06e236b2440c94f1101360e3c08774924b257c492480b8616202a6bfc197085935ee2fd8da690171ca4509899d10160f541e98daf00f52cc63be87c490171ca41ae8a13133a10ac217838f155a2a443628aa91b5e1d5c3ae86710e3230a455781e7032e2a9c29485050a0e1ae42e9876b0b962a923ffc5e90e56023440589590ffe371c37f86fd00d11c4e38986eb09c61a92457cd8312951ff60e383b286bb284c4ce8af7155a0d743fe87cd0fa22abc553830b1b45202629a8aa28ffb3534457830b15ee2ab45488b31071a28f41c08a6b190625344a7896f06d60d74509899d0f6e17cc3fe8aa710120f5421183d300f62c46293865c90132a4457b8aad06ba2cc41b5838d147a0e04535830b115e1ff455389db1426267421781e703c22c444ed8a13168d1ff6641894d129e25bc40488df0ffa2a8a457c8af1a9b2abc4aec3d70f5122be394830b15ee2ab45488b31071a28f41c08a6b1906252c4af895d06d60d74509899d115e0eec1ea83d30f4601ec37a88090eb6149c55348af8e520c2c598838114d60d7457b8aad1522276c509899d085e07444578aa703ce0784588c75d1b5e1d5c292807b01420af45884bcb8e1a1c3c03d4b3186ba2bdc55689db142626745988aa7061610ac21883d107ae07a45358aaf00aa0c3c1b88b571296257c43f8d7a96632bdc556835d152228444cd89d9142626743c2894b129a257c4a7895d10fe242c4b7830b085610c41dd83d107ae0f541e981d114d62abc03d830f06e222bc19c87a3099a0acc6e185e90f7230246de48e99a9a0232416c4b50dd50d7657b8aad15620d745538c0b15462cc41b5838d147a1e2c4a4896b11d220b2598caf7155a2ac41ae8aa718162a8c4ed8a13133a0c2c215843107760f440f48a6b147a01541b8811917950d761ae8ab115ee2ab4509863d0fa62abc18583d7085610bc1c681eb1afe0ed458f832705de1ccc3d388c1857a0a6a1aecab115ee2ab4460838d070228f45358c83129225ac474835d154e302c551882d905a14d455286171a1520b663a85f31a150d7657b8aad15222ac4460838d147a0e045358c8312a6243c416894912d623a4444894d129e242c4a5895f10fe0dac18789db1426267402a83971422276431e830b16622a8c08c836306ca0b6c122835d1b920eec19c820f04e137266bf842f0eda07443e381410be612642be48c195ee2ab44608a6b06e21e1c4a5894912be25ac43f88891b922a9c6058aa30616360618789db142626742158431077607a419c8a3d00aa083c08c8d8104d9302e3bf8c0a9b932bdc55688c114d60dc43c3894d129e242c61983d7155e372437a830b0862074439c87c90eb617cc6e6c5190c99372657b8aad118229ac1b887871296257c4ae830b1aea10aa460c3d1186520263c2894b12be17a4187894d129e25bc6e1887f1422266c4ec88c10f721edc1ff85ff101123061878785129a253c4b78dc3129225ac4448951127223044a5895f10fe22bc6e484f509fe12943d08139067537261878dc50bd228444cd89d91013023440589590ffe37223fec785129a253c4b78dc31296257c4ae8a11133627646e387fd12ae20246e687b90f6e0ffc2ff808c9b9b266c50887851296257c4ae8dc70ffa255c404830f129a) (q (ReplayFast.packedGroup 6 0x19947124e019c160fcc6888e009c37286c00e8019003623da706c9a313c2286452c8ac7043a0dec3c48e15129538066f98e0d1c3638243dd896f17e6388471585cf14aa38045564e338622236a715ca59158e380670087889c43296c5688e011b49386e6f98e1b14262ac44ce8aa9154a2a8c5358aaf0f7614d4188896f1c5622b270dcdf31c42386c5594e3187221e4a710c52d1c422b2c5608ac31346278450c8a5914de1eec10e896d06da3852710ce210b9e2b32710ce210b9e29c2710ce210f76173c56a4e2192da173c70ccad314b608747104e0b9c163864717c7770f8d386670c8e0c9c07380c0b24e2d8fba20d270ccdff062237cc70c8ab115522a8c5578aa50a6a26745098e1711b638ae3328e299556389e3d287a907d61c5270cce19159a173c5614e23971635da412c8251019386670c8e230b9e296a712cd7711b625b2711c21d1be6173c56a8ad31c2e3886601877911a6387e6a08e1d87761ea245cc1d50fca20fa27bc04109ee121400888b89c37173c55a4e199be62b2c5608a5915660db4296821d143227844d18e151c2f25b46bb4e158622300c46d833d1a82199c33480e701be0ef458685e11911382e6858e0a9c2729bc2fa8a6c9c231d0c55c4e0b9c162ab45688e0f8b9e2b1a705ce0b1c1b2a1453f85cf1505382e7048df31bf5382656a8e079562173c5654e05877a2c225e8cbd10f75380e4198af89c030dec6ffca6b14e2173c5374dfd9812178458b4dfb9aee25bc5f98df98f1237de1ba8371149d37ce6f98df51582181455a4df58bee17ec5594df395aa2afc2fa8aca9be30c5c1b04def95a2174c56344559baa11542ca4d71852e35c26f6c10307ca0d426f5c1190af937a61bb83751469379e0e3817e9bcb0dfc02682669bc72b542e98aca9bc32b743638a649bbf30a403d84770d55377612986c29bb70a5c5e586ec9bb32f2c3754dd78de625e414c4dd5809201142ca412d839604b259acb351569374e56785d3158937266e48dd195c61bdc56e4dcf838e05f26e4cae31b1e2b726e3c093011e18e26dec349144536e649c89111b1f199434a4d5f806a357a6bbc3f90f7534be01a803306a518d634083230ee918c631a809d0c61315e04c80950c7131562a2867f0ee927ee669836493ef072c09749f38cf61ae24f7c35106ae0c8c11e4057815a015a0fdc3170cca0924109828306ca07ec44749eb936a28ac03d49e78026005419549e3959a174c56149df823229024edc5d31569274e0118209098a1bca4afc9d312bd275e19285470ee9274e3d183c114e2174c53749cf856e1bb24e5c8f70ba624fa4e3c03500660d5a4e1c049008e1b0a2b8c57106c925ae0ff896a938308745ac49b986a60d44161823c92fb11ec2b149798dd60af4379496b857208ea4afca850ba62a0a4acc67b18ad255e33d8c54929f152c69748df8f9e237a012c9a10049250e4ce8942928326e44a0493f935224fa49ec9b5127924ee4de893a927326c449c4933933224ca48ac9911229244e4c48912922326b4488490f931a243a481c995120523de4d288f6928f1de46c740a1930a028247ac98511e923c64c188f0808700c4021403992f600e2454c0271151251601a8d7680af00c402b405580620152028c0a500a1013e052804e80a70294029405180760142027c03b009d014e01d8052814325f4050401d803a028200dc01b0141006600c80a0804b277c012494393b600924a0c9f7004924fe4f38024927b27cc012493b93f6009249cc9ef004924ce4eb8024922b273c0124913938e0092488c9eb0049243e4e580249207274c01248f793c6009247ac9c3004923c64e08024812f025c0124095812a0092024c0490049011e02380248087010c012403980720092454c9790049026604c8024808b01140124069915201a2008c8a900211fee45487fa811b240c04647e392061f8a401c93310051f9649987e48fbf24cc3ef4845928e211240cc94710311f764a387dc9097251c4254825928e209240fc947103d1fe64a387f8918f2564463486592b22192424c959109120764ac881c8a7f255c29f48a592ae2292431c95710c5213e4ab884e915b253c45648db92be24f240ac95f102923664af88f6912f257c44b487192d621c240bc96b102d20464b58810900f25ac40348ab92d623d2062c8ab0189226e455889a905f22ac4174447921e111a407c90f101d235e48788f08a0724e428142e192720b820fdc93903f51d9e4a287669197250c3b348ad927e1d9a438c93b0ecd21be4a087668cdf24543374845922219ba421c9130cdd14fe46b853e9083236c29f481991b214fa281c8cb0a05111e456844685c321c4170481790de0b820fdc84503f5205642181fa902321040fd40c590320312407c8170189201e40a80c4811b20440464803901e0232034c80700d1200640080688fcb200c03440118fca00423f1c7e300211f7e3ef80108fbb1f740084b498d022d225a8c03716a1335e3648cd698af007462b4c55803a31525a0c049168136963c48ad09acf01246b34d2f803a34ba62cc04918b11c4e33987129b271df45ed4c5d8cfa31725f2c37117c9047e01e811e85fb02a417e4b458cf22d120eac0a703a9075e05381d681d700ac07540ed805603b2112c02d044908860168220844700b4111424d807e0932243c041090d) (ReplayFast.packedGroup 6 0x167c2b14e7f9466398a704ce0915a539f669587869cf71b2c54b4e09943e398a6fcce0903a637e453c8e7994c62b941bd8d7712de2fcc3c38e778d962a7a738c1d1085d37e6738896f17e637e45158e638ce2357c38c8e629ce31edc39487810ce21ae42468e6d1ce139d635486a51ce70b1411d4e718e321d52736cc5f0a51394e1de82190671382667e81d383a6382459a8df31ca6293c53b8d7712de2fcc1ba87889ca737cc59a8e531cda296c568837b1c723692729ce5314b139b66bb896f17e639b43c4837b1cdf173c52a4e6d8b9e2ab2726c7110f492cd63bc878f0f221b5e1c885b08733095401181fd1695074e1cc8df30dae074c5648abd15d214d46bb896f07d21de463a8e4c83a737cc59a8ad514ca2afc5658a7b03a638aa281c5ab1cd5074e1b683110a6a28c44fc89bb0ce21de47218a4d1542013463a8cab023223bc479866b0cda20bc4498141027e0d8c1b281d301b60fd41228502966b37cc59a8a6f14da14d46bb896f07d231d471fc7791c8628da59acdf31c7e2b0455a85350ef2390c6bb8337166939ae1c887969c7f37cc71f8a57156635dc4b78971111a277450a8a17133e26841888e27157239ac29e853b0ce21de43c88e4306d628fc1fc836306c22a4c733c115048a09247334e6b911a277450a899f115a198c335866d0ef21e44721836b147e2a4c734c3f906c60d8408a8111048a399e12585038fba1aec35f880d0e5211fc256851b0a0538fe1888e3f1aee25bc44687790f22390c1b589df1ccb0fe41b14e3f8a6a38fc3bc8e43146a36146bb4e3f9c7e198c6af8719174e398e3528477174a1eb2730c515091d38fe29a83110f06154c6a288db10e223ac484896d10fa15e43dd88791c7e083c6fd4e5f8ce239763bc86b89bf71c645d386ad006e1c8236bc55307321a0c6f98dfb15922b4c53c8ae5157a298c574853506220dec3c4894b1292300c46c88db17161b5a6fdcdfb1cb7264450387209bf737ec72cca33137a1c826fdcdf31cb237ec5304e599be635dc4b78bf31c16395a431c863161a19ac1434e57945626d439048458a8a11d422c46d786f62ddc3dd83fb07fa1edc3b087891292254c1e7890d0aea15e471a8041088613fc71f880d04221b5c4224e53958e393e1bd8e498f1238e671189489c0319c435249078a0e14a21cccdf30c620e5c700839915b629cc56e8ab7158614d44838ad91aee25bc1f487791c8631d45224907956e14d41888acd144227a44d68a5d1356288c2a98e0b129625244a98c0311b2236c1e78b8b121a15d42bc87bb0f6e13fc22181b507f6203471f8e2704222b5c36bc7dd0dae38e21ccc631072e38042a98df3120e0e645648ad314f22b944db8abd14c62ba429a8e0b043a393a1cccdf307322aec4d08abf14ae267c50b8a1513ba29b41bd86c71c160874188894b12922ffc6018b8b1c4e0ce43dd87b715720efc1de83fd07f619943958ccb8d2e2be437c8b14873337cc6658a7b149e29c44c789cd140a29dc53786c70a6a39243c28d291296252446c88db079e2e2c18e831f0aea15e43dd84ff036a0fec1cc880d0b8610fc3ee4ccb9be60c446658e531596268c4f08a19134a296450d8ac7043a0dec3638e0b129625247138bff18062e2c5628697067239563dd87b70e561be437d83bf07fa0fec58b4e53862214d443889491ca62b9c7058a649ca70c4429a8e249c170dec3c44ccb9c1637cc3328e2b1996269450d8e519c4e2b12665c66519963816501898d1c091f6e3ed89489c9f252c4a4895318060f3c5c5890d0aea15e471f87ba9997199471b837b0f122e346654e37936a28ac7138ade99971eec1f9821d0cca1d8418885531ca238dc6018e4f1c4e02bc0588a2b085e0dec6654e4f8f76009c4da837b0f12252472789529c6f1eec1fe87b70cca1d8447589090aea38d427f8e369ca31eec56f89af06f61e244a5894912a6300c727c3cf121a15d471f85789c170c444d48a1f14b62b04568853506f61e24713894b159e199446d49079be6241c4d08abf157a295c4cf8a17142a27745598a6d156a08741888e27157219946bb896f11022234456853d0a760fe41b683611a8209241df83bd0fba17444004b1384c62c4c13349078aa6241c56589a313c2269452c8a1b14de2b2410e83111c4e2b143328d7712de220444688ad0a6e14e41fc836d06c20d8c6a0833d049204641df80eb0fbe2082589c2cf16260bf2483c535120e382a726ce431495392e63a8a4c920f14d44838a7b14f239241fc8c1b12de0c5c4564e49940e26443328e2714e9391e0b18b08920f241c722ca631c7b280c4c687209c0b389c52f49079c7a0c4429a8553120e17442ea821d0a6a199c3348e4513ea28b44db8ae918361de44b78e4311020fa4525857906f2044c7028d409c8b1994715821d183625bc44087a907763912721c5ab1c6138f618885350aa638f4483c8711196241c43e88d71c6a390c2bc4e4586da3502721c78310f2087418885350baa17441b68c750236350419e80eb077a390640f88009c7f06d471a804107f61edc27f880311d2208418885d50ba232241de833f1a8202dc1bc80ea9c7b38f41fc8ae89c7b19941fc8e2a9c7713fc6364e39817e170a71bc04107f631b43db4e358156029c3264e2b95c6388638587a49c172b5456989a9143e29c41888e27159e)))) (q (q (ReplayFast.packedGroup 6 0x2a7c23f81330a39381e3948a6315ca0dec4db8a2d13ea0d846e2824504b22be458a86710f021b0c54f847f0a3b14742524dff809a09926e7ca6315ca0dec63287889ad717fc3008a6315ca0dec3c4894b1806393c4a48b0317fe26dc51689f506222b6c10e86c70fe20efc6328c8b1b8a31b2632cc651291345635486a503fa39ca667c6710e121a9a665c04d094d2da633886a692eb2da44ba4c8b8cca1cb46654b698a86350c5b48ccf06f6322a667cb690f520eec3d28ccf0fe21c642a18d4314461c823f8c21d0d8e1fc46a04ccf8a86350c645ca2b0e4127ae37a845b09d61a7436389ea97a3087434e4b698a86350c5018720902b074c40a8aaf15d22da42fd8cfd15792da6531836d1aee2abc188896f111a33f455e83f906c61de47218119149520561cb8815146626945584815902a25d2575c2d917d925d64ce8a130e41205618883970a861ea43d282c7134a01bc4ba8d51102a2bac64549a58f521e9416385431a8635ac4d287110e4601ec0cd81a10b9615a4589c50f129925d63d483bb142e371c63587ef02b6306c4ba839c934b1ea43d282c70a86350c6b589a5034201ec59985cb0192373a4d2c2c70a86350c2b484eb08f601ec2258cce902b0b1c1dd8d430ef616746a885630f2603640d084eb06d601ec19d87ef17a1074e40a81d31bfd191e5388a6f0bee35da0e9c815134a2b4c52d81d315a20dec5dc8aa71582296c7278a1d134e279456a85d70bb62c5470589490c8e2e2c304860b1c422be456783fb0e5a1ee2323ca1d13ca2b544a48b8b0f761edc71083fd07f62b3c3958af883a720544d28aa7158214bc52d8ad315aa0c440e98b691626381c5668e4d14860394323887d110a21c45d086630aba116c68a464786220cec1df860b0c12175c2de8a1d134e2794188833d067608641dd8b150c8e2be456783fb05021cb41d187b912eb226c4ba4e0794b60c44703887d10e219947108ace9c1339345214e07843a2da43bd8311067a03947138a4296d31dec1b583790f2616945214b1395a60c445898acd1c9a290c0728d7712de220419d83bb16d137e622d855c9627386470b49a5902a381c40a81d31bf226941bd8b130bee18042ff8aa51346278450c8ac91c122b0c3c4894b1292300c5c58e2915f2393c728c5e50bc22c52727c37b1c1b0c447294e0986f61e244a58c0317fe1e0c188821d0d8e38346cbc33d0ab31d842ac86989627393c6fc49a5934a2abc2e78ac8934b26946bb85f70c0217fc55289a313c228645638b13158638a457c88e91b2e39345208e0901ca0de418886410bca178464483bd04320d0443e888510e22e845fb855d188610f42364e098bee0c447044e4d8ef6389a714c3fb0f721cb47268ac49c131dec50c89e1134619042ab85e50bc2383c7048e289c1f084410c8cba9627383c3bd85f70c8238a410e8a1913c2268c1bc80e51c2a20a45894e0f8bee0c443bd86410aae38a410e8e0986f20cf44428bf71627310c54a49a5934a383c55649a592de26942fb8aa50ef620ac3c785a514822a540728641188526965898aa5134a2b0c50c89e113461dec4b7888111c20c443c785a514820de4072833d0676083c1088219077e17846448a1b0aba116c6234a1b8a6214cc58649a59436269470486651ca138a65208e278b4a38c2704c21d12de246c54a8e058d922d52589cb131c0a173c5548e4d155538163bd878f0b4a234c2e7896f11020c445ba8973121a38d44b68e85111a25c455489d9147a2a4470288ad0cc619b47344e0593b225cc4868e3512de22344b883110a7a19c41fc83631cce37c2589c77b162638141b583790f2616942e78a3c9c0b08744b7888112da0c446a083bb1c12236c702852f0d922a42704c96f11020c4419e8b7512e624344b687611a4e169471a8e2701ca3822713ca13133a38a2704c9c51c2938164b7891b1c112c4e10e877b12de246c4b683110cca236c297899b14221e3c2d28a3d15221b2402686970df20de4440885b1a820efc1de8b129bf339bc52c4ce981ca28d240ac1d30a8237e47028ad513ca2b4c4d38a1d1352287c52d8ac1159a29c410e831119fa2b441bd86c70f0e252c4a88bff18062f846a083bf077a389c56786651caa33a434b86090c16167c37c8a43152e20046448de5102a0b3c4744e059c0a38de72d8a789c5714f43ee4e059c5637e40e98e571c0a38dc7468e6306f61b1c74547078e0e01a44964e8d95b6288c4d68e2715ad398e2fb89a5143639445644e379cc633f471b4e059cae38145314e579c5637e40e98e5714ba29647468cfd14c21b145294e8d9d1a3a3e67e8a609d1b17dc74648158cca0c4446d8e850a7a1f7410b828310293a366fb8e8b9c721e1a72bce2b1bf2074c72b8ac915b617dc74586c71cc53a2e4db8a2d13ea3954731ccfd15c9395610e866506f61e1c4a5894917fe300c5c586971caa350272bce6319fa395a744c3090eb5398e73186c71d0f1b2c54c4e6386f61e1c4a58c0317fe398c1bd83110cca087434b83390dea39fe1dd87ac9cc7288c4d687209c5737e40e98a7b15d238ac67e8ae699d32ffc601869919d20cf2715c31115ba299410e8de106f61e1c4a58bff18060ce471583bb0cca382666186969bf338246fc8e7f0bee2b2450d8e629cff39fc5744e858cd614ec46d4df99bf23a0e72c8ae89d03) (q (ReplayFast.packedGroup 6 0x207c7584ea99d522f944d94eb38f7625bc4b689731056220444b890d16ea0cec1ce8b150fca02e470488cf10423ac604481af034e03ac3268141009a147a754cea71d561e244f84e699d520db42f48a11133616e418883c11cd21eec4b7896d1102223444b8eaf86c60e740d785e71c1139a64ec8a11133616e418885fb1d563ab45518bd31cd228f2756c5ff0c020c441e08eab12c2256c440889517160cec1ce839b0f72036c5754eab8bfe180418883c10f46179c5bc8b15100a2be44958eab0f7225bc4b68881112e38241ce4eab86220f0439682d907361c1444c888113812de61888b789c8339040754ea99422266c2dc8aad06f61e24753c3110782252c4a48c03112e2e2c2f4839d0f76179c3008e089d4b02dc29c857891732c5445c8af89d4703642b24ea190762be40ea8e9f8a36193274ec1dd029d22e62ff81370bce22e43264e9b8da60a1a74cc02b0052001409f4e978e560a1a74acaad1d27150c2b24e9186220f045148a110a8602940558789129625446018bef067603642b4845b141a1b2c2534e8d910a2fdc09f4e799a823834739c2111611399e23a85629c130c44706833b0fca02e441b81669b4b01446d285e315a93696188805107820fe42f189a7143a296c6d28e67010e38241bc8a431c9a2ad4296860f1cf21eea704c311078238243dd896f12da22041f4889706760e740728557035e290c2bc8e4d1569382618883c10366183c1ce8ab51132220419d80e51c11399e52d85b91ce60db450e89a706220f047458e670f713a2e18883c10e5a0b64567839b0cf2226444d888112ce35044e087a3041e340c5664e7394b616e47394e7992de25b44568bd3112e1e8c1cd85eb0bda1b4c0fc82a9100a21ac1434e7393ca269c50e836d06220f047398bf11ccf25bc4b68881112e2054706839d0bd6399c73bc831191139ce18883c1100623a441b8e730f4617ac2f68c8916f338341548b7910f939ce188896112b6220444a8e670739369652d831107822b441bd87f1159a36944a5894917a6225c5c587a307361ee437a86d104f21ca433886ed159d39be36c82869cd315243bd85a51789399e18888150676037c0b34be98c1a2fa2731c4ff0ae936163818701161101460288e3691c31de436148438cca29d2388c4670945178633486670fb114762fd8e0680a301440e9cad3143e26a4390405183a614743888a6315d201442f08a4a8c8314c429987d88bc30394188837910862b942f0833b110a2fdc43e8b8b07f21eec3208c43153d19264428bf711062fbc072804d08ce310c32484a68bc303941df8e6307f2178455e85fb0a5a361460d45e1843a2b6c10789b7145a27d42a983110bc2399c3dc896f11c222b42ae866308b61aa2733c7291c1f19c472f848b169517862f08e0e9cc70de40728311067a21f45c58b03077a26dc51689f507f21eec3dc86010bfe3714431484381ca0de451689f50622320c4a58c03067a0fe44214e59840a0a62028ca6306da16e4531805115ca395e1c88ca0978b222c4b683630f761c560868bc480a326dc51689f5026201443c4894b1806383440a8953121a25245c5884307fa0fec38a47118a3a074c3888e589c7b14b455f4e2390e2245c34b4dfd88ce1572028c3f900a11c5638a81d51bf9014618887891296300c19e80e501be383440a8b7512922e2c4a88be1112e1ee43dd86010bfe218c16982d905ba09741d1825f02ce1b2c41a87f900a1385605280a904cd312e16982dd04bd311616c8b1690871e244a48b8b0f7617fc30087b91296300c40a889717320864108821d005a0c442f08e511c1e201457c88db0e5a0b64421843d07360cd42ae4b33887a236a431ce5115f120961b18dc5104a047a38ace5110751c4671e836d0e211246248864c8e2338f43888e570e2a17cc2fd87b519c60c443d483bb1a8221f444a839d02b6171c2e48549166626845d247159c46218c38a87ef0f521eec1dd896f1102350238ace3d1c4635dc37a8c45062225bc4b68973123622044868b7518961a5c3b086651c6a38544bd871513d9388e3d383bb1a82388c43e4e5b88ce1a7272bc21d0f4a218e7298ce30e411c46388886315fd387e3328ab890c725bc4408e1e8e232bfc71e821d0e2217ec2f9831112da225c3d28e530e42285c3d485490776171c0ad87ef07391c4671e87b712de220438888631c3d39564d08e4d1311218e1fe87b7010e020c03e896f1102383440a831116ea25b444b82110f520eec19d839b01be17842ab8c8910c622b2388ce3d0f6e25bc44087110fde387c10e87a50f520fac72a47118b7238f43db896f12da225c440881506222dd43d483bb1a820cec1ce821d0422037c0b3883507d6395c4df8a230fba1e947148711144d395e72d8211043a083c4b7888106222dd401b897b135a1f7429888ad1cae198c3554e5b8e2e1e9272bc21d1cab1c5c729c719135938a6298866b1159386614686ec9c0f14b42bc49758a5a22b240ac311077e039c19d451d83a620544ba851d15d1373e0e0842e9ad7007400c80468a3b2b945318e791cee298c5728d6b0bf617fc300837b0f12252c6018e4f12922c0c4a88bef112e0c446e787b50a3a0efc19d8187073914763948abd1806298c572837b136e28b44fa8e07067a0d8c1b08dc5016e091457c881d162a19c43c086c301d6) (ReplayFast.packedGroup 6 0xcec1ce839b01be06cc575486392a6243471a4647877e36ea18fc3a3073a0a9c16c886285bb084419e405186220efc648400b80a2002c53d8a4f1a8a29ac16e831f1c7e191a18fca4f14ee191c4b78bf3063d0b76005805114f635145358a4f05ba369471fc96f111a38fa754c3c30f460aa41cd43fb87fa0fec57c4ea78a36120c2524e3f9c7e33f453683f9062e0dcc5904da58016014453d8d4514d60b745388da51aed399609b84ff094936962fd8cfd14d90e7e18b8e6485bb002c16e896f17e629dc527831f9b4a1e1216ec00b14ee014453d8a711d4e35dc527837f0f1225445f0894b112e2f4c2dc8a05139a263c30085ff0bce17a41fc87b905ba2be44198b1507861e8c154839b073e0c7c0b342dd86fe369416982dd04ca01345344ea7946e29dc6a28a6b0a8629c46bb85f30bf629b42cf8df7062e0fe43c4894916060d8c718c10d1c131e042c94da58d9629a26a2c5e314e131c6270852892bf281c00c801d00362452005c0510016378c005805112be0db4223c00b00a2111c4afca5b0d1b174c52c444780160c4402883c1088e2b041fc895f10fa2254346495f87f231c465b8aa706220f046a0833b1382083c06c8acd12be256c5c587bb19fa37ca4afcac106220e5c4af86f51aa237cc55a87bb0a6a25bc45686630d4d32de2ec8ac098e32b0456883c106221e2436ac94b1292225c346cb8b073a16f43dd4447801601441fc85e90ba6268c4f08a191d4e1e24563844710fa2ed45c589671d561eea223c5d3143227844d185e90882154c18883c1072e35047068211088e290475687bb12de25b45e9889712be32dc1ce839b09be14ac4028e09115a21ac0438e9a888f174c223895b1716306c7268ab2888f16ac2e98553196e1dac71844438a82159a220c5d30bc62a92005c00b14ca0db46d2800b1562150c5328a3113762b542dc831100a20f0422085e9088621f45da8b03112a259c1ce839b0f460aa42f387e5106e0d8c0d7c1af017e059a221cab108862b9c2f48a3113760c441e0844712c2256c44688951d5d111e1e08311067603642f48a3113f226ec3d185e71aa215942b48abf0b56116c5268aa101b6013473c853709021b54706880510d635041088311073a0e6c704808703663a6c6a2444397720f04188833b1c1a17a451889bb0bce31c44008899103e0e743c48aa11c1202e44a981af034e03ac5fb804d028111066d2800b1562150c5328ad50b7201441e0844115ce110c4b0895b112a140c2f385e90622220419d8a4d01b629946a082111c1a28c44fc89bb088e201473c83a110d60b5c143866b115a14dc67e8abe88872ac4532854308822b9c2dc83c10bd21e8c2f386f50886220c43e888517de0f3c5fb868d0dfe1c0c5718add0ce630fe353896b16f31cc4376468d956228c44fc89bb162a20044588503149a349c61f8aa1009a3a2c1fa8b7915f2146c2418bed0aea1294346843b08dd3a2e0da81ab02812fb628d8483093d2de60dc85f915f1110e51889f913760c446a08e0d0676084440280d910d635442b28569157e16ac22d8a4d1542036c0268e790a6e1204221844707421b5644c88bf07d2127c31f8574888f06c4704444385ae0a1c74d86d5088e232a220cc73078217a43d185e717720f04558831118e2226451889f913763504706833b0422200440280d9103e21ac2b4845b0f122a844a589510d962fbc5bc80eb1cf2013425184430882236a5bcc0b9017a0e8446d82d71d35002e6d285b900a2002c52d83f906da28744d389e506220f045bc896112b6220444a8b8b06760e743dc87bb17e2061c05c8e8b03662fb25bcc31107821e8c26f8b791d1e062c0c9839d0676220444c4e8f8bde1f9447e4c4597720cea005cda50b720c4402883c107f2002c52a8a01131631141b58e8f0f7625bc4b6888117e62f4c44b85e90f460e741cd85e70552200440f884b1d5229847598eb586de28d2759c5ab1d213aa61be8ea90f093ac600d890e9d530aa475880eb067e07c47544eb1801a02e419f8ea98d1e088a747c36b0bf6295c6fb8d0114c131164c58a0106220f042f48c450f7625bc4b6888117a6225c6a0833b073a0e6c15281f10172179c40088050fca212c43588370446059c65f8087050d31162f489c914020c441e086010bfe31144b0895b110222545c5833b073a0e6c3dc80b915d531162fd8a570bfe18042f489c9131628041e087a30bce31143c48e8e988b0c444a589491806225c5c58d4107361ee41598c4480170db40054e918ef21e4a734c01b1279002e73485430b720c441e085e91d2232dc4b0895b110222545c58b751a82383419d839d0736306c3dc87bb042202e416c860102ce20d441b881f10d203ac14386d9115a20640058ead19fa285265bc5e906220f043d185e716f232dc3dd896f12da25cc4158881112e24345ba833b073a02e471a8b151d62200265bc78306220f042fd8cb71d5228543bd859d1aa22f1406c8b1c996f21e465b8b749d5318041e087a316f2179c2f483111d561f94003803d106e0d8c0b3888b112e0e72748c5b906220f04748896112b622045f9889517162dd46a08e0d06760e741cd8c1b0f721eec10880b905b218040b38835106e207c43480eb050e1b64456881900163ab46418a289d2316e418883c10f46179c5bc8e911d523aca758ce09119e))) (q (q (ReplayFast.packedGroup 6 0x540098795127a271c48a8371002a004c00b89c7122a3de44a88be11296300c7bb830d0ee200cc0188d5f135a3d5c487821d06720cf41dd80e513123df417c830304be111c0f4842d02b2053c7b085a3025d111e1228017002a004c3ca893d0f5e24543b687730ee201c403989a9088e240c7b486bb0e521cc428a8d290536028426388f71eda17127bec017002a004c7ab87af138e24543b68771085610cc0f481dd088e240c20280a104aa3dee39d86ba9eaf00c401a8f569eef005c00a80130f2a24f43b88031006a357c4d686c71eed3de600b801500261e5449e8789002e00540098795127a00c401a837b1eed3dd6363821d19721e1a7b6c1cd038e0ed27b0c0330062077c7afc1c9029d271e7b08f5f137a3db400b801500261e5449e89c707760c844ca8031006a0f9c4a087cd1eea252c3c483751eef3d5c4c64f75802e00540098773112e35b40ad8d430b8e26742ec88f69edb0c844ca8017002a004c3ca893d138e0eec18687731306009c2f983e712821f346bb896f12da0fa45e988971d521e8c6b6818b09be350c644899d1062178c2ec89a911ee06bc3098e0713413d7e3b68f5f1eda18b431780a11ee71d0420587c49edb1db47b64f5f8eda3d7c7b6c7c70f861d0439f840d01413d7e4d08f61138e1db40198031002617cc4fb8f6d1ee226240a784190f8a1d047af4f71802e00540098795127a0c343b98037006604641bb83631122235c7038f6f8ad2250a7b6c5f31342005c00a80130f2a24f41868033006218ac0e088f7029e14d44898c7502320ddc68d4f61864226543b683f307f22f6c4de47958f2a3d827b4c76d0ee23d9e35c8f5b8d7e3d3e39e82548f2b1e541c2899096a7199c3348b0c8c930874324833c8f2b004c00a80170f2a25045a98f4f133a1db43b88d5f0f1e1e444d685a506d6244c0728f5b1ece0e3c4c64f6793320c3410e8c49173b119c5aa833d0ec22e727adc30d12422ed4797ce1d0675352e6a58bd09c4f1db43b9861d1e5d234e3e2862f0c5a102c05047958eda234c5a98f4f133a1db47ad8883110a2c8c5d08e271ece26347b487950b423dae2f189a89ed32d4c7a7899d0eda1dcc00b801500260e4c2ec85e311ee26a430985c70b423cac2c94f678ee2357c4d68b531e9e26744cc8467043a312434c8f658ec21572713cb531e9e26743b68e269ec7199c3348b089eb72d4c7a7899d0eda3d6c713c0e51c4e26227adc7711abe26b41868031006a0cf410e898d071e3d5e185827696a71db41868017002a004c4d08f5716a63d9c4ce852d1eca24547b4891301ca3d6c4d687911332119c2ae88e7176a0e3c7b1833c9dfb3bf409f4e8d9d1a0cf27b4c3911eae16b43b687929ecf1dcc2d38d529ecb0e147b04b538026005400b8f570eda2d4c4c88c050b5a244c1b9838913192d4e1b58f570eda0dbc5a989889ec708744874f618eda1e427afc73f01413d7620487c69eb71dc46af4f5988d211845844f5793521dcc6a1899d0026005400b8f511eab178c4a04f519ea21ea27a9c50f0b953d4600a801307ce0f5c1954f4f8ee616746a94f4d930a005c00a801302320d8c44888d718ea381c29a8943134a23da771c59b1dc5346610f8d189e9704041a843ef80ee01d439343ed87da0fbc03d48e58a5a0394472855c8bf317e46f54f4986c62c7658e888a9e8f0ecc15d83b89e8b0b540fa82849e8733ec1db82ed11813d0611b86a69e7f246c4408f3d8d2e3cee3b183389e733bac34a4f37943e006c00c893e960f085c5834d3d8cf234f279ac3c70e061e8a799c6690626236a798c041162a3ca2797cc590b1d3cb61c18c2e9e57070c0944f2989fa06e457c4f2786c60b6c1b24f258a6e12042bd4f2381b60c5419d4dd78ee2375a790c6c70f0d3c7e00d801d00893c760f481589e333c645ac47f186f61fc278dc7310d753c661078b689e2f1b2c5ab4f15806600dc2b54bbd8a4a2ef2789c45b0ac53c4623b86a49e1f02ac05284a714193c3629386609e171c643d24f09818e0412783c94b0f0d3a8e10e8ea306793c160728c8316572cac19d4f0383e20a941434f0183e6088a77cc52d0af224743c44879913225bc77c4029805600a443c8b751d1a261a77fc1411dfb20bc4794efb83ea097a77cc39b0da21ee24b3c89b12cd3bde2ae8ba111953bd60f4865a9de714b452a4ef1889211ea6fecef115f124160728dfc8c2324143084ef18bc221c2777c4510a1a123a5cecb9d0ab93bb641d81d69dd72c8c437472581ca310a391c7230e493ba670a821d14413b9e01980370ad62672772c0af01661982771c5410ac93b86297831101be058c4074edf808200f42bd4edd84ce3b6e13182cf05f919be008866e9203200c57c89010c22175c58a4ed985f210a2237c46f1162200276bc2b30f453b561e187a29da71bfc3d1431f862e0d8c41280bf063d3b462b18ecf8896138c23d4e198ed23862766cc910ad13b2e33587dc9d9312047604ec781b215a2762c59f0ac93a6e0fc8e9a98df0de46374c1d983a0cea761c5410a8637ca760c5370ae93afe2d28d789d7b0de40288e0d16293aee2f98c6a9d7314342634dbb9b76171275bc7090d493abe4b586f09d5b2b7c3328ad89d571a043ba4e3f809a128a6ddc1c70b9536960ea84d70c9932460cc80c90209218e43187888c8f0c443234aeb8622) (ReplayFast.packedGroup 6 0x260c4bd80270fa21e244a58949112e2e2c5818c1b19761ee45f8831e8fb7005400980171ea224541b889bd07f20c5c0198031128626144d487d100160e344d28363021a05542cf87890fb626824d2c9bd13521f4458249858026005c00a89430b523b9a16ac017002a004c49e8941137a0fe418b8377130a250c16a89a91dce166c6a189a10a56150c08c88f706c6181444888d718e926164de8013002a005c4a0893d06ee3d4448a83f9062e00d40728dc106c226146fd89ac930b00c401a8245130a0cf4601894b0f161b1c7bc4985848a00c401a821d1ef10b564de87d10c7a00dc0198017002a004c7a88915190625245c58d771d8615a2032c013002a005c5758941083226f47a889151a5e26a40328e1d06de0b5401285cf128616742a08d5280cb004c00a801715d625047a8891500ca0db47b740658026005400b8aeb128210644de8d2f130a23dc4d2899d1ea224544ca806501ca387672b898885ab26541fc83170bf63d32032c9a9137a019416a8e549b83222c6018f2e85ab14b44de89a90bf6005400980171ea224541fc83170f520eec19d887d17160f3c43887bf0aea198c394847f1cb9019600a8013002e3d4448a83171e5e0054009801711ee0fe418b807310fa2e2c581889506c60d8408a8119022200943bd85490eea198c4388e1d0a62260c4bd8027073a0e6c0fa82d50c821f7c3f18af9106e21ac2ff81af0f7e019474b4d2f802a004c00b8f51122a26541fc83171f0634bc69385a10b5a2684489811901ca1ea41b183bb163936e61c88f1c9a5f005c00a80131286169c7734aeb932a10646e08aeb132234bc6dc89b49a5f10645758991137a34bc3e683f9062e260c4bd8789129625245f98bd3112e2e2c5818b3d1aee2fc41b183611b8a06dc046886b0f9a0c5c1fc8ea900e600cc00b8015002600d41a9835507020eec48787a30736092443c828695d718f44de8017002a004c7c18f8515d624f27c3cf1512852bae3e683c107f20c5c4c1897b004e22bc3c4894b12922f4c601889717163aa459e8d7717e21b5432384df15d63a3a7c2cf83078226f41fc8317002e00540098f850b42169c2d689a1133a244c08c80e51e913e164de83f91d22005c00a8013071e0e444898017002a004c4878f83065a0c5c01b8b930f1e26843b481191cea0d8c4d6888b1806270278ec03300623c727c1c03300620dac1b78371131226d47c0c5ad1e39370600b80150026111e4d485d311ee005c00a80130bc6111c2a189428833005c00a80131a2210644a08d93081610340508013002e00543148621139510e621c84b096630a5405048d3860610ba20cc4191a5e26d46e08f6e88331ce468888d31342004c4fb85f3002e00547a88915061e2cc4295876b0f8a0fcc20c89131a37046468d8c7488331ea40198031083210540a748d38efe234a598cd110e723e041f98b309f03005400980171ea2245418780730efa1dd43e2866308161034050862d0a2618a44d088f70a6a1d9c4498361048a1b027bfc76b0f853df608e857887971f9445083ca9ef326347bbc30b04e13dc631187c69edf2bdc4c64db980e600cc01a8db89ed321c44a44f5180e600cc01a8cbc9a5f01cc1b583711a5d3706039836b06da34be69789909b730e141a94d5f87a20ec265dc3fd1b810bfe12882ff05ed271e1e088ae9363087c19c479587fe37143dc4687852a1bb2223c017002a004c2f18d43128501ce00b8015002601cc4de84470eda1a1c1c189130e721f0c3e285f3039a0fcc2058f71014218b4012468780e6271c4de4073888e0dac00b801500261e5449e830d0ee61dc401b80351a8626747a889410f9a1e244a5894917322f4c60180730d5626b4343898d07020e3448a89131b7e17ac6d44687935a005c00a80130f2a24f43e6836b0f1225245818b8b1296300c5cc8bff061a1b1c4d886cd197621c43438d5f115d1a1e2f685eb0cd2199c1b5830d130625ec01387a10e061a243438c8906721574586899101ba0e0c4c44cbb802e00540098795127a1b1c3e6878912962ffc3b0898312f6009c2f585ed0aaa1a5434c8703042632ea4d8c9ad17fe005c00a801313621bdc3328db90aaa236a039c771006e00d403986a9135901ce00b801500261e5449e89410f9a0dac37a88af0f12252c5e981950bd625245818b8b18062e645ff830d00e201cc34187270d9a36a448786c71abd36a61b5898312f6005c00a802700260e041c6891512263cd40728c89067a085c50d88710d1615726afc1950bd6005c00a80130f2a24f43e6830d1306009c5ed8991064226541e18d7715fe2c542808dc512621cba5edcbd1043a156e2ad833c93cf181447b4447802e00540098773006e00cc2238f6e938f279c3b68bda888f271c3b68447137a357c4f387c50f8e1d0439f874f1b5202824f3c40913cd357e6af8771006e00d435589ad002a004c00b89c7122a1e5449e83711eee005c00a80130f2a24f4186878b1296300c19c821d1ec33d5c4c64d5f888e26f400a8013002e271c48a876d07761e9c4a083c1120610246ab87c50f8e10b439f81c10141111e7bb8017002a004c3ca893d138e24541868771006e00d422387cd12823d5c487837b1abe1aac3d389ad077608745b183389abf005c00a80130f2a24f437a870b1362394c1bd821d0cca2e1c34b4447802e)) (q (ReplayFast.packedGroup 6 0x2e92390c0130e412d360098b4c80f7004c03d4b1b80262c6a72ec4eb08f5395623d85689ca718143db4e1d89c613126e0c2b9053136e60ce842e9ac70dc41878d630f0d36a619084129b0b1e043614b07874607d4126446188d211845834d538cf21cc435e44fd8af613f42bc4d438436084c5844d2f842e0c4c19e413d823204f264dc97f0ab931262968c1d81ca2c12343c6790e8e1a1a5edc8cf173f0134665898509452e763a6865c96632c544008875116211ac0268edb1bc92c163648467173e205a4fbc5350bea15d24f3c4671c7d272e30587ba937b1ccc3e249ad8a6a26b240bc21d102e1d8c5aa49b588ba199c34c49ad8c0a15e24d4c5250ea9268630287ba933b14d42fa8578933314b42bd49958b8a145c3754991835606b43dd41f783ee07bc19c4989863614cc46d498589e214824c1c4671eca32024bdc6f5115d24f631087c2818b037c06244438b3e110a450c84b04451926429824c80cb086473940378c1a120c2ba40278cce1f7200bc7bb17e2184200ac0e50a5a239419d887d110a0f3c5fb8c9a8027005c00a801300ca009c450403181ca1922013c0150026005c01889b5004e250c01b8d430a86272a01bc5a71e29009e0138036806b04fc65883648067074417c8c78804f00540098017006a019401889b51aba2454187802712422ed4019890f06da087419e80e5131225ec7b54027802a004c00b803500ca00c44da8d5d122a24f44c483911332009c7b0497b8b5a36e2013c467061e260c4bd802706da08743648b55102e2f44334866701ce037c6c2493d802a004c00b803500ca00c44da8d5d122a0c3c1b780e50066243c4998817843a1b245ce4073983a1e8a019c38f1ead00c60328073006600d4018899107a20d5220cc29b00e31cf417586ba8063019420c89bd002e00540098071121e00c401bc03713590c7e39588e8806f00dc01a8c4680630dc41878397002e005400986c7043a00c44a083d7063e22743c5894b17fe300c19e833903220f3415a8d19171e24e218fc371061e0c7c36387d113521e2c4a5893d043a25ec0138bff18062f4434b833d087a19a458680db01be26144c4431f8026005400b821d0d8e0dc4187898312f6009c3c3894b1292300c46c8b8b16060cf4223831f131224f47ba87610cd2199c58680b901be02dc4a189851e4e205c4d488e911ee17dc3db898d89f6170a49ec013002a005c6618940863f0dc4187821d0d8e1e1c4a58c03067a0ce40c8894917162c0c22389551062005c00a801301ca036c4a18165063e14ac6a14031843a1b1c1b8830f072e260c01387cd16ae252c4a8894912aa2ffc5e98c0317c22e2c5818f35067a0ce41e480a1162a32244008875106222c4223803101ca036c0b2831f0ec21a6421d846b1bca367c17e444788020d8c0db87ba81431c0426d8bd0806326241b8821d061e1b1c5ab894b18060ce41e483bb067a1f345e98f3512a624344a48b0317162ffc039898312f600cc0188017002a009c00987a11eea2f6c5e886650cd2199c4a184db12722c3458a80b706c63c9c1f988b915f20ec41d989a909de0a540f485a90142070c0a84071802e0054009893d00e2111a18fc30f12f6009c46d8f330cce2c3408880db018901c620c89bd127a1f341b88065002e0054009898d0f1225241e780710b3616a44d089131a8614ac2a189e718e901c620c89bd127a01944c68995135a1f341b8878912922c0c4a589251806095c187878300e6260c00b8015004e004c4ce85eb0bb217b447b8071122616cc5758f0501ca184c2a483bb078e1e8419e85c50b8e322440084a902f2212c11181ef03e607c41b088710dc60fcc18f8939076213bc598407180ca01cc0388037006600c400a8013006a0e340f485a3029e268409789f7039214b404d817911b60ee42e4866305361ba435549958f9a0dc43c4894916062e2c4a88bef1296300c5e98b9917fe266412b830f130625ec0198031004e1b1479a8995133a17ac2f684671b522c5458287f71312013c0f485a3094e053c4d08137021a35a47938af8932b1f341b8878912922c0c1878031002e005400980350b3616a44d0891302320d941228f76931b26643e68371061e005c00a8013132a244c3c4894b17fe2e645e98c031b7e0c2c4c689ad0d8a3cd47c38b05930625ec01385eb01ca2e742338c89042e286c2ae498d86e21e244a48b03061e01cc0388031002a00d44c6870904e21bd412288af06c20eec1f983b105d60a6a575c401022a0d8a4d2c46509ae12724cac38d1e3924763c4891d0af5263601b80350d5924f60328017002a004c450c95d12811a46465876711b62e845da894b0aba0cf4348878a902f00dc01987db8a8615a218fcb03130625ec0138a1b11d207bc0f883ff1b3e371440b42d5879a1f94450406588322654575806505aa26244de8017002a004c49e89411ea224541b887db063e26a40f48317006600c44d2888b112625544c680250b4605641c6890f18921e2a4c6c037006a14b43c588db0cc61aa44d686c7131a0e347ab49a583d2005400980171ea224541b883f9062e260c4bd80330062009c1b18361021a053c0a8838d1332168c48789a118920924125852d023a046c3c5894b1292236c5c583cf134a1efc2ba84ff09022bea4d2c98312f6009c3068af90bc2394c3d2431f87f2) (ReplayFast.packedGroup 6 0x284c21b8a2f016602c40578ee50cba169c2f98a2b141e3dac30b8a331b7a252c4a48bd317161edc3dd872907e61d6c21786f51ae93dae3218a131dca166c0478093016602bc32e8b650c75327e3218a13086e28bc77285a714561f3448c4643886e28bc3218b651466327c3e68ee50b5a28aa731c7bb036b06d42bc4c9f886e28bc3218ee50b5a28ac5078b65146636f44a48b8b0b46154c05980b1015e36042f987bb07e610bc2188c9f07760dac4574dbd816202b4048808f01261e143c486c50d960dac5118a031a6709dc11b837112bd190e2a986430ada3b942d9864313fe02cc057865d141e17cc2968091011e024c3bc8baf0f22280c1b58385023231d4026895f11e60394417813e9a57153c3ba4c9587fe2cf2627c1170c1e15e25f4c5011cc52e9e1e78b8b17d12c962a88b248fdb08c41aa4643942e10dc51780b3015e024404780930cba184c2ec8e1a81ab0354699844f864e23d221bc0b3015e02b4772865d0be61e9437a84371456113c1b5837713fe168c2d48a17141e284c29687190e16288c22b8dbd08ce1b140a7869d021a1fb448b444f9e161ea464a84371456288c3d483bb0f4a1bd47728a0f0d8a1e2c4a58bff18063cf43858456886f3b942d38a130b42285c2d689ff141e1e9405980af0cba17cc5d3870b1446119c37a8a2708ae199434d8917079e238a1a4c349142619c45118a0f08ce10dc5158ca5189e28bc3218663089e1e344a58bff19921a5266ac6c508ce3492616c37d1e0a0394616444f886e28ac6278cd5145d0d260378671089e0d22692c785165a1a621a4c6711446313c517876f0ad2158c71083489a0f1bdc34b4c7d861e257a085c14b02151fbe60183c903260d0221bcd07086e349c3218663012601bc33c867b08ae2d9467084c7193e28cc39487e90d2e285c48b85a11716287c3f787b6886f1a0c3b4867d19c21abc649843714051fbe3b78c7c889f113c23d4643989e28bc3d2870b0c8624623e0c44f1cb9190e6278a2f0f8228ac5d38a230f4a1bd43b4866300de1ebc671867b0cfa349c6708dbd08ae1abc6958a13141e119c34d8917123e10dc5c588c31406324c3f48a171a4a169450f89ff1996190c3f787be886f01b41c48241086d34ae3b78e549a4b168477247c18ce22d9451987d1143e3dac6278a2f0cc60244047809314461ea43d28c2707760f5c37a870b12be282c22b87c1124234945da8a171a82168c1be89fe8f83198c3e04d258622245c4908871176a14b46a08a1306fa16a44ff4d1391b633de4458b20994723ac63a4c4f8f3219e462740d39b1a0952068c0d301a21dd216ec31305b92fd667b810d141e3dac05980b100de344c3c4894b12922ffc5c58bf50cc61dbc338867b144611ec7c385630f6e284c3948cff19012fd65078f6b19ee0434689878912922e2c4a58b990ada024c6518a231f0e349450987b70e5234ac247854517e934ae08680af015a024403786bd0d721dac2b1847b0232008c4ff8255071a055a692c10d015e02b429684671ef1328e5078f6b19ee0434689878912922e2c1e789bf014602444c08ca3145e3e1c3dd87b707e606d439482df1a4a1bd445783bb032a34ac509852d0bd600dc2ba8af908fe2c5435e83c70786281c5058f859b1a353412a4d2b9a5639fe2a28e669a573e1c2b68093091e1af435c876b0aca04646bb89ff141603d46c688f49a4b02cc058875899471c647b58cf7021a344c3c489491716252c6018b990ada024404780930d4a1a9c22d820f1a56257c6928a1308ea123c65180d91cfe0d02651c091011e024c7498e1b0c0a15943db876b1945349605780ad0a5a157406c80e51a4934ae35386a508b6043405780ad046234ac509852d1ef3157406c8151023227fa695c47511ea151c07d85649a2702bc0568d1299ef3dac2b68f8719ee15e42be847f1ef225246958b8b16061eec7c28f891f1709142b84f898e523644360c7690d813de67b5856d1f0a1e2267bca0f1ed602cc05880af11d60fa446b8bd312de254c7bc86c514461edc3dd872907e61d6437a8719145e1e243d1836b19ed3e1e05980af0be617ec32c8a1e9f0b02bc056808f06d60ddc4ff8f8382ae0564063812e9a270dac0ab8d129ef33dac3c24f77820215927b7c6990ec60cf27b5c7d11dca287a7b2c30b0ead26f63be89bc8ae31d942b84f5186a60d3c0d08f509ec30c841a78f5787b20f6c03d4f53864619dc1a9834f0d4e1aa40d084eb1ea30b1c03d4e3b85be17ec28e852d036a38ec2ba44858bf61f443db857509fe12127a6c3d502e6068a715c53b1c553cbe1908f4a9e3f065c0bf4e038b8606c40c58e029e3b14bc57a4f158ad21a8c1aa4ee784a21aea657c701195d3b6e185875e9baf0c9433c876d0646270c1908dd708a21ae2760c02f005a1a72496c069125a1c125d4c3f915fe0d843948ba89d2f150c7a98c6a9ac327fc00d801d0032244a63dc52f08ce31ea066c353019a358221bc0b1015a09c21f6c4371d81004e00983ec9ce7004c78f472380261c8a6b5c0131ad5377e0098dde9bb7004c6ed4d71802635c204bc013012d315e0098c569bb3004c6ec409580260252022c013008902660098098808f004c0234dd580263752024c0130091270e00989c288ab004c22a4c29802630a25e5c013179535860098d608e2f004c38b4ba58026))))) (q (q (q (ReplayFast.packedGroup 6 0x914394837316ca28cc2fd88df12de22341f48a0f8ae231d2477ca031a4e1de40138a230b3a285c21b8a1f141e140c4ff804d06922d9451985fb16be128c22d86a9041e0dcc6f588ef07d22f844b7826311be09145dd4b8397ee050a5afc437143e17ec45d83cf1bd52cc63bb8e42960f07fc11e43dd87ba1eaa513c2970dd927ae1dd89bf9a2e1e8a4c0cb23170524665ff8c031e79207621b8a1f0122023c04985e30ba63e3450947e98e661ace20487c48b170c3c1b24559822a0502013c0271231115e33481ef0d2d028e011848e80db37ac50b40278fd228ac652858b12a22f844a58c0301260244047845712be1fa45158437143e1f4405189810ab227fc1be86b31406087401387610eca3dd46928339067a337415a84dd08760384598402781260244047845712be1acc501821d0fd228ac21b8a1f0b16252c5e98bff0fa226fc051898100da28bc2f48f3501423ccc4008027062a1f744da8a0e804f260405187e91456024c048808f08ae257c21b8a1f0ab227fc1be858b12962f4c3e8806d145e3cd42f48bff0d66280c05088011e66087460189bf067a236c06d802680db1fa451580930122023c22b895f086e287c3e887af0d66002c5058a03043a15644ff837d0b16252c6018bff00da01ac1eb881d067a337406c8a130f5627ac4bec5690ad615042da481d81260244047845718f91ace21b8a1f0fd228ac3e8858b12922e2c359881d0ab227fc4a58c0301260244047845712be0df40288cbb0622095c5818897137e028c1fc8d7715fe0d8c6f885f71b8a2be4406883310a606bc583481d886e287c2ff8d768d67024c048808f08ae257c3f48a2b0ab227fc1be8437143e162c4a9890d12920f3c5818b8b12a22fbc3e88349016202bc505895d145e1acc2ff8bf118121edc1f9872909fe348c6f588af142e0eec3c084290d76283c1228e65026a323a359c7e91456024c048808f08ae257c21b8a1f0ab227fc2c5894b17a61f444ae8a2f1e6a25245818b8b086e287c2f4837d137e028c4c085e7162a0c3c5758af91b8a32522acc0930122023c22b895f0d6625f41878a130262162c4a9890d12922c0c5c5894b18062ffc3f48a2b086e287c3e889bf014626041b88dc3103a0e34501821d067a039c06f855911b61784411883b023e07547938c0915f120763f48a2b01260244047845712be0dc4187858b12922c0c4a58c03086e287c3e880b1015e02b440e820f043a280c136824506c20d941f9810d0852366c0a7497d9426162c4a483cf17161fa45158437143e1f442fd8e0718360d6c2968437143e17ec2c58949079e2e2c4a587e914561f444df80a318361edc46d86651c751ace0498091011e115c4af87e914560dc4359858b12922c0c4a58c0301260244047845712be1fa45158437143e1f4405880af015a0c3c40e820f043a280c136824506c20d941f9810d0852053c1dd8ee4903b0c3c05880af015a358c19e83bb01b210a4684814e8d6710dc50f86b30b3e285c2fd87e91456162c4a483cf141e3b242a9813112a62434581894b1806024c048808f08ae257c3e889bf014626041c68a03043a0c3c6b1833d03223a94075881b103a2c34124836107fe100475046b38b162524581894b1806024c048808f08ae257c3f48a2b17ea285c2a08cf5061e1acc1c68ea314051ace05880af015a055c0ac810d1dca33e41b1458b81260244047845712be1fa45158437143e1f4464189ff0f0a115c3f48a2b0d0601b43638a03071a3e1c64e44578fd228ac21b8a1f0fa2115c4a58d3a88af36f4509808f0122024c6138a2f086e287c2e98e1b0a862f4c3f48a2b0fa21ebc3418349016602c405780ad00da01bc2c58a270e4e32fc1dd84570d8e280c1c0827517b21d643598b5f0ee9115e6138a2f144e1bdc3328dbd1426023c0488093086e287c2e98e1b0a862ffc3f48a2b0fa230c434a84571e25162e3f48a2b194a1cc421b8a1f0fd228ac3e88dbd14261e144a48b8b011e02440498c27145e174c70d854317a61ebc1a480b1015e01ac6d486f50f460eec64686f30b9617147b585f31b8e00843dd817d07e60c842148775070616142c5897c991b2f4c21b8a1f0fd228ac3e88c27145e1bd43d183bb1b7a284c3c289491716023c04880930ba6386c2a1834909861ba465a87751f1e0fcc1fc8c8c9f1f1fa45158437143e1f4460d8781142d36a61a486eb0dda36a47c887bb1aee0fcc5808a0a9b7b309c5178cc7886e331a6d4c437143e024404780930ba63e3c70d4d3b9b7a283a5afc091011e36a24bec08f0f023e4c63085948fd32d7c509868300d601bc3bc87e912fa3e542b585650a8a11ea5fec36517fa098a3f4cb5f1426167450b8a0f0f5e2bdc50186c91a761fa23f5c30f0fd53e567218c05020925f6010854712f9324e010810496bf10dc50f8b5f0bc628ba5afc7790122023c0498b5f15ee257c5018791192610dc50f836b072227fc1878031141d3e4e1a487749f2310dc50f8091011e024c2f985f71c363e3c2e34e9f8bfe3a7a7c3cf8704813e3e2618f6a9f1b150c70d4f898dee199465f86970776083c1a74f87816202b413b81fd04e93de613b827503fa09027b5c08f00d63dac00f829702f93dae048806d11ea05ec14c4ee581b20cec0808a069aeb17cc5be87b6993f05ec6354643803e05f221bcc9f0c86) (q (ReplayFast.packedGroup 6 0x252c5e985470a8a00943b9876f1d760f840cd8abd07721e8c0ff8d029d770094614807b045f08bc5b44eb18ede284a751c07505160ec41db841102fd1eae1ea83d300f50f7e3b786ab08ee1eac1f083df00f52d0e2558b16927b150449e8abf0a862acc7518e9b12922e2c4a5892517a628544ee899f0a8e1dcc3b78721157a2d0c1dd83b7076207141f9817f1e3e1ee45f887bb00ee060c39485f31d86182c7588ab90cca1bdc39685dd0b7623a437182a719113ac62a085470a8a00942a18b49098a3676292865c968732fc3d18ab90dea2de249ec5411d423a8c74d894b17a615042a38545004a150c3b9893d0e7e1d045a1801b0f4610446ce493d95661dcc3b5876f127a2ae4376870d169213142878f7e927b32fc1dd85d3076e0ec455a81c5081e24f400d4ea39d36252c4928ea30ede1ca42a085470a8a0094102876b0d753a8e2a085470a8a009414b8ab90cca09e436f86f71d43257455e4e9b8f1239ce2a0837114da0dac1bb8a3f07a23cba734c5410f9a39963908abc98db1ee45f88c6c9cb32b6c3638a62804f009c7a84e3b804e3d82713c0271ea5004e01380128e47009c3914e11804e389a6efc0271bbd376e0138dda9ae3009c6b84dd9804e376200dc027003500660138018803b009c00e4c29804e30a25e5c0271795351e0138d468e2f009c38b4c59804e31625d2c02717491c86013872096a3009c5a84b4d804e2d3202ac02700a92ce60138b3880f7009c03d4b1b804e2c6a6f2c52d1ed21e226eec027074e006400e801b00921af2683c6651a0d371e16182409b83009c00e8e689b7b13ac2b44da9804e08dc7a086a909d63d426cdcb7d134135e60138f5693df03f41c189ee9ad7009c00e8eb09a87350c2c985410a9a041a6a1c0c702511ff60e687fc9a771db43b886bf1e9e27ca699c6f10dd60bbc14c4d238256073a68cc0270036006400e89029a2f0bb414c4d09871e1e5a67cc50d08a2131267ac023097e0a6a671c027097601ec0b685c699c30ca41938914998f1d2c3e54ba983862ea265bc6c508ce127265ac04f094532960f4865e993f199457a4c9d804e1d542938ba50f59049e0938094992f1bd428c875498e314146384c9592da2bfa647c3f9062e0da2090c121012932360f0865a990f009c32981e717961d6a63ec24f04e530de1fc88db12da1efa612c513086d305616183b098231304261848e97eb0c5c5334bc1950e08745284ba9819e05f25cbc027003239ca5b2c441196e2a9a58ecb1d16412d7e013801b003a00644a04b4f85e60e9e01383a696871bdc70848b98f9e22e2519c317175100c61bc8030945f0df47824a1f865a287a515c6fb1a3111563b484548d83009c0cc807a8d7b1b0435e48178d92205a018c6c90061288e0168d4288c300b42304a1f8f5e002a50bc37b1ee9274e3b889d294271c6c78844f7887e13da505c6cb1bc911563b78454940f1dfc60a4a038e7a3b9a4ffc0411e5125a633e8ddc91eb0aa474d48458cea21123e0c2eb1cb11a7e34f87c0903b07fc6e0451d819e3caa227c0270032007400d89c2886f009c60843a7803635aa1a4caaf15d2147455e41459d8e0cf2082c82f11cd0356107845b0d5902ce18b836481630fe46f840af864e1dd2013c027190d01ae00f8104804f009c51186f50e3201ac51740ad804205f2035c06b198e284a049c3c100e50246072836f0675023e23a856880df04041c3835280db04042da406b80d61df41a48c3700d601b435a8ce080db1df41a48b7080d72074519806d0122023c049806f015a257c059802100460cac0138a23146601bc0498091011e01b4056895f016611d401080d5074e0eac03680b1015e01ac2148569071a041206ac027144628cc03780930122023c03680ad12be02cc23a8021086e287c03585d30ac615a470d81050b8e167c6e340b381aa02cc5058329089d02ce21b8a1f0f9e0244047809310da0fe44ad85d31716386c75d87ba815b009c5118cb508ea2e6a037ca33086e287c3e7806d004e288c05880ad00de282c0598a2b028a35dc4b68bd310da281c11b8c9690db0f043d140b380da009c51180b1015a0244047809301660dac69940b3886e287c3e7806d004e288c45789c70776281c11b8381069d01be21b8a1f14661f3c0368027144602c405780ad0122023c049806f0166285c4368a2b17ea16d4097838d04ee053c107823701b2257c1b88bc090db009c511809310da15a423a88f5091e251a436c027144601ac43685ab0ac22e6c082486d8ef201ac7488b9707260412059c3491b0501be1a48d83086e023c0498639086e287c048808f0126174c64f8e1a80db280c037806d12d228aa036c437143e2d9451987cf0ef20d240a280b3048a1aec35f872908fe1edc4b783e91a4e16ac2ce806d13fd02ce5b28a33028a02cc058886d1685051621b8a1f0be617ec50b8d510b3a35e40a28b4e9687280c5b28a33086e287c3e787b712de22341f48d270b5616744ff8a1706e6283c6f5495785620ab412f406f80de28cc39c8091103a01bc519877d06921dd435d88ef840e0952037c8ef011e02440498437143e174c70d881d1456280c1ba87d30f0e25245c58ce3004e288c6128437143e024c03788df0f6e285c2f9878112ae2d0a477ca03086e287c1a4850313fe349c2ce8a170ef223bc23f86bf0d72) (ReplayFast.packedGroup 6 0x2f4452f504587620b8c2154c499536297c55c8a75155631245235043955a14b455d43df8efa0f7a820ca6b043a295281fc1190b1526566bc83b085df153c6dd899505de007281ec3271f5940ee3bb8d56a073375462b4d7d864e35f2819c32720653ef6193867d1f7a40de129801aa06b0a2c1064ff59fea298a819c297077140c619083d11f693ef67de801aa01b403455e502f82320e7a816c5a903d217cc32d502b95c240a656790278bc62aaa812cb811995408e1a9842106a9408606c8354819f033c022501f951a2a142f18a7ea03b25445268bef19953ea67d48ae69c7b38f4558501b8ca610ba80cc0ff1cd126562608994a02f2a142fd8a80a02b06c40b3501387420e7416b8286a0232dd44c74d7f833635fa6dcc1a11b71403e71a8a1ca01b2ad42f18aa2a01710ac217838d03d53fce3a08ff284433b9411049c3832605524b4c44f12d2270a595cb2b0f0d402655f8ab111c62932063c0c70089401e1c0835285df1bac17786f0a00b2bfc5434be3957a2abc53c8be3149505de0bb80948f971df43e5500384660d3a800c86d14e13ce62968f389fff3edc0054ffd87820e825fac30f17e905f60e3817c9ff71cf47f94ff987f22a327fbcecf0b893fd610e8a789fe70c0c3ad4ff18f02163a7f7c37114e53fb63c0877506520c9c6ea4e1f9c3e2ada7f5cabd14f21fac5254fd786423f5a7f4c1c9172d3f9e0058a8e9fcb2abc2968abc9fbb02747ee4fe39502046451c4fe1883a197a7efcbbb06a13c1617a8f049fbb027c2094fdb862e3ce27eccb8d16793f5e6bc83549fab0ddc5224fcf964a3f3c2e24f2f86223cba271c4e3089611e27e9cbbb06a93a665458a7706220e724c3ce99130d3f467dc8a8118ea28e25bbcb7713253a26744807a9f9f253422580989f9b2f045334fcb86e229ea7e4c449091d3f1e1c383509f8b139c294417d819205f27e1c89b0ecd308e6118d069f83160c2474fbf839a07146354fbd852208327ddc2f505da1bb20bec19902f93ede7d88ae71f6e2ba264dca710f9e29ea600c3111801055664d8784821305540ab819d02113ee6540852d14fd3ede3e98ad49f473e8c5544fb19f6e3ec45724fb78f9a1f445694fb587063d2a7d9cb2d1b913ec63e78ad09f5f2ba455e85fb15a53e967d28ab69f5b19f459f4fab95aa178c5584fa9957617ec5684fa7981a1eea7d2c5fb15993e8e2f18acc9f4319946924f9f861e0d827cec77d165d3e6e27384789f331e042ca4f9789ae3a3a7cac4d11d1d070e0e180cf025d3e4e03b807907e13e461fa83f715f13e3e11b838106ad3e361e08a8e9277006c49d4a0f91d6222c5074f878a863a5c4a685ca988b15a406c8c448b2f01ec5dd859698fb08a463e47cb8e861f2a7bfc77506460c940244f758ee20d4a7b8c6710d713dae338822b16952e6e22d8b9a9ed30e947b0c59f1eed3d5e11983569ea704945cb44438202110a7a8c1230b313d3e33886ba9c8f057c7234f3d8c5e18b41d34f2f878221b44b3839c9e57122c0244f29969e1afa78fc48b0d853c465d287ac9e0b0b9c3ad493b8032007449d4ee59096200275dc48b091a00640244025803a006400d8024930b128c4c284a69d6301ec23b85629d4319f433d80449d370dfc026878d17f204fa42ec37f009a2172739c507091d39a62d485649cc308c41a94ce38c32338a6f3c38d03d2054a18fc72d063d340e20687c48b2f03f41a845918b22165a5ddc3e507c601ea4edc9db0b8d2bb62a18c6b13b717140b984bb00f50aee4bc87c0853b0aec14e499f84520d3a49ec6bb1cc21afa1d2c99f0a8224f455f83a515020fe42a083a51502276c4a48aed048a2c0c6f84aed93b625245c58541127a2afc73483a515021dac3b78bbb15d91b561e083110da92bb657f8abe93b7150449e8abf1cd21e244cfc36b0a82151c2a280250ee60dc41bb837514da28fc52b810115d924f62a08721157a150c55985470a8a00944ed83e18ed60f843a0873f00361aae2068f7085270a4c00d43e18ed63dfc3e281cd0c42102c00d43df8e961f121d2c3a50a8239a455f85470a8a00943b58ea11aae1f4c55a84090f8a1f1c39f862300350e962a08543156628544ee899f0ede3a6c4a5894917a62e2c49e8ab71a062afc1ef83bb07c20fcc1d287b917e21eec39087290c162af43d186f509be177c3768ab90dfe1cb458b43e19d36252c4a48b8b0a8224f455b8d0307be0eec5e985470a8a00943b986ab07c2066c55e83b90f4607fc6cec6f516d11aae74d894b180625245c58541127a2adc68183df0776150c5598e730a8e151401287731b3a0ee4390817f1bce2af40dd85d3156a1aac107823119da29b2355cc290ede1aac2af865a9b3b1dbc75843df8a822afc2a38545004a150c3b9876b0ede0f7c6ce83b11d6307fc1458dde9b3b0fcc3dc87291d620edc0e2817e87bf150455f85470a8a00943b9876b0ede0f7c1f987b90f761ca42f98ec31d620edc0e281971b3a101400d4eb1840a1aea1efc5410a862acc2a38545004a1dcc3b5876f07620ecc6c6829103fe05ac0cb801b07be2af42e98ab51b3a3a8e28b8ea287bf1c641ef4ea38a261b0a681c541127a2adc2a38545004a150c55987730ed63ac46818ea300f610241d883b3052205ac4ae801b157a1cfc3e5862113b5340e20483bb0a8224f455b8eb11d36))) (q (ReplayFast.packedGroup 6 0x25a28a7c6bf169e1ae28a6c5110a1a1ae27aec7771eb90b6e16d807913b5452e29286150eba452620f865c9893312456b51479b4230a2892c65d0b8a109c89251458c2a18648854db19b6243e402a51438f76227c3d150f3957a2abc56d8a9f14f2298c8798a4aa21735846b590c7004a443488590f312bd45061628240a27f008c73a5069964a0a441449069012d3e0e1c881e91f0544f60f381a2a27743dc35284e500f502461878090a26b041c1aa4031a21a3cdc8858d6b1ac2257c01890c6a073002c68c410b865205ec00c80d7216206840854b17935e27b45128b16926726ac4f48a21162d245602480450b31244e3bd90390b4a250c4878933122224fc4899135122944e653c830f14f2292c89bc36f19b902be33b80aea16342c41db5135861e00c2899c7651f8544c637b8a74a25f1e8c81586f71f4544b618082749d570c9c755439387263afa895c8470445421e8438598a25301340728034a24f08d4353447d89d611f2892c76b0f21336e66d87b88daf1b5c3c751238e523d92890c31b0fb9447e03a8239169938ee1908d791c760d4411c80fd00f51fee7a3829a80a7014c3fd846ca23b046c2c5511b8c561f1e20887c6a2331eec3db83f30e522352695c67f1a55445e5e5875a9f0716b47c14e25862e389275bc6731d6d27ee08c89faa22b206c07451138dea1d5a888c3030e121cdc3ab4db1871e36c4684510f8eba35266a48756a217006400e910aa21b006400e801b1265442e00d894285830b043ad51098616441e02a82769f7724a443747ff8e5a1ffa58ec30f16392176365885c93df0f944f740c5862a031230bc7430eee1f0c30b86790c421f140e6843711c2113c17686f31f76139467c451f9c6a147a645c72b19151ffe3e787fe9adf3b046b74b6181522d82822c4052089417e190905e87a70c9c1e94e9b8d963a6a4f7c07513dd3d0e1908f42a09f01e4827499580f226527b5c0231ed534ee0118d3a81270c4404940c58a660312136c30504d9415e3b790569ffb0c447fe4b718efa2dc27b4c56d1ed13f062a185ca998f1df466342dd86f60b726edc6811bb539862898fc099eb0c8c73044cf813e33d221cc4cf087144163be8f72942719c45094ce18642338270ec44b1c39440e0d38166a20302e480950ff8ebe21fc2944d879b0e2a8a87ecaa70f9e2ac2656c5391959389e1188e26963b03941b78b1ca1f7222c3f550f98b5a0e4c3cb50f78e3a1a9287ac231169539ae2d68e6a91cb0c5c1e0836f11c943ce2968fc386f230726d8c30b04ea09dc0fe8dc7048210cc1628db098b73f0c6b64107819206640834b478782326a3d4cb47029d004e3d48c5b002543c68028adca1df119c5504fdb88ce3f6a863c019218d43b63e7800aa1d7235c46550e986f2335a779cef314ad439e5b78a56a1cb25843d150e3804204a2870c3f914fd437e15f82c3085d437655e87d31569436e54687d3150943662938bbaa1af0db453b50d582320dcc1b24f498236037c7a450d3881610346e0508f89b6423a7efc3811fbd4346205840d16bd433e3a0840b0f914336218842d06120fc2865c95f07823462864c37b1381431e00d801d122143160f3865ca1870e3421842ef8cfe130c17750c18eda0d4285fc76d01fa3f1a85ec12300891fee3fd88b2a17705ec04c48ff88b61a722f8c06911fe17c264cc371193142e614b820ca16f02f407550b58f5a10cc0f18716a1670c9c1db4dcf839a373a858c2ed076542be1888870a15b0a241d84d478f5238843d287171a8e066c7c387da9deb16a477a50ab99221f6a5b1cb631a8142a65dd86449e6f007479b50a78f5610142174d9797fe300c6cb88daa133007c083426d870208cc13647f78fee4262852c33102a9428e542831114e10b6e3d582daa1430cc42ae509f86160e045dd842a8fab28ac3ea8f3487b30f641198321069d427653a83c115113b563818ed4a1373cd46445099809e129a84bc38d212b07a421949798cfe130c4bc509383c21912848c9430bc624fa6b8c1e70c890b2611982c8998b004c3d448d58d020c9c6b8451f80d22c5446a8af90a3e33126b5c0191ad5321e39b8303080a321c21742db87660ec40b9908c85a3312c59e82d105b6097a847c4df0d294236147807a960f0ae4583446988d21c0434a4f8997fe2f4c7c4508b843a341a81ac925206a2cea844c95311f5421e0868140a10b149c03d4971925225c2841ca1513ba1842840c0fd06ad41fe1b88a68a0fb0dc4535507b809a293283ccb671be141de2a19075820615a2290c81311aa1482279c4f3094906b60db81aca0e70f04188839aa0e30dec1bf8a36835b06b40a045218946129426a8520a0df0dd4528506d9522178c54b42f786060bda835c629165d148e291875aa0d3153c2e385c502e612dc03d5035895217121e9c3d31b1a40d282cc96b20b208ea2cbc3830b2d370600c8dc0a0cf101c67d50658b46329260acc150475418e20288d29da70f1c769406d8ac601b42b4506187e610b282bc76920ae166282fccfb076e0bb414d505d8a3a166282dc5a31de9416616183b4a0af19d433b8044a0ab153c00e81790b9926567eb832105722652829c1bb085d414639f87c8a09f0c243d582c8a09b1eac1da504b8c2a186400e5049953e2abc5318adb15a600c45255047a08e363c53a50479b1e) (q (ReplayFast.packedGroup 6 0x231c49288db09a614e40fa87d8a1231ca46ee49158f9e245431e80190036007484849158032006c00e8049074e47f42a08781122a17cc8fdd1fb0f6d47f600c801d003601241d3802511be47ee39486bca3f30dd45c2890ea3ef04342c951f589ce1972733c5a91ccd455655885e315d101160928123209601127a8c7810d721dbc7a891549a93474c174873d1a9116363c0858d0396453a7adc7790ce23d6c72f51f38eda1da41c08da89e2b1db43b581031e2947c62a2808ea3df1b1c3c58b2d1a0d0f661c083d8a1cb28643148a309e7f3cfc87251ed8b4e3a4a8f5cd0f148947a6140839a9bc7378c57451e7956a2af42e98ab2a3cb1dbc2a78551008e093c49e51e38cf611247b351e1956a14b45534fdb956e295c5498e1f0d923f6a71ece3d0c5235ca8ddc2550d7935ce6b991bb1545477e6f88fe306cd37466e88ae8a3bb2b0c56486f71589476e4ef8ab2a3b317642ae91d7953e119c56d51d58ef22dca6b9d1bb1ae5474e1748c50a3a31de47b8873b22f5473e30f85a10b25400e801807aa39b09142c551cb861e245c4908b0310c22ed42c5826302660cf28e4cb6515922b4c2e78aaea38f0dc418786c51e391c1679983130e0a471633688daa38711e424785611dc535ee5478a81150a299c6bd8a38a38311448dfd14d098d46f65588e3d0ab918e63b8877308b118ce31986290c7109b6136807aa37714bc2968ab2a25b09448964f5797763d5c03d51b9804204ba8dbc1c9082546d61be831501b60cf232fcbff1a0e085c5158bd30cca32fc847832f0792236c4008e2b1d1d142e28585170cbd46ce1c28deca363164c0929156a35f0b1403d446188c215724e9c2090ee2274c37684e50de5024e545809314ed46b63388d82a357091435e51a9835606a41b1446f89b611ba8d3c401023a3262877cab121de2b728bed17d1559273e38789cf0ead469611c86a6a347059c80951a18efa1aaa8cfca390122299a8cec6fd0dfe200249cc01d0032006c49c519b8ce23dfa8ccc7690d4d430e0ee90c2a32f10246c9519588a2123a8c9c1790b8d464638e8758a2af00648ab518f82ce07c41d04d398efa34e28c6c20504a9462e332918386e2460a8bbc80119121f748bb811b1e4d462658687dd191220d413e83bd02ce0e828c3c67d137146163628a9e85730ae414d4e2d9c5a059a8c1c30f1bc92666020803d133227728bbc8e9161a046c27e4c7f91b631fa68cc0250032007400d8d19218e257c29691771271460633e824f1ef545fe2338154a2fb2a742338ad895fb2a9c57e8acc9efb2d3411a807a8bfb17f47be517b8ce2453a8bcc42b08621eac5dd82c7033e0fc2738c3bb1ce145de33290aea2eb0c243ab5173959a1f4c56d5171828227f28b7ca051dd22802778c4371de21b0a113c227060a09c281fcabd149629e41be903ea2db0dc41bb8a36a15b103c856516b951a42bc53c50ab95c2199456d50878a8642ac2e35015a02a0e82171cecf08f61bbc27382e30eb1126623f8499210d0c1e183823304ed45a602a8270a2cf015c0a74b8182020d5a253cb81094d459656d8a79142e298a315d07f0d8a3fba314cd110e7218ac31491051bb940068008a84a2c719c423a80af0eea0ca40234d2d83ba34b28b0cadf15b21bdc572515f8d8a1b1c529515d84a23d3a8a9c2510d792c260f68b08a28b006400e804286570084011832b18a9283e4b08bd307d2283c6f5511b9d9e1bbc34fcecf0d3e1bca835c6f51e0940ee06c813e9dcf1d1c7734cc7891e453a62bcb4b1cea08ec03c847892e34534228914e92271d1c37945878ef2042c88d810b0ef240ec83585838e72377220ac40f198d042e20a85830cf619f433c810b02f207348ad410b8b061dbc20a877912e22ebc5b987910f1e0e4448985b10c4a161c08549138ce219f433d876f1226315a4b8c5830ce210543bc86130f1e16b45d78b7322a64512372c9710dc9160e2c184150c32189c59a515b8136025419487faa097317400d45838ef2105485d914f209618e42c18d26a09742ec8a9801b2095454e39e830318a236bc892c653214d3ca671e8f28a177144c28b86b88ff71fec1dc504b8c32412c592c019008d0ba617482e50d75105e327878e882b1de420b84150cf619f4338878f0b4216b45d78b7321762c9404b8095221542ee5928098882b105c3bc84150e7614948a691250eb93d565398ab70fd629126aecabf14f61fac526493f88ce1ea610e8a52882b1de48ad8023064e317400d81790b8e15243c8848f0d7e08141db84150771108e147870f0dd9107e6839152882f257420b8b25127d105e21187792176007c01183271eaa027439d8be71ef61ae412781fd040a39cc02b812f1aba1d7420f841b082e1e5c1db87a90b6142ee3bc8d231eaa1cec8a686b90b9a122485d4f5588461de42038b389a47153c2a880469673453c21b8b390d75108e3bc8b25084615248aa8be7207a456a211c95d164a1de449f84230e763dec35c84890a0e02646c6875d08421e4249fc67b0cfa24fc7aa894288472c943bc915b064e317400d817907661e441c884231a45456e5928779008e153c8ad4047808e012435f515b8b8a171c0bc914f08a201228acc0911485455e00e801b1229455633d867d1229454e72d8a9aa2a30c3c5394f2995622a8453d8a65149a3f0c56e49699e52) (ReplayFast.packedGroup 6 0xc2c7b28daf0eba1c245e5870f0a4a079c49c8d530d761e04247802308a22d145cb801905da01240308055128a09c25cbc09b164a0a6249cc9691f6e1cc45508ae71eca1c2456e86c51796079c185875d0a4a1c3c6d78ae90cf209141288019164a2a3c3e08b97034233843b5869f0de615a4671893899c31cc47b28bcb049e1c3c1858daf03ce1d74292825100322c943e086790d722d7c5a24b978616424c2178fcb07e641e25afc67919f2348c4ed4b258f56101c21749db99c633e24b4c7310e163d924afc0e5043a0db41878cdd172a205a4a1c36d19ad24e649c87cd12772ac42ec8aca92732ab42ec8ac692231cf448849158b66196a488c73b00310aee33c873b0efa34e43f4850f1d460aec5a249038cf23c6a47bca3f14ae2a4c5518fc3156d23c6081807a915318743e4488597162c0c6bb856f073d203e18c831b0fba12bc70147158e2a0e7a403c1191642334c4d646c183fa09522c1c9a1066e26b2229c8d71359113e10b800d1a5e0ce40c88e4085b71b143c241f5807a00fc2c5410b8f6e0b7c3dd4049871a2f5a021c467147500762b1856509d61b0200dc93d08a61afa00cc3a7004a24ec00d801d0032012439c86bc804b00c46e09145006237042c18b5f03ea252c5ff80391ad6042c01289392122031486380430ce2006c00e8b24818b1b1c8454043806237043c080c4804b19e40128731089d00962c18b5f006237040fa8949171642443db85f300860fcc407801d003600643b5876d0f02009472982db11ed042e0188dc103ea25245c58807101e257c1e8801d19c200c46e0858316be07d44a48b8b1296006c00c83f31bba1ca43db85f302161da43b587810762009472988f7115224e414d911f110922a614789da8217160c5af80311b8207d44a48b8b1bba1ca43db85f307e6203c39887290032006c00e803900923d9c49c80311b8207d44a5801d003600643b786710216221681a8910901f007400d801912060fe40188dc103ea25245c58807a1221ee22c1c0391ad600c46e0801d00360064613895f1c1625245c590910b062bfc4814583900e160c49c42d5867a0ce40c882b505a9201e84880391ad600c46e08019003a006c613895f1c1625245c587b907f2240c1eb88071e16431a403c0391ad600c46e08c2712be19946618a168b070f5c5c744558e121bb21edc6710d7d042e00e801b0032257c67087fb02fe01d41ed8d88808700c46e08fd903e900e608580391e6e010c49d80311b821f446138b5f03ea25245c58914821700c46e0895f06e2424400e8019003600e479b80431276042c0188dc10fa21e244a48b8b11ee1edc2f985fb004a15243c09156821700e479b8043127600c46e087d10f1225245c585f71a31010e01c830b0e72443a01cc30b0072009400d801d003201240218b97074e2e143c0845512d209c41c0876f0ce209048ab82c50c9e1d7a01cc0390b0624ea01cc56d0c7a00c46e0801b003a006402483a7221a203c47b810b110a252c4a48b8b12862d7c6a385f3007219c435e86bf0e521dac3b691f3167a2bfc4af83f312060b6c062403980623704601801b003a006402488f1008622a401c83a712221b141858b851aa6201c1c089390cbe257a6a3cb8b1a33006400d801d00920e9c8fd4943803a006c00c8c271c42351c4ae8f0b1a32250a442c03103ea3702407c0311b82451430280311b82006c00e801900920e9c0fa8949171647ea403c01d0036006402183a704ea09c41b58381071a083c4af8d61061e3372085c031228a3702084c3110a6a058c08980db1e46203c44240318b060e9c00e801b0032010c5d9803123aa257a018c93b0036007400c80490062201c0858e1b021237548e890c69bab006c00e801912860cb4021868322163e0c2e78f36921f1de469e4109a21a006c00e80191276201c4a180310216386c2978d6b065a010c5cb890f12223f0c6b083910b4a0422487c01b003a00640248c571726243a403c779100d308e669858a900f201c79b89418b4e349a403d10d0032006c00e8807004a35ac02483a723a21af469e89110e5224e410e86c90e422d7c61188de806335ac1b6830f065a24ec00d801d0032240c1fc80310ef2201c72180251ac21fac08c888b1122300c46b89ad11ee1c845af90cb067603648f68f370f9e40e2018c7790036007400c89431ad60db4187832d0092474469e89110f2208741c88d610062337468c887c900f1674403490f8c6e415a018cd6b12be358400d801d0032250c0728049172e0e9c8e88911221a115458285a10eca00c2403c5411ba9079607f81e502a1115622a87810d7d07d63c4836b003a006c00c8043074e47e2062c025003a006c00c89491716031430687b70f7e1f341fc894112ba240a062c02512922c0c8d38b8b12720c3c4a591fd06e2006400d801d11e222a401c80c506ca0d8408d83ff15f21f6433688db0ade45143db40c5804a252458191a7171624e4187894b23fa25541b8876d0032006c00e88f1115200e40fa87610cda243c57c87d9023632641cf83f312061fec0ad8807018a036406d89431ac245143db86050bf623dc79b85a91d25451600e801b00321f343908940921f2c0c00d9145003a0e9c00c824b07fe243c3f58d61071a2e120fad1fd11b614d40fa8af907fe3c9c2b787bea3fb14dc33588da83eb)))) (q (q (ReplayFast.packedGroup 6 0x3cca911cb8b1b85488660f921f8e323c4290ecb4d07ca4202596c6c505b62cb46c7521b8d8a341a907c99103a9365e3b087651b2d47a642a824c88bf178434b8695042e117a74cc1b303723a624b3c86d12ce41ca73fc3170fba1f644068f9123d11c8e2b280ff1cfe1c8c758822f01e947960b480d6a3c716a42b28e7f01e9472e07d87748e6f0dcc8e542e38e6e0b8a8adc02323c53d261878f489f9f15248f24dd582ea456a585c54f1f9d152e191920e8a8f152c6ea417f96160ca207dc54502fd025607d809482df05bc04a416982d202520bac175012903c6078809481eb03d404a40f381e602520bdc17b0129032e065809482ff151c04a40c98192025205ac0b501290086010817e82570084095401f803e05fa094c01f025104be00f812ea433298c42e8a9ea42f28f452085d9149548565258a631d362a7a8fdc38123f5484e06c8154a423181c08e8e06a2730ca402f419fa2722aba0cbc19f032e3772068c0d10255483e118820c93af275c62a8094a41b2ba45468abd14c6334c525520ba2aa2b520b8c171012948262968ba686530c9c19452078ec2155434a4c9f8d8e327a902c33d0aba0fb40325203808e3d02900c10d1359022604380890e5d47fe187821d1c453a86204842c8247048c7504dbd891636f27adc02309163d6a8fdc3e50851469e0e68b389a6f1dc469b91a6a3f3244435e51ed9ce61d528ddc09f237546ae3b8832586460c924a1ca71159a250c54b51a78cf619f404a4947891627ca3cbc54d128e16043cb4f2b8a822e4c390854923910c961928f2b1ecd2d0e2568b4291970c444654905920a28d28cfcabf0a6a2b2a870d0e11561458e3a3875aa2af2b0c54a8a5914de29044af8aa491ef23dc5364c1d94ce29fc5438a51183a29f24b8c67b12e1451652886c914f9035e06b8094a27f467c53f4843908629ca89bc47f23552cde00c86330e822cda886c40d085d08261d982090535442e547831114f50bce17982e50ead1ace3bb86b2a1eb0c0c20584308f4f0f9c3d3801313de1c5a865ca5f0dee2972021c043147942061c390809c2729b470985fb0c5229ea669c11906e631d4669839ea18f122c8cd50b3804619dc87a50a986460c9404a507583de089207bc0f7012918863109074a123091481a50798a2e18ca83bc4491eb541d6311801886530ca404a4c17891e39cc60b5057804619f449e5039a2c639d2076c141028602dc07650359ef61afc49e8fc9227d338e6718dbaa00f15348d6445f8fb2117c58a500386420eda668c31719a13f6656087cf15953f563b786ed0a221bc26d1c7451b453e363b7854b0a923e0e37686f309ca13122a6c54d0a9602527a5c1cd00313c6e2ba857b0bea277a77ec0ff0ac93bc65038e2f07be18be3178018965f2cbc00c40f981f20252720c7ab0765382e187913689d73bf470340278ce2311c35384eb004d377614b90b29bab19ec2458dc19fe2186c6decf990b1a3fc26c4c6a70d4a08e423b807a9ad7040c2b24d61858a08f26a7d0bb229d03363b980cc99f73cac246801907a2101c0ba8cfa99c319e42728cf919c1351e76089aa9a471db41a74d17880e0ec23a3c7450e8e0062176cd1705da346620380188aa30c2c85a454f8aa2153c04a4c138b6e164a5cbc1cd1a9d0d367ea8788812f19c46d44047808e0264275834d0702025c5afc24f127308a45c4434d81f6151c2b44097812e011c1c080950a8a2d7c080834d2211025e023838106a20d3c07d82291272025604a809692730e04023834f04520d4407d8f4b013213ac272867b0a8a11642b1805509123cac89689390031276e41c81d692730e0465090930b6902661c08ded1776400a023c3810ee21db41918325008e24e4390809908ea13ac1f78f5702020d1c60940998ee60e04185856902020d1c88340978132025c00c493992720d1c191876d0206040407d86790702011c60989db172d338637386b8982713ac5cbc07b00aa304a4edc76d0cf23b9c3b984e51bae116435a805504e524e633c89db16be1db47738dbd12712d7e6de8fde93b71dac3b985470a8a401c114804692733f7c3988dd6833324e433c8ae70e62066456a89690dea1c24385870d17962ba45af8a8f172e276c4a58bd30ba621b43d18acb14f60eec8aa830b0c8a0e042158ded20ee07647ee876d1de12e5e1bb8fcb149a078c8544b5f92d20664398830b0eba1c2c5748bcb15aa174c565817318e22ba42e98acb1f8245524edc78915cd25a63988f648d6f09146a944e18e6219e4386875909c21baa34fc16d0b950666185819883b71c34293875483331cc449c8ae70eae36bc3ae86f50e121c2c5e5870f0a32149456e8ae912d200640ed89db049e2a843848add0d8a1c2c574870f17961bd439886790d3e1bcc35b8d3d0ed61db46718acb0f0a252c5e987a30776176455885690206066453d83b71f191ade35b8b5e93b71cc433c8d530d761dac4ed86f283b71cc43ae85250eae1bd45e585190e122b743858ae912d200643878daf0cf233840ed8d530d761e0473941db83b6093c5cb4ce18e621d5c5e5875d0a4a1bd428c870915ba1c2c57489690032076c3878daf00462e5a4b4caa10d8a19e41288a031aa61dac3c0847f091e3f242288785168a252c4a8829517a62fbc5478cb710da2ac483a8a7a927319e44b48fb70e62) (q (ReplayFast.packedGroup 6 0x1aec172847f0a0e091400c84d324aa17d46d344d39e7a24020fdc7212496198c2698adb14f23fd459b90050a06134c3908a79166e19ec33e80b503f648fc6c941fb8e422af45258adb15c21bec37c8a7914c626dc51689f524960e5c6e88faf241a0464817853703f6222c3ee8c0300a22002802c72114f20c441cb8aaf1fca395c5258cdd22d621f259bc3110e4233f4726904889a7134c92a89af19fa178c92844d38ce2432c390924b0cc615b459b91d5128239ac89892512492493c18883c119ae134a59bc56d19420e1437a86710e421de47af8739247a340c59b4f5f935e43b46e84e9fa05e336666c8b6e9b971bd457789110f2e1d543ab809f0a0e106c21080d30d792bbe3cc91971ba2495408c924b0ef22dcc898809d080e2bbc01190570cfa123c12286b90b161ca4446896f11bd2bbe04d877904aa375433d8f670d7611fc3948deb066e237a2c0c5811f4524ae3148705a3aa161c57b800b1611125e24b87990dea26a42c09161249e149c28c8ad70dfa28844d58f650eae492c865805705f20c24365807b0f16060c4a8919d17de22c438292511b96013492485a903ca072c77a470595ae1bfc37e8a211356060c402892b233a212c92a924f0f32492c86586cb0f1625241e78b03171625445f08c891296015c29381e1034a27a42968aef24922f348988705161e2a1c8cb8dd10f9a00dc187879524b92c3e60183c1062247f4587833a979b0e0c5dd80fd1ebe10b2577d0cb0d961e649258ad70dfe2bbc0268a0b150e09942699074935324444d4879695df0ddc92a8799232e37443e6852d15ae1bf437f8a21135627a43c485ed129232245c583cf2412398c92e831f10f30ffc3dc4581892e1de47358d7b249249448ea91310f3236c42698b0908df161c23744d3a1961e6492a852d15ae1bf437f8a21135627a42ec83c106224774637862910fa22043cd85ed1ba22c545d383fb10f1125e37a84d3091a1e5c0f087f90b02125c2c4865a892f1e644808dd10f0215b431e8593239e168c2cd9161092e4922480c40d1a15125e1bb9251034a2b5c37f8a21135627a43e6878912922fcc24b8b8b1606464c5439005062e0fe443c8d770a0237141e289008b0307842c0865a89a715b43cc8b9322c2134c1d28aee89a71e6437a87f9172645843c085991fe2168c2cd84d28ff3186c30f879689a7492437a87f909a62bbe2a484968ff3072c30d879689a71bd4269873b1351134e37a84d30f2f244400c83030ead134e08683770f3207246858dd10f9a1e244a484971606464c1cf8a86892f49443cc846f8bb247721c9c3192389048e3c083931f32163c09281231a9d0e4e3c0876f15de15320eac54d24920114245879906d60e4c8b08fef215203cc0ee80d702a605dc2cf85a323910116245848d0f0201120d4d2490f0206a40928911128e1af412790bc835349241b5879903aa06a48b0434d8e723d920eac7970b4a3e620d4d24906d61bd47f7830b035242540d5d0d90ebd06a63c09249179a3e8a09acad70dfa1bfc51089ab13d226bc3e7924d009e17a43db8c891ad20c7a027c9af0f9a25bc5f982db135617a49268973121a403c56b919d0ff21bfc1f48ec90bc611bc3cc878513d225b449288bf111a174c26f81352496095c37a830b069a04c402781d5034a24443ac85190c9a127c0d581a908fe15e435e876504ff09141b441d58dfe1f9441f806911923224764831f03aa193474f849724ba15d43b08cad04fe134a92bc30b0eb104d609a89afa4ae2b3209ad24d0f9a1e2426f8953121a403c4a48b8b0f6e0f3c4a88bef0bd2497c3958c09090626bc56b857d0e061b143f28ea7107e04d4907525f8f9a1e244a48b8b02161eec200925da4b62b5c3818b16a4b71bfc37b8932a49b15b42fd925aa497493492590caa4b7495c7d25259a2e61f4c92bc6f7159d398e3078e62a4ab2ae437b8ab6a4a70dac650525195561bdc554524f95361bdc54c524d94c6492e1b5837519424582898d13114e5492652386f71489491e5dd842d0856079c922c30900f5490e31087c8a4830c5c1ba8c9ea47f1bd4868923d8e721d542848d10a4771df439c8b691e9e0bcc36052398bee392291bcfc90ac548d62cd848d0b1d44360f0910c8fef019c26f84d708be2f443fb52339322075a595ca6716122a2c5fa8371165548c61b8830f088d48be48189cf0f8148b62d4856aa28b07a4024455b8d16156a6bdc5a70f1d307631a80949613307453f8941183a29fc542872123aa2a342e985e90bce2a0c3148a8f0f9e48c4693859d0e422a343bc85ab175e2c245448d3d245a240a584ca3914fa29440268a6706de3f8c5478a85150217ec5fa87cf0ef2264c50489d1228a40d41228d7b141e00d423f84811da6036c5848f66a28b29445338993141227445438fcd0dee19948a2922ea4632fd45338721151a264c50489d10cc619c433c8a8715ee3f3454486f714a20db46938cfd0b5629f48a28a811fc628e4026922f8faa47fc5fe8c89049232b2916c47f048a35ea915c1fd047530762a98c1d0c7a407e390901e99df33bc4904c1da3aa307206ec11301ba04162ae8105027d30765428c1d17262a02914c1e71751307669385ad14ce28e4072852d0ada154c5fa811914ce0dbc53e877915ee294460e804d0ce2424401a52278cea0252912c2171b2e) (ReplayFast.packedGroup 6 0x40d468a845b02320412865c1e11649424e0e2801ea0eb1bb437885110989045e08b811315f5105604f809b0c661052834c5130d791b5e3bc86d71b553d063388f40a093435455f50378ede153435c86bb091a40da77fc3851b5539de33d867d0129383e77f89ac8b0704642c14c058b4e30125a3c0ff0ad5250e1e080908ef716842ce85a5128619e4398877a928716742d08b6523aa2bdc2c38b090f32482c70786630ce22fd400587cf168e250c87e4e0f8b4216742d28e770ef72d943bd86bb17ce475457b858716121e64905906d00161f3c87e8c9b1a92290c52d86c112be383c7d14e778b3a16845b28911034a40a48ea85a515ee161c58490491f4619945fa8e772082002c2f18b471287250c52d504995ee2d944ac91d50a921dec62b8b4b04021dd273bcb650b721e649058bf507f2002c3e78b4721fa326c5218a1d134e296c2f685eb06da350443e8b03112a0d8c1ce839b0222059c13e8e769fd303dc06b4f5f8d061e0c0cc8de0964f2c9c85885c70b96143c00c4b2782f22c9a76bc3c71dae3cea5dfc37f009a2efa240cf5f06a510f6075800d220104ce240843d1e4a04cc2514f5fa3e242a25dcc677244d0d065dc83409ddb19f43ba4e35848a368a3e3c6210f8e00626e5c5871611331e0d083b49763177c4004b2f80f6195c273856295df1d04310461785ea3fa2207c5351a2500a60148d2687bf078400c4029a3aa2bbc207861707be0fcc3d785a10b4e38f42d68629165e2fd40148b08965f169c2d68629148228f42ec8af58e42292a014c78315ee455c014837306de293a014c8f7023231245908d131116224442186650cd6300c0148aa9144227a452e80511c163b842eb806495df0f7c2d085a70ce21ddc2058af7073110463ec8eec881f0f7c3bb840f0822188459749ed86da0dcc51b49afa06a0e6404f809b04a6331c8bd84491ce90e661cc90348c5f29040728aa487bf0f7c3108e2e8c0f1f3c4b0896f1b861ffa2c0cbff211511be29a8607022e15e2104c62d0c5d07ee29a8af483ab35642d8404f8f361e64027916103aa07ec9248e6b0a0624aa0fdc799009e45843bc8b7322620c3c104896f11022bdc92590cb03f649442c0821d19b907ee3cc804f22c225044d781fb0e723744488877916e63d7c67e8b0924aa4934577420983aa1e640fd87391ba21ca4027916115fe1edc5848587128233f4926925483ab1e640fd87391ba224440d28729009e458482491dd041249240ea896f0f6e1ee4729860907fe495492e8cfd0bda49420eac799009e45841f481d5128233f44d78d0f24a908263cc804f22c239ac28191c883f71e64104804f22c207ec584846f13da1e640278e5722c127b63cc8dd124921e64027916115ee26bc3cc804f22c2174c8ee858719fa328492a924d1b9511be3cc804f22c207ec584894108de49420fdc799009e45841048dd107f207ec4d789ed1cd649224f6c799009e45848ea9131078225049288779163a2ec492a42098f32013c8b08209135e1acc58481fb8f32013c8b0877903f62dcc89842098f32013c8b0862923ba25040eac5d924a106a66ab86210f8504d63c09234809f27b44d7879904121ce46e88729009e06a409a924e83531f340d2904912922e2c3db8b3d0bfe0ffc84941358f32082439c8dd10f9a013c16d87890f0a3fbc09a836b24960ddc92a81a903aa1ad449c49ed8f32082439c8dd10f9a013c37a81e113da38d4185875f0a4e1e241b5837108662eec8984e358f32013c10487391ba227b43e6924b0f1127b60f087cd0e5225245c58aff0f6e41d42f989018cba125e0f087510a4e2c92104c04f034a026c3cc86f5120226bc7b287550eae432c92584970a4e0c2492786f70d8a01ec4f68a250f1625444a48be117162c0c8d08dd10f9a45ac63683f307f241d43d5816b04120ed2480c799120237443149068920318f402786f50f321ebc2e991dd0bc649442a189010136101c0bc91c50b8e44c41728e3524a9013e37a8799135226bc02790698ba64772027c7990dea26a448886291ba2013c480d24f1eca1e6483a831707f249644d790cb24963c5c4a48b8b16061e54876404f8c521bd44d48901080a00642779069009e4952834c9110a92473c172848d17ce173435e867d0a0a495c12a49018c521bd44d48911120244c471a92550a92473c3aa8c710b9538d63cc83711ba249644d79049249a134c5f28789129625244a98bd317162c0c1e79223121a17a408581f51c6a49743ff84ff15ae37ac38188b8920318a437a89a906420f4458083b1239e495483484ef009f493c3cc8dd1249a49644d7804f0bd22402834c0190c6641a28e7c9110f02251c0bd867d17ce412a8e2c179160145ae3e6879507fe0c5c59e90750e5a45aa480d0491b8624028b5cad70f9a493c3ca824b05a20b4c3b2830f04ca083c3499131009a0f44924838320620d5c9099250a1db1f345f887bb20921804849c5e924b941d654486f7150d412638086fd15ad4016289850d0b8936b61738018966f186c30f80189203042c92e44d38f9a36b20d5c911086e1af209ac6cb14ba1f3437a87891fde04d418581ab21250b963138625003107ee57b832d0c7a134c92481fb05c9134e3cc8f5f072236aa172c79915ee0cb431e8f5e83f71ddc4d787990c52477489886f503f61ce43aa87570d72))) (q (q (ReplayFast.packedGroup 6 0x479c520836f1e462ebc52c8e7923fa2b1433889bd0fc224f685d91a68cdf0b8c6938d010eee00a43cc91c90ba616742d589e5134e2ad45218a970a6a0c4446d8c0306de2d640f9820f0cc60f0479181191a4e16743418869112e311c23a893d048a162c44888d709fa11bc7928e7f0cdd34063cc8acb1bc6169c659c5d915610b8e17189411965277e19689ed1d691a26107821d1a12296a171c2e3134e2794659889718060f042818cfd152e290c55a8d6d07f204641b790730fd62d640288f2303e222441078bf711ae34244d68f2514b61f74026883522060502171ccb30f9e0b8c1078d09143d0b8e1718bd307821f3c43686f50ba632cc3d78c030622350419f836b01b234043448ab31be6140c4ef8d0d14811a263ed847721fe0c2c50f42e397a61f3c43684df0bd221a444b8311009e1b3417189ab125a0fe475442e397a61f3c436804f0d9a137c2f485d3196621a479a82e3134620143f2886b10421a24107821d1a122962344c553112e300c1e083111a820cfc1b7843c85c72f4c3e7886d009e0f0437a8cb318060c441cb854305de1a2419f80d90ad2354423d8ecf05c63fdc03b80791e523f046dd85170c860a6488d468997a61f3c43683c11966150c79a86cd09be17a42e98869112e0c4401682170d1220143f2886b106e404c0ad85c70be60fe4712907301863e02686c36f1a193e067818df9810e059a659cc03078232cc6fc85e319420e448ac4df999661de43d78bd307821e641cb90fd10da1bd46fc8683225e19e4398922f0dd937e65e983c110da1bd46018aa90ce21a9c10792531a8136663388b93135d33a651e8ce906f22952659cc0307820c447358ca106d60e3c5ac820f19d232cc3388c471696008c83b4ce987820c4419d8b59065a2704674904099672aa46018091148a0e4487c805714ba3e041b68d98944b19e45bc486990d228445128a29014a029c6fc8cfd0a0628544fe9235023232cc8174d099a120e3c18585ab220d48d651891e5a1ca00a42e98a1c9bf337e45189235143a1f3c50f8d090b56479291ace6b23cb0dbc4fe4df98eee2cc45d789fd06f22802512cc0307820c4451280d91bf1289602e805900fe020402d807d23ca24cc4348a1117a60c4491a86f510da1f343e98a3121ca28747718a150a6a236c3318665144a0aec3be91a1167226f291ac37117a648d450c85d3143a300c02e805900fe020402d807d23ca24cc8648a0110d228441888b59247e236c29a8ee3142948fe344866510da28943e68a31247b1d0c7b2523580ba016403f808100b601f48f2893310d228446018bd30b7243943e6886d0fb6116c1b88b590f121a3c90951e598062f4c8f290e50f9a21b437a8f18a3cb174c50e91e50a6a28544348a1118060f041888df9244f036477151e590d228446018bd307820c4446d866323ca21b43e687d3146228741b88b590676083c06c8ee316d230a40f3877d0e721ae46238449091e39cc85d865ca4272544906cbef1e1d479637a8c031e330dc478c48699806178c50e886914521de48f280e513fa47c62d6878ea3cb0f04188833b06d6250c4fe85ad1d2121a660183c1062221a42ab8df986e20cea434c86906220f042ec90e50f9a2f4c43686f518062e6446d886701be0cfc1078689144237e435648678622236c5e990e50f9a21b403f807d00b2225c8f2883510ce059c47a8ffca3cb0c4446d805b18060f044258f01239f0dc46a04f018d123c02434cbd30bb243943e6886d00fe01f402c889718060f04188837b07f20cec8398c0101be155c0b388db106e21a447a519f86f20f04791805104ae0cb475e8e791076467c8e78ccd13a9473e041803d06f2254c5fb81d70281467e3c187990c7a3ffc599c5d3130b18a44f0424788762cca082c257020a2b9c1bf878b1296300c0288e0d12a22fbc0268a31137627e475e8c8910ea233c123820f1309091e1bf878b1296300c706895117c201348da8a0b04c62c3412382fc930b19c45b487190d522ba422d87d3130945ee659858aa2d71b2c550515782f60eda86fd0df0d5944c657b8104a2030414532837b15cd43561ba8a64a123153c5858b130b9541263c08c129e9b1ff40e74f299b7618cc2e2431d8cd20c744384e71909a088a34fc54f03421a7c26180d69b9705e430c8c6a8acf03d42b34c4d8586068403d4c3f824e4792487c3c11b95192e1948774820b3ca408290d5166a299472b8a4d06f22a8402690d5157e243c571872115d2192c56e8c4d043a422c48b891f12422c0c5fb8861176a099c17c8119061e2c840a0833907e639c2325ca651cae29341bc832d154201340828ad521aa2afc8248c29187e04644488bf711ae050409f8d0f03a203645658f4d0c963f9a824c32d020a43543bc8671142640d45b481fd04760afc87f4c3f94ca395c5268379065a435455f8119061e0d943bc86712121243e4878673065a1c2461f490f94ca395c52683791542013456e8c4d043a243c42f8263048a1de4481490f91ae435455f8105121e41246f9919f0ae941265328c4d15ba150c532821d1cae29341bc8aa1009a43543bc86790eea240c186824504c6215c5819048921f11fc48750ed88ea44e286ac72119fa04149054f29a3aa29ea082c9411a4e299455085ad149a01342d08e3d157e2ac43bc91d514f63ca407283790ce2) (ReplayFast.packedGroup 6 0x3a3c15485c1001227645ba90128a2b09045e987cd10da0acc1e084df005a21a444b8c03062243241fc837b18020cec323892d1e52155c78042a984822f4c43682b309be00b443485bf1761033e292809d0c7a0904107866f17a60e5c71687cd10da1bd443f875506121cd428b85110a2a013c86282a90d5a01ec2398d810daa17248cc85490c86033c2cc46d584822f4c3e6886d05660f0426f802d10d2300c3cc8311242e0df45178c8307f236fc36a8e8e9c5b19bc6018a491c5a250c5564e2d8cde2924292809d0482083c601836f1c5a0aa456c89c114c20c2c488875c9c5b29242f986150c3622245638abb061614d46698a6085531494706887f0d5a0c2423b90c500f50906220866f18060f046a082a91d9609041b78a489c1b43146144241888219bc1e08c031a820aa4765824106da2982120c799088219bc1548fb703d2090418883c11806350419f80d91d962b9c4f8802b06d621a444b830b00923c641f990731802061c05c81f9004a10dc888826f15be08ac13e828308aa2ab407d8e6888ab00ac2f585571c1a20020fcc27903d201244f881a50392379c2d485a3155a2aec29688db0cc607e471687dd23fa2b7c39884549c5b20d43cbc5d902cd0906220866f06220f046018d41067e03641548ecb15ce27c43cc8fb700560dac44b8bff065a0e5c56c8d6d06da0dbc0c380b914c2292418581e908623f7412081a50392379c2d485a3155a2aec29688db1e6617643338e2c848329240f4830b0862425456c80d9004a10dc17a8f370cca090456f8de71aa61e5c5c485a3091e008c8a04f379492036479b85a904de1d5c8a080231cba15aa79bcad922fa444c34d424195b2199456f8d530f2e2e2402282c7025e090278cc1e911e93c062e08e8e9d970cb43e68fca91eb149443f875d11122e72154cc0306220f0419f802b1a8221a444b8bd310da137c0c988f50d060aa478087e5125a20dc4108f1906fa236c369839b074206c405c8ecb02cd3c664348bd3078221b426f8c0306220cfc01588f50d06064c780892d0552110433788971e322b9a794cbd310da225c1888f1991b60fe436990729e03300c1e08d4106e22f4c3378311112e3aa422083f915cd0aa6601831107820cfc5e9819310da350443488970aae02f478082a91d520e840d885c102ce20d440f8f189e0302f42ab819309be00ac3f288211e3123d6601831107820cfc0c9802b1a8223d42ab80bd1e023c661b780ea9e032f4c1e0886d09be110443488970622206c41088310fca3cd41548ea915ba0e841fe85c102cd23d6601831107820cfc5e9819310da137c0158d410cde21a446d88f506fa036c4f88ad916a6426a47ac31117a621b402786cd18060f0419f8d410cde0cb447a8fef15b13b2e2ec80ea91eb2f4c1e0819310da137c0158869112e0c4479a8f330fca201441b882110d610f480985d911e937e631e8e8e91eb2f4c2f6886d112e0c442ab80df11b6059c0d89073180237e447a45bf97a6177c43684df10d2225c18885bf1d953b9678190729d9724ec46d4eb58efa1d0c3bb4e798efa4574921468990d22f4c43685df0d124672706cecb11b52dd65e9886d0aa61bfc1e08cbf09be18f44348c0306222dd45ac833b0c8e3a3c06c919d1d0a159442585a90d12002401d89c5233e088a344c4df10d2225c1e083110d1216fc46d46898cda1bfc3444b298e722ca26f1c77d0f9243142928b3887c30f8407d46238efa188c3e14d098c9e48da220c73908812bee4f889b315f5028e3aa87570d761ae429282e901460952220c44116531df43bbc7c50f86102c31046dba34226a2220c6db180619bc6848ad108823c6456646db9a122ca452d8c030cde2b441bd8b59042238342208acd134e27943148777188a21a446c889707820c443848c291ba6060c2ee8e851002391c2df839d1ffa236c1f986db1a1617cc2e14b298cde34245688441159a269c4f286290eee3114434889718060f04188830b16520fcc206840b20e6300479b816102c60dc4277887f16b21c240f88dd31d0a39fa594c66f061611046848acd18062b446f183c106220cb41b8833b16521c6c39c87c90eba22242944b2986163d9443f8ceb0e823cdc55390c31651378e1e0820f239d342633786290eee174c6224d0187e6364a675c30b1a021ab2622cac70fa62b023bbc4410c5219bc6018bd310da1bd44f18f191bdd1a2644b8e850da61a222dfc5c11c5607c47fe44418c521a0c5e9866f0b7e2b1c56087d310da013c39983c108821bd444b83110d1a1ddc1f9907304f219e437647778c521f143e4876b0a1e38741b88c448b7f174c2df468d8dde1bac13c876919d60e6a2dfc66f18060f0456885bf043e473a2dfc68d0bba177c4d389e50c5221a4492831110021ddc6e9866511b616fc71582830dc51dde4d383c10bba177c4348801103e20144358c890bb219bc56889e5112e300c18886cd06e22d6419d8217087a38ac7918de28d1b19bc6018ad12192296c34186f5247a013a344ce47074119be3378d511a1200a44f1877705c6300c5988baf13be2d644e0868d0d11378e5a988da92770acc7728f0085c70b8c6a8893b0f3200a48e4466f8cde35463148d0985c644c2680c47721fd19be33789a313c20f041718d271a0200a4560877710d2300c3cc8311239217a42f3859d0b56)) (q (ReplayFast.packedGroup 6 0x88c2d4884d156217ac40241638882001c120820f0cde2b9c1888aa106161b140b18a4d071a451413783f3048a2d9c1b04163862219bc2208241000e085c60183c10676062c05c821f041e2b9c550830b0262039402a8ab104e2058c55f83a50b3607e41d0c1e10c3e196a0c5c3c106221104003866f0482225c1ce8ffd07e607c4152818a8433116c2b541f9848a1b143c589491606162c086824f04a23aec7cc418b98060cec8a28a4d01ca2ac479180d9030f0c2c5738ee3157e058e526811904ae27e4016820f1542015413882450b16224444988d712aa3c943c58b0d0d8a44aa0aec441000e19bc5738c03065a3f2c32340cf8482225c8398c0103e217040d84007848200b410784410cde21a444b8799065a0e5c0128007034e3edc0f480cf14c20c2c1c68049212a0fcc7c99073180207c4152816315b2088c423884d1e3209bc21b81cd02ba201477a85eb155905764f8818302ba057c6148b0d158e1ab421a8fbf08f1058e44b866f03d2298402483f318020e34185909502c6062c0c34163912e0fcc8398279180219bc120820f06160c44061816311b62b1c331866518d22b7c8a586ed04de10dc163824f0a9e338a0c3c187048219bc0f48a61009211044f8886917320e5c10c81f9039a196c77a82a908c22ab2154c5a90b46410a0fcc1e914c201241788412830f090444b866f03d2298402483f320e60a946008441041e00b44348311072e03640c380b903f2086417891b715b227c46f385a90b462ab455d852d0bd63d8c46d42198cde29841c68241041e2e220fcc0b9030e03640f48049071a0c2c0fc8f19086e09ba067c799088219bc0d38fb7000e27c40128241005a21a444b8c0307820c4410c821105520dac19d8d6d07f2061c05c9073019e16a42d18aad157617ac3f28805191220dc4358b0f1e06021c3cb40cf878221a43378241004a001c0d3879908823edc601831105520dac19d80d9112e35b40c383f920e609e405c81e9019e2b7c10e8ad90ce61c2437683a10e8d033e06c8211043227c422a8e950822033a1d0c25700ae05440e5865a855319bc2208241004a001c3cc81a71f6e095c0f48869112e300c1e083111ada0db419d80d9030e02e48b3810d073e224446b825722ce04344f8802d153a015c0ac85a90b462ab455d8f250bd601920d3c66f000e27c40128241005a21a444b8bd310da0acc26f81a707f241cc0f882a904ae087449686d3048200b45e9886d09be0acc4348c89088219bc3cc8311065a1a2446d8fff143637e2154cbd310da137c12082b3005a21a4400866f13e20c4449d85bf0362236a0d3c66f112e300c1e0879906220cb41cb81830bd2062c3238ad1073a0dac0f483f32199001e601800706e2191a003cbd30f9a21b41e084df04820acc0168869112e0c443f28801100a20dc425886b034e287c12b893b11b6001c15481b1001a07c41cd83a107fa059a0d8c24117a621b415983c109be21a4016880510d6200442587e5106e225c1888223197e404c0618167010e06c47724007800e020c00489e50446174c65f91a2834f09040168bd30f9a21b426f82b310d21f9441b8c89004a225c188832d0c7a07a428a893b0aae236c6fb804907e641cc60081f10186170474781670106286a012c66f0f3200947d881a7143e095c36a86430ba62794154464397a60f0433787991f6247242a98a1f04ae21b426f8241056600b4434889718060c445208ac106fa36fc7918c830fca20043218949106e212c65f8bb08dab009433787991f62069c50f8bd3078221b437a8241041e2e642dc86d50d061ab422d8b7519d619bc3cc8fb1143e095c5e9886d0782137c12082b3005a21a444b8c0306222a9c51e88350bd20df47918c83233a1f944a4884b106e2ec65c582231976463a36ac5b9034e2f4c1e0866f0f3200947d8886d04822e6402786cd0daa3e8c349883516eb178c6168a42906b300c1e08a3d06fa3c8c32146d597a619bc3cc80251f6221b402786cd0b72069c50f82570782137c12082b3005a21a444b8c030622154c1b8833b0c8e1f94402893b104221ac46d843d017a190e5e9886d0782137c12082b3005a21a444b8c0306220df46df87e5100a3a3c496883710d6320c10b90131292059c5c58cba834f2f4c3378799004a3ec443684df048200b42208869062229246f78ad10b7217a40d3893b11b609040168bd310da0f0426f82b310d21f9441b866f112e0cb41cb8d6d0186059c0d78e991a19069e19682571ffd009633786431492009433783c10482300c1888c6f06f20cec06c8a9d009a3c8c6df8211005a225c0d38d6c8823177456341a7955a27c431e8ee3157640bc08c889117ee235c0a08f25034e1042067c21d15b208644f8863d005a083c0328e8f1d0a333c56f40258cde190c524836f0c8619bc5248c0307820c4419d80e51e4636fc4f8863d048200b443488971ada0fe483981f1054a00944008e8f10961f742e082230cce236a012c3c1062219bc12080cf0c86300c5248dbf1e460cec0728aad112e35b41fc907303e20a9406c8a610616083c26685dd158e1b5441a8167034a009412891688dab150c4f8802d10961f7411184350d063952321c63d18061f3428a83710c8e155e1888869048200b45e983c110da137c49d88db0a560acc402886b0c7a225c601833b0aae) (ReplayFast.packedGroup 6 0x1c84516843d0ef22834338825701520294053825d048a40d469384110b3a16944858a1113fa20ac39246d58e4228b442f890d0822349a2f7c721145a1ebc8f245bf86ea28343658027041e2dac70a44d78f9a487c516402780b6020402e807f00b201f40d88b17004e281426b8a290b7e28b432185ef14411a268c985c7209605ea321c37b043a1b1c0628c191c2917be26b8a29188e0edc26b8a29004e28141bd85bf145a19c405480a50bde25445ab8a310efa1ce48cb86bb14120914003885904c917be22d920c8b7f009c50284d7145216061bd805b0102017403f805900fa37ec499821d0d8e38542abcbe112a2115226bc4d70a2b1c8451644d7804e281426b8a1d08c233f42f18a1088c306c450284d7143a28542f18a1108c21de472189fd0a2a016c02e807d00fe020402c8933162e02940538119141a050436485811051145650a8a0509ae28742f18a110ef2390c4fe846104ae02940538671206a091408c917a89af0e2c230c36b06f227f42308e6b143911862f18eb3142110f6929838b143a1f3c2e990e4871702940538e6b128227f450880e5028620a443485d91412161c50c4027804e4754514421594520e2c650402780b6020402e807f00b201f40d88b17042a036421e8a2d004e24cc02786c70cca11843e690e509ae14544fe44d786fe135c5fc878a8a2b03640808a1118f6283226bc0a5014e0dfc0a1446180b6017403e807f0102016401389330d8e06c421e8a2d042a2c5c10683bb069e036426b4027887a28b410a80d9014a029c3388461004e0dac3c4895317ee2d340a180fd13f9135e05280a706d60e0c3c48bfb13f9118633887cd0fa628c450e877d0e722d348d086b90d52040c6f184491f36474c310443d842a036405280a7087a0f9c1a7838313fa050c5fb895308aa004c51044558d8e1e2a21ec36b07ce0d3a10ac455087a08544fe837f03620d541dd88af0dea2da4027443d887a115665e8a2c887b1f343e98a31143a46844888fd3204636ba10ac38306a508363c28bd5197d06c605480a51c4208340d8821523aa28a41ba878712a22f845f7873104ca091435e847f014a02ac2528a0c88232874518900f0bf61dec50a4215876e085451443b78d962832130c119028107e60fc8786842b475410641b1945a475451487d30f9a06c2106c215041a333c510420d841a28147108a2d04ae1a0c1db87790efa28a451886c706f609845bf916e876f19e412b890300e24632130c37b0f9a3c82106c731140a38845168679010201fc03e805d00b2016c1598933043a0edc10683bb0822098412289030ef21df45148a310d8e1f346b1441190b221a450483d516350ede02d805d00fa01fc0408059056624cc7108a2d0eda34f44818b4508a2091419482611412001c42c420d80b6017403e807f0102016415989330e6228147108a2d0cf20834122826110b223644348a09076e2d140ad84a90dda2f2c20881730efa1e0450c8a31142a14d430285c288232f2c0b98ce084c3087405480a504c20b163648a0c841b016c02e807d00fe020402c82b312661cc410a8e21145a281433c89030d7a08343b587790efa1bb45a28a2914621c345e58cf908a21b1c3e6817102ba2c9c50442158cf2095c4b5821504860b145bc42b38e12289210ac25712d63adc3518a2483f32dfc70a41b194623ad450e418b820228420c3c0a501562db425241678ce646920aec00706f63c1a099d0a9013104161c19094819f0e046174067a03230a2003cc030cde1104120820f000e2b9c0338a6521922b74067818318522da2067cc0307820c44220800700ce440419d80d90cde2b9c53290c915ba09041088e4f065a1e647ff89f9005a21a444b80cf02ba1774402880110d6207c71588db0bb22ac45508ee30d962afc3c5895112922fbc1e78105202610f40998e46820b03647718abf13f200b41888e8500ca0414752902d1499058e8128ccc82bb300c1e083110882001c0339101067603643378ae714ca0cb43cc8fff1596057426d85eb09ae2ac47498aa10b521b2c80e878a82bb09040168c03088219bc0038ae700ce299472788690fca20dc402886b21922b7419687991ffe18f41e0831122020cec10889f9112e3a3c06f845515c6404c3848167034a26a2067c66f065a1e64220800715ce019c7ff863d18060f0418891010676090453282111c9e43244fc802d10d22f4c43684df0fca24b447e86890bde037c22a406780ce057412b84410cde001c120802d10d2225c5e983c10f320c4456a8fb70ba621b415984df0fca24ec41b88db019e06c400681f12029019e22080070cde2b9c1968fcb0882001c1858241041e300c1e08311067603640fc8a4d00aa03941388ab100ce159412780fa80cf1104003816315ba300c1e08311067607e452680e50482083c337818b0c7a05740168869124a06645b48ae30dea019c10a81f303e2236c37185c11f29019e120820f0882001c0b18add06160f043378c0306220cec0fc805504e22934550824501ca2ac42cd8abf0232162c1288671169a079c0c580d911ea00640d2819915c6224446b8f25017205744fc802d10d2225c0c38e7f00ce13f42e0918883f311040038163078209041078c0306220cec06c830b02ba095c0168869112e07a41c691451e3209bc1f9843720e607240f882a502a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20402c89330d8a02a41c58039015628743908a2d0f9a28c487281a914120c5c10c81fb142a166c0c342198cc62dc20c3c38b015202ac50e87cd14620f8450680390c3a163c23f81868363149c76d40ab8fa61452054c1b107b60e9450a80a9143a08644fe85a30716009c50085470b2a252c0558a210ce217bc9018a2d140a21a43258a08815716544a88bef036228540548a1d043227f42d180271402048c23f83db074a283405280ab0d8a3c4c25045678cfa159a2caca0d0072020403f807d00ba016402d859512661b143c34595836228540548a1d043227f42d180271402048c24683db071619c48a291a71de90f6e10c89fd01522874506838b0072009c5008a1104ba1e2451089491e9e19c45c58688843328341c58039004e280405280a70156086450883db0f11086650681b1142a02a450e838b0072029405380ab074a166c349895112a62fbc5fb814302820364086859508fe086424f46938072009c5008c830f1a281436280471e8228821edc25d12a2254c5108bef17ee0f6c0a1847f01ca127c5cd8a048d1f149400c426187e6009c8a28a00836306c42b6838b00371dbc00d41b1941a15b40548a1d071600e4052808100fe01f402e80590156016c34789330d8a06c43c4895112a62fbc5fb8f0f094a098422d847f13fa16a482b86bf0cf6159a347c0a9143a0e2c01c802714021e244a4895317162fdc13089fd0ce23d3c344cb710e5228c43dc864387e645122f7c5a90e4502a61928a15071600e40138a010f1210f44a8894912a617cc5f78b8b17ee02a451085ef091a19c47a7848b16e21ca45188aff0bee282450c8fcf0d1117be21e85f300721e244a88bef12a62fdc0548a2107160f6a054ca15141a0e2c01c80a5014e02ac362825d094a284423f8d1f074a167c0548598864b0c9421e41a98352355c39f87c68aaf001c5db438b8efa28c41c585558f9a14521c5c555141228342ab8949071515ce13089fc8aaf1df45188781142a155c4b783f9134200e43dd8027140202940558b03110a0e7c08d85730716252c4a88bef094a1b1451091f31e1628144338a2c8aab11841f98409146217bc202840700321e0450a855712de268450c87210c8628b42aa8a1c8c8724448a5455797e60e2a2aac7d30aaa10f2230c46117ee155a230c4610aaf254c1c585570bdf1f342dfc95d145916060b7807a88c311842abc77d1461098601c80a5014e0982230c90d014e02ac2308a1d0fa219342aac3250f022852230c8c30072020403f807d00ba016402d895d145a1f343c4894b17a6300c23083bb07a21e8c50286f5061e0ce4107919912661a3c3498f0e894f1dac2d48e6901fe3ac2230c76d076600e40138a01014a029c1859145085627f41c0814102862814648811901ca28547718a10887b00e443144118fa60ede7858a2c871700e43c443258bea17ec872425d8072029405584670d8a129c3c542158d8a1e2a0c5c06f031500e601c8371140900e610a8a1d00721ebc8728c27047f174c516403980720ddc4fe40399462085450e87d1034e28240138a01141a0dac1fc8325177600e4516823f0d8a09745108237210100e61858c3308663f740f181dd0a5200e438b8f04864b28c410a8a1d0fa2069c50483f9004e2804506830b06d601dc12e823f145a0f9c85a425d804e28043628a2118523d0211fc7d10f0a25444a48bef17163c3c60d845b142a178c2218a10834f009c5008a0d010201fc03e805d00b2016c6a690311266069c508421586d6009c500837106ee28144fe81e90616451408283f307762eec1f383d10a4e28b40fc8a310f9a19742f981cd228641ac20941f98a4e43d4310865c80c30c2c4a5894917a62e2c3dc83f300c2491c21581e107761d1c3d18c1f009d01be037822901f506c65088a0d034f1b143c284672425062e0808e68815304348b8402783162814013805b0102017403f805900fa06c458b8257034e28a405489330c8628b42c08201047d02a60d38a29076e062c50281a7145202a4013876d04ae085438c8a2d064a05740fc8a09041e0ca48ad8c46842b069c51480a9004e1db45b4820f03f20c943d28a2c834f062c50280a9004e095c3908a2d087a0e2c10a8721145a349c4ac8d59065228c42088a09034e242210ac721145a11840c5c25d042a0974013876d04ae062c1928554831709741c18257031615563d38a2c83170edc12e81b1004e02a4186805b0102017403f805900fa2c5c0fc8787041e252c5ff8bd30aae2da4499925b0cca1a5465f88db077615540c583568aaf1e1c4a58bd317fe020403f807d00ba016402d86f50f460eec1ab810101fa284461489330cca481c63f425da3aa28a41db89fd004e02a412b825d0f150c963e987cd143a28c439c877684bb254c5fb876d0ee20294053832504c22852054c37524a628a2013c05b00ba01f403f808100b202a4499825d14521b1c0138a0506f6155c7744027804e309c516402780b6017403e807f01020164054893304ba28a43638027041e06c458b8d07124221841ba8e14858b1f343c2425d8362016c02e807d00fe020402c80a91266009c1079253058a016c040805d00fe016403e8b171c2a21645ff8d070a2902a62df8a290e4247545168a0524a60e2c2df8a2924a6009c10785ef23aa28143908a2d087a1b542f791d5140a) (q (ReplayFast.packedGroup 6 0x27344e88c830482252a172c20f045608c44e482c3139905a607c816903450b0e39089f5015227c401f803b0d960dec1318b7f1e2d09860f080ab0ce202a418482c3223e08d42198dcf1dea0e520d8c72113ea02a44f887cd0fa627e436d89e4830f0e144e240ab830e02a44f881b1138a02ac654418793b202a44f881b1138a061c4e482e513f21f343e889f513ca27541bb835b13d21b145b6826086b70c2c91041b1830e272417289f9015227c405583b70f9a1f444fa89e50616425c5d2871f036102ae4ec895117de25244ea826113d22c0c0554261815227c401d804104c102ae01e82e513f200fc64789d1030e27241ad8d4d01550ede0c389c9015227c44ea87890f0a1b144f483858ce202a44f88371139a08dc90e435b830e272417289f9015227c401f803d191e0dc44e88d4d1399061e0c380a913e21b2c4ea4187815227c41ba8186864b1f446068bc6830f02a44f8878b007600fc4a88be104c6254c5fb894916060b944fc803d191e162c1b289cd061a083c4e883d1007600f41aa8f2d030d0b964ec82e513ba0d6c19289cc86b70d6c4e480a913e20dec0fa835b139202a44f8837b1126255447d89d486b727541ad82e513ba1df405489f10e721b144f4915d04121f0a1adc0a913e20d6c4e6837102861e2a1adc9d905ca2774192c62913c2173c2ec89e513ea187460587a5219e281c662801909d206fc32e42e58c5227844ec80a913e20b941b889cd0bb2309c4fa42e58ada26644798893007e00f4680836684c31b14388425d807a01042be899d0bf60b92054c26113ba00f4020872113ea09744fc86291b56278429a80a90aee23ac1c29197139a19bc4e8425d84c2277412e894113ca17ec28189c504c2277401f804123aa369c4e6425d84ba395c4e242e5930a27e212ed25304c227744ec825d0a5a00ec01e80e5027e209c1e78ede84eb039440b42618ef247544e6830f0f1e09841b5803f007600f42ce85a513b2271401a80e504b9098612e8779179e09844f0858713a23afc4e289d901ca0c4401f803b007a0dbc01a42619d2216844f28779179e173c4ec425da3aa273211fcf73041106a63169050834f0e0411b830b04ee389c1f28b4d0cea3dd40798054830f036409f89c48287252458181f4815707d44e640a98c0a17d4898802913c902061ba89c880ff0c64890407d804e0f3c703811b171648243dd810b06b637f202ece1314e1016e14b828f02ea05ac25c807a80b309d413b824f1b8d00e635484491695009e0138a0100722bdc5144039810201fc03e805d00b2016c0c3893300721b1450640a58efa06a201cc0a5007202ac50e4039807228c4054814305e2188468841438072364c5184039814a050c50480a9048a00e45b380b08287465c2aa8a30814b02a40138a01048a00e43c3825d087a093c128830b12962524581823f171602941f9836106ce1eec187810d0be628141e88143142a0c9408c8a1d020a27f20a1c54d0f0233ec2cc40a5804e2804054824500721e1c12e843d049e0944185894b12922c0c11f8b8b014a0d843dc830d061e1ca43fd8a0507a22f6405381a703d5029601c878704ba252c4a48b03047e118401c878704ba252c4a48b03047e16fc0548027140200e402d805d00fa01fc0408059030e24cc3c3825d162e10f4127825112962524581823f12a62fdc5c5892517a62ffc68380a50e521cec48887b7167637542f984a90b76415450c40a580b6017403e807f010201640c38933197e0eec0138a010152093c128830b014a28640538a1d064a178c50a8a11128e0b940bd8c6a814f10bc3ae81e10d1d029602d805d00fa01fc0408059030e24cc65f8027140200e405280a70ba6176450e8a1104c20edc02389fd140a0cd40a1443d80721e1c4a589491606097411f9197146108fe02d805d00fa01fc0408059030e24cc58b86650152091401c8a09062e02c41b288db14624394086852f0a6a284450a8bc30e4208fc50e425d80721e1c4a98bf712922c0c12e80a9048a00e421e8a09016237c46808a30887b009c500830b09c234f439886790152093c12884230f5601ec21e8a1d064a28544a38ebb065205bc20381d9024e3d3221ec1e70eba2c94347425d8e62009c50080a9048a00e43be87811462285405883251412287418581db0f56425c2b94187804e280412e8187004e28041858c1f243e28b405482450072135c1db86f51852079c3c488af12920eec5818645085e28141f98f9e8823252c4a48bd317161e8c63c8b3c87b71ca46ba8b9c876f009c500830b0152091401c8f6510fe1d7c3948b4f092e282418b83f919b509761858187015228c4128873923420866347875c830f009c500830b143a104401c8f0b145a061c10c86f51852178c5088789087a22bc4a5894907762e2c2e98a1921ca09742f9875d0e521ee41f9900b18d509760138a01061614a463888890a0e21140998a05000e28240b98c6a843328740138a01061643fc0c3c411064a28540138a010152091401c871b1b5e1d7c27386ad045608dc3c4843d0a9a28144a485f30d6a1e041878b031a6902a60c38a1101524394506825d14423c2c2ec8a2c815302a450681871422097451087cd076d061e05480271402061c0558a1d043228c426b838b8616307a10cc18707161ce47a74187941a016c02e807d00fe) (ReplayFast.packedGroup 6 0x12e44aac18d13b522de45b84d6927701a4459492d839a3092462c8c50709242e2a08ec492130c8c77648fd812a159247ac1011eee33d407d48f18e8a1bca474c09f0eea23bc7bd48bba3d62b0a45cc1191846343a452c77300dd21ce2458844870f04041c3823709010afe3b580fb049e415a03ac07523220afc5a64869903e0eda433cad3157a27dc39c847f1ee1218e0818fd2909b04341cf484b81fe068a424c1cb18c120d632d81bd1a85209e55e859b15a51b96534886d14f91a7e33a867701e5033e11480ce85df35e485842b7856209ce0ca85a484172adc54c81191d3505260bc814918d5052e56f837114e905261058407238a052401181790a8607046dd9091096e15a42b188270f56413403a82b71926052c214420b8292150c2618dba829305e463581490652150c0e681cb0d3e36ea0a4c32902f2150c8c981cd077237541058b3f0a860ca404e9193039a36ec263807702f20ee46ea81ff040a09e43fe862702921ca424786bc829307348e286291b961b942a181791f0e158c2b480d91b7612a41dd85f3015e01ac0a5814904e60bba372c95d1f6d0bbe40686e504c239f41778a7a8dcb2b9c56f8ead0dca1eda1a0cae5197e2b62177cae715ba299410e8340815f05e404e8543080e0bbc19480af07721da46358dbb03961a7c2638dd509ca07fc353469f82f20ecc7a384bb20661a7c03d42ef906a1c24177483588ea19d40bc90f718d6209e011809b0a860a6c6dd8f6d096e1eaa057c0af22723752412c54f02f6172a409c6ff0dfa0e122facad115763ea42fa8629158d203e2e186930baa0eda406cdf721ae2982402d0bd0b25200e1188f2c900316ac2e98a42851b0a3403d47ff8a16135a3fdca6d0a6a29ba3fbc50107091f9e25c838480ff298c3e78a5a8013002403f407d801201f2013c02715f51f96013892c8fc7002401387f68fbf009c7cb41178012009c08b40178012009c00b46078012009c30347dd8012009c73f47db804e00245a1445f804e002422f47d98012009c90247c7804e0024407444f804e113a032c027001201923d3c009004e3d6232fc0270012197a16ac02705a9088601382208f2f002401391768f1f00246564707804e1c1a2f8c0270be10f2e01383ca8ef700245b0451f8012147a308c02700121842290c02700121482391c027001231b2388c02700123e4236ac00916a50c7e0048027063d1aae00480271c051a4e0048e2a8d1300240138a228cdf009c4ff4641804e3cc231fc0090c8118b60048a1a8bdf009c72845e1804e3af22dfc0270012322a2ddc0090bc10fee004802707f516960138e8e8b2b002401388b88aef002401388248ae700243f14011801200422aac0090fbd145600487d88a1700243ee450180122c32274c009004e2be226bc009004e203225cc027001223a2251c009004e204a250c009004e200a046c009004e0232230c0270fc910f6013880480d3009c03443b7804e20021d0c02716290e160138c88868b009c00487fe85cb10cc17384128587073432d426587a2345a130d15f1d0e297212ecd0715b62abc85591d70d3108d64788e5483eb14d43028cd283630c5c54541438de6143c7c140ab8cf619f409340a981522bfc54240a99a522bfc541408583ba04940a94083880a0ed2040c0270012225c18b8aff1aee0fe41cf8795088e1404412808d018202fc43588db1ada0e8c1538e6e804318a41c183d106422f2420480811afe0774010801f01e60d42040c3d11d4101063b285fb0fce306a01fc3cf16060e7c4d68a82807b0e6c1d18189035d00ee0f490a90eda0e0c01e877702a6142c1a2803a807b1db470886ab237100ee3b686ab086636b42164009815227c405589d50082050c4e6804713921b2c004878b015227c402080ab028627340238080801302a44f880410156050c4e6804713920dd40138949160625445f0894b17a62ffc05489f113aa01040558143139a011c4e486cb0dea1c844fa8085007e00ec0048083007a25dc131826505560bf44398875114a2124112836706ca1d8c18b8caf08062c543e681950f45050e0d88143015227c40d8872113ea07d4445800713a2465c67889f8836302a41b889f0830f078c21440418362010209dc535248101064ea8187046a279405489f113d21b14055803b007a010412e89dd0f0a25444a4895317de0f3c5fb84a5094615ec2be851908b614d42f989e10fb63bd432e80d9138a074409d425d93aa061c11a89e50156166c1d0825c826b150430d813484bb27540c3823513522792120c5412342187409a90cf003108d64f4872113ea08d459989f8846b02a44f8872113ea1f4c16d89490d8a00ec020895117de129428c8b8b17c208d439089f5015227c43e987290c7e1eda11ac0a913e200fc01d875905f20c2c4e4837504c9061e4ea803b008219c4352845b04c227940c389110eaa1464736849f17ce22ec4ee83cf04b9061e4ea8261015619c4352847516d2284c04e8e6d030e30d44fc82e5046a27341208d88846b083c05582e50586272411a807b048307640b44187836202ac5b4820f14261c844fa80a913e22eec3d58755139a274439c82411ffe252c3c48c83030d09860d880ab0ce21a9423a8b69041e284c4ea872113ea02a44f889a9234207844fc826100f60b9407d80f902d239a45dd87ab138a))) (q (ReplayFast.packedGroup 6 0x1bba051c77916e6028c38485530ce61a9435384e315ee3aba004c00911a122ee8a69194814719e445d81850aa61de43cc87311206076c35c8705014633e45a240a38e6219e42c380a291770e246d88184917319f433d80f3230d224e05b8362815b4754056461b894624dc39745a18032149430d9064884f119c3648d8e815b06143bc91f1015a105e2ec8034815b224c2a98185005244c46d887990c7a1de42dc85871a4e32845848bf50b420dac45c8c49015a25844ad8c67111a2e2c394872b0e5a35dc22380a32106198c4ba40ad809e2fd44368843146e29b41fc852d1a25028e3bc8d270b4222e465086b90d76028c1f784270046114412a809b23a602b420b85c8884f16847308e73182e109c32e48b98cf21cc44818d3d139e1f046088b44912706142a98af70ef23662444c6710ef226ba377c67117261bba430c21d1c1511b649d846c90b722ec55b4833a25a0062414c96b076906162f1818483ab20cc27441859cae06148ea8a70830b01542a98a43152e075489885d9006a161c58483c105c620a4445832d0aa600d42c390a3161203941b7809115d60e7c1fc8df110fa091444a8bb31ada296c6218185035e075c419883a83ab154c0ea8d3e8fdb1c8401947e1920a294a3c8c363196204fa377c779175e35ec4d746d782ea0eca057cea50da900ce72b80af15b62a7c0198aaf15ee298c525895f23aa29e2019c0af15b62bdc53180330d922a7a13ac31f070900ce3bc8b7314f202bc56d821d061e140c5258373136e1de467e8a9f157a013408c8bfd1d1a091412480e112062b84855803312421d9c34c8a2b0f1e1b5a019ca4b157a0464187832d06e620bc4308bb511260504133833900663faa100ccd9073d02be1008abd153e1de43388af714c602bc6bd8b731cd62abc53c903513da292c18787ec815f2bdc53186710dde02bc13a8201157a1de45698b73166a140c53c903513da292c12288b8815f19c43c887791282390c5258201157a1bbc7d78ae9175e2dcc6508a79206a0dac08c82451b4e162c23f888d1cbe47444b78729015e3fe43df479184022af454f8779155e161c33887e1175e2dcc7358a630f2229e481a8a4b06d62fd43f6c245023244a23f0cb3504032bdc33891d51e56349c7ad859d1696315c10091ac8e0b0bac8c646ef975a364c6d590d108362222191c67508961a920bfc3230fd900960bf80250dde1ebc4958df28ddf216c898417fa3aa17cc0bf8bad1be505fe3bc8baf0c52150c0bf87790be61bbc584903d1c862c2c843432ba07a1de4338903882ff17cc3f0913102fe17cc3f08df3004a1c120bfc17f0f5e37cc2a186790ef247545d78d3d065623a4247417f8f5e37cc3bc85f302fe161a42fc86509d11fa606f80e70fed059e38781668ddf009400542c18ae647a20bfc1490a862bb475587470e1e0a3c4bc817f0dde455c63882c080ff3d746f940258fd21de45d787e910be44c43e78a97166a1e643f4885f226201fc3bc8b7319360db41878df30f9e2ad4307860d134e1ecc2a18e431486013408c87eb1116223c4488c03004a2f845fb88d71b7e2c240a0813f1e4a052481e81d701b6244441c85010972092410882cb04c609543648f4f1f49217e3f4885b8be638bc2f9840b081a3e7400c47e98f3217cc6888fb68f8b1034861473787062e0236bc465070902a63c28b8d015111061bd821d17463c8201fcaa5006a2b1c54a846714b20dd4363844112922e2c0f4838313462acc6b98d6902aa01f406c85f322ce360408685250a4e00fc5dd924720c63462220c0350f0a2b1a01ad1d514de1c8456482750ef21b5c5208737156600d456287e90e662c243e2844107e643ea01ad1d514de2bdc52c86d714820de401a8ac3043a1c84564827510be422c4908bb516b2465c58447379ab209d236bce4d04ea2cc401486d684eb216c4ed8aa50e6e2b0457b8a59006a2b0c4ea8e6b11062a545208b2306f209d24edc73712822b024ecc75b0a4a149c865801893ab2bdc52c8035158608744a08a95154a39ac52083792266337242fcaf714b200d456186c915291cde39b885ba3aa29ba39bc77913aa2a9454a8af714b2390c520804d006a2b0c3649131043a0de439b885f10b6098c122890290bf44c44ea8aa50e6e1b343bc8e4314822bdc52c8379006a2b0c10e8a95009a1b243908ac90f9e18f44d1896112de3cd42f485e7074221d44988edd10be230c67e8ab31be6237c753810b0e5d1cde3bc8e4314822bdc52c8379006a2b0c10e8a95009a1b243908ac90f9e268c56287d52116245c490891b0e6e2e2c43086070496370c13387b70bfe1dea4eac7210c7a154c8e449d18f1e0e121c4c779071127364b58c148c5f18bc69c4035806a34443388779127a157e77f8d270ce21de45d791051de227341cc825511de34542af8fac8c5f24f44de40358ef22ebc3c18ca10c5e47541b58391006a3f643908ac88c5f2b1c3908779175e44c48ea8ca106d60e4401a8a4114de19c43178cfd156637cc8ed9035048a369c2c5847f111a397c4b78cde8c5f1de45d791d519420dac1c891c9006b29bc1878a410ce229643bc8d7b17262a5431791db206a01341228034939b1de433890350d7e27261048c588c7318e419449c58642357a319c09f013618ca0ddc1bb030126660ef812102a1261609f89778282) (q (ReplayFast.packedGroup 6 0xd456386cb14b245145208c830f9a39e456546218776133c5648061043200d4563803f14de1d5437a8621158630a41ea8a83138e1f34565869f0eb918863108a5906161d72310c4cf1592018401a8ac7007e29bc363821d12323302267c4cf1e162b0a267c4cf043200d4563803f14de1eb437a870b0e2e2b140f38665085a10bc1b5830b14b2160622a86c7043a32e2267cba50a4e1c7c3aa44b5843a2d8a02dc295051e016c00c84b5099e160227cc03524622b1a173c6df0dc219ac26884f9118a12c210cc035158e00fc5378371007e29bc01a8ac704322b2c3908ac90f9a0b9c292840b081b155c54142e785ce1d72205c4051a310866173840d081608622c8c5250eb90b9e17385910c42103434746218b222b2c173803f14de00d4563830b0a4a1d4c52c8019152a327420386cb15922a0c3e6815c8b2345241738621039a2cdc31d85f306160fcc7ee8acb006a2b1c4ae8ac90f9a1eec5c689fc807f00d4563890f007e1f342c84a118cca0ada506c5250a4e00645dd90cf08160c0c80d403f807e16465948aca856f00d456380610f0e252c5ff8ac3195e2f4c4d18ac5009e32fc15b8d06807f243c0308035158e2df401f4387806a27e4563403f807e1ca457f8a830f6e17cc48881e112010bde1858381085504560b783b2807f243c0308035158e0cb431e89a305ee2d5c4a589511292254c5e98bef17ee00fc08a810514820e1c1cb875d0a322a5402a826d14b201340b184a508fe283437a89d920c6074432a8653028204342c891da941b2d5c4a88be112962f4c3d184db032a0f2c1afc2b1055a282a08ac3bb17761e8c2938cfe807f00d4563890f00c20bdc5ab894912a22f8431e82f906120c2c1818a59152a0d7c08a8ab3141a29041c18733007e2b0c859875504aa1c6c7a7876d0b2d283601a8ac70262282c08c8387041e3a6c19083d120410d7e185805706060c2401a8ac7121e018417b8b57129218f4292852700322eec03d81e1179a0e1c0b59066822b0c0c59b856d152a0c2c52c82f9006a2b1c487806105ee2d5c4a98bf712a22f8408a863d20ca2904026892b0496005c1af81411413074432e43678e020e8217bc03505ee2b1a08ac90f006a2b1c2008b3d0e52045417bc2f7061627e452c42f7806a2b1c3ae8daf17762a5408286cb00aa09b452c4115806a2b1c48784010f7606dc59e87291ad22acc0d2806116ae25245818447073e0d9c3b18a83048a282408a8019080a0a5417b4a09806a2b1c0308b5712962f4c5ff8b3d0e5218f44d18ac50f023d3c54a8ac3009e341c8478cbf056f320415b4115921e10043dd85f31ad22acc29290651482018408a4a0783ce2f2a08ac6791ad2045455983670f0238d2502c0d91d3527fe8d481d6921f309c564438795062c0c5c58035158e243c18b879480c30e1c03048ff81f62f7447e473383d216a47868cf31776191402b4387870e27fc1b58035158e1f34565837706ea290452c81e90c8a07e45dd4061870e27fc1b58035158e0ddc1ba8a4114b207a454a8645034e2eec561852703f21b145658a5906160e1c4ff836b006a2b1c3c2875d0e5201821c3c035158e0e1c1ba8a588d1b1b1454a438796ca00d462289ff158e2a541bb8a41070e2b0c16d86c5129625245ff8bd3112e2e2c18588ff009e1bd48188a83062e00d46228ac1158e1e847b48ab316de2b2c399868d140331c43ad48ff82021e8c1dd8fc70e6e1dcc10788ff0ad127fe537803506e22b1a4fec035158e29643c289f98d962a52324c64909ad27d622b831906c107c60f882848aab155441f4937806a1e2456348a7823a0d8c0dc8ef881d315744e180e88c831f343c48949174e17ac3f342598f9a0c3c3c4894916062e2c3ca894b18062f4c46d8ed70bda0d941b18259147e17ac48e86411df109663c4895317ee252c601830f01ca382c09f8259126d100e20184a1114d27c61c680f1029d0c9e19390b893db1e2404949e98f7635724f2c9111e9d232e1c088ca91fb03ec47e499981ea26621e9c3d300f506fe185842b0c8a3d940df891093c319940fd49dda152275a4edc77d1e9d18be33c877d0c5d275618a811301b63a322cec77912061c1469e86791a4e167445d8b44935f03642b5497995ca32a452549758c521c846f78ae488db29643148a648003003c000846c926f17b42f58c031732157419e833b0ab607cc1e388a191420eda136c5250a4e427c5dd8645037e079c21b826c92570dfc6ff490f94822a0c1bb902f07f20c5c468caeb002d232e11b91088eef300c4a584548d3f0c0c3a792428b5b1db43bb4417861e3c9a1c4c0fd0d3e2d3219bc38d15e10b8e1859096830b25245818b8b129602c41248080815b0c2c8a38f6481470cdc6da404391a2061402183891b61010e4958043014614b48ea8a6c8147010c0c28d270b5a24ac05188d1009e105c2a98587161200a48988fdb23aa210c5278a3717ea27b41fc8d128087061469385ad1256028c468804f005244c40568553065a232c47b85d90f3e00d42c38ca116120dac1718043111624168178a44919706142d688d10c7a154c3b28d73121e24da021c3110aa6241446588711742245c43e87e1043a31bc021869a926f154c3b0852d1de62a4c62990e9147d24ae5c98184920b19945238a5f1f862a6a474ca7501ca291a468c18523aa) (ReplayFast.packedGroup 6 0xd456386cd053a2b0c129866507ce0d3c1078cc318610a76118854b069e30bc14e42ab89162a5401a8ac7024e0aac52c805706ea0b341c180f31d390b3601a8ac708fe122c365801d0f1a25445f08bef059a049c2a690a9148238fc22d82d301ae071c2b4904885a7007404a91c8859b00d456386cb024e153485483e7059a0e0c5208e3f05a632f46fd80951586119c55242d3a152083c1a58a0b01ae0be40e29052859b0f9c093854d21521e0400e8035158e30e41a7809501e6083c6098a41141607340e08ed8855742a41c080971586094c33282cc84a700d45638ac900c21e244a58ac30d8a3e220ddc47f006a2b1c3c0848d09161ad435890a9152a06ec1d382ab04a629641c0824f1b522b0c362866505b6252c1668f8915910b368548035158e0f9c61c834f012a083c66a8aa484a72a54122825704aa015c12942ab803a2b0401a8ac70fa22b2c79e8c5884a700d456386cb06ea069400e8ac10f1a252c4a88949124a2f845f78b0304a62904495804d05560be425282d31b3e0b3428c876319fe1b7a129c035158e1b2c1ba878d12a22fbc4a58bff070607740928e2702ae2b0c2cf8aa5084e325c65b41bb803a2b0401a8ac7152a42a43c0824501360b2c12882eb04a60bc43a1903714b2015c1ba86cb0f1a25444a48be117de2c0c4e28a83062e37c41b283f7021a0aac520838301e6053c06b81e303750aae365885d1256013415584a50a361dea3a7c035158e01843c34743803a2b0401a8ac70fa22b2c3bf8f7288870f9c5c74387870e2ffc01a8ac7134619946c78a1708b61174537850108860c6c52088db022202f474d471d958a00745608035158e0c7c3e887b680df1c7403785f31a2101be01a8ac7003a1c845648c4500c21e244a483cf040a0e942958ac503da2b044d1857900de29bc3c48949079e15e42f48953121a2c0c4a58c0317a617f463a811b061e21c48fe8ed70a2a1e5c41d8da480df081401a8ac70a821dcc2958ac523b601bc08083832062296467a8a8324822b0a38ec035158e00742a0872115923114030878912920f3c5c5894b17a608141d2876b0a561dbc5628ac113462b2c76184d31cc617a42bc85750e520d1418f847f14de204c36187a323b607f41dd87368e17018449b46e180c200745608035158e202c55942058dc226f437087430efa1a0401182051a721b8634086cd004600745608035158e2b2c3e886e107e61c2c56480610f1225245c587bb1be63b0c3c0864b0d3e2a0a385c6e107e600d4563801d15822b2c3e8868100461c2c3c4894917161d3c3ad8ab30f02192c54187310e391d6e01a8ac7003a2b043408acb0dc20fcc38587d10f1225245c58b6f0bf62a0c3de82970e522c623a7c7d118360e92385c0350e9e2b1a370cacb006a2b1c3858ac90dc21d3e1bb837506e2290452c8a6f07ce08a439b46e1959600d400e86e115062b1c56087d10e621e244a4871d806a2b1c00e8ac10fa21a045c58b0316de02c455983a5048a1e046d189d30ee91c2e366869f15061b8639888d48d3f0c5c1fc8061006a2b1c00e8ac10fa239243c4860112922e2c58186238f2a1c8a102c143039a081475182928c4320745b444b58d96136426e8162881b013407643db806a2b1c5648beb16ad00fe8469074803b007401f874d07b60ade15b865c87b700741ed8aef15950f6e00e803f096a2b240308035158e1f3420683da896b1d343a7871f0e2e2e940f3842f0cba0bd40e685170031103600e82b783c2244201fca95007e29bc01a8ac706e20adc2068ac9006a2b1c56186c5007e29bc3d68f1107760f5c2938a831db612d452c44cf96223c42206c035158e2b0c362801d0c7a2ca456587cd0e62284456242b7803a00d4563803f14de0adc3658a5906161ce41ad89110ebe2b2c56484970f9a018420642b7856e3c2c56442b7803a1ca401a8ac7007e29bc030873913522b2c0f087cd1cfa2d5c2f9894b000e24045414219861e1e5200ec01d056e2b143848218856f0adc10cc2190c4200740568a59099e2b2401f8a6f006a2b1c4d487550eae188c293830915962a5403d87cd0d960574541816b10522da215bc2190c4200740568a59006a2b1c4fc82b68d1f398c18f84e90f6e16b63dc82d705cd0ade01a8ac7099e2b2410c8621003a30a40f3842f0d3e2b2c3e6875306061b340568a59007e29bc0ae8a830cba2cdc38e8d8b056e1db44779034856f0ec43fe88c100323634834401d8c42133c5648219007e29bc31e8035158e2b0c3468a950dc2252c5ff800715061a3c562804f0cca031415b8c8114b21f34552830b15960f8421785ad0f92490c58f90ad0ca6194400e8ff28d1f00fc53784cf15920864561868d0dc2252c0038a8312a22f8431080610d1e2e443858295051e149429389d9003201ec185816b07661c143b689028e172e446be8ac30eb60be41858a59043a097c33c82450dd6016c1d9876d06521144361468f807e29bc10c84cf15921a3454a86e112962f4c01a8ac70c42001c541868f15961f3479a8bff0c7a268c37a8bcb0f46079c217830b14b208740508e5b04e51a3e3e48c8724851a3601a868d158d18862678ac9007e29bc01a8ac70c42149c54a87ab1506001c4a586e10d8a1a3c56146e180c200d43c58ac68d1f00fc53784cf1592188429387ab1506001c4a58a950432)))) (q (q (ReplayFast.packedGroup 6 0x19e42118bd30dea1bac1668f35158631c40f642cd802629bc3908ac9006a00746228ac700c200fc3c4894b000e2a0c12f8acb0cf21cc437a86eb12922e2c58191c9040a1bb427c805b0d0e1e8456082bb0bd21b344a9890d1806268c1db83a10fca214c16684e90e4613bc60483f31c36074467681cf043a085c086824d0b150b360098a6f0e422b2401a801d188a2b1c030803f0f12252c0038a8304be1cc45658949171625445f08a951eca1b1452c821d05a10aee3908ac9003a179c56042ab9be60a6e3c086b884bf10243e5403f806a00743908ac9188a01840098a6f158e00fc14d8aca807f17cc01a801d0e422b24622801314de00fc5418209800e385a01fc01d0e4208240d285f3006a2b24622801314de2b044d1803f158a1c2c129c94b12922f4c5c583450f6d00fe1298671041207340e380130e1240cc01f87310dd6138c7b290590d59094e10481cd013a17cc01a801d0e422b246228061002629bc5608ac713462b0c155874f129625444a48bff17a6001c5f08b8b1506094c845821d158a19e41668acb0c62179c1688f350bd21edc3c0843d0e5221ec17e825f1ac609141dd8f1f0449094e0098a6f0e422b2401a801d188a0aac3a7894b000e2a0c52c8253232e2b2a129c01314de1c845648035003a3114155874f1296001c541894917162f4c5618209039a069404e85f31582268c3d785e70c623cd42f487b7070a1e04394871d061613844a387ab044908262f9801d04122b2c31b84ef04a62b0c3468035003a1c845648c4500c22b1c0098a6f1582268c3a783db1cfa252c4a482df17a62e2c79a85e70bd20e846e184e884a7007410486370a2e0aec24687811ee1082615d8781006a00743908ac9188a2b1c0098a6f04121d2c166915d14b22a54365815d04a50b3601a801d0e422b24622801314de2b0c129800712961a343a742bb806a00743908ac9188a0184563801314de18c414dc7891296001c129d197150508ee3c08946844b35f419483b3076205d414a8e1a83e71e0433c840b0e8a123435c403f840a19cc3848eb708ea11dc194803f02de39020f6c6a70eb20c2c11d41eb94021baa05bc20501f501061e8832106aa0d441c0823c8027004c562873100821df488282bb1a06386a020c013158a1cc433c80b71592010401a8ac700c21e244a48b8b003a2b2c34f8a8306420f440f68df30dc22d9488c83f32062271458089d700b607ac6ec86eb17b201dc78a81031ac23f5a0f6c013158a02dc5648acb0d3e2a0c1908679003a1e048e4820513ad02de0098443158902a605b8514802707b401a8ac7003a02a4559832d1582268c0098ac300821e144a5894917fe2f4c58183cf184e2b240308cbf1a0e0bac2f391c90bd20eec10787370796476c18b91fd06ca07bc0f94041806a0074622890e8027004c01a8ac7003a02a45598ac113460184622874f1296252458183cf0bce01041c08d4d046e2a0c18b91fd03e60e4c6b984811772480a0f9c5e903760e1418b878f0599010654a8a59006a0074622874f12920f3c5c5894b0d9a01840548ab3158207cc112825305e2010418b82d315962a0c11882390812271420a829a85e300d400e8c450e9e25241e78ac701522b0455985fd00c2179c581894b134647f41668a8305e2290478d91db18ea2c842418f271bea100a178c799003a40c48e442cd8bfa17a40dd879684a700d4563801d1582018462285e701522acc4d187651ae614dc29c878f0a2a094c8188a830bd206ec1c24253806a0074622874f12a62fdc4a48b0312a22fbc0308ab3158229048ed8b21009a3c9c7538e8b09d1089658180a906320924336881106ca236c14182cc83e7296401a801d188a1d3c4a48b03129601840548ab3065a083c1698225049207cc1b288db04a60b368ed8d7320622a0a112c035158e018400e8c4505d61a0c4d182cd044a1e3c42342eb8dfe0ac445742d3806a2b1c186831715060f4479683551482476c50242cd841e00d4563801d1582018462285e70e9e25241e78b031296268c8fe8d9d053b17f445785e905621e5a129c035003a31140548ab30e9e25245c58ac116de2b2c4a5831723fa2964581895117de01844d188db1ae614e412983bb0e6e29048ed8b21009a0d9475382490a2a1c42129c035003a31140308ac7115e1bd491d41bb8dfe0f0c45740a9806a00746138ac9188a07b40dd832d041a2b2c12987810ce2007401a8ac71ee21ca439d873d0d7e02a41e8840b1f09094e00e8ac1006a31143a789491716370c4a58bd30bce2ffc4d18ac3197e341c2f482b1070a0f2c11fc31f15fd08363bf823f1a39004e0098ac883db07b401a8ac7152a015436586c514b22b0c1c0830b19c907b601a8ac7152a1b2c3628a591586069c7c78237071106ee6138ac9006a2b1c00e8ac103da0a744a585e717fe1b343a181bb13460b343c0848b0e7a3d3c8548a9515864774129820d1a0e47242f48381056229641c28213070d0b363c0873d1e9e0aae3468ac2853b1d0c38541ed803a2b0401a8ac703da1f44565877f139107b654a81bb091a386c15581ed14b20e0449c41ed8cfa07b424590a9003a2b0401a8ac7037611fc36689a306ea1b2c3c6894b12a22fbc14e83831482013471f84a508b613543908ac90bd20b3456191dd23de472410d838707090b361188c46853b) (q (ReplayFast.packedGroup 6 0xcc0218e6b147a00a457b8a55009a29ac1bc80311612001c42c87791552410467486c904c6220c1228b2312060974555407f804a1c84019804314d644c45538ca100622c241c78200804b00c4584877919fa01fc72180250c521c8489880330f9e25046508c9b156a290c1b58d51111640ba012c0130ef2390c67e82ab00622c243908941006600941b6862f033a004c0188b09000e23ac1c380d114850e1e2e9801286db1c8401989410ef201fc7218cfd00622c248988c9b0f9e001c52188eb01a101fe3bc8baf00622c244a0807f002618a4005407f99fa25043908033004a0aac2ce850300622c242dc807f033b29b43fd8a37108632aa03fc5b90e4200cc155859d009e32841b58503128233f40188b09000e21b447589611236220403f8b5910b608740ce42ab8dde1de47218cfd19420dac0188bf5175e19c481a824505560db41c387791c8633f4650836b00622ebc3389035048a2c243c180b123be08141f9855e870f00c4584888b000e1fb21b6ca6d00ba1fec51b89fb18e90aae3bc8baf19fa19c481a824519420dac3778031161218a4390913100660fe4058802511162234003896f19361eea014c02905562a42014c02919fa2a4a100c7cf143d00a60188b090ef2080454b80290fda390c60285a722621e4c51d8bf514d20fe41b5800719ed08063bc8e4315ee294c51d811906e60804009899d11d61c84019803116121de40038b7314d108060188b090c521c8489880330f9e08021a7c00711d50d2e3148012867f1744407432b9fe221247cc43278ee222e2178c00711150bae68382130d250b4e1b6830f0b162bac20b82b984921ffa147c96f0c0e237a069c1ff0571032642f8284806300c406991d515ee03242a1832a81a7004c39080330062032433882d323aa2bdc3bc8e43194233f41b59035048a034c0a4c5d314e1034e2e98a43156a046461180d080bf04640a1403180be004c16980c9029224442a1903d15ee00c43ae910f0a0e46ea018c0c9194205242a18af70606106c21080d3006240148fc407f8e4200cc5678a7114b62b3484586c9152d017e2dc82d30e4200cc4f191d50ba629c4187805f1ba619940648d2719fa01fc8f3828f02850b4e4a080c8833b28d46878a5681a300946828ab480ff17cc03f40c98556161c39091c91726475454885871ae60d7452a805f155629ac4448aa90cca1b248ff804f0fd9017e3f6804300be0d74068805f0b0e19e43bc873103b61ae406486ba81a31c8402f8587239103263828cf90de501863828d550769017e3988cfd00c20b4c1d7832906421dc43bc805f11aa032414a86b3128218c469385ab01a20bac2b08c93033a073c00c84bf091218e2175c05f11aa03ec2b4805f11aa01843bc82d30ee20ca414a8449175e095447042d38ef2017c46a867923950a3e2d381191001050e29a90eb0af1032614a828f02922bb400c850f1d2e20941d78d2a80c3017c46a877900c2050c62a80c90771050e030805f11aa03ec3b8832106521bcc22585630b56324c6488cc680c3017c46a80fb0ef215a4876911a80bf1de417583ab00c2315407d805f01920eb42058735223615a2030c7310ef23aac2a084090a863884898803305d6424c1d591b30816065c030852b0d0231541d6815b07e62d240a184a90a0a0b4c6f985c311f22364446896d22321f3c64d8e43175e290c55a830f13be2c82175c77905d63aac14b82f11faa102a178c2eb1bba0f545e542eb85d6102c3bc8c550cfe12fc1d488f085d703ec3bc86790c950b4e2d38658859b1a0419340a38146268215dc82d00f50aae02187ec84bf03ac19f422596122a2a102d13115cd07b625784ab0fed05563408a26817702ec44940b797e20c5c040800d0aed01be3b0868b02a9018603780fa807f0044420403589b611aa00ec3150a15004e01f80131a222b2a009c7211592004c5378035003a311456380610f1225245818b8b0432007456080350e422b246228ac700c21e244a58bd3002629bc05b85e913462b142f38ed3074225245c58dc30257094c2ff84e8816f004c5378721159200d400e8c45158e018401f87891296001c5418953121a25245c58bd31582268c366825f159617a439882bb03da1e8c1dd83c7087a0e8449a82051796022405b8b45052a0aac27485950e4613bc604813107e6089400c81d102d6073c11d812a855700fc0098a6f0e422b2401a801d188a2b1c03087891296001c541825f159625245818b8b043102de01a8ac7003a2b043908ac9188a018401f878912922e2c366801314de252c0038a8304be2b2c15d89a317a617a40f687a3078e10f449a8089040a1c34398867919f202dc155810a8113180404487b6816f0814374803f002629bc3908ac9006a00746228ac700c21e244a580071506097c38689a305762b045e985e9159607b43d183c70742472405b86cd12a624344a48b8b09d2165439184ef02620fcc70e8ecd209908164d182bb003a2b0401a8721159231145638061007e1e244a58bd3002629bc0038a8304be17a456581ed0f460f1c1d083bb2392081439886790d9a254c486894916062e2c34386eb0dda016c27c830f0f2a13a439184ef18120fcc70d822503a20ecc0e784510eda04348e686c283db007439091c9040a004c5378ac9006a311456380610f12252c0038a830e62) (ReplayFast.packedGroup 6 0x25343278655085e10cc240840b05ea0dac1028225003240bc0e2889108a6161a0ffc7c701f21bd40ff83b88a0f079c32d43b988ea2da44d481e10136196c3308dcf0ff21d441858e7305571b0435e41ff81f21f1c37a81ff05550ba63cd8afe855711dc2a18565189a2da20ffc6f503fe09a636d820483ff11dc90f83ad17760e1c3d58225000e25b444581ff0be618141d385411c620e1c1cf836f1dea0de20ffc79b1aed03e63e5836d0ce203e4102877d0dea07fc5b486310e723dc413485071cd909a603a875904d248aa0ffc7cb06da03e410286f51e8219c43be8b690c621ce41188d5504aa1d2417481fe81f303e41c482ab07720e1a2afc7811ecd0ee61f386f50bc62d741d642ab81f20aac2af822480e30ca400c904b00e20ee235fc9590a92192a2afc38907ce1bd42f18d9507590aae3d786f502660aac50f430183c627c208ac32902290aae3e5836d0dea19c47b28edb0e7639b2145c30b05562e2213fc7810ce21afc2458045024e0154115827083ff39b43ac41758f4a0eb20b5c6710e7a094418086bd0eb216ac35241338f4a110a07cc7cb06da1bd439080f9044a105c1d683e714261fec0b5813306160e1c003896d02ea2dbc1d341758ce22f9c73687590e522bfa0b5cb69044a1ebc0b58231084105ae3fd8a130ce2089420b83ad0f5e0f9c0b583a70a0a157c2108d89223e37b42cb836b1d3e0de20b5c6710f0203ec3fd8f672336108207cc721075a1f2c1b6828b07ce1bd43388a1316d21eac3fd80f90f022f9c2058e6d02ea2da411781ff209601ec0b583b482eb09fc04d817501a60ed213fc9110ea903e63fd832914261eac33883af07b60e9c3fe8d4d057e0c2c7be82d7070e359c0b780f9051e0ecc06b888d07e6101c086827f23f11ff650987fb0f562da43fe8407080a244436091ed23f11ff63fd832916d236dc3fd83290ce227341d9816f1b110b5e33b8d5a81930b5c06447fb8cea11d435247e98ce2449a21ac5411d010ee60bd83b887bb15248d6428b8fd21f2c1b681b1061e0e1c1e8831b06320c341f383af07b61bd41ee83ad0ff6150c2f488130a0210d414583b30026171c287840a851705cc0bd86770462377c145904e8ff70c3c1c381b10dea0f741d687ed8ba60f9a3f4c38907ce0c3c1c381b10dea0f742f183ac8fcb12a42ce47e3a00642c406947d98136034c68b47cf8c4e189400c47cb8d061f1e39084aa82fb16740be80128f7b19f47f647498e923dc42898d0a8e871d0c52547ad823614520a4cb290696052471b47a7a2da451428b4793871a10cc0d081528f1b10dc4f243278ce20c9a3c1c6c522fd1d9629687d8833b1d840ce406380c61d92227c317089d0976366825c80070c4c001455b8ec6156a370c52f23b100ce0aa803282c719ec0b146b18eda46aa346c7710dc118ee3c086b08b971e0434645b98b7218ea00fc5b9003d13262dc84c8898b16e426244cb8b72132a0c0c5b90301004e2e580128b8f171c009417782ee004a0bdc17b002505c60b88012897b12f4009416d82da004a0b9c173002505e60bc8012896f12dc00946278c4e004a30cc6190025185630a80128c27184c00944c18982004a312c625002512ce25980128987130c00944bb8976004a2a7c54f002515262a480128a87150c009419d8ec606723b2c4db0fc5113e3b287c684bb1a0c12e44118f9a1042001c003089d1de6338903484330dc410c41bf870206fa22fcec108bd1dbe04f8d488eb71e64897423da15208f23a7c5b923911d2e2848d0881bb14cc06e4743a4320eb23a0d21507591cde22491c28e6b40fc1d64733a2ca0eb238ec4431fcd1c463c090c68e170dfc620456780561fa20b1c76f0acd045e3658162800b001408b46f38d962efa032c02d00c91bbe01787a68dc319c48c34221805a088236bc78507591ad61c18732857f150415f46b38ce2480a358c67b1e3d0996190826480371dac00d469f8ed640da346c6791b4519661c08f5683cb16a40f245458a8a399a31cc6791dcd18de33c89128c631ce44ed462997ca0f6a2fecf5f0409066631781988beb45cc1b645cda1b608922e4d0dd074d171683f83aa8b873fbc1b645b7a0fa0e222dad06f044916ce7e582048b6339641d645af9bc208122d5c4491f35169e6fb83f68b3b171400945878b92004a2bbc5cd0025032e06580d6853719e414d423d80f603dc7e98fdf0479157e8548209070d009601289748a9700944bc451b804a27b20a5c0250295145e012880c8a0b00942fa4341804a0d02281c02512f906c601281b089f300948244027804a009a154c025055113560128eac897f009448a4199804a0662049c025012512be012917c895700948b04481804a434a036c02500d9112e0128d80888700947db4421804a3ffa20bc0251f6110560128c68880700942d743f7804a29821f3c02515a10f6e01289b2875f009456f4395804a0e521d6c02515c90eae0128a9c875300942da43a7804a2aea1c8c0250b650e3e01285b6871300945564387804a29da1bcc02514910db60128ad8855709c41c680548403052453c41a991761ae2065c0cb0ee9067633386690f2d0346003894a80ff142c43b405b81b2068a021c3290dad00ce376805b0dd500c645481a900531d0400c4025a3aa00a40128ca11a4e0e442d88d5900fd00a637780250e42))) (q (q (ReplayFast.packedGroup 6 0x11fc2478a6d014646e40be8152844707140e68222835f0dac28b873f018645b41b88149035e29ec38c8a790f9a097c2db814b0586006413585b706e21e9c6a2426b9ed619c438d8c290e320c2c394840b039207345fa8a67060a425420187811ea208ec7a7803904d60c02182c3f314f21ca40a486f507761e8c412896112b6168c44a8a6d073614b440842c3818645b428b873f06e205240d78a7b06d61c6453c87cd04be0c2c394825122ba1af43b5878108fe3bbc53684030f4e0fcc62880a30c9e167212fcc2903c61c6453c871b0616052453d86f504be0afc07f8a710586167c536887712da2f4c2e987a3077615a4216884b1f9205b40d542c398520afc77e41af8e1206bc2db80c306e245b439f851706d630a40f1830514e21e9c2d482c3025d0c1638c8a79185203fc2e982bf0ad21a8c4a684751712093c0b88012835f030c1b8851722da0dac0d780c306e2052453d836b22da0fcc1fc8a6704fb30a40f183d5085906be0a48a7b0dea0c2c38c8a790f9a2cf44b685e317a629c43d183bb2129030e39f86830a2e0dac1c3830f06de0de418285b306161c64614871b0e120eb40f1885f0296030c20b82e3033606bc2f98ef50b6e088e2ec885b0b8d06be38c83ad060a16cc1b585170d061cfc1c3830f06de30a438d870906160de40f1885f0296030c20b82e3077601242058225000e25b4445819b03060f6c12b87bf0e521cac39686710446097c2db85d910b606bc8398899115a38a4336827d0d761af43c08eef002509f60248245086e0da40d281cd004e200408d83a6835f1cb413e82830db206bc62d425f857e019a0d7c5d90bd60e14418884f035e09341b442238ce20c142d9871906d6145c341873f070e0c3c1b78c290e361c241d6830b06f2078c42f814b0186105c29582a900ce196c3c985b70b1a14b41d340c383060de41ed86f504ae224c2058225000e0f044368f2f12ce25b48a18961036609f414182810f722fc444084b909d21b6440d8847115a088c31f80c304bd224e0f18bd6911305b42e344818a92171a182c7190e7e120428b836b06161c6c8bc42c7860a0b1c84b412f8b5203fc7718e6902a604bc07d485b9ed6153a39fc6f50a2e0c2c38c8c290e361cfc42d8889070e0f9c1b78f1906f1222628b830b22da0dc478c8a7090b716cc28b830b0c7a105c42d916d06e229e441481e30b66027c04e836b14da21dc4b68bd30f46178c1dd85b7109610a420985d302e521de60d8b6f07e6299c3d5842890b718f420b836b070e0eb41b7837903c6174c42f882910b5217e1f983f908521eac112485b8c7a14148a183bb0782178c112838902e6212a39fc34b02921cfc1b8875d075a14943f6402986163d9443f802890a724447b24849803224440b58755142614a2416c4c10dd520a63388be6904b0c2c8bc8337221e0f547ee48118db222b2407c54f101b130438bc6150b39133e2d1854687d72e941f583d70e2e149c7ee8f051e96133a405c09b013e0bd459c86bd0f02123a400c5a30cb51f2e0ee89108f8f0c2c76d871f8e3e1c5c5d283368f5f05cc00947738a6a394c0858e63090a2fa445b437b865a0dec2d343b388160eca369c17b0b8d14463fd816883ff1b2471f41ef804619ec245854d08b106262928511218a3a2207cc0f90dea07fc0c486d303de1ebc1e881e907061d44205842c83df1b4c07c818903fe1bd40f783f30ee61ebe4d487a582f218640f085c70a9212fa3b9c1e90ea21dcc00c86190dfa197429387aa8ee707a418190a70a4e3fea3a8c5250c2a197237ec1790c320ecc3b985c6873b0e5421641ef8dea03e40c487c70da63c2c1d687af070e0c3c1a58205073a0ebc0ff838907b61e9437e879d07921ee466d881312de22347148363021a1d441bc8e0b022207bc280475183d226a40bc86190ea11ebe1c3851706de0c2c1bc887f0816451237ec30f1e160eb437e86ff0696081437a87a501220cec1bc81e904d21ebc29682a9074e184c32d47af861e22b44b7879b0f7109a633582688f4b0d2c102887d17162c0c3df83630be604344d4817903c21d4620381ce8da70624369895d07591d2683180188db707844d446d383fe1b3e2ec83888cab0ffc25c439d81f20ebc1ed86f50e5226a43ab8755034a0c24293831f00f6060c40942e98616078460f8b24831303e437a86db19920eb40ff83890bb2081466483ad0362089407c83af0dea0e744d481890d9e1b4c1fc82e912da225c3d0839a831306941ed8767115a226c4b7865507f20e8c1cd81890f3a08fc4094655915a25bc36882e8895705b42c3439d81f207fc1c4852d074e081466483ad09561e0429683a70c2614ac2e3852d074e184c295839d00ee079c32d859d0b460ee482e439d844a0fe41ce8ba9070e1c442cc44518b3211442c7445386de0de2228c5a3021a0de41b783628773114475c439d844a056c5d48c010b2622642d1888112860de2134c66d0acd057e44c896f073a0e6c0b0815f0da20a041c287bf0c1212e20ffc6f50f8e38043e380f9075e1bd423b921f075a1bfc37e81ff0b3616a41d3837907721eac5dd8225070e001c1b7888b205e09a21dcc3ab0b520de42cd83a70ac211dc1ed83b906160c241fb807b06e601340c181e703460e8441d82690306046431e89a9034a05b40eb8e0e8773046443f87570ebe) (ReplayFast.packedGroup 6 0x130c33f86ea84fb0c2c3c083011a7a13844838ce682eb017400681af0a2e0c041f381751b2a0eb4182833312221cf42e98125080e1f3c13e433386d6145c0d7800d02ea0c14180878106161d6411d825f08160ccc6ea83378cfa348212fc48d04bd0cce18588490816412c00c84291b8e09445c4430583ba214a0bac517035e00347b287cb00ba0dac28b81af001a0c0418590ff08663e4c3cc8174860307a47b289110c3e2002163c007192905f611084bb1a66004c2ce81c702f90b16260840a8367168c0aa86870a9a06ca161c5a303650a4e2d18b370a9a133c3c0880484fb05e40e741698d0e19e40aa86eb0982130c25d840b003202163d5804280bb05a41b8805d14ce02141dd8517001a06bc1b5830b04fa102c69689110032212412882ff128a2e2213ec00d0a2e1cec7b2425f8a123d42110c6790e8a20b2101c5f30b3905a604283bb0a2e06bc1b5888680bb01742db808506e2080c53c8517077606bc1b5830b212a351202ec51706e2052453d83f9072e02141dd800d035e0dac0b485c3010a0eec1b581af0a2e0c2c84a8371029229ec1018a790f9a171415f86c51f4e17cc02e859f04d505a61859095142619c43fd8f7d05ae078c2148fdd02d22122101c517035e02141dd836b0aa106ce59b91b0810b021439481638a2e00347b24085810a00340d7851702c606cc31585a90ff60b5c07d80f50ac906ce0b180850a2e0dc400681af0e4208042a1862b0ff60b5c07a8569121611dc3f4867100f61a9c0f181710b8e004c425863316261eac40e8a2482c70dc40a48a7b02c61f3471b41638366058c4a48b8b06e2052453d87b907e61e9a0d9c16312922e2c1b8814914f6003453887d115fe299c0d98d9514f106ce1b8816312922e2c0a48a7b14e21f4457f8a6712a624344a58bd3010a263c00681af02621e643d18b3d11be1edc6e184df040217a41ff83a50be617fc25c859510261c0c2e3814b0b8605e43a386730065058e3908371029229ec1628a7881872e2c9048d6909d102162db851706e206bc1b5830b010a425453885510bc629e2042c371029229ec0428a71018629e45d283d714ce0fe428b8371029229ec3e8800d035e1f1c7b284e70e5217143dc896f17e60b6c70085c2818716dc1b88d45010b16dc1b8898f0a2e052453d800d035e1e9c0f483f307d629e43e680850f46176426f85ed0ea2102c5fa8a671f26030c3c28fa71296252444b8b8b1ada0e6c7548b3d17e206cc16c87e68187171400685170d8a3d942e189110ce238047be816d0c32138c2c3408592b62e2c8918b3c801b06bc28b836b0dea030c2e1830b04be02142e283710d8a052453d8a790f9a003453889eb21290036042851706e2052453d81af04be29e43e6898f0186170c2e286c50dea095c16d894b1292174c5ff8bd317161e8c2f385e30bd216dc2a1814d08b611740b18bcb0296341c158822107960edc006839316de20620b1c0ff0ad1053634a869d0cd20ac411040858a2e06bc12f83ad04060f9c13e820307ce145c0d7825f075a02142f185b6810b145c0d7825f0406110c2d9814d07ce0eb41c3836b01860c2c37a80850e1a2f2c0f180ff10be058c8a183bb078208942e980f082c717cc2fb8ec30b3a3b3c2b540858a2e06bc12f8203088616cc0a683e702c60eb41b580c306160e1c1ed85c30dea04c40a584d50526021448b891f1646246c5c5890d12c6181c79a85e70bd21ee4137c3ff08021652042c69b041e09bc091824f04a2122c75d80f501090a4e1f383ab061e0f6c1b583a70a0a0a3c456891b117e14dc29c869b041e0ccc10b82772286145402583ff08022fb4274414d84060f9c28b81af04be0eb418586f506d60534317870d179616cc22181e3066e066c42f83bb2286174c2f984810a09053628b81af04be0dac061830b052601248bc814d00f23de2149c0c309aa052c10183e702c6145c0d7825f075a0e1c1ed85c30dea0fcc14985e30712167c1d385050ba60d2c2d9828f2286246c199869a8527009422142038a2e06bc12f83ad06d60c2c0f49145212a0b1c09785b704060fc420585d90ea1080e0d7836b0a2e030c1c381630616097c8a29095058e04bc2db820303d20eb41d583ef07aa066c3988225000e22f4149865d0a323de4025849f0cf211fc35c876b0bb2171a149c64f0eb9080e1859095228a07a4786865b0cc21eac0e685251652104c21b826f1b8e080c011880a825f07a42d48f0d1dea01ec0e6812e82c7145c0d780c308b612bc0b181e90b520b1c7868b4700f5058e28b81af04be0eb41f3816304fb174c1a5426b8f02048c02285928447120c2be41638b66145c0d7822307ce097c1d683ab0dea058c1dd87a312c2256c4b283e91716243413583a70a0a306c1f98359009215f40e8849084d706bc06184af08b610d20b1c36b0a2e06bc061830b095e088c22d8433085607440ee83f304d6167c3c0816317ce2ce2135c3e7074e141460d891112e61d744868dcc84bf0c2c38f42238616009438f8442835f45b4229838682fb0064149863681e305cc6ee81a30a9e03c4261801281871c2428b80c306e2052453d916d0e7e1bd41b5830b0e3230a453c81e30f9a097c2db81af02fa10a43d3827d07760684533815307f2450c02e8045024505f60f1814914f60fcc20582230f1a06ac3b587811682)) (q (ReplayFast.packedGroup 6 0x1bdc2c087cd0fc329544e3835d14fd13de00687e111362b745718e3d149a199427b489b809e00343e688af0c520f1c1e485eb070a226c12cca45156e14b408c82589137156c523918b147d156e3c4894b18062e640728d2f0c5a15742ad889a8fc31c8456d90ab14963f9427bc30f0eed0a9e390800d14f2263c539884314ea29ec5358a3714da1bc402787cd023217ac2f688af0f12379448e894b062e0c6c18c8bff124a0f2c64082a709ee1b8a2d3c72121e61f3413085ed0b4e1e144a98bf7130e25241e78b8b12a22f844a58bd31732214c3f08f350bd623dc10e83851cc62e9c16884b883731c845748add14ca06e4571489b8eee17b418983150ddd00063658000912728e45408869823226b205dc311129625246018b031a820cf41df80bb01d6206c36a8e328c6f19943c5894b17fe300c91286371c6521865948adc8eef039434845e1881600640f0842c821f08743328bff1806171434c8d41067a11941df8869216d01963bb886080030c44072852f0f16176c2eb894b12a62e646018e8517ee1574727833d0bc2019441d8ee10002043c0eb872490ff044434448778d920eaa416c82d15b9214e779821d1b2d213e3e885ff0e5639f2423c84714f5212621e804d10f63b72423ca670fa2002a418c88b01611d9e1b68389095e3ce233ec3a706f20464187838901ca14b446d87671a2619f44758bb5036a0fe427e8d2f06760a9c06441438c0a050a416cacd150e1f4491c48098ece33445da8808904b102c217481d91ba239c5818bb5016220267058245101120663c5894b0bb6175c6018e0b01220ac4450481190de3344405cb23048a1a6c404c20f051520160b9904c8fef0e0c0f180fd02b11fa623a81708fcf189c6a747c784921fda3e2ca3d06fa29aa339c7810ce515c62a487cf05510ae62b885370a720ae23dec5411cee360a154c2a90f4f171c0bc80188f332b5c54d88e913051e4e80b8fd08e8b0f3c5c58d771fa100b62b689491716392457f83f90be600b239fc7750657122c195473d8a72145238fc5bb0d29169e83885a686e30dc430283f9061e252c4a48897072647f45c58b03079e176c2eb87bf24221b4c3cb872b077a1f7238cca37149e279c5344081873e04440404717832a17c2378ca6b0a5a29b218ec31d12951b9e29788088da7046c4d6407d94d629b4302807c8d4f392451985f30aab3bbc2ce4113809a1c2c09f81d70226155233fc535193d19f67dd86de8ceb159c19e806f8d0a01ba339c6790d621ae435d8775091a1c147c6464f99de1a5a0b5c2b302d62072198c2450f023d3a017cbff005e28ac5cc8665244a18b446d83150dde15741988fa08b8b199437d821b0d2d00be65385c4805b252c4a48b8b16060e7c05b810d026213e2015c02f005600b47b7898e8c5318a44c74637994e28ac40a862d070918ae10e852f0cca1e2c64f894b06260c545ff8a2b0d32176c37745c594560e122e1caab0cca2aa22e0c1790c32171a263c4c70b0d163e2a486130b1d0c765ff8b9911b642845aa40a9879e14b47648e070f060c7405445b78a5a01f22d9c61900311636307811d1df115f684c81071e8514362a786d2803b0c4c00e44c58a1a131221fc0d90881003e007843f0d5515e627f861a8aa3064419c4517959a1b1454b450f8f023fc42c9848b0f7a42f2014c02902f21d1a25ec173082a15a42b180ff075112a62b48ecf002512462a18ed10b39120e08d87dc8343150c0d0819b082a15a2240cadd151e2a8455f8ae3062e1b1429a84778cca31fa229ca3f13422932226c781121110a64c0869c882b004c58985c687d71b1455043d7897a1c5a1b7c3a90a0615942268e5c86d315047b0435b8d8a3e9a111c60d04450d663e6878b14f20df45254333840a29345508add14f62b8c6e886c506fa2e1c6c7432383d216a478641b9843a47ba0dac1b903690c162fb8e7c855313042ce41978a4a376c5a481970a1e197203bc0231bb62d2403b84c4838f19d489d832300ee1b9c26441af8b9e2b4a0bac6e30dbe1cac2584163a152267c04a414b89761bc2047c17f06a203ec04790a88267004c2ce81c71a61017644b8e850bba14f42e083b70a160a0c1d1404980662c02014c1730602376c0bd400d82c61cc40b18729001a01740ba82a90a0a00a41a585b30a2e0c2c0d7814b01f22444099896d124a1b7425481dd0092073413ec1c50b0d04ce3df83f3218500360b1800d055200a41a5813300ba0eac3b081750a0a0f9c2d983a7070e0f6c0d785170e521edc4b7896d07d22f4c2bc8ec902361cc40a5827d0cda3b4c2f385e90fed0aa628b800d1eca01741b58517035e221c0f48029069645141f583ad070e07e43d58225000e25b47ee83f3001a16cc39482f50f7e00642f981c50cb63bd42c382a90952138c1828663082a1a941b643058e5201741c3830f115a249c398814b01f21b720fccf930ea2102a014c51700ba06bc1b58029075a0c140f48887228a2e940fc83ea860b01740ba85050a2e06bc0068029075a09f41d38535070e0c3c7b28d950e521ce41128c370b6509f61d68e210616135470087c710fe0d6c7e2402980ba00a41128517035e0c2c3f691451e32102a014c05d02ea0e9c28b81af001a0e1c01485b30c0a001c4b683f922461efa014c30b0f8a00a20bac517001a06bc13e81748603) (ReplayFast.packedGroup 6 0x252c074800705ce01bc006805b00c601940f882610f16252c074800712a22fbc2d187810bb2184c2a4858f0a1e11fc53e8cb70a324192074c72118062ffc56d8a9f23ae489407441f18f021cc431c8337052503a63908a631fea205c5e88b55136a3cec26f82b50acd018e037800d00c603a456e8ab70f9a17ac8c1858d0f12252c4a48bd318062e2c58192090bda3b5c10c893281d3018c037800d00ca03a43e681990bfa29943c5821d12961e6c3cf891881d3018c037800d00ca1cc402d86290f12252c4a48bd316060f3c79a85ed01d22afc2f5830f2306229c0ce40e981d20b8c7b283bb12f503a63c4894b17a617b479a894916062e2c5ff826110a648942f5821901ce295c549821d160a26d42b340e78f1225241e78b8b1cc61902031c72100de003402d813115b63f941878a9f23ae1b1410a894b12a22ffc5cc8c031e66236c5f7855d0cce039c06f80630ace087c79d82b50d3901be3908a7914f61f34539805b00de252c4a485d9160603a43c085a30c261524199850f021a00341cf8a6681d31c841e78b031716263c0988a7914f61f345e98bff14da1bc42f68e630bd607c412b800d14d21b1423380e90e0605343d141f1949e003439086c714f217ac53d8b8b079e1f345368e630bda2c0c4c7813117fe29a423380e90e06086c34e40e997320edc0ce881f131203a2032c065001a016c0f885a3063a013c1be8add0f9a271c173ca870bb20b9a1bec05b00ca00340f8831d0b461e041538123824601142ec8332863b1c842d1878115c22b6c855831d02462a7c02291c70667184c2a48592863b1c8456d89b70b4616c453186370c562a34173c6130a92143a0f8c1f1009e019417389ab15ae2b7455b87cd0a5a17ac3c488af129625241e383c9124a17645c583cf24120e84347838485cf07c4027806500b60a9c17387cd061645145718e3d21de3c641f9840b0cca0c3c4088a8e85cf013c45783bb05c50a9e02782610f16252c5ff841f127e411a0f8c72100ca42ac7f2800d0e422b6c8eb8a9f00fb1b1418e821480cb29ec3908a790f9a0194037c00d0f1101964a58bff00c9016e390805b069601bc36783ac80df1c8402d80a5029201bc5548aaf0f8a29fc003894b0f161b14548406f869614bc052862f029217643908adb2156292c546837d01ca0c44348405b8e42016c3c0806f075a0db41c3838906f20814072807d0cf21cc41d5800d12be0fdc19b8f65120608ec2a686f5048a192c0498225054e20c203ec72100de08141c4838706f203941d680f9061e003426a836d00b61e041d584af12be0fdc77b81f10a5614bc30982a711160b9c03e822485cf250c058880b11050a9e601879f012107c6390806f06f20e241b680f9070e016c1d683ab12be0fdc072800d0f02176404986130a9201f6185859d0b8e1e9461d8971209605ea037c721001a01f4037899b15522ac451e8aaf0f9a0c3c54887890d8a252c5ff8bd31806001c79a8dbf14fe0d7452a9041014246d437989b50f8d07be3908aaf009e2aa42e18a170fc101be390807d00b607c4398806f15b62b7452291510f9a28bc1e08a8703e6176446a86130a921674261850c80df016c0f887310cf201f40068781054e01bc51d82151296001c2ec8a390a9205a4325847d098607ba037c6790f0201bc3e6819914ca257c550406f81ca0034314878912962f4c60185d91e6a17b469785490eea0c3466e806f0eee18b42f58384854f1c84398878114962a7c072895f042a298c4a58639066e2e6469e823b166e15343708ebb02ee171a0f8c72100fa003415389ab15b62b5c56e8a45009e1f343c489c7115e17644a58949078e0f24601892517162c0c2f58e0b2462086421e8385063e21ac3db81f105cd0a9e03e8721054e43bc19942a7801a0a9c02787cd0c521e24457894b078e0f245ff8b990bd60e142ad879914761b1401742a78e4218f44db8ae12156292c18787770a5e2a7c362821512962ffc6018ca714561c5c048407d8e42003402d87810c7a29e45398a7b14d61f343c4894b12a225245ff8bef1606019433c87310bd601f419b823b12061534122864b0162299a03eca6908ce1b1451b898f0ada293c38c8117173e11fc27888cd119e361445a8245090e2174298821b13860e82032ca690e4229cc53c804f1086320202dc721001a016c1d6836d070e0e241bc8205074e0194398807d07ee0c2c7b2875d179612bc29281e704b22394112425987aa209203ec95f075501961878389074e14b41bc836d01f20ebc26a867d11b6344c3da8ca280b71c8400682a70e6201f40328aa9156228f45578aa30f9a04641878789129625240038b03079e29fc3f589ad06ba05a41f9839514aa1c345e58d7f08821eac0f3805a80cb1c8403e800d00ca26ac56d825915b9019603e82a7001a13dc526819900ca299227bc07d054e003427b87cd0c521e244a5894917a62c0c1e785ed1e6a226c07285a691371f3451f85eb0b1a06748c145a78f9a00343c4894b17a63cd42f68949079e2c0c5c58b9917fe18a439885a71eca1bd44c18a930bd6460c918819c89ef003439091d7153e2f8c4bf821480fb1c84153800d14f2263c5398a7b14d628dc53686f10f9a04643c4858d1df2252403e85f3160640bc533873102d2281c25f42a78e42003415384f715522aac2e18ab1155e))))) (q (q (q (ReplayFast.packedGroup 6 0x19a4333894b08b6110448c82a70e4203642d8878712922e2c4a5889704860802153c72108ca2a7a121c7210b621e1c4a88be114c6000c15083bd12ae090c5468245059a03ec2b442018e4206444db843d070a21ac4518501079a02e41fc83a30f720b64143410f8dea03b400182610f0e252c4a48bff18062e2c581802b021e013c37b87030e02001c2ef82190cf20e841008a510e6248c4343815500661c8c274825507e613bc00c82a7056b174c52d42a794a600bc52b863b166e078409381ce840308743d08d62821f1c843c3894b17fe300c0158ff5061e043c210818589be0b52087c7210f0e252c6018c2b1ac6064415a894917162c0c918821914c625445f086f501ea2a7c37c84dd09b200bc5708723022e2af43988ff914961e0409a81b281eb1c846018bff0aa61c1c21e83b70cca21ec76e8a9f136a013400e82d5021e21c2076c0ed14f6080412b8a730616061439080030a8629cc4c78a790f0e252c4a48bff17a62e2c58180f50f4606541538a710bce370c16f82a105623b54683869714ce29d43b1873109c21e540b4807b0e4605cc3d783f306fb1ba482642a78e4229e43c3894b17a61e8c1dd894916062e2c5ff8a73131e000c2a9863d0246198c3b188430cca111c3ca873109c21c8c4e7807b07e63682100c0ed04ae29ec539830b054e0614390898f14f21e1c4a582010bba177c5ff8bd30f460b7c15082b11daa341c5338a750e620dee270875d00f60c7629282e783ce096216fc78712922c0c5c5894b17fe0e841e58851062e0fe4058879513ea0932153c72101da29e40f8c6f512d2013a0c2c6c514d103b6390800301da150c5398a4f1e4225245c5895117c2252c5e98bff0d8e29ec4c78a7901ea1e8c1dd8195030a10845388a670bce370c1e582b10b8a0b4453a87230e620fcc0b48bcb02e61ebc37483b4830b1c8453c8a731e42252c5e987a307761b1c4a48b0317162ffc4c780030aa618f409187631086199422387950e621c8c1f983f914ce05a46be86fd1796203c00c81e720c503d63908b03171629cc53c86f5009e1bdc398816914ce2fd4077c3f9088e188a076c72114e6293c790895117c2252c5e98bff12921b1c53d898f14f2000c2a980ef0f46174c10085dd0bbe29a40768a6d0b36061415082b11daa17144ab82ad04861a745338a75048a282c166845b0e6218ec51b80f50ad506160c283ca81df1c845398a4f1e421b1c53d8a790006013c37b87030e0203ba0c2c0e9030903be39087310dea2524527898f14f2154c3d082010ba6177c1db8a69103e00bc5368781026a03a451b80ef030a06cc59540e9809a03a20f7cb8b005e0c7c7294123832a1a5c84782b10b4903b65c5802f134217141fc83ca81d3254c5fb894917160e841db883b103e48cc076402f879e2e2c29a89a11ca6398c01b82df0c35000e390802f075a0e2400180638bc60f9a017c721000600bc5538a6b15522abc54887d305b6252c0038a7f00c61c840178a6b155e2aa40018aa70fa62a440f786cd0c5e2ac43908aaf0fa629ac16d894b17a63cd42f4899b0bce0e844988875000e29fc4a9890d12922e2c4a88be10d8a0d7452a904100973b74168804d01121652017c00d0e42000c0178fa315b500be00181f1005e0d2c317852f00960a9c03ec77d0e720c2c887875d0a121f0a025c721153e475c855807c805f1c84001844303e200bc02585e30a2d012e3c4894b18062f4c79a80e917fe00ac02540e98ec6048a017c7210006110c3c489491716252c0f88ae9153e2b4c36285cf01d2370c0fc8549005a2a343908781136e1e244a585e5005e2b8431c857083f31c845698ae91716110c6e189b71f5e16dc55e41f18e42351453c404b8f12252c912804a824719a409141db8e6205a2091c6670bd619d2037c3b1209a1db46308b5a80cb0f1c10f8f3e80c70d741bd402982e62f2c014405b9b7e0eda025c78512962f4c79a8bff0bda11a41c2862d18fe0c5437790a51a49000e3908003075a0e2402580598bb20d2a025c00307120e1c02d804b095e003418787210b461e041d6805902460fda02cc7210756168c1c3836d075a016429587610a5e335c30983c10a1e089202cc6c900de087458280590cd2199c0f840599dd63812025c003074e08141c3805b00c60eac257800d061e01941fb8721070e0c3c39883ad03d20c2c1c6914505c6076c78c885f0eba102c02c8519044a012c003888b117a0d8424f824508fe354a032c721095e0eac1c4852d06da0eb43648b0500ca19a4333806f03e317ac2b3406f843a1c0c1e38d4a80cb1c841d5836d0d920e241d68cd70f421d9a031c00d0e42000c26a80f907120e9c2968205070e0db41d6805b095e018c1fb830f0bb207a4185838d228a0b8c0fc885f0f56204411240638756135407c83890a5a0db436491fe80072ca43908063155e2ac43e68a6b001a2aa44cd805b0f12252c4a8894917fe2f4c601800717c22e2c5818f3514fe0d7452a90410d8e02843f782d1070a000c55185a300ae48c46158d63097203641dd81e909de05448318f5280071c845358aaf0f9a00343c4894b000e29fc1ae8949079e2e2c4a88be102622a4439086c5155e1f345358bd31e6a300c5ff899b14aa410405087ef05a2000c1c2878f006e398c25c406380de0034032805b00c6168c0f882610f16) (q (ReplayFast.packedGroup 6 0x1e0400185430dea013c33c81db04c23f343c3877512960c34601810e80971c8421080030172150c07685b114c63fd43c3894b17fe012c3998bd10ec6116c763844080971c843c3894b18062a344db86f503b60dea01ac72102ca108405c80ed0006154c3c4894b12a225244a98bff17a6300c5f08b8b121a10fc79a80890f46065401a86c500560a741398385087a02bc497887b14ae0874845804a853b179c0508a5a815f1b143c4894b17a61e8c0ca8f3512920f3c5818c0317fe09cc1c283b70bf63b2400e829d0d2e02bc19e429d842e1e3c14e40358f12252c5e987a3032a3cd44a483cf17162ffc1f686c71316295c52d80350bce0e1445a845f0d361d84333848488bf085c342832f865e1e3c46d43ed8f12252c5e987a3032a3cd46018bff00560fb452b821d014224ec6b743ed8f12252c5e987a3032a3cd44a483cf16062e2c5ff803508522f4434a8217065e296c3b086670bce398c3cb4035832a136c13983b70bf622c41f6803481131e244a58bd31e6a254c4868949171625445f08c030dea013c37b87010e6205a45428a811f9a405c5288b770bd2134c08586c7087a21ec49a8edd01121cbc2ca8c09027230aa21fc72102ca1e244a483cf1716252c6018421017203b47fa8abd1f5e1edc08583b50e661d843328e63174e186a1dac7210e522a344db86f502d20dee57086f9061e0b520b2c0b902ca03b219fc6571dea196c245852703ce11ec16ccf090ad50aa60b486870e8e186415441658006154c130878712960594003833f0f0e252c5e98f35000e2ffc601802b0c7a0b644578123077609cc33184cd08ca02848238a510e62108c03d81e70ea203c483183950bc10cfe00185430dea013c33c87310dd605a47678a510ad22fd421f42d98f0e252c5e98f3517fe294c10e80a10fde16920b2c7210f0e252c5ff8c03005625245c5895117c2298c7fa8a9f136a059419f8a4b0e86282c8da82d908ae2f4448c850b08ca0ab41db433f8e4207a477a87510be618646b18d7700320eec8318a8c85b3282c15784b501e905966b18191185502e639080b902ca2b7456d80ed054e000c16c8ab7074a166c0f98ad70f121c8456d894b12922f4c5c58b030bbe3b4c10c92310bba24cc304872b0f6d0b663908adb03e218143c488af12920eec1e782e31a0a29120b2c0b902ca0b643908ae9066b174c56a42d98e4203b40cc8ae313762ba400185530c7a2a8436287870cbe252a0b2c1650f110b2e332830b16761b8c39482791b5e0bfc3d580a683e7151c3c087311a7a18e419b8ebb166e049c2c9416582ca03b405c82cb03e61b142e98a9683e70c2c165894b17a63cd42ef894916062e2c6018bff0006154c01582d90f020c143d185d3200217741dd865f074208649188acf09d207cc398863911aa13bc11d833e860b1bd40278ce70e621384483829a85b325244a585d30cbe0b4455a42cb92962f4c79a894916062e2c16586c50bbe0c2c0f887a30bba0eec4cb86e507420e1410c923109d213bc304840b0f6e10bc394831f03ce3d945e58a9a859718f44a58bd31e6a177c4a4800718062ffc00185530056197c5c58003061607c43d185dd07760e8415f82d90f0204d42cd83050be61824305859309d230f41658018860b0c2c73e87bb0e520fcc7b28337014e4504128828a85b30b4455c8a810cf21cc4211837a85a30f3c5c585350c0a394c5d38e630216186a0b2c7890e4246143908949160602e40768b8b043248c44a588d917fe0c3c16889b700060cd456985f7178e0c146bb83f31ff21ca416c8abd0f0208ec19b80b50ba20ed42ea8164876b1c84394833717fe087c515891915c2186c1dd863909de0cfe021801882cb117c230838509d220dc36a84fb02ca1a5c10b833e85b32e2c5e385f7079e14d44fb82d9174e003c3b94335861e0804390863d12922a7c15f82d9157a209c2a38e5d0ac50b664f0802e85a302e40768721230a1c8437a820115a617dc18789b70f0e0c144a5894918062e2c58192311aee174416a85d5043e09d438342018e420c2c7b2875f153e1ca448886c5092e1e1c6328a8c817303b400180b915ba0804130872114ba2b6c4d5878702ba252c4a8894912a62a1c2e985dd0bbe2f4c5f08b8b17ee2b343d183bb078e2a6421e83a1070a21ec41d9233036a2adc1d28781026a0b34522804d0e160cd476e42cd83d2418c16141b5879e2e2c29a81ef036a2682100c26100061c8456d804f0dea29740ae8a870f0e1a1c4a48201054f174c56642018e422b6c02786cd153200bc55b859b026a2cdc646801881731c8407680030aa602e457489bb14ca16bc10e8f21129625445ff8bd317c2177c79a80a1087a0edc43d88b10402285c21485d31ade3b743b1845b15aa01342208a4d01b248b2100c72115d229944dd8aa11e42252c5ff8bd301423cd42ef83b7180608744da801d021f1e8419c40b981da000c087820104c2154c3c3894b1292174c5ff8bd3000e3b043d1865f077602e452d8a5114be1cc4529802f074a295c3c0859b026a01dc1218ff10b26195c24580c70a4e11ec2b54243990e2cda05cc5df0f0e252c5ff8ec10bba2f4c79a8385074225245818b8b12a22f8446c8c03043a285c16887610daa48c461584e9017218244c68e7c84031c8408780ed0b62298c7fa87330f0e10a43b190ab0cca) (ReplayFast.packedGroup 6 0x2863908a790006298c7fa85b10b021c8453186f90df61e2c01ac721136e252c4a8894918062f8407a830f0aa230aa015c721006a0d2c0158adb054e00d4317872100562b6c01a8149009e1c8456d80a5138e2a1a015c0a1005602bc01a402b800600d4050802b0d8a18bc052804f18e61b92015c63d00560522057cc73069618bc02785d3232e4002015c5530f0e252c5ff8c03000e00ac32f862f014a2a22050c0350292000c050807d0e4218bc855834b014a2a340578535215e2dea057c72104822af2050c721006a052453180a1015e465c54640af877e1fc2050c7210b62052431790ab1fea298c790894b17fe1a64601894915c21ccc37d86f9136e0d2c001855308c20edc41088b1061e30ac7428871216e11ac34982490de501465818b8b07f21c543dd40358e4203b405c803515d22b744dd805115aa2a8436282db129625444a48bff17a6001c5f08b031e6a17a454780a103322b8c6e486650bce341c22e830f11b60e1410782170516140412280c10b1502863908ae915ba3cd436289bb14ca06e410e80a1087a21ec76e80f120f50146390803513762b7457480b901da000c2a9863d15421b143c3894b17fe2f4c003865f1e6a2a3c571805103321bd453280af0f4502d62cd81f2815f028413940518e620884180868702aa16cc28640358e4202e4076803500a226ac56d830b015e2b3405a8305115e1e244e383c7079225245438b8b1606370c10c85e7061a0e840958ad6816b1c840578acd15b626ac55b84d30f1204e44a4895317e622bc5c58b03079e488c486828f0bd20f1c60d82190c36179c13784ff0bf102be0018543028a1c840018adb03e218f48a8830b1356154c55b8789115e271c4a483bb078e2a1c5819097148a3d54139811907e613341b286fd085e09144d481e7235e0a2a028c035017203b402880af0616043c18282010f12000c3c0856d0aa6252c4a48bff17a6300c5c58b031e6a179c2f4830f1b8608648088385074212e409585ff0f6e1ca411d8337016a1b5446d853f08761a5436286e5061a2a6a100c0030aa6269c28b878712962f4c32f9001061a2b3a087c0af0006150c3c48629129625244a98bd3000e2e2c58183cf121a3cd409c87a30792043c2f383850742370c10c8595097204ac2ff8bf10f6e0fcc27f85f915022ae40b2c1db0e1a2f2c3d7817306f9043e057878912962f4c09c87a31e6a25245818b8b12a22fbc5ff86290006154c55a82730432136c28b8a970cbe048c4d28acf0ec211fc35b810e82730c2c37a804f09c208842948ce680a31c8407680b9006a02bc12b8ad302721e244a5894900a22ffc4928b8b16062a7c36287210432370c0b28a8d061a1c848558ae10d2e1a54515884f042e117423284e910ca231c142817482cb0fe40588bf113ea1922028c721017200d407680af02722b4c0018543129625245c58b03153e1b1439082191b86300c37a87810ada0c3c4db825700a22a340ed8ae10df2213c16a808d041e085c42a828b049a0944127858b06c21f3c08683f30b32122c6ea8eba80a308646018bff15fe0fe45f88723016e12e451586f900a20e1209cc72101da0c3c1858ad3157a3ebc3c48e49129625244a98a8d18062e2c58183cf2446243410c87b70e5204e40ae8a9f1d9203c4362816481e3076c3868bcb0f56078c07841658e422ffc4db90ab15c21a5c46d884f042e14e43ff415d8e422af45258735226e37aa09cc7210f6e1ca454689b70dea0ed40ed8759043e2b8428c84df063e19340c78384815f02bc001854303e204e40a2c7810c2604d42cd81f30a8e0ccc13586570a3a149c26341398aa604e43628a930f120c3c4cb830b0c7a252c4a48bd3124a2c0c79a87a30dca0eec13982e309a228ec59083f3059610bc37e8a9b03ce2f2c4d44139861618f42a98787129625245ff8bd317162c0c7608f350f46197c1dd812304e61d843b184db0852083c145824504a204e410c810e82732ae41b0873107e6029a087c78712962ffc7608949079e2c0c5c58e63174e13a488e871e815f1c840018543153e080436286f50f0e252c4a48bff18062e2c58183cf043248c405787810c26166c0f9854704d6164c1f78e5d05b102be3908a9f0d8a0c3c4db8257157a012c122845705160934107885110aa26d419e8515011a1834752404b8e421cd43218360806b1c8400180b901da00d452e804b08422a1c130872115b6022456685530f0e252c4a485e70bd22f4c5c58b030f460f1c057830d15ae48c43908adb0f0e252c5e987a3078e25245c589250bd2179c4d5884f04a60d142d68932815f26ac2308821087a21ec1c2878712a624344a48b8b12a22f844a58c03159a2adc7d2810b05fa02bc3c7853904220b740758edd02723024505851e815f0f3c5c58e63174e24ca044c6f503b6013a025c72114ba2b6c4d585430aa618f454c82611e2e05744a58a8717a6012c3d183bb078e0f2413987df09b6045c52281e91dea1d4483185b280971bd4154804e806b1c840b28421017203b401a804b04c2000c3c4894b011224946018bff115e0f241e385430aa600ac14e843d076e01a42d2886b11622324057810f085230c422d87630289043e10e82171782043c186c1db0ae21c345e58405052a2012087d04714be1a2c22e884f02ea12c4142872d167502be3d48d6e8113))) (q (q (ReplayFast.packedGroup 6 0x2f4c1a08f350bce17a40348461070a22cc410845f0d360c3c46d91fd067a42dc23584931bd502360028003030a0f9c102826b002214141d38387060a08941f5808509aa0ebc1b683db0aa6042c3db872b068a25844b1891b110224a41878d69115a174c1f784d70946023429b853910362324435850b042e34bc34d833908720f1c1e486e3216e3d145074345840a09ac28287b7000606141f383a7060a08941c38085075e0f6c6b483448177001400883a70a0a09ac10283e7070e0db40c283db00060c141128085075e135405d896112b6246c5c58d0702161edc10b872b061e35a443884e90a6e1cf205dc36d070e061400183a7010a0ebc3ea84d507b60d042f385e9070a0fc44b7896d123602ec68343f1830a0db42f38387000602141d787d507b617a41f6c3ed07090fae0c285d301110c16135820500c301841c340858ba60312008c00506da0044042809390ee0fda042c00500060db400883e7040a09ac18283eb044a021426a83af070e06142e9830f030a0f6c049896112b622044468b8b088e179c20b83f1078e26c220bc5e903090fc605e83850bfe0fbe18f8879097102f63c087bb0f6e0fcc394831f04760cdc1c2832902f613347204093861e15b40c283db0aa63cd42f385e9070a024c1f6896f12da246c44088ad0d360cf405e82470a7d0fb66e183450f6e1ee42ff8654810b1e0433c87311a7a0c345f388770476102c03b83f7061618e427080851d750fae002838706da0614003888b10da25844408b591382083c050c3f7014202c2182c36d030a21dc18283f680c308240c240118ada09ac002820507ce018407c83af09aa0044002836d070e06143ea83db0006179c2f485d300d223240498d07122e246c5c58923061e181c43887b7167617fc22284b081271e042a0820f043a0fdc1458251049e1f3c2e3859d0a1a05e44b8401184d600141f3838706da06141ed80030aa608940498311078221b479f8961042e246c4568d8f017a10ec00885d31081018600283e7030a0fac2e9830c803b246c65786970d2a0edc10b845d0d26007445640438cf21e0403086c30b9618ec75d840b00850fae0028781040a0e1c0c28225000e222c481824501610c161858304835f1c840d743598e420d621e6c7210a950ed6390874e86831c841a043ad8e42209a1bec72110cd0976390825c86f71c8492543678e42482a1a4c7210e81067e390819e865f1c8437042fd8e42475a17dc7211fc90b66390915485ab1c846e842c58e4245e2157c72121550aa639085f4853b1c847f5428f8e421732142c7211f5d09be39086d684d71c8422142598e424032129c7210e3909363908ff884871c845f142418e4240aa110c721082d084639085b084031c841a441f38e420fba0dcc721136d06463908ae0830b1c841d641658e422aba0a2c721153d04e639083f0825f1c84393412b8e422b6a087c721151903d6381836681db1c841538ada81d7150c2ce40c58a8600a40b282c5002502ee10b832e815f1c0c3d182b10d2d01fe2cd8bcb03ce0f54121865a80b70b8c19187aa805745d403d40058e4200ac0028adb0bea1f3443040058e4200ac02d80050c5e110a002c72100b600ac0018731000a0c2c7b28199057e1d745e5870f0f9a02d429281e704b22a7c7fc86c50f1625245818feb006b0e340979144800b016c015862f0006098400287cd14f62994550862f0f9a08744dd8455129625445ff8c0317c226d401a87630cd23cec19e83c70f3a036403f8bd1149a116c91640358f361602002c72100b618bc0018a791fea1c842d88a6315d22a7c02b80050f02150409a859b006a2a3405d8ccd14960c8c05740bb92962ffc60180bb0d2e2f443b1845b135e0cf205dc721136e0c3c0c240358e420e5c4db855308aa252c4a88bff18062f844da8e4f006a1d84334807f1ff202ea03fc04d236a01fc76e40058e422a7c3668553157a11544a5895112922ffc6018be1079e26d40628a8d01da1d8c79d833d0776036400281db179605cc89e40058e4206443b080370cd226dc30289ad1d4a1b5440d889d01d60f3450582fb000903b622a8949079e25445f0894b17fe160434c80350dea0abc0ed8267092a36d2062c721153e2af422a8949079e25445f0894b180626dc1888e4f067a036406280350ec203b452585a903d20c8c77a856b02a21864078d1b908f503b601b86f31416313c167877a806b11544a58bff0b021a6426e8034818b11544a483cf171625445f086050a6a07ec75280370b760fec49887bf18961cba02dc05b01da01f4390802b01da016c8cb85cd029203c43e98acf018a296a078c72100b6052401580ed232e1734188834b15c2298c10687210cfe1722076cb2900b503164e08b9501890286122828a80b71c84015844301421f3453d83eb03721e2c550830f15c619944dd894b12922ffc60188db160628ac6e48d07195e091c1078217051609141b0858b07e603048a2850b00b62932057c7ab0599028639090ab15c202848c280ae817304640a140af8e4200ac5748a790886000c05786f50f161c8453c830f129625245ff88db16061a5c295820f05160914128804b0b161e042cd8b3723ed02be390830f061618f47b2875f0e52244415f8497151a3fe43c587211296252446d8b8b16061efc1cf85f3021a15bc55e88271c11) (ReplayFast.packedGroup 6 0x178c53540358f12409c314803480ff1e0435f4065800a000c03480650ba601ce2a180730ffa12f4614407392b20ca48d6406580060014034826b00161e24129884713260192034c2b312d6333a002c26b000a0b6400185d3002201a42f1835c80df2f9c2a487a680d317a403440118e621c240b4816b199d001618580030ce209ac5098f7d057e1e244a5806f14f606640038a8f0ba619c400884bd086a0012037c1830006284c33885d3003a01a400881730f5e158c25e85c7077216143f340698f1225245c5862900ca299c53a8cbb15fe06ec2f3827480cb252c0038035151100763388731003901860b2800714fd016e01485770986130419483b2806b252c4a48bd3171617a476985e707d9007638481ea802305cc20a40058f12252c60186a9041e30ac06c85028007000c5948010800700740028205002200141c3836d0006024c1878061044a028402d806909aa00d41bc80b9074d0186002807300de0e9a012c423057500760028205002218f41c3836d000600740128065074e0184112807f07ee015c05381e9064602343d58309085e2c9420589110b21029e1d5821d061e0e9c29a860507b60de402681191a3627540a18e0f1d1a100436a8954811b07a419187ab00f607940e1884a80ff0c3c112853506da06140f880a100b60ebc26a8379081e388c43787b10802087c10b89290dbe03242568b3a80c3001403283a70a6a00441c3836d030a0f6c0018007111640bc1cf8379021a046c191807307ee018402b86d503ca17742ef807b05420e12039c005070e0044013800280cb0044002838706da06140018541026a1e040398225081601a41fb821d07560c3c03280f9075e13548458921176a0ce41dd82cd06f20e54026842b05f2193a032c59b026a102c3c0873100fe06cc3438b3700c901a600181350816166c02d806506162cdc0348c5080e715b4002838706da06141ed8311000e0f0442c888b00de0fdc10e89c10756220c43e8b23112a341c4da83f9073e02c46b6839b017e092412581610a2a15cc411886b023e0a1c02682a304cd01be0028185070e001c4458781000600442cd8541073e02c408682450b260a2c59b87f918ba4502034c527224901965de865b0cae079c0f0852700321eac03d828900dd01861888bdf138100960088005070e0db40c283db0006150c01280f9075e135405d83a7006a0fdc10e908b0756015c48b892116060f3c5da8b59044a170418791ff067a14dc29c80d900c20de408c822305a501862d481e906460544078856a806b001400880bb074e000c2a183870616009c11285c1122226a46d7875d025e149415e840b05fe0062013c30f0616061400383f911160d841b18b21048a04341bc828b0b520c8c84b8c4d1bcd009600180110a8600141c3836d030a009406283a7044a001c42c88eb075601cc01a83f7043a27044418b230d2e2f444da87610cd2116c01385a90ac5009e1d583a706f2013401b8c4f04c6099c4ea82cf004d00d63988679000a06141c380071116004400189cf205e00d41bc401d800a081400e83a700d2000c2a98005070e0f6c008863d06da06141d7865f12da222c07c806509aa023430285351342394c08587290e56018411280a707ee08748458f3f1c46245c1e48313062a22ac0f686aa811b00440018553000a0e1c1ed863d06da06141d7865f12da222c42c80f900ca13542a1808d044a170448880a707ee08748458f3f122e248c13984d10dba1b8c396872b23fe35a429b85390ef63bec01340a7802200141c3800300b60c2c7b283791b5e04bc3f587ab057a0fcc17f80a6811b0e1c0c2831110da25844ad8885115901a6002801d040a1b3400283a700220e1c1b6818500060234302806900c2089405083f70756177429a91ff061e061410e8f3f079201941ed83a1070a21d436a811b01c2245c42b887d17a23b7419e845b009a0364916837881c314d43028b8b079e394c0858d690af215fa050c73106163d943ae831d179501a639886790d9a0e9c1b6818507b61bd40f883f7043a01a411281550dd603ec767830f0ad203641688c20811b00141c3836d030a000c0628225000e0f0444580731e7e083c10e80a080e71cc433c836d030a1bd40f886ed07ee09e44e083f910fa2254839401d800a081404680030aa600141c383db002218f41b68185075e197c42c80f900ca13542a081350f0202ec07a8225003a0fdc10e83ab1e7e0eec1e482cd06f21774424401d8006004409a800501ea089420580bb0f02154c1c383db0c7a0db40c2865f12da222c032859b0a82016c1bc83ab061e2f1422383ff003a0f240708072803b1f6c00e8927059503d63c080030022166c2a08005070e0614436805112b502ee3c080030b36184c2c7833f0665023600282050176000c008859b0a8200141c3836d004a03d4112807f026a02d433c8731011903d62a0818507823cfc10e80b507ed02ee00180110b361504002838706da06141ed86f5004a04d405a86790e620fdc0348225011b1a1c03b8033166e276402184250cb501a610e800707f221644b685df0f761ee45f880f50c16312c27440258b361504309830d0cb61e042e392290b25004600280250176001400883a70a0a09ac1f3838706da06141ed80030aa60c1411283eb010a0ebc26a808d12de25b448d888107d2)) (q (ReplayFast.packedGroup 6 0x10bc0e7819b02ee04e4127822680d719c45f3878114060064086827f048a02ca00bc005002e01cc5368e370f9a299c00180bf14ea021c51b806b0f11021e5368e370f9a263c001803914d61bc43c481bb12922e2c1e785ed1cc619041fc872d167901ce71b87cd000619c431e856d003a28dc3c4894917162c0c71b87cd14ce2fd41fc879511a1005e00b8004803b15243c085a300e5005e31e8003017e005c00e81b91cca043c0c8808702ca0bec0a2809115ea030c722824d103a2c7412183bf077a118c2f840c381ca0c44666894b1292254c60191fd079e2fdc32382dd189e044a048c01d0006005c73280bf021e021c0b2814505f60c440c881b90c7a012c72288fb129625245cc8c0323fa38cc58183cf102a393c33680370be2118c2ae80df073e02c428a811d049613a2025c145021e0c4400180bf032239940dc868304ae0b8c12683bb1e92024444588eb00960e7c01b8245023a0a2c1078d4110fa2254857866b0cda1f72048c3111806225c8fe83931a820e6c2b982a51ce1021e73280030ce2284c0a2806515ea021c6668e451efa079c81787511122235c04585f30c3237ac488801908fe454a045ca130ce23df40f387510616150c0d085c70b3a10bc0b683b90355021e001806515ea3994035c949160640ba032c54303d23bd4033854523c61d4430c8b69091e07f48fc401d8f9a2edc00e87cd002e000c05f8b9917a6001c03088ed0bda2a247dc8a810bd63b4c3c4838501ce2524043808b17160fba00ec7cd176e000c01c85430f9a005c05f8c03000e2ddc53e8a8915021e244a48b03079e2fd48fe801d14a228e47f182231d36036c16940398a863bd40338619135100763e6894917162a046b483cf160629f405f8a89142619c41858f7d003a060c0f38a391fc61fac1b28223048a0fbc6c888130821005e00180bf0ce21e043098549002e043c0a2824d007221f46018b0312960e7c05888fb021a091472285991e9e0e2c145848b2382244411581770b0d00e6001814500d605943388be70a921e0403288fb1c8a0c2c50180190586078457a819f0122083c1dd842f00722e5a032c311028a152430987810c7a25444a48bef17162c0c1cf80b1021a091419985991e9e01942d1847f0e5224447228af50f7e0694365804d049613cc29040178f9a005c5db40739b8201141994017800618f403580c30f9a01cc3388be70a921e042b68bd31806001c2f58ed30bda2ddc53e8461070a0e843c4883f12a225244a98bef17162c0c5fb923324620fbc10c831f002e04dc3db83f30cde031c52886cb0e4a127451c845b0586317473a40c787160c2c7be914503ce31dc89f40c38f9a01845db406b8c261e0477a859b1dc6151c199865b018e079c03540738ada000c05f863d03222a243e68072817f0acc38491110c4102f649287e50db901fe54d8e9b148d01ce003896d11160c441fc82c7088e371400b40658c260c2c82d803580aa2bd4138820f19b9007603382d723c500462a185250c2a43142ce8c2909660622005ca8f000e29ea002c00500160f9c2e98184801700140c283e70016178c1c4400b80060014102826b0022002c0348073044900462a1800314260e1c0c2867106163df400e80110a0a082425e82248023000c50986711efa150c01a4005800a00440328aa70bb2074a032c005000609ac56a801100ca002c0348acf134e074c5388671152e1e244a5894917a6177c76980a7036a2ad403f8be710e608ec23a81c681770864918831f097218243db40a78bba0e1203fc5410ce21e043258a8480cb074c03280758bb22a9a032c9a703a629c40018a970f120c3c4a58949000e2e2c58183cf150a08649188065156a00bc29a8ba70da647f41c987fe80cb284c3388f7d06161e045f38a03003207645924011800a2b544d381d314e2000c338826b00ca2a9c3c4894b12922f4c0038b8b16060f3c2f68a85002201a403f8acf156a47847698e6304321902008c1d30f12252c0038a85154e2f4c2f6894916062e2c4d3867100222b3c0378ed3156a478410c80e680cb001456a826b00060194005806900e62a12032c5430006284c4d381d314e219c41858f7d003a060c5678789129625245e9800717162c0c7698a85246205cc25e85c70be602f2002c00500ca01d42e7816480eb001474180650bee000c338826b142605143c4895112922fbc5c58b03079e2f1c3db83f30e52029c0058e45021e1b2c3d580751cca27dc23f86b90d7a1db438283b080eb015c7228145142619c43c08be71e9e3dc4736847f00ea01ec9158c4708b638fc57a859f03c603fc0228150814f0fcc509867106163df412687ab014e05741c68186814f284c3388f7d0f0208ec19b811480cb001471b8e830372000c338826b00ca05943c4894b12922e2c1e780a70016043c034807f0322399414282fb040248240858e6309ae0c3c1c9811b23fa142a053c26b0f1225241e78b031716252c0b28e83037219c40088191014e043c10c830f00de399417d820123fa030c05cc3930f5901be3c08a030f9e01ba053c949171632ec0468b6f1cc902362a4802c80cb0014741826b00061e244a48b8b00ca002c0348073021d01962a18003142619c41858f7d003a00d47328b6f097a043a01ac78117ce280c3e7888900310016001800500d2019413582d9006a) (ReplayFast.packedGroup 6 0xf3c2ed85d724221b4c01b876504d214542748dc504960ffc6cf827b05c1005e3e687890c5217644a5894914d62aac5e98b8b16063b4c2ef80bb014d005600580010022005401c803517ea009c3c4894b1292005c58185d901a9009e3e680f0802b000c05f80110002002c01380151d06081453d8a65151e001c4a588fb1541005601c86e7002a06e471b810f028a39940b28e4503220dc447d40158bb200545354027800a0044000800b006a1b9c01580390f9a009c0b2402b80721b9c3c4894b002e1764013c04b1c6d006e73285d91545005e0308a6a8017000c5098001000a005c0f0801b00160ba420380c68017000c00280110002005c00d802701ea000c00280110002005c00d8027072a03443c4894b12922e2c58180d500561ca4033800a8057078404d809d142600ac05686f5115e0eec219842d0ea6073486240ad8ff62da424782aa805730a401540278006001400080170036069450986711efa060c0568387004e0812056c25717ea000c05f8001002202b407887cd137629ec55f8aa115c6293454780e10a6a04641fa80070782222c475810901663c94160866d17be07da056c0010f12252c4a48b0301aa002c000878912922c0c06a8b8b0c522fd40018005017e004403387291eca1bd445783bb213a02b418f83f3014e114c59081bb1501019e7298aff1501006e0f08a130ce216a400d82bf1dfa3df200dc5a90136015c06186c100361de403384a70ff608bc4cc40c38b5219c45a6865b0396079200bc0050006284c00086710022030c06480e70f561ff461481e720c6005c00c8753218a17cc28990bb23f21db438283b107e603fc08a80db070e0de408983a6822b29ec55f8a4d022714d41878d1a81b7036c3e6830f1c6d03fe07f89490f1208141bc8583074d03fe5c58b0313d1039e06480030002001400880c3072a039c06880f5840a0fdc1bc822503ea0e9a068cbf501e21f3453d8aa114ca293454780d1199903c6741824d01b5039e0008011000a000c0738789079a0e1c1028225074e181410440e7929625245e98b0301aa26a437a8c290f46079c1dd82e508590356741824d053903260018001000a00440618911142619c415f830b1efa3d943ae81e70dea149400c85b905ce094432d8bf523f20a2c39b847f041e15a406c8db907e6032406a80e101b60e1c013c225004e0e9a070ce8314f635741788a8e81b71f34732880715e9035628d83cc8193252c4a48c0316060f3c6318d5d1b6a29b2061c91101861dac253806722e9030e48886710d723bd428985b88003000c0088005019200e4001800500220324000803599663a0a000c0030192000471b85d914d5000600180db0c3e078404d882900020ba4061895900d2132c1ca85e107aa1eac29391f5185213b2000c00301b6187c0f081a501921e04338863d0d0602fc00a81b9021e05140b28191006a30a40c180d515ea093407080011c890386072852f062218f412b8809103a19ac336855d1032126c5ce87910d760444122850b016220f444881d71705035638d861f01361e0433884cf0b46329414984790e9a311c35d83370d8100d600180db019200540a281650a5e043c18880bf032206e40618af501aa222c4a5896d11f639147b2830b049a1ca464c836110121efc08882450cd619b42de8035058221f41408895074503560728b991806157406a8cdc802b005406fc5d914fd036e06488290f0219c400c914f2096474c50185ab1ce9032641487810ce2284c2a0808b1222006459c86bb0606280c1798067072a0b12063c7ab0739030e30f81e11001022e30f81e10b36196a01cc3890bb2061200bc395086500563e68556802300140018011002a06141c38225000e222c102801706f200140458039205e0e9a01cc619030a0e1c112800711160f0418880030ce21e042a480390b360e24072833b10fa02fc0f088950cba35b429383f902b611448e08586807321341994017802a00140458205000619c400e801703be00e430c8185070e0894003888b0896149c058824501221d342e3859d02da071427190df00f502462aa86bc811700541128911002a06141c3800711160814001808b06f240bc0588331074d022e00a8185070e001c475888b040a000c3388005003a00e41d38017071214b4058824523f211fc77782030ae9005600180050022005200bc76b0a9e150c62e885b0ce21dac1cc40118022005c043c7a500e7244404381e700e5005e00b867103d2021c0bc86190b82112c2c3876b092e06a2043c91100e201ce61487550eae149c922407187aa01ae3a8874880cb0e2c3d582e28023005c509854300ca00443d585c10816244400c80ad06060e5421540178ce21e042a48be7002e25642e086710f1a01c200bc67117ce15243c08a030b82006200ac01700d62afc7418a7b151e001c4a588eb11160f048858003000a02fc0398a4d154233345328119002a02cc5588245011617cc30c8deb08fe47e2039c0170006001405f8ae300d62afc7418a7b151e001c4a5888b0782442c4dd8039156238f455088fb14ca45141f98df11e920914145820f16b221f444a90af073619ac3368281058101ae00b8e8314f62a3c003894b1116000c33880050f02184c2a48be7003a2a8402a8a4d199a29941c5830b0332280c00c81e100d6166424591c104fa)))) (q (q (ReplayFast.packedGroup 6 0x13c3c5894b17fe351c4a48b0317162f4c2a988af015a0eec0ca83c301ee03bc56e8ae3157e11b46e48d072482136c10989d081df02d402780d501e203bc48240f78002150c08089ef1f6a15a4767813281a30004185804701a203d6135875f21b206fa068cc7300020e040608543016a013c3d183bb01a234dc08086b51f6a43042b490a91d9e105422481330b3a1ae40b69078818300042a18781018209ac35a86130b363b8c6b588350665030663980010ada150c2a980b5009e1e8c0ca836901a209843c3894b17fe02b40788add154211b45718a4d1b92341c332831708b6136c22e88db0ad21a2406c80c11d3503c61e180b5009e1e1c4a58bff1a8e25245818b8b032a035407790f10036370c395872d0bce24ca077c3c30f0e25245c5894b17fe06543328123211e32ec032c385063e0192056c04f1a8e1e8c0ca8a89150e199484780ac81a3000402a80b507020c2c5c28277048a083c3c4894b12922ffc58180d115ba2a8490d8ae281a302d406880b101d729f43628a8681a302c45448d07150d02d600080d10d9a18bc05a80f10e1a2f2c5dd80eb01de00046b8800681e302d431780d10d9a03ac4b480ef84c21e2c4a48cb30f9a00be2ec8a91156200bc55140eb800202d431780d101ce03ac13587d30f9a1ad45478aa114ca2afc5268ccd0a6a0c5c08c804d1292254c58183cf17ee3c9c23784fd130903ae00080e704c202d431780d10d9a1e1c4a4895316060f3c5fb80eb0c7a1ad40778a8f1542299455f8a4d0a6a0c5c63a811908de01343018e9b1e4e25da077c3cf16062e2c06a889281d71e1c4a480d10d9a174c070cab5152e00bc56a40b58c5e034436680b501d603c413080ef01c103c60008bcb0f021cc433c8a0317ce0cdc11d8dd70032153407b8c3e81d702d431780d101d603be3e68cb281d7034431780b512d2098436680e18f0e25245c58b030bb22ac406a8a7e81b700444a58bd30bb2177c2ee8a91156229fc55480e114a902d6000862f01a21b3405a8bcb008e040c1308ee304d603ac19a40b58e6202d406d40eb8ba61e1c4a48b8b1606035454240e58022254c5fb898704d6174c2ef85dd14b6290c56a8a9701c33b5407440db800215043c08679089a1bb44ee87050c7502d62a08679061602d45f38ce709c214a2068c34b0d9a038401180eb01a21bd45e580db072203bc13587cd03ce19845508a6521de039452640ef830609843c5894b173201fc4a98bf712920f3c5818bd317fe1e8c0778a8f15ba2ac45508a65149a2afc1e185eb1902013447181ad033903be1c8878b01de17cc2838949079e2c0c5c580d50f25034600080e1004603ac130878b12962e64398834b0cf21bac376830109763bbc583870521522eec06886c30ed60d5406c810701e21f3407785f30b8d03c687791bc81df1e2c3a2894881d7000407080230cf20e04185819909c22eec4b48bcb0e1e03ac02a8b8518fa1f045a284c3047903ae00087cd0f1225245818b8b0616420408290bf0452407c2a786a680470004398854301ce01e43868bcb0e1e2eec08189ef06de20342b48e5503ce446c011829905da234a03cc0010cf201e43768301160e42a47e98103051a0252073c0010e62011c7b240e181960382072c519022d038600087310ce5036e4f7800081ab0c5c07740d180022eec1c1835701e603f414640cb800215243c087310cf2280c19b8d3d04763aec854812702ee032a066c0010a921e0439886790c6a08ec4ee40c98002153c11480cc80f3150c33c807902f9031e0008671223d030e30c84aa81770c7c03340b983c2186425f40b78ce2157a01dc0010b5204041c181e9007605640c580568167176451e40318b3600041f08d6b0d6a1dfc30e8bc31c222cbc1f18309221a28340188d4302523f844dc40ad80222a1c05783ca810700040f483830b46055a03fc8ed133501d63ba84c3215101a62a180690002150c0f383e50206068c2b4817f0fd101a60008c291b121fec3b88677177223f42b486a116a101963e68afe80c31f345ab8949171600342b6813112922c0c5c5894b07f202dc57f4053800230a45dd807b0472059c88f86ad0ee244d420a404b80fe297a021c0010706167c47a40398002150c07584c3097608d472a870f183a386404a403596ce40ba015c3170f0e252c4a4888511b5006e1fc831717162c0c6bb879517e2111c30840178dea458c027401586d20002008c32d0001003e0218295010500361fe89ca801726442ac40078ba601d2002c5c1101a0062001c60f07fa1eea000c00d000205240018007000a2ca41d381850696141439c877d232e3dc4112847f001500160028b290001002e1a78db2800b001c000834b000600143be807d06fa051472288d72111001600081490696465c03e80050f121e2c3e98e7b14b5001e1068000800b252c00385d315090006008800b006a00541cb800b000200440018683000a00e400780db0f9a1ecc71b8e6502ca2bd4187811901ca238c27585d711d6235c5cc8c0312a6090c0cf8359048e096c24d8052801f1b9c00d87890c5218144a5894911b22e2c1e78ba705a2398c4d0810b135a36d400780b909d1001600a80110002002c002800300ca01a401c86e7002e06e471b8e6502ca39140c8830f0c0a051436588fb1e3a252c4a889490cd619b45cc8c031606) (q (ReplayFast.packedGroup 6 0x1b64438401b800604ac741810f005a05940a286c5042a25245c58b03003614bc18b847701a9006e0958145042a25245818b8b0d8a3a0c01c863d00360354332802a807304ac0b28145042a25245c58e8303a632ec04681d3171604ac74181b91cca0a1460d80a924120fea016c001000604ac741810f028a1b143c3894b12922ffc5c58b03049a1eec3dc85f30e5201442a1802d00fa18f435a803915ea06446c7845b0ac640bc1d6407d9d0604ac362878712922e2c5f887b90f762c0c4a589250372074c1428cbb183603340c882af165a1cb4232845d094613a446481750506020428a405197162f1c4d08e65075a0e943c08050805b0004001812b028a1b143c389491d06043c016863d0d6a2bd401a801a805b000c09581450d8a1e1c4a48b031716252c44b8e83021e074c65d824d062e2bfc06a839f17e21e5436881d50079003600083830b5223d2001c001000602fc04d800d00fa42cc047802d016a1f3404885d901872a443658a54816b45ac5324091800202b461481e707ca42cc048809b00ae02cc05c875100320c0c21783f3097e17cc3c4894917160f3c3dd80b4805b01f4003800100fa000c859808f04d600b43c4400d8002000c04d80bf00fa42cc047800d0f9a09ac5328aa1156223ec4a483cf0bb202d600090b3011e026c02b8091157e38f40568c2907ca079c05984bf0be6392a056c6710d4a138c056408f8002026c338808e801b0044000878712922e2c4a58bd300fa000c04d80bf016a030c00387a30ba6177c2ec85dd07762aac5488ab1133629fc52a800d078603a40538a3d063e0e0c0f490611679030e00180bf016a1e1c5f9807d0185036e000809b017719c42a680ba8187137c2ec87a115562ac44cd8a7f21c21bfc18b815e816b00043c38949079e2e2c4a58bd3000601f4859809b00ae02fc05a87a3077600b404880b3072202e44d48c2903ce196c33085f30ea610bc060c3f30f764022048c09b0ce2184c4ac8113015a161c0b88c28805b000400190b30a9e25245818b8b06ce407c058839f15fe35dc12287290be606dc0168090816b1e1c4a48b8b1296225c03e8003017e19c437a86a509c602b405a901e81771c442af40b58dea19c435284e3015a0d9c81487a107f22bfc18b86d1073502b633886a5018e26a430c81e1018647d403d409b80023d044658237034e4204614408f8efa18c412a809b0ede28348e9407d8002000c5098bbb018e01ec081817f01f61acc338807d0ad23c5423a8f7f1ecd01f60008a131776031c03d810302fe1fec854859700fa26a40f3851080fb00043fd90a9200e03ec0638a1300f6040c034c3a90ac900c60008a131776031c03d810302fe03ec359867100d215a4047856508ea0e0c85481710752035c2c4855e800700c4001834b1652001a02ecb2900f900c600180b500ca01740188b290fa60d2c060828e806301743e9800300ca09841a580b500620aa414789a714b62b3c54b86650f1647bc10992411296086c29e853b17fe140465785df07090176000800300ca09842a9834b016a013c3c3894b1292254c2ef85d30bba2ffc5e98b0317ee351c05687a307860eec1c283b708c2207c41f80bb01821ad41f0831713fe036c74280ed01de0fcc1b1805d0726236c280811b1c3d03be39c8d0b2486194446940ed84c215942b180d908b6363c54c8a5d0e16291206dc0111536291c2068a5e818303b452d8acf02762ad205dc261009e351c1a5803101da296c56782eb2481019600080470699018600085430aa619946c7812308b618f40364003816a02ec00187cd15ba2a8487786c51f660852001c0bb016a013c06082610f0e252c4a48bff17a62e2c6a380ad0f460f141e1811700c2000c2ec85dd001a2a4455181ef0709000e05d8061016a0304130878712962ffc08b8bd3015a013c3d183c3078a0eec6a3894916062e2c02b80ff0c7a035400d8003016603bc2f58064816700041c1810503d20c0c1848751085a00640e48619029e112c07e908480c302d406082610f0e252c5e98bff015a013c6a380bb00c204542e980db0165045605a80bb018209843c3894b17a62ffc056856d022e03fc31e8114822f43bc6e441158f0e006c4a441138f0225648df852709ca1b6c32e406184c2044c2ec80611561044e07f81098c26416a07fc04f0f0e252c5e987a307860f145ff8d4712922e2c1b38fa320da09043328c810246423c07accbb01cb08fc1c240c180020e0405d80b5009e030445783bb01ca03c67d186c520d90306000838104ae02ec05a804f0f0e252c5ff8bd3015a1e8c1dd83c507860304072c8870c8a0bdc02a81e11fba20ca060c011009e1e1c4a58bd30f462ffc6a3824106ce3e8c8368d8f08ca0b7a05dc001016a0304078826101761f341358a8f15ba2a845718a650d6a2934666894b17fe372422d80e502762afa072c5410b36158a05dc0f104c2030405a804f0f0e252c4a485df0bba2ffc5e98b8b1606351c05687a307860e140728481001a02ec06a40e58002154c2a0844d06d203942cd8ee311fa0cac3de40e592962f4c072882c81e30004185804701ea000402380b5009e22bc1dd81be81a33da400040c1800202d42a180c101a209843c5894b12a62ffc5fb80f10f9a09ac5508abf08da372435a845b149a15a402680d9023204fa078c261016a) (ReplayFast.packedGroup 6 0x401380031bd2015c86a80950f9a0dac19385b5003a00dc05584030fee02dc3c28261018e389c614807b1c02317c23980f302b21f2c3aa40b7806e435404a87cd12922e2c1ba90e6815702ac2e9803081571f3400182610f0a252c2e98bd300460dec3d18067877603da013c001003a000c1b5830b004e014402a826d0eba1d7c4888081008e07841c88f0c80a3000418586b5228a221c5dd85271b5e24440e6844a804f026c001836b017e0c2c00e80ab00ce009c02a83a904ee02742f18050813b000415f88ff000202641a3856480cf007404d80ab04d60c2c001836b00ce100c05b804f013a02ec394891101960fcc69683bb0eb625844ad8bf317161e1457f80ea81971ee44b780f1180d02ee05d830b1b5d0276135809d15b902ee000809b003a02ac001836b00ce100c05b826b017e2eec05d81f3025e1964119830701e60a2c69181470cf609444f9842d082606a423f83f3039a07142c385d91546028c24040bb80022eec18587590a52027c7ee829f17b2078c164807a816f0004185896909c22f2c5dd80fd03c642fc8fd81530c7246da033c001003a026c055800306d602fc185804701ce01d43ac872900ce2442055c26b1d060934095828506b60512033c001114a09ac02780ab00ce2b745718aa1165a116c03640678002013c135806708e201b2033c001020242a40908fb501ae0eec0bb87a3113e019a055c00103ba04045dd86591a5a07140d1407580022294080803d0cb214a40f18fdd23f500f600084e700d900e67f48000803b0004001836b007a37a402b801d03d2168c01c401d8002000c01e836b003a389c05d401d8002000c01e803704d602546f4836b064e43542da878104c202ac3c2894b129238e42e98bd3171617cc2a4801d00ea1672055c00100063da46f4409586ea391201ec00100060dac185803d012a0154136912d0eba2cdc15b4095800600f4058836b017e15341858055170a44b413b8045071e014404a8019016e153409380ab1b79025624680951fe102de2a684f9012b17643e7404580020254022834318c207240de8bd8812b00042a68781008a1dc4854834317ce122c00c8599172e07045ec40458002011c2a6830b0f02026402286af0ee9011600080450a9a08ec3ac80951f8a15a2022c73b0a4500f604d800306d600f41358015008a066456e82d5013b2b8c55090ef16590116000800306d602fc022809b061602742a68781016e1dc48548a03091600642cc83b50c4d01163c08125008a42f448889f2816f04c4001836b017e153404d82570f0202dc08781d3049a04ac0b2814505fa1b1416d85cf1f4e25444a480cb0be618045f78b8b0322166457f831f08fe1fd465a40bf96be000205bc09b0616027405b8911221d02de2a68781016e122c2cc80070c4d02de00080f301ae001c0bb409d80021e0404e873b091a2f9c12f91810d3e08ec14d8f510ee21d6485e80f301ae18940f98180814f11cc700402b929625245cc83cf240200aa03fc7cd01be1e144a5894917322f4c03f85df0bb22a8c5488aa9036a3b5405340b59c8a0dfc57a40b186ee2bd2054c747222d025e046909508622eec1f98527190a3e9a046c0010d6a0c0c04180b321b2112a041c6150b6502060008bbb213e19147ee82f507bd00e60ab81250b420c0c01c843280fb29941bf8a4c80a30ddc51e403d8002168c0f4888700733c345dd403786ea296a01ac0010a923d82013c37714850076027826b0bd21e8c16c85e32052179c1e18cbb1336039200dc0010702025a001c01b0696000c00e8e650a6a043c02e8e45005a18bc0c8924102550076106801b8002006c001810f03723a0c135801d1cca051401c80bf0136064472286cb049a0c5c01a80270c0a1ad40b2878b03f62524336866b17162c0c1e78c0f0f7e1b4c9088dc50ffd00d618b81450136391436580571cca06e401882fb0f1600d44a5894915ea225c8fe839316060f3c059839f006e0eec08e8482807300040088e65028a06e409586c50f16252c4a48b9916060c5c01a839f15ea046c35a816505f60bf446d855d0daa064c88a402b80021ad40f48165029e0364197401d8002006c0018e830fa209ac087824d005602fc04d8959003a00e485980da803b00040a2809b1c8a1b2c33880310c2600748598b4b15ea1e2c05b820f009a254423f8be117de1294133851905f238343af402b828a0c5c74181b902561b143c5894b12a225245ff8bef17162c0c058839f048a0434015803d1c8a015c125808315ea2bac088804d00a2059417e852f0bae236c5cf85bb119d01463c0856d074a166c2c98f990be611fc3df84a509ea148201ec001028a04ac362878107022e244818b85041e064402a80d104b900ae000812b028a1e042b686130a920ccc2cc83ad0b4611fc0b28af500aa0bf40ff8e4507022e1200dc01b005600b600086310136023c91d90b30462081c614871b10c500ae001810f00360c5c095834b0c5e0abc0a286c503f60834732401b80063a0c087801b0056093401640398002284c2a08829235a1c442648845215100b6000814501363914365802d2166366c05d8e64805b01445d5402b8006006c05f81911d06043c1268317028a06e404d80311c8a059436587871296252444b8b8b16062fc457f8795088e02c41cf84a109d2092441b863f007a))) (q (q (ReplayFast.packedGroup 6 0x264086811f0292053c2b084b709da11642ce874b007900460008002801f000c1cb801f0f0a252c5ff800f009e26fc6a381950022004c2ec85dd15522aac0ac8a548027008400f800f0022013c4df8785129606545ff8d4712a22f840018397003a18f400985eb01fe0ab4158841f148a29745058a988067000c01087810a92184c2e3894f0a3a14342cc848d08160064017c2910265007600f80368023008402789bf0f0a252c0ca8bff1a8e000c03f839700760d7405f85d90bd603fc15080f7020e05e40bd80fd122219ec4f984190d76122421b8132801f007c3c2894900061b340078011005e0012008c01f0039003e02487310042007c3c2895117c2000c18680070bb22a4431e80971562266c51e8a55001e1bd45e589bf030617741af8010801f19e403f803302aa003a024c01f0f0a25241e78b8b00060d742ec830d0181007e001807f012a0e5c024804f02be01b40768785137e252c5ff8d47032a01842ee80ff0542012c06c80bb016e0104583807f012a054c3ec81331222007c202841b03e62762025c04f004226fc00183970f0a252c5ff8d47032a177407f82b112920f3c0258d07148a2b744348ab680c3000c03f80950a86018406c80bb0ad22c1c76781330b3a1014041406180421e144a58bff1a8e0182076c15f009e000c03f80210a82166c04581351bd200643c390631296254c0e88bff17ee3b8c07680d9148e297c3858a9a80db01240af804f00060e5c3c289bf12962ffc6a3819502c2012401081630f0a252c4a48b8b17fe150c0b383f3075201b4248845b0be61eec6e441678006057c01087851296013c5ff8d47137e01fc04a8133160e02ec06c806180960184522820b14b9012e0108a471572046402541638092057c0278003072e1e144df894b17fe351c0ca800102c3174c2ee82b5054e2b3c0acc5c501fd00062a08781012a03a400081510cf605ec0ac415f800601fc070c047028501260018021012a1b3433c87310846039c6f487871292052c0128bcb01aa010406280770ba6065c0704025884601240aa840b00820354012414b8cf21e042a081390295045e03e811708a903060018021007601fc064802900b6032c2f980c0822f252c5ff811682bb101414a8132821b043402041598a8612a2074c0950a861dd2008c01101d100063de800082af15f400041538fc60002024c049000105462268000829f058c000414d91fa00020a5c9d70001052647f8000828f09b40004041808200020a1c1bf000104ee35a8000819f033c000413992120002099c9c5000104c60bf8000820b0414000412f84ca0002094c8a50001049e5dc8000824b2f2400041238d620002090d0a90001047e69b8000823b35ac000411b99f6000208acd890001044e8598000821f400c0004047808e000204cc099000104361ec80008207196400041018d1a000207fc011079503f6860800080db01b400040f7a0be0002079c995000103c6818800081df2eec00040eb8b2e0002072cd4d0001037e617800081af0f9400040d582060002068c1010001032e580800081770d5400040b786a20002055c35300010256190800080ff0f44000405d845a000201dc381000100ae1c18000800b0004190802900560012009cd471552170c09140058a9e004c00284bb05dd00ae0008029052e37743408d790e1a052a010c00100060f441908021070638ec1a8880301e611cc38d8e00804300ac01d80950002000c01d802100560e0c81883d100ae098402e81e9020a418c216807f080e16842ec808c80770004001903107060f44098888706ba00ec13580ab03723a0c095814505fa074c36282db129625244a98bff171624341da80af0322363c37d8ca70bca17bc1c2883b241e370c60483ee8157000400183d10706221c01d903101e2017613580378f0a01744a5402b8002000c818838307a200dc01080ab1d063914095821100ae051410a894b12922ffc05b81e9020a418c21684070b423994015808c816f00040a2816500060f4413581d3076a02bc0c8825d194e083c1ab80d90f0614c429985e50d1102be001830d03f102ae0008003006e0084818838307a2015c130878b129625245c5805d03d20414831842d07e6101c2d0808d19661f342ec89a1154501765e98bff00060e5c02e801d800e007202ec01104d6013c3ad8d471f4641b40ca90290cca02bc65783ca806f0004001903107060f44443835d007609ac01b878903723a0c095814503a60bf44a589490d8a2ffc5c581f9076a370c1868191109e363c65386fb07de01662f283848077000418583d117921024805403780060d7412b80f1006e176400e4037802209ac3c4894b17a62ffc3ad804f0bc63e8c2f685eb15fa053200ec001000609ac1e88029160237747d583f30a9e3e9c2f9805a8007000c02e8de900ba000c04a800300ba00dc00e805900fd00de00e803b00ba0074001834b0ba600da02ec05d0039025e52a837f147901fe1ba8a54804f15042cd8eb0803b0004001836b003a009c6f480ab0d6a07a403f80c71c4e025c39d8911016e149c38d8e01089611cc0e580f322cd02de00081e9248e01ec30b80fd22cd025e04b85270e361d5204bc0011c4e031c92385971aaa1db47a7407f8002007400180271bd202ac35a81e900ae435404a87cd06d6098403f80968157) (ReplayFast.packedGroup 6 0xdcc00d83a702322c840fa87911116150c010802301b22ffc1d7856908b6363a00dc01b002a1e042a0859b02a2053433d873e8053006c18580471eca1d7c29380808037000c00d83f704d60f9c1128205002a0de41b681b106e600cc0148e9f074d00ce003800f06e60fe42fb8d7712de25b44468bd306c21f5c2f38ed50bd209240888385076e1a4c36a8e248053000c003800f0ada00541bc83f706e608941fc81b106da154c01080cd075e13541d586c90bce00a44b0891b111a22b46c787d713ea10ec088803e8053001c1b983f91daa17a4014896f123622344568d071b1e1f5c21d887e8053003c07a401b802a00ec18580bf00aa44b45c28277008a0ea404e401581a204ec01580150efa1ce4032820d0202006c35d88ef0d8202aa00ac003000e04ec1f385d30006001c00a80f1044a08141fc813b04d6008401a850500ce450a010c0030dea03e43988078802b000c003813b07ce039c26a85d30006001c07380f9075e04a4023813b07ce081401580f1061608941fc826b01a200541d3850500ea2dbc8a1875912da0eec3948911023e34b407e893d0179006e31990ce801f000c1ed4007830a000e00d800f000e000c0728e450d96051200dc007001e04ac3628144800f008400d80410096001a010c01b0052030c007400780060104019807f0036044c0638021000e153c07b817302f630a40538052800f001c00dc01b008300a4130800e807319ec0bd40298082057c001835d0bb200ec0278021007603240018055170a02fc03f80950cf20c34014896900b6032c0878bcb08fa1ba4096892d08b200e2027c00300fe008404a80df016e041c0a9404181ca000a01ec1e700e100de06a812718520452007c003006e1024099812500fe003c01080950c5e08340208107026202ec0798d6501a61f2404f830320c618cc32982e718523fca01bc021006e0104058878b12920f3c007802115ea3a0c0018095007a21a40248e64807b05940108af5000602541ee803d1cca0a144714037801e00dc3e6826b00362ac4025c5d9007b00840438002806f00dc0078021000603946f440378082000c04a800f007a1e1c4a483cf0bb22ac401b80498226401a020c00f0037000c04a801b00fe284c063807b01aa04c405d80fb00821ff43518568808301fc0638a1300f603540988095200d00f6007803d0092010455885e301222b52024c041007a003c048800f018e0104001809507ba006c03f803d00421e1c4a98bf7130e25241e78b8b12a22f844a58bd300922ad45678a4314b62a9c8f08d69023248242f585ed0af60fbc409838508fe20e43d1923312ae04f412280d90d7a47e40988d65025d0126007867100421e1c4a483cf16062e2c12c85e30bf6134c60d8a3d1b0e31d46f58f8b1b210106018800e807b003c0198002806f00845518869147900ce04a801b0ce20acc38487310e0a3adc0ed86eb0d7a1c4c57984c4804f12dc2ce40118a82166c08e8026801f003c00880331cc90046010800f15ea000c00880b10f1625241e7834b1a1e02940e94033841a00460078037032200840088165025600f4019852f0082391405a8455193e252c4a88bff17de329c2e2800f0022059431e802115ea04ac0dc83190636176c37783a117b60512020c011008100ce31e800f0322008400881650256000c3d28041016239143c5894b12a62ffc5fb8ca70b8a00cc0108af502ca06e473285f1031e038c09e403d801e00440b281af001e04ac0088165006e0644135826f12962ffc65389491716074c74180210372000c05881f91b86213c1f7803d1c8a171402c403d80fe025401d806f017e19ec06f817b02a500de33c800302ba003c741802115ea04ac3988037000a028400f8e45016a095422a8949079e21a4732811b1b0900de007801102ca04ac13581d304de173c0578948802300440078037055e06440108af50006465c0af8e831c8a02d401e8145199a25244a983cf17ee01244348e648093000c03f808b026a006483181d1244e1c2a01ec00f1d0604ac0dc81d3007a11542fb8325109e252c4a48bff11b217542e2872d0802135c2df844f04261a4c43840118042003c57a80111cca0d2c7418543000604ac03f815f1c8a02d422a811912a62fdc02482210b820514026814103a201aa024c00f0256008457a8037002239940af80b51c8a11544a98bf712920f3c5c5811906963a0c0c88d69009218f40a28349009a088c0a083ef031a20e49194049801e3994741812b00422bd422a8949171635a41e78b030372074c142884f18ea042c15c8dea807b003c69481d2806f00840078af5000602543178e83006e052c0588e650fe621a201bc0c50005003e00791970005003e00787cd04d62b7401b803d19662b8c001807f0042293404a815f1542299403e8ccd009a47bc4a9820f17ee02ec06c80d5027e1c2c08c81d1157e418c3c08b370116166c6a1403d806e003c3e68add04d6008401e8041022e2992020c00300fe008404a814300760c2c0f98157208a1784081873b1b5d00f600787cd006e2b8c001807f0042293456e80950022057c5508abf14ca01f43c5804d023247bc4a9820f17ee40ec05d40378006003c13587cd0cf21cc4002801f196600962118025008203545e5401f832e01da00ec0952162020c2e340138a86025403f803b019e)) (q (ReplayFast.packedGroup 5 0x15c0568c2901ae079c05984bf06f202e42f98cd300e60892004c005013600040918048800b001c0018001071217640018007001e0d2c102836d00020e24006863d00160e9c008837902320eac257805500260fdc3648015000a02241d784d5084e1d9c2f58917123e0f3c4618f2500122e7a00ac003001e001c000838906e6013406e86c90a5a08940d883f9205e344c44786d517de23342f58b9e8027000418581470eba02e44884011800e000c00583a7001a0db4000802b00a20fdc1d580570d920234082807f01ae03bc0d885270896186400b80a909aa1d9a005c003001a0db400083890f02184c2a483ab095e04241bc801107ee0dcc364800b00260ebc07c8427123e2fdc46181ff1996146450484988027000c1d5801107ee04243098781000a0894001800706f215241a582050f3e171c0ad851d1ada166444c847f117e07fa005c003000e00341d5810906f200441fb804d06da1b241b98001095e18f41a582050712004c1d780f9084e17ac48b891f17162fdc461800b19962e7c09b83ef1199004e2a486130f0219e42ce84c302421dd2008c10900aa184c18581470ebe1d7448881e11739003600180070002018c1c440018006000450980c700f600dc04d803101de0fdc09880fb011e0814009800d0022079c1bc83a70ad2068c0fa847502de0892009c003000200dc50980ef0262023c10280fb018e026c018826b002601a40008037142603bc09880da8027000c07580f10086048469d8225074e11fc1fc80a2800300045948003000200541a5862f09aa465c0d8820d00060de41d3850500bd000600380030042006c04a8205002a0de41b6807f0756000400983a70c0a14d408c8c7511d623cc5ff882f01c20fdc0498373009a04fc06c80bb041e341c1d786790e62007c01240138042006c00a81350a82166c045840b0032004c017814c8027122c8718f988003001c00180210756006c03f801506f20db406285430002022400984d50b8200741fb8093122200f41b9804d00461da40138029041e0174327807b05f236ba014c5c1007a037c7de86150ea2167420e84b307a5009e2a185c1007a01fc00e809502f60f5c20580190762418c144807b004e19440a440238a8603a409c80388043000c00383e70ba6000c003800f002a0de401083a7023209ac1f3801b072e08141b68089010a0ebc26a801307ee0dcc1d5804d0d92179c011896112b6246c4158b8b2446171409f88df063e064c1c240238006001c007836d068217a407f82b1055a193a009c04700250086003800300361fb4000401b800600a41fb8225040a00541bc836d01260eac02681b107f2) (ReplayFast.packedGroup 1 0x5005a001c0018001071208142ec800300020e2400483a70a5a0034002809b07ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458061 : (runProg 6 (evenMask 217) (s2458061,get4 s2458061 0) p2458061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h46 h51 h58 h59 h61 h91 h96 h100 h115 h116 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458061 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3981,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1553 27),Z2392⟩,⟨⟨(R u7 Z287 7),Z3566,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4080,Z1019,Z1019⟩,Z1748,(R u121 Z2532 121)⟩,⟨⟨Z463,Z3754,Z463,Z463⟩,(R u120 Z1196 120),(R u7 Z1978 7),Z2770⟩,⟨⟨(R Z630 u69 69),Z3900,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1412 96),Z2198,(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z4001,Z866,Z866⟩,(R u96 Z1624 96),Z2416⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3602,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,(R Z4112 u100 100),Z1057,Z1057⟩,Z1822,Z2577⟩,⟨⟨Z501,Z3783,Z501,Z501⟩,(R u121 Z1249 121),(R Z2035 u56 56),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),Z2255,(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3477,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z4023,Z896,Z896⟩,(R u1 Z1655 1),(R u46 Z2439 46)⟩,⟨⟨(R u1 Z383 1),Z3656,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1097 70),Z4132,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1892,(R (R u115 Z2645 115) u116 116)⟩,⟨⟨(R Z552 u44 44),Z3839,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1295 u58 58),(R u121 Z2093 121),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z721 71),Z3941,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,(R u46 Z2283 46),Z3257⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3515,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z974,Z4045,Z974,Z974⟩,Z1701,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨Z433,Z3710,Z433,Z433⟩,⟨Z1132,Z4160,Z1132,Z1132⟩,(R u70 Z1935 70),(R Z2724 u61 61)⟩,⟨⟨Z596,Z3876,Z596,Z596⟩,(R (R u27 Z1344 27) u59 59),Z2158,(R u57 Z2926 57)⟩,⟨⟨(R u96 Z775 96),Z3961,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1517,(R u46 Z2340 46),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z835 65),Z3987,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1564 96),Z2396⟩,⟨⟨(R u7 Z296 7),Z3572,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4085,Z1032,Z1032⟩,(R u115 Z1784 115),Z2548⟩,⟨⟨Z472,Z3759,Z472,Z472⟩,(R u120 (R u96 Z1204 96) 120),(R u71 Z1993 71),(R u120 Z2780 120)⟩,⟨⟨(R u6 Z641 6),Z3904,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,Z2205,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3433,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z4009,Z873,Z873⟩,(R u96 Z1634 96),Z2422⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3613,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z4116,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1852,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z521 u91 91),Z3806,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1261 121),(R Z2059 u100 100),Z2806⟩,⟨⟨(R u7 Z691 7),Z3924,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,Z2262,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),Z4029,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1670 65),(R u46 Z2450 46)⟩,⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,(R Z1902 u69 69),Z2663⟩,⟨⟨Z568,Z3858,Z568,Z568⟩,Z1307,(R u121 Z2102 121),(R u115 Z2849 115)⟩,⟨⟨(R u71 Z729 71),Z3945,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R (R Z2326 u110 110) u125 125),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3522,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,(R Z4051 u100 100),Z978,Z978⟩,Z1710,(R u57 Z2497 57)⟩,⟨⟨Z442,Z3716,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4167,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1947 70),Z2736⟩,⟨⟨Z607,Z3880,Z607,Z607⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2168 u110 110) u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u96 Z784 96),Z3965,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1522 96),(R u46 Z2345 46),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3993,Z847,Z847⟩,Z1576,Z2404⟩,⟨⟨(R u71 Z302 71),Z3578,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,(R Z4102 u100 100),Z1041,Z1041⟩,Z1800,Z2557⟩,⟨⟨(R u27 Z477 27),Z3769,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1223 57),(R u71 Z2000 71),Z2784⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1420 96),Z2218,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z4013,Z880,Z880⟩,(R (R u96 Z1638 96) u128 128),Z2429⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3635,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z4122,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1874 u5 5),(R u115 Z2636 115)⟩,⟨⟨Z527,Z3820,Z527,Z527⟩,Z1277,(R u57 Z2072 57),(R u120 (R u115 Z2833 115) 120)⟩,⟨⟨(R u7 Z700 7),Z3930,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),(R Z2271 u100 100),Z3220⟩⟩,⟨⟨⟨Z163,Z3500,Z163,Z163⟩,⟨(R u115 Z931 115),Z4034,(R u115 Z931 115),(R u115 Z931 115)⟩,(R u65 Z1679 65),Z2468⟩,⟨⟨(R u65 Z408 65),Z3691,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z4144,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u46 (R u6 Z1914 6) 46),Z2704⟩,⟨⟨Z575,Z3862,Z575,Z575⟩,(R Z1318 u122 122),(R u121 Z2109 121),(R u120 Z2895 120)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,(R u96 Z1508 96),(R u46 Z2331 46),Z3270⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3540,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1000 u116 116),Z4055,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1724,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z448,Z3722,Z448,Z448⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R Z2751 u125 125)⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,(R u27 Z1379 27),Z2185,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z798 1),Z3973,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1532,(R u46 Z2353 46),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3410,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3997,Z856,Z856⟩,(R u96 Z1616 96),Z2412⟩,⟨⟨(R u71 Z310 71),Z3593,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),(R Z4106 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1806,(R Z2565 u58 58)⟩,⟨⟨(R u27 Z484 27),Z3776,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1231 27) 57),Z2011,(R u120 Z2790 120)⟩,⟨⟨(R u70 Z664 70),(R Z3916 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,Z2222,Z3158⟩⟩,⟨⟨⟨Z88,Z3469,Z88,Z88⟩,⟨Z889,Z4018,Z889,Z889⟩,(R u1 Z1647 1),Z2433⟩,⟨⟨(R u1 Z373 1),Z3651,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4127,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1884,(R (R u115 Z2641 115) u116 116)⟩,⟨⟨Z538,Z3830,Z538,Z538⟩,(R Z1291 u58 58),(R u57 Z2080 57),(R u120 (R u115 Z2837 115) 120)⟩,⟨⟨(R u7 Z706 7),Z3936,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),Z2276,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3509,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z4039,Z954,Z954⟩,Z1687,(R Z2483 u110 110)⟩,⟨⟨Z421,Z3701,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4150,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1921 6),Z2713⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,(R u27 Z1328 27),Z2126,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u96 Z768 96),Z3957,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1512,(R u46 Z2335 46),Z3319⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3548,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4061,Z1004,Z1004⟩,(R Z1741 u100 100),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z454,Z3737,Z454,Z454⟩,Z1163,(R u7 Z1973 7),Z2759⟩,⟨⟨Z622,Z3896,Z622,Z622⟩,Z1389,(R (R Z2193 u44 44) u59 59),(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨(R u1 Z811 1),Z3977,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1547 27),Z2387,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3982,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1558 u32 32),Z2393⟩,⟨⟨(R u7 Z292 7),Z3568,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1022,Z4081,Z1022,Z1022⟩,Z1751,Z2541⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,(R u120 (R u96 Z1198 96) 120),Z1979,Z2771⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,(R u96 Z1413 96),Z2201,Z3052⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z4002,Z868,Z868⟩,(R u96 Z1625 96),Z2418⟩,⟨⟨Z315,Z3603,Z315,Z315⟩,⟨(R u6 Z1060 6),Z4113,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1823 u44 44),Z2586⟩,⟨⟨Z504,Z3801,Z504,Z504⟩,(R u121 Z1251 121),(R u120 Z2040 120),Z2796⟩,⟨⟨(R Z682 u110 110),Z3921,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1454 u61 61),Z2256,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3479,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4024,Z897,Z897⟩,(R u1 Z1656 1),Z2443⟩,⟨⟨(R u1 Z386 1),Z3658,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1100 70),Z4133,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1895,(R u115 Z2646 115)⟩,⟨⟨(R Z553 u44 44),Z3840,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1300,(R u121 Z2096 121),(R u115 Z2843 115)⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R Z2302 u61 61),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3517,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z975,Z4046,Z975,Z975⟩,Z1704,Z2488⟩,⟨⟨Z434,Z3712,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4161,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1938 70),(R Z2725 u61 61)⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2164 u110 110) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u96 Z777 96),Z3962,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1518 96),(R u46 Z2341 46),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3384,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z837 65),Z3988,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1569 96),Z2398⟩,⟨⟨(R u7 Z297 7),Z3574,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z4087,Z1035,Z1035⟩,(R u115 Z1786 115),Z2551⟩,⟨⟨Z473,Z3760,Z473,Z473⟩,(R u120 (R u96 Z1207 96) 120),(R u71 Z1994 71),(R u120 Z2781 120)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3905,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1417,Z2213,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3434,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z4010,Z875,Z875⟩,(R (R u96 Z1635 96) u128 128),Z2424⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3620,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4118,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1860,(R Z2592 u122 122)⟩,⟨⟨(R Z524 u91 91),Z3816,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1263 u91 91),Z2064,Z2820⟩,⟨⟨(R u7 Z694 7),Z3925,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,Z2265,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨(R u27 Z903 27),Z4030,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1673 65),(R u46 Z2451 46)⟩,⟨⟨(R u65 Z402 65),Z3684,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z4139,Z1110,Z1110⟩,(R Z1904 u69 69),Z2667⟩,⟨⟨Z569,Z3859,Z569,Z569⟩,Z1309,(R u121 Z2104 121),(R u115 Z2850 115)⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1502 u32 32),(R (R Z2327 u110 110) u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3524,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z4052,Z980,Z980⟩,Z1715,(R u57 Z2505 57)⟩,⟨⟨Z443,Z3718,Z443,Z443⟩,(R u71 Z1148 71),(R u70 Z1950 70),(R Z2747 u125 125)⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,Z1375,(R (R Z2169 u110 110) u122 122),(R u121 Z2937 121)⟩,⟨⟨Z787,Z3966,Z787,Z787⟩,(R u96 Z1523 96),(R u46 Z2346 46),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3994,Z849,Z849⟩,(R Z1586 u91 91),Z2409⟩,⟨⟨(R u71 Z303 71),Z3579,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,(R Z4103 u100 100),Z1043,Z1043⟩,Z1802,Z2560⟩,⟨⟨Z478,Z3773,Z478,Z478⟩,(R u57 Z1225 57),(R u71 Z2002 71),Z2785⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3911,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1421,Z2219,(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z4014,Z882,Z882⟩,(R (R u96 Z1639 96) u128 128),Z2430⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3641,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z4123,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1880,(R u115 Z2638 115)⟩,⟨⟨Z529,Z3823,Z529,Z529⟩,Z1280,(R u57 Z2074 57),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z701 7),Z3933,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),(R Z2273 u100 100),Z3221⟩⟩,⟨⟨⟨Z164,Z3501,Z164,Z164⟩,⟨(R u115 Z937 115),(R Z4036 u100 100),(R u115 Z937 115),(R u115 Z937 115)⟩,(R u65 Z1681 65),Z2470⟩,⟨⟨(R u65 Z409 65),Z3692,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z4145,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1915 6),Z2707⟩,⟨⟨Z576,Z3863,Z576,Z576⟩,(R Z1319 u122 122),Z2117,(R u120 Z2901 120)⟩,⟨⟨Z746,Z3952,Z746,Z746⟩,(R u96 Z1509 96),(R u46 Z2332 46),Z3276⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3545,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1001 u116 116),Z4056,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1725,(R u121 Z2519 121)⟩,⟨⟨Z450,Z3724,Z450,Z450⟩,(R u71 Z1155 71),(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,(R u27 Z1383 27),Z2188,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z802 1),Z3974,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,Z2382,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3998,Z858,Z858⟩,(R u96 Z1618 96),Z2413⟩,⟨⟨(R u71 Z311 71),Z3596,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),(R Z4108 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1815,(R Z2566 u58 58)⟩,⟨⟨(R u27 Z490 27),Z3778,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1232 27) 57),Z2016,(R u120 Z2791 120)⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),Z2250,(R u46 Z3172 46)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,(R Z4020 u100 100),Z892,Z892⟩,(R u1 Z1649 1),Z2434⟩,⟨⟨(R u1 Z376 1),Z3652,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z4129,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1886,(R (R u115 Z2642 115) u116 116)⟩,⟨⟨(R Z549 u44 44),Z3833,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1292 u58 58),(R u57 Z2081 57),(R u120 (R u115 Z2838 115) 120)⟩,⟨⟨(R u71 Z714 71),Z3937,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u46 Z2278 46),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3510,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z967,Z4040,Z967,Z967⟩,Z1693,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z424,Z3706,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4151,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u46 (R u6 Z1923 6) 46),Z2719⟩,⟨⟨Z580,Z3873,Z580,Z580⟩,(R u27 Z1334 27),(R u46 Z2135 46),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z769,Z3958,Z769,Z769⟩,Z1513,(R u46 Z2336 46),Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3550,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1008,Z4062,Z1008,Z1008⟩,(R Z1742 u100 100),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z457,Z3743,Z457,Z457⟩,Z1164,(R u7 Z1974 7),Z2760⟩,⟨⟨Z625,Z3897,Z625,Z625⟩,Z1390,(R (R Z2194 u44 44) u59 59),(R u121 Z3028 121)⟩,⟨⟨Z814,Z3978,Z814,Z814⟩,Z1549,Z2388,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3983,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1562 96),Z2394⟩,⟨⟨(R u7 Z293 7),Z3569,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1025 u5 5),Z4082,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1769 u51 51),Z2545⟩,⟨⟨Z468,Z3757,Z468,Z468⟩,(R u96 Z1200 96),(R u71 Z1988 71),(R Z2776 u56 56)⟩,⟨⟨(R u6 Z635 6),Z3902,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1414 96),Z2202,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z4005,Z870,Z870⟩,(R u96 Z1627 96),Z2419⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3606,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4114,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1824 u44 44),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z507,Z3803,Z507,Z507⟩,(R u121 Z1252 121),(R u120 Z2045 120),Z2797⟩,⟨⟨Z686,Z3922,Z686,Z686⟩,Z1456,Z2259,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3483,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z4025,Z898,Z898⟩,(R u1 Z1658 1),Z2444⟩,⟨⟨Z391,Z3661,Z391,Z391⟩,⟨(R u70 Z1102 70),Z4135,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1900 u69 69),Z2661⟩,⟨⟨Z556,Z3841,Z556,Z556⟩,Z1301,(R u121 Z2098 121),(R u115 Z2844 115)⟩,⟨⟨(R u71 Z726 71),Z3943,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R (R Z2323 u110 110) u125 125),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3519,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z4047,Z976,Z976⟩,Z1705,(R u57 Z2493 57)⟩,⟨⟨Z437,Z3713,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4165,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1941 70),(R Z2726 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3878,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2166 u110 110) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z778,Z3963,Z778,Z778⟩,(R u96 Z1519 96),(R u46 Z2342 46),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,(R Z3991 u100 100),Z840,Z840⟩,(R u96 Z1570 96),Z2399⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3575,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4088,Z1037,Z1037⟩,(R u115 Z1789 115),Z2553⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,Z1216,(R u71 Z1997 71),(R u120 Z2782 120)⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1418 96),Z2214,(R (R Z3078 u44 44) u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3437,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z4011,Z876,Z876⟩,(R (R u96 Z1636 96) u128 128),Z2425⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3629,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z4120,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1866,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z525 u91 91),Z3817,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1269,(R u57 Z2067 57),Z2821⟩,⟨⟨(R u7 Z695 7),Z3926,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,Z2268,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨(R Z921 u51 51),Z4031,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u65 Z1675 65),(R Z2460 u44 44)⟩,⟨⟨(R u65 Z403 65),Z3689,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1113 7),Z4140,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,Z2700⟩,⟨⟨Z571,Z3860,Z571,Z571⟩,Z1312,(R u121 Z2106 121),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1505 u32 32),(R Z2328 u125 125),Z3265⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3525,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4053,Z998,Z998⟩,Z1716,(R u57 Z2506 57)⟩,⟨⟨Z446,Z3719,Z446,Z446⟩,(R u71 Z1150 71),(R Z1952 u110 110),(R Z2748 u125 125)⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,(R u27 Z1377 27),Z2170,(R u121 Z2938 121)⟩,⟨⟨Z792,Z3969,Z792,Z792⟩,Z1525,(R u46 Z2348 46),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3401,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3995,Z850,Z850⟩,(R u96 Z1614 96),Z2410⟩,⟨⟨(R u71 Z308 71),Z3589,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,(R Z4104 u100 100),Z1045,Z1045⟩,Z1803,(R Z2562 u58 58)⟩,⟨⟨(R u27 Z480 27),Z3774,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1226 57),(R u71 Z2003 71),Z2787⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3912,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1425 u91 91),Z2220,(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z4015,Z884,Z884⟩,Z1640,Z2431⟩,⟨⟨Z368,Z3642,Z368,Z368⟩,⟨(R u6 Z1077 6),Z4124,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1881,(R u115 Z2639 115)⟩,⟨⟨Z532,Z3824,Z532,Z532⟩,Z1286,(R u57 Z2076 57),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),(R Z2274 u100 100),Z3231⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3505,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z945 u91 91),Z4037,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1682 65),Z2479⟩,⟨⟨(R u65 Z411 65),Z3696,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z4146,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1918 6),Z2710⟩,⟨⟨Z577,Z3864,Z577,Z577⟩,(R Z1320 u122 122),(R u46 Z2122 46),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R Z760 u32 32),(R Z3955 u100 100),(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1510 96),(R u46 Z2333 46),Z3317⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1002 u116 116),Z4058,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1727,(R u121 Z2522 121)⟩,⟨⟨Z451,Z3733,Z451,Z451⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z2753⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,(R u27 Z1384 27),(R (R Z2191 u44 44) u59 59),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1545 27),Z2383,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3999,Z860,Z860⟩,(R u96 Z1619 96),Z2414⟩,⟨⟨(R u71 Z312 71),Z3598,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),(R Z4110 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1820 u44 44),(R Z2567 u58 58)⟩,⟨⟨(R u27 Z493 27),Z3780,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1234 57),Z2022,(R u120 Z2792 120)⟩,⟨⟨(R u70 Z670 70),Z3918,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u61 61),Z2252,Z3173⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3471,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z4021,Z894,Z894⟩,(R u1 Z1650 1),Z2435⟩,⟨⟨(R u1 Z377 1),Z3653,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z4130,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1889,(R (R u115 Z2643 115) u116 116)⟩,⟨⟨(R Z550 u44 44),Z3835,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1293 u58 58),(R u57 Z2083 57),(R u120 (R u115 Z2839 115) 120)⟩,⟨⟨(R u71 Z717 71),Z3938,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,(R u46 Z2280 46),(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3512,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z4041,Z972,Z972⟩,Z1696,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z425,Z3707,Z425,Z425⟩,⟨(R u7 Z1129 7),Z4152,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1924 6),(R Z2721 u61 61)⟩,⟨⟨Z586,Z3874,Z586,Z586⟩,(R u27 Z1336 27),(R (R Z2141 u44 44) u58 58),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u96 Z771 96),Z3959,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1514,(R u46 Z2337 46),Z3321⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3563,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,(R Z4078 u100 100),Z1013,Z1013⟩,(R Z1745 u100 100),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z459,Z3746,Z459,Z459⟩,(R (R Z1187 u32 32) u56 56),(R u7 Z1976 7),Z2761⟩,⟨⟨(R Z627 u69 69),Z3898,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R (R Z2195 u44 44) u59 59),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R u65 Z821 65),Z3979,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,Z2389,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z832 65),Z3984,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1563 96),Z2395⟩,⟨⟨(R u7 Z295 7),Z3570,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4083,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1772 u51 51),Z2547⟩,⟨⟨Z469,Z3758,Z469,Z469⟩,(R u120 Z1202 120),(R u71 Z1991 71),(R Z2777 u56 56)⟩,⟨⟨(R u6 Z638 6),Z3903,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,Z2203,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨Z35,Z3432,Z35,Z35⟩,⟨Z872,Z4006,Z872,Z872⟩,(R u96 Z1630 96),Z2421⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3610,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z4115,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1825 u44 44),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z513,Z3805,Z513,Z513⟩,(R u121 Z1260 121),(R u120 Z2051 120),Z2804⟩,⟨⟨(R u7 Z688 7),Z3923,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,Z2261,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z4027,Z899,Z899⟩,Z1661,Z2445⟩,⟨⟨(R u65 Z396 65),Z3663,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z4137,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1901 u69 69),Z2662⟩,⟨⟨Z564,Z3854,Z564,Z564⟩,Z1303,(R u121 Z2100 121),(R u115 Z2845 115)⟩,⟨⟨(R u71 Z727 71),Z3944,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,(R (R Z2325 u110 110) u125 125),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3521,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z977,Z4049,Z977,Z977⟩,Z1707,(R u57 Z2496 57)⟩,⟨⟨Z440,Z3715,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4166,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1944 70),Z2729⟩,⟨⟨(R Z602 u5 5),Z3879,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1347 27) u59 59),(R Z2167 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u96 Z781 96),Z3964,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1520 96),(R u46 Z2343 46),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3386,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,(R Z3992 u100 100),Z845,Z845⟩,Z1575,Z2401⟩,⟨⟨(R u71 Z301 71),Z3577,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z4089,Z1039,Z1039⟩,(R Z1794 u100 100),Z2554⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1999 71),(R u120 Z2783 120)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3907,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u96 Z1419 96),Z2217,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3439,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z4012,Z878,Z878⟩,(R (R u96 Z1637 96) u128 128),Z2427⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3633,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z4121,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1869,(R u115 Z2633 115)⟩,⟨⟨(R Z526 u91 91),Z3818,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1274,(R u57 Z2070 57),(R (R Z2829 u51 51) u56 56)⟩,⟨⟨(R u7 Z697 7),Z3929,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,(R Z2270 u100 100),Z3211⟩⟩,⟨⟨⟨Z162,Z3498,Z162,Z162⟩,⟨(R u115 Z928 115),Z4032,(R u115 Z928 115),(R u115 Z928 115)⟩,(R u65 Z1676 65),Z2466⟩,⟨⟨(R u65 Z405 65),Z3690,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4142,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1912 6),Z2701⟩,⟨⟨Z574,Z3861,Z574,Z574⟩,(R Z1317 u122 122),(R u121 Z2107 121),(R u120 Z2889 120)⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,(R Z1507 u32 32),(R u46 Z2330 46),Z3267⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3536,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z999 u116 116),Z4054,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1718,(R Z2511 u51 51)⟩,⟨⟨Z447,Z3721,Z447,Z447⟩,(R u71 Z1152 71),Z1958,(R Z2750 u125 125)⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,(R u27 Z1378 27),Z2183,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z795 1),Z3970,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,(R u46 Z2351 46),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3408,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3996,Z854,Z854⟩,(R u96 Z1615 96),Z2411⟩,⟨⟨(R u71 Z309 71),Z3591,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,(R Z4105 u100 100),Z1048,Z1048⟩,Z1805,(R Z2563 u58 58)⟩,⟨⟨Z481,Z3775,Z481,Z481⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2004 71),Z2788⟩,⟨⟨(R u70 Z661 70),(R Z3915 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2221,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z4016,Z886,Z886⟩,(R u1 Z1644 1),Z2432⟩,⟨⟨(R u1 Z370 1),Z3645,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4125,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1883,(R u115 Z2640 115)⟩,⟨⟨Z533,Z3825,Z533,Z533⟩,Z1290,(R u57 Z2078 57),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z704 7),Z3935,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),(R Z2275 u100 100),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3508,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z951,Z4038,Z951,Z951⟩,(R u65 Z1685 65),(R (R Z2482 u110 110) u128 128)⟩,⟨⟨Z417,Z3697,Z417,Z417⟩,⟨(R u7 Z1124 7),Z4148,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u46 (R u6 Z1920 6) 46),Z2712⟩,⟨⟨Z578,Z3866,Z578,Z578⟩,(R Z1321 u122 122),(R u46 Z2124 46),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R Z763 u32 32),(R Z3956 u100 100),(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1511 96),(R u46 Z2334 46),Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3547,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1003 u116 116),Z4060,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1736,(R u121 Z2523 121)⟩,⟨⟨Z453,Z3735,Z453,Z453⟩,Z1158,(R u7 Z1971 7),Z2758⟩,⟨⟨Z619,Z3895,Z619,Z619⟩,(R u27 Z1385 27),(R Z2192 u44 44),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z806 1),Z3976,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1546 27),Z2385,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z4000,Z863,Z863⟩,(R u96 Z1621 96),Z2415⟩,⟨⟨(R u71 Z313 71),Z3599,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),(R Z4111 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1821 u44 44),Z2573⟩,⟨⟨Z496,Z3782,Z496,Z496⟩,(R u57 Z1235 57),(R Z2034 u56 56),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z673 70),Z3919,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1452 u61 61),Z2253,(R u46 Z3174 46)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z4022,Z895,Z895⟩,(R u1 Z1653 1),(R u46 Z2437 46)⟩,⟨⟨(R u1 Z379 1),Z3654,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4131,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1890,(R (R u115 Z2644 115) u116 116)⟩,⟨⟨(R Z551 u44 44),Z3837,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1294 u58 58),Z2086,(R u120 Z2840 120)⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,(R u46 Z2281 46),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3514,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z973,Z4043,Z973,Z973⟩,Z1699,(R Z2486 u128 128)⟩,⟨⟨Z431,Z3708,Z431,Z431⟩,⟨(R u7 Z1130 7),Z4159,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u46 (R u6 Z1925 6) 46),(R Z2722 u61 61)⟩,⟨⟨Z590,Z3875,Z590,Z590⟩,(R u27 Z1339 27),Z2145,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z772,Z3960,Z772,Z772⟩,Z1516,(R u46 Z2339 46),Z3323⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3564,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1017,Z4079,Z1017,Z1017⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨Z460,Z3749,Z460,Z460⟩,(R u96 Z1194 96),(R u7 Z1977 7),Z2762⟩,⟨⟨(R Z628 u69 69),Z3899,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R Z2196 u59 59),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z824 65),Z3980,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1552 27),Z2390,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458061 ok2458061)
