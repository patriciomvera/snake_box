import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2468484 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754603065534) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 12416524441) (lf 117112149942421)) (node (node (lf 385031) (lf 3440925) (lf 385031) (lf 385031)) (node (lf 97318121824421) (lf 15436226662) (lf 97318121824421) (lf 97318121824421)) (lf 11732412989545260630046) (lf 1040415)) (node (node (lf 7822122132367603810436) (lf 3227973) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (lf 46734412161093) (lf 16040878283)) (node (node (lf 102815008776339) (lf 3375473) (lf 102815008776339) (lf 102815008776339)) (lf 101716973740181) (lf 15906513101) (lf 1657386792661942320))) (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 11275395112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105016045559963) (lf 119311441748119)) (node (node (lf 270353) (lf 3227943) (lf 270353) (lf 270353)) (node (lf 32438613270563) (lf 119856968712216) (lf 32438613270563) (lf 32438613270563)) (lf 140200551866527) (lf 1892579)) (node (node (lf 100615985504407) (lf 3178833) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702701) (lf 14227898452) (lf 11879702701) (lf 11879702701)) (lf 56630151028807) (lf 68726792429613)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (lf 34638307680295) (lf 13893198023) (lf 9445818463007429755056))) (node (node (node (lf 1237127) (lf 3227913) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 1106020) (lf 56628540203047) (lf 56628540203047)) (lf 68723570860085) (lf 1794139)) (node (node (lf 10134659219) (lf 3211569) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 131952670539816) (lf 4094009387) (lf 4094009387)) (lf 17248526513) (lf 61029808136231)) (node (node (lf 18143619751945) (lf 3539287) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691405331) (lf 136354072559706) (lf 3691405331) (lf 3691405331)) (lf 44535120453701) (lf 69826572574799)) (node (node (lf 4228112407) (lf 3441023) (lf 4228112407) (lf 4228112407)) (lf 828762948696850582) (lf 131955422757008) (lf 141303956185273))) (node (node (node (lf 630813) (lf 3195157) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 12080783412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12685058221) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 3211577) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 102266795671606) (lf 15906218149) (lf 15906218149)) (lf 6644359235) (lf 1044962122311188646)) (node (node (lf 7969822190145161576596) (lf 3359079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638579221) (lf 139654620758136) (lf 31339638579221) (lf 31339638579221)) (lf 14698520779) (lf 17114718439)) (node (node (lf 10805829785) (lf 12080685108) (lf 10805829785) (lf 10805829785)) (lf 12416639157) (lf 14698602707) (lf 141304224522429)))) (node (node (node (node (lf 548883) (lf 17249067261) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 16644087928) (lf 15235113123) (lf 15235113123)) (lf 9150418326558640242840) (lf 121510330671253)) (node (node (lf 1302673) (lf 3244321) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 16644186232) (lf 128105521160359) (lf 128105521160359)) (lf 12819325103) (lf 8523571231)) (node (node (lf 1237015) (lf 3211591) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (lf 97926090784102505085681668) (lf 130857723248842)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973625493) (lf 8707854109071898132676) (lf 141303419363561))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 12214919222) (lf 99517413531813) (lf 99517413531813)) (lf 105015911276715) (lf 118761685926038)) (node (node (lf 1319057) (lf 3408169) (lf 1319057) (lf 1319057)) (node (lf 11745468587) (lf 136349643374616) (lf 11745468587) (lf 11745468587)) (lf 12819341497) (lf 1859747)) (node (node (lf 118208171532435) (lf 3342675) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879686313) (lf 138552693194836) (lf 11879686313) (lf 11879686313)) (lf 56630687948871) (lf 16980517101)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 11437260579666835947558) (lf 1712209) (lf 203416228479026))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 16107233392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 68723570810909) (lf 121510733439131)) (node (node (lf 10403111059) (lf 3391797) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 100067638165556) (lf 7315267629) (lf 7315267629)) (lf 17248428193) (lf 1612349146650951718)) (node (node (lf 10330428896601853558792) (lf 3408225) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550840499) (lf 16107044964) (lf 12550840499) (lf 12550840499)) (lf 1477224663142154308) (lf 13503521126143398363182)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 31339772813353) (lf 5704933443) (lf 140754200363192))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 31338833174565) (lf 12483436602) (lf 31338833174565) (lf 31338833174565)) (lf 16980091037) (lf 995415378645057692)) (node (node (lf 83417800140907063963435012) (lf 3391803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (lf 15235326147) (lf 136904835915945)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (lf 33538930286629) (lf 14698504387) (lf 17114718383)) (node (node (lf 2617548835) (lf 12483338298) (lf 2617548835) (lf 2617548835)) (lf 12416639145) (lf 14698569875) (lf 140754468700348)))) (node (node (node (node (lf 1335429) (lf 141304224751857) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 17046741118) (lf 55528088969251) (lf 55528088969251)) (lf 33539064487963) (lf 990909030104334484)) (node (node (lf 1433735) (lf 3391779) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 17046839422) (lf 128105521225897) (lf 128105521225897)) (lf 12819292319) (lf 23622975520)) (node (node (lf 47832446984211) (lf 3375433) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 819272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 112163408068740) (lf 130857051963562)) (node (node (lf 2214830107) (lf 3424627) (lf 2214830107) (lf 2214830107)) (lf 846777897163571348) (lf 7449747535) (lf 132507057856689))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 1105992) (lf 1368103) (lf 1368103)) (lf 855787295844221098) (lf 136903762043093)) (node (node (lf 1543675923) (lf 3522857) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 100066832859176) (lf 102816082649251) (lf 102816082649251)) (lf 12819308721) (lf 59930162274341)) (node (node (lf 7895918115861830975622) (lf 3473749) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 126458199326806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211393151171) (lf 16980484269)) (node (node (lf 14832607389) (lf 3416479) (lf 14832607389) (lf 14832607389)) (lf 11437260579116744491030) (lf 62127843418185) (lf 15168323762))) (node (node (node (lf 684626317392527492) (lf 3162383) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100617059377319) (lf 16912539772) (lf 100617059377319) (lf 100617059377319)) (lf 12685107373) (lf 120960977617050)) (node (node (lf 14161240211) (lf 3522869) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 1153025970829394080) (lf 131407277777095)) (node (node (lf 84122774184073) (lf 3514795) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388643) (lf 131956831289446) (lf 12282388643) (lf 12282388643)) (lf 1477224663142137864) (lf 17114734831)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 66524279136297) (lf 5839151123) (lf 2072701))) (node (node (node (lf 1679493) (lf 3424537) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 14228267092) (lf 26940786647049) (lf 26940786647049)) (lf 1564735) (lf 745559)) (node (node (lf 117108257235091) (lf 3277117) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (lf 15235375299) (lf 136355080093864)) (node (node (lf 50031738707987) (lf 3244397) (lf 50031738707987) (lf 50031738707987)) (lf 93089501971846011145191444) (lf 7315529805) (lf 1974385)) (node (node (lf 3422871587) (lf 14228168788) (lf 3422871587) (lf 3422871587)) (lf 136901614297257) (lf 1531270608053633044) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 1157564759124410608) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 1187975) (lf 55528894308389) (lf 55528894308389)) (lf 11584834534455804051482) (lf 47834326425623)) (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 102264782405656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309487) (lf 6778806307)) (node (node (lf 84023517546408279781031942) (lf 3490121) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11215841098488869093392) (lf 16912449608) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1630279) (lf 62129722662957)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 1499191) (lf 909391) (lf 9445818464107210014896))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 14362402902) (lf 56628003282983) (lf 56628003282983)) (lf 855786745484361882) (lf 136354006221012)) (node (node (lf 1812127763) (lf 3260715) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 117659019165736) (lf 837765199746654370) (lf 837765199746654370)) (lf 17248542881) (lf 13134568224772871192612)) (node (node (lf 18143619768341) (lf 3408215) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 139652339056726) (lf 3557187619) (lf 3557187619)) (lf 963883583311200390) (lf 1957999)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 105015642742935) (lf 132505178595533) (lf 25233924152))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 10201735192) (lf 127005338427555) (lf 127005338427555)) (lf 103916399665309) (lf 121510733455565)) (node (node (lf 46730922074131) (lf 3473719) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 131953475846196) (lf 11879686309) (lf 11879686309)) (lf 4765294659) (lf 131407143297191)) (node (node (lf 119309428007063) (lf 3424613) (lf 119309428007063) (lf 119309428007063)) (node (lf 6863008549520194945170) (lf 136355548954736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410416455883) (lf 132507192058063)) (node (node (lf 2214846489) (lf 10201636888) (lf 2214846489) (lf 2214846489)) (lf 66524279119897) (lf 14430150867) (lf 208915598770236))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920688686960707141640) (lf 14630920282) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 69823216705583) (lf 712783)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (lf 55530236715075) (lf 16040960171)) (node (node (lf 120407194837147) (lf 3211631) (lf 120407194837147) (lf 120407194837147)) (lf 11363464594523139899412) (lf 14832738507) (lf 1657386792662171728)) (node (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 16711622837) (lf 186922681532436) (lf 17181958382))))) (node (node (node (node (node (lf 286725) (lf 17114710206) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 16107044869) (lf 12013854883) (lf 12013854883)) (lf 16711622825) (lf 121510599237829)) (node (node (lf 647199) (lf 3490077) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 16107044881) (lf 128104447402149) (lf 128104447402149)) (lf 11732696719070832476190) (lf 6107619407)) (node (node (lf 7822230218758660702340) (lf 3293509) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 55530505183301) (lf 16040878251)) (node (node (lf 120407194820755) (lf 3408241) (lf 120407194820755) (lf 120407194820755)) (lf 103915996995733) (lf 14832738501) (lf 1657386792527724592))) (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 12080021511) (lf 95119098552483) (lf 95119098552483)) (lf 103916399648939) (lf 119311441649815)) (node (node (lf 401425) (lf 3260711) (lf 401425) (lf 401425)) (node (lf 1342097980676988962) (lf 10201366552) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 140200551833775) (lf 15504007363)) (node (node (lf 118208171548823) (lf 3162451) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702697) (lf 126458065109076) (lf 11879702697) (lf 11879702697)) (lf 56630687899719) (lf 13429734148748914294828)) (node (node (lf 12684861595) (lf 3473785) (lf 12684861595) (lf 12684861595)) (lf 34638307680279) (lf 16040714443) (lf 811091))) (node (node (node (lf 1368199) (lf 3293449) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 15435874311) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570860077) (lf 6107586587)) (node (node (lf 10403094675) (lf 3309873) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 136350717116456) (lf 7315234859) (lf 7315234859)) (lf 17248526497) (lf 1612349146651181126)) (node (node (lf 31338296188937) (lf 3359067) (lf 31338296188937) (lf 31338296188937)) (node (lf 3959840803) (lf 138553095848026) (lf 3959840803) (lf 3959840803)) (lf 40136939708425) (lf 69826572574767)) (node (node (lf 253975) (lf 3473791) (lf 253975) (lf 253975)) (lf 855785096552431766) (lf 1728595) (lf 141303956054201))) (node (node (node (lf 630829) (lf 3227925) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 12214255633) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12685058205) (lf 139103053717709)) (node (node (lf 46731190542357) (lf 3277113) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 12214403126) (lf 15906349229) (lf 15906349229)) (lf 97322144410151951708749891) (lf 1071983720075411622)) (node (node (lf 7969822186296669536392) (lf 3408231) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834789) (lf 139654889193596) (lf 33538661834789) (lf 33538661834789)) (lf 120410416439491) (lf 16040911055)) (node (node (lf 10805813401) (lf 12214255621) (lf 10805813401) (lf 10805813401)) (lf 101717107974313) (lf 14430134467) (lf 139104127525053)))) (node (node (node (node (lf 548899) (lf 141304358969585) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 16912449541) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1531963) (lf 990910679573217476)) (node (node (lf 1433745) (lf 3277089) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 16912449553) (lf 97318121808009) (lf 97318121808009)) (lf 12819325087) (lf 8523538511)) (node (node (lf 30238247673875) (lf 3227975) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 14227767368) (lf 12819226791) (lf 12819226791)) (lf 97926681079912863791333380) (lf 130857723248810)) (node (node (lf 981871590655615122) (lf 3506545) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996881045) (lf 1695823) (lf 132507192074417))) (node (node (node (lf 565253) (lf 3293443) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 12482723847) (lf 774711505958748292) (lf 774711505958748292)) (lf 105015911276699) (lf 972895731106496662)) (node (node (lf 1450129) (lf 3424553) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 138548666662936) (lf 102815948431523) (lf 102815948431523)) (lf 12819341489) (lf 59930162520133)) (node (node (lf 118209782145171) (lf 3375445) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 139652204838996) (lf 132503030833321) (lf 132503030833321)) (lf 98530627489893313900199942) (lf 16175177933)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 11437260579666835947542) (lf 5436465225) (lf 1859795))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 16643981319) (lf 96218610196643) (lf 96218610196643)) (lf 11658617006051033448476) (lf 121510733373595)) (node (node (lf 12013723795) (lf 3424565) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 855787295642878112) (lf 131407277777123)) (node (node (lf 10330428900450345598984) (lf 3440993) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12148170915) (lf 16643981412) (lf 12148170915) (lf 12148170915)) (lf 12101424440460528091144) (lf 13503584177088541343790)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 31339772813337) (lf 5704933395) (lf 140754200232120))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 31339370061863) (lf 589841) (lf 31339370061863) (lf 31339370061863)) (lf 139100905971885) (lf 1135028616763703452)) (node (node (lf 83418980732527781374738436) (lf 3440955) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 12214632502) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 136905372803241)) (node (node (lf 32437539397651) (lf 3539303) (lf 32437539397651) (lf 32437539397651)) (lf 33538930286613) (lf 981897982156300482) (lf 140203773452495)) (node (node (lf 2885984291) (lf 589829) (lf 2885984291) (lf 2885984291)) (lf 12416639129) (lf 1744981) (lf 1153060608667254972)))) (node (node (node (node (lf 1597573) (lf 17249050873) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 139271) (lf 55528894275619) (lf 55528894275619)) (lf 34638576115739) (lf 990910679573102740)) (node (node (lf 1695879) (lf 3424547) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 92369177608216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17114325175) (lf 1859683)) (node (node (lf 47832447049751) (lf 3408201) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 15435874376) (lf 1450033) (lf 1450033)) (lf 116561454579844) (lf 1941613)) (node (node (lf 1946378261) (lf 3473779) (lf 1946378261) (lf 1946378261)) (lf 828761849185206420) (lf 647243) (lf 141303419347153))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 14227767303) (lf 30239321546787) (lf 30239321546787)) (lf 855787295844221082) (lf 119311441764505)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (node (lf 11745452195) (lf 102265856147496) (lf 11745452195) (lf 11745452195)) (lf 17248542905) (lf 1603340847750594628)) (node (node (lf 7896026205551489900678) (lf 3490133) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (lf 127007486173379) (lf 139104396091597)) (node (node (lf 8117414157133615939732) (lf 3441021) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107859607) (lf 7583965261) (lf 2039929))) (node (node (node (lf 756683911430455428) (lf 3211535) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338443943) (lf 17046683655) (lf 127005338443943) (lf 127005338443943)) (lf 12685107357) (lf 120960977551514)) (node (node (lf 7748434236364146507923) (lf 3359031) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 1153025970560958624) (lf 131407277777063)) (node (node (lf 101715094462613) (lf 3195235) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388627) (lf 136354877866086) (lf 12282388627) (lf 12282388627)) (lf 1663051) (lf 16175194319)) (node (node (lf 855771900802187414) (lf 1089553) (lf 855771900802187414) (lf 855771900802187414)) (lf 66524279136281) (lf 6107586627) (lf 25502392428))) (node (node (node (lf 1417373) (lf 3473689) (lf 1417373) (lf 1417373)) (node (lf 31338833158153) (lf 14362001425) (lf 31338833158153) (lf 31338833158153)) (lf 34638576148527) (lf 745551)) (node (node (lf 99516339626131) (lf 3309885) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 138550679928886) (lf 7449468971) (lf 7449468971)) (lf 8338874188302428700867) (lf 136355549880488)) (node (node (lf 10404224882845128286226) (lf 3309933) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608782372) (lf 7315497029) (lf 62129856946257)) (node (node (lf 6644097059) (lf 14362001413) (lf 6644097059) (lf 6644097059)) (lf 136901614297241) (lf 186922681647124) (lf 8523735103)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 10200743943) (lf 55528894341157) (lf 55528894341157)) (lf 11584834534455803985946) (lf 5839052823)) (node (node (lf 927837191354318982) (lf 3195173) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 10201137176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309471) (lf 6913024067)) (node (node (lf 87421443301523) (lf 3539273) (lf 87421443301523) (lf 87421443301523)) (node (lf 11216124826914795126800) (lf 17046683720) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 47833655337027) (lf 68727060930637)) (node (node (lf 4093878293) (lf 3375481) (lf 4093878293) (lf 4093878293)) (lf 34638441930791) (lf 14027448523) (lf 8892402629997261095088))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 14630469639) (lf 56628540153895) (lf 56628540153895)) (lf 1548349) (lf 119311374647448)) (node (node (lf 5570224147) (lf 3309867) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 12685090993) (lf 1603340847750348836)) (node (node (lf 18143619768329) (lf 3424599) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187603) (lf 14630551642) (lf 3557187603) (lf 3557187603)) (lf 1035941177349128326) (lf 69826572574823)) (node (node (lf 270367) (lf 3359103) (lf 270367) (lf 270367)) (lf 7010591510958326464662) (lf 114912791199888) (lf 25233924152))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (node (lf 127005875298467) (lf 11274616849) (lf 127005875298467) (lf 127005875298467)) (lf 139100906021045) (lf 139103053766869)) (node (node (lf 29139004465171) (lf 3506487) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 5570601027) (lf 1071984270166999238)) (node (node (lf 88520954912905) (lf 3457381) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (lf 13893214411) (lf 132507192058031)) (node (node (lf 2214830105) (lf 11274616837) (lf 2214830105) (lf 2214830105)) (lf 66524279021593) (lf 14698586323) (lf 208915598770236))) (node (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (node (lf 10920724715757726105608) (lf 819217) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216705567) (lf 1040471)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 91277957943850287122169894) (lf 117660227125306) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 46734412128323) (lf 15906660555)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608667668) (lf 15906480331) (lf 1657386792662171696)) (node (node (lf 11476967587) (lf 819205) (lf 11476967587) (lf 11476967587)) (lf 101716973658265) (lf 121510599237843) (lf 140754603065534))))) (node (node (node (node (node (lf 548869) (lf 141304359002361) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 16107217008) (lf 15235080355) (lf 15235080355)) (lf 16711622809) (lf 121510599237781)) (node (node (lf 647215) (lf 3522845) (lf 647215) (lf 647215)) (node (lf 101716705222823) (lf 16107315312) (lf 101716705222823) (lf 101716705222823)) (lf 11732696719070564040734) (lf 8523571287)) (node (node (lf 7822230220957683957892) (lf 3342661) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 55531042054213) (lf 16040681643)) (node (node (lf 120409073901723) (lf 3441009) (lf 120409073901723) (lf 120409073901723)) (lf 99517816152213) (lf 15906480325) (lf 132507192107241))) (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 12080701492) (lf 99517145063587) (lf 99517145063587)) (lf 103916399648923) (lf 118211661586583)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (node (lf 1342104577880981547) (lf 126454038577176) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 140200551833759) (lf 15504007331)) (node (node (lf 118209782161559) (lf 3195219) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849705) (lf 131955623329876) (lf 132503030849705) (lf 132503030849705)) (lf 56630151012419) (lf 13429788193594314162220)) (node (node (lf 14832345243) (lf 3506553) (lf 14832345243) (lf 14832345243)) (lf 30239992635415) (lf 16040714439) (lf 811059))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 15436144742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68723570860061) (lf 1558295504352788506)) (node (node (lf 12013707411) (lf 3326257) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 138549740404776) (lf 3288703013) (lf 3288703013)) (lf 17248493745) (lf 1612349146651181094)) (node (node (lf 10330320810210796666888) (lf 3391835) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (lf 44535120453641) (lf 69826438291535)) (node (node (lf 516127) (lf 3506559) (lf 516127) (lf 516127)) (lf 855784546461073558) (lf 5839167571) (lf 136904835801273))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 12215001142) (lf 1384489) (lf 1384489)) (lf 16980091061) (lf 139103053717661)) (node (node (lf 46732801155093) (lf 3309881) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13356277955) (lf 136905372803303)) (node (node (lf 7969822190145161576584) (lf 3424615) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834773) (lf 13893198019) (lf 16040911023)) (node (node (lf 725166411895472272) (lf 12214902838) (lf 725166411895472272) (lf 725166411895472272)) (lf 101717107974297) (lf 14430134419) (lf 140754468831452)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249067257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (lf 34638710399019) (lf 990910679573217428)) (node (node (lf 1695889) (lf 3293473) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 16912621692) (lf 128104984289445) (lf 128104984289445)) (lf 17114325179) (lf 8523538463)) (node (node (lf 30238650343447) (lf 3260743) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 14362001480) (lf 16040452263) (lf 16040452263)) (lf 97926681115943859833552900) (lf 130857723052202)) (node (node (lf 981886983952621714) (lf 3359091) (lf 981886983952621714) (lf 981886983952621714)) (lf 6936804533563976614036) (lf 5436465223) (lf 141303419347177))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 810740302977712260) (lf 12483354682) (lf 810740302977712260) (lf 810740302977712260)) (lf 105015911211163) (lf 118761685827734)) (node (node (lf 1712273) (lf 3457321) (lf 1712273) (lf 1712273)) (node (lf 11611234467) (lf 139648178307096) (lf 11611234467) (lf 11611234467)) (lf 12819341473) (lf 59930162520101)) (node (node (lf 118209782210711) (lf 3391829) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174686381) (lf 119861129461846) (lf 16174686381) (lf 16174686381)) (lf 98531217785703672605851654) (lf 16175177901)) (node (node (lf 12684861589) (lf 3375485) (lf 12684861589) (lf 12684861589)) (lf 11437233557518980268054) (lf 7583965263) (lf 1859763))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 16644104312) (lf 100616656707747) (lf 100616656707747)) (lf 11658900734477227884572) (lf 120410684874907)) (node (node (lf 14161207443) (lf 3473717) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 12080185396) (lf 7315234853) (lf 7315234853)) (lf 1153025970829459632) (lf 128108608643271)) (node (node (lf 10330428900450345582600) (lf 3473761) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12148170899) (lf 16912449636) (lf 12148170899) (lf 12148170899)) (lf 1477220814650114056) (lf 13503584176538181550126)) (node (node (lf 10671579287) (lf 1106053) (lf 10671579287) (lf 10671579287)) (lf 66524279136309) (lf 6107619411) (lf 136904768684216))) (node (node (node (lf 1286277) (lf 3375385) (lf 1286277) (lf 1286277)) (node (lf 31338833174537) (lf 1187912) (lf 31338833174537) (lf 31338833174537)) (lf 139100905971869) (lf 1135028616763637916)) (node (node (lf 86321931657363) (lf 3522875) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (lf 14161600707) (lf 136355549880550)) (node (node (lf 50031738724379) (lf 3178861) (lf 50031738724379) (lf 50031738724379)) (lf 31339638464533) (lf 1679437) (lf 140203773452463)) (node (node (lf 3422855203) (lf 1089608) (lf 3422855203) (lf 3422855203)) (lf 16711622839) (lf 46734814781461) (lf 139104060407996)))) (node (node (node (node (lf 1204359) (lf 17249050865) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 1187847) (lf 29140078370853) (lf 29140078370853)) (lf 34638576050203) (lf 1761367)) (node (node (lf 1433759) (lf 3457315) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 98966247473176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17114325167) (lf 6913040483)) (node (node (lf 84022336846697872777953286) (lf 3424585) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 16107044936) (lf 62125695688745) (lf 62125695688745)) (lf 954875284410613892) (lf 68727060930661)) (node (node (lf 4093878299) (lf 3506547) (lf 4093878299) (lf 4093878299)) (lf 846776247694688404) (lf 647239) (lf 141303419314353))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 14228185172) (lf 56627600613411) (lf 56627600613411)) (lf 855787295844155546) (lf 136903762043033)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 12550791339) (lf 11274879016) (lf 12550791339) (lf 12550791339)) (lf 12819243169) (lf 1603340847750594596)) (node (node (lf 7896026205551422750854) (lf 3539285) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (lf 127008023044291) (lf 139104396091565)) (node (node (lf 1302559) (lf 3473789) (lf 1302559) (lf 1302559)) (lf 105015642841239) (lf 7583965257) (lf 3080313))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 17046757502) (lf 127005875314855) (lf 127005875314855)) (lf 16980091067) (lf 990912328639266970)) (node (node (lf 1220629) (lf 3408183) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 12080414772) (lf 12684992683) (lf 12684992683)) (lf 1153024871049330848) (lf 128108608413863)) (node (node (lf 119307280507029) (lf 3375461) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 138553901154406) (lf 12550824099) (lf 12550824099)) (lf 1486230763086635074) (lf 16175194287)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (lf 31339638497305) (lf 6107586579) (lf 208915598770236))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 14362484822) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 34638576148511) (lf 1040475)) (node (node (lf 117110136283283) (lf 3277119) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 139650191573046) (lf 4228243495) (lf 4228243495)) (lf 1613893) (lf 16040960227)) (node (node (lf 10404368998033204142098) (lf 3342701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608782356) (lf 14027432139) (lf 62129856946225)) (node (node (lf 6644129827) (lf 14362386518) (lf 6644129827) (lf 6644129827)) (lf 12416622761) (lf 1531270608053633044) (lf 210015244632126)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 10201653272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11584825526706189451290) (lf 1540278906820018198)) (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 116558433779736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866551) (lf 6913024035)) (node (node (lf 100615582834835) (lf 3244363) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124826914660876304) (lf 117661971955796) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 56629748359235) (lf 68727060930605)) (node (node (lf 10478020867438799962132) (lf 3408249) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 34638441930775) (lf 14027448519) (lf 9445818464107209818288))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 14630838362) (lf 56628003266595) (lf 56628003266595)) (lf 33539064504365) (lf 136354006220952)) (node (node (lf 5570256915) (lf 3359023) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 11275108392) (lf 3288703019) (lf 3288703019)) (lf 12685090977) (lf 1892455)) (node (node (lf 31338296188951) (lf 3473751) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959873587) (lf 126458467762266) (lf 3959873587) (lf 3959873587)) (lf 1035945575395639430) (lf 62129856897103)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 855785096552530086) (lf 1080978823360118928) (lf 25233924152))) (node (node (node (lf 368645) (lf 3358995) (lf 368645) (lf 368645)) (node (lf 127005875364007) (lf 11275477032) (lf 127005875364007) (lf 127005875364007)) (lf 139100906021037) (lf 121510733455517)) (node (node (lf 46731190509587) (lf 3522871) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 6644342851) (lf 1071984270166999206)) (node (node (lf 119307280490633) (lf 3506533) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538930286643) (lf 139654083887216) (lf 33538930286643) (lf 33538930286643)) (lf 120410282221763) (lf 140203907735759)) (node (node (lf 10625473221738958618640) (lf 11275378728) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11511025036863824265240) (lf 14295916739) (lf 141304224653533))) (node (node (node (lf 385041) (lf 3244315) (lf 385041) (lf 385041)) (node (lf 10920724719606218145800) (lf 1187940) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823216672815) (lf 712735)) (node (node (lf 117110136348821) (lf 3490115) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (lf 55530505150531) (lf 15906660523)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447603) (lf 14027432133) (lf 13577312605488510795824)) (node (node (lf 12013838499) (lf 1089636) (lf 12013838499) (lf 12013838499)) (lf 136901614280873) (lf 119311307530389) (lf 17181958334))))) (node (node (node (node (node (lf 286739) (lf 141304359002353) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 16643981317) (lf 12013887651) (lf 12013887651)) (lf 136901614182553) (lf 119311307415701)) (node (node (lf 9961593105864873607174) (lf 3178785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 16643981329) (lf 128104984289447) (lf 128104984289447)) (lf 12819325111) (lf 8523571279)) (node (node (lf 7822230220957885309060) (lf 3162439) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 55531042086981) (lf 15235375275)) (node (node (lf 120409073868947) (lf 3457393) (lf 120409073868947) (lf 120409073868947)) (lf 103916265447589) (lf 15906611405) (lf 141303419363565))) (node (node (node (lf 172037) (lf 3260675) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 12214255623) (lf 99517413499043) (lf 99517413499043)) (lf 103916399583387) (lf 118761685926086)) (node (node (lf 1187977) (lf 3375401) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 131951596797976) (lf 102816082665643) (lf 102816082665643)) (lf 9371806279240076607646) (lf 1859779)) (node (node (lf 100615985488019) (lf 3277139) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686383) (lf 136353669906516) (lf 16174686383) (lf 16174686383)) (lf 56630687883331) (lf 13429788191944442740780)) (node (node (lf 10805813397) (lf 3539321) (lf 10805813397) (lf 10805813397)) (lf 34638307581975) (lf 1071971074416656582) (lf 679987))) (node (node (node (lf 1122313) (lf 3195149) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 16107044871) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 68723570810925) (lf 121510733439179)) (node (node (lf 14161191059) (lf 3375413) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 139649252048936) (lf 4094042157) (lf 4094042157)) (lf 17248493729) (lf 1612345298024710182)) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12282405043) (lf 15435874404) (lf 12282405043) (lf 12282405043)) (lf 44535120437257) (lf 69826438291503)) (node (node (lf 10805829787) (lf 57349) (lf 10805829787) (lf 10805829787)) (lf 1515577) (lf 6107603027) (lf 140754200363224))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 12482723857) (lf 26940786663461) (lf 26940786663461)) (lf 16980091053) (lf 1135028616763703500)) (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (lf 13624713411) (lf 132506789404841)) (node (node (lf 7969822190145161560200) (lf 3457383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140480991253) (lf 14698537163) (lf 17114718415)) (node (node (lf 1335331) (lf 12482723845) (lf 1335331) (lf 1335331)) (lf 136901614297269) (lf 14698569923) (lf 140754468831420)))) (node (node (node (node (lf 1204357) (lf 17249067249) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 17046683653) (lf 29139809902627) (lf 29139809902627)) (lf 34638710399003) (lf 972894631594852500)) (node (node (lf 1302663) (lf 3359011) (lf 1302663) (lf 1302663)) (node (lf 128105521160357) (lf 17046683665) (lf 128105521160357) (lf 128105521160357)) (lf 12819292335) (lf 663585)) (node (node (lf 47832447000599) (lf 3342663) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 14630469704) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 129757540335786)) (node (node (lf 1286173) (lf 3391859) (lf 1286173) (lf 1286173)) (lf 846777897163571364) (lf 663631) (lf 132507057856721))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 810742502000967812) (lf 589831) (lf 810742502000967812) (lf 810742502000967812)) (lf 102816351084699) (lf 118211594469526)) (node (node (lf 1204243) (lf 3506473) (lf 1204243) (lf 1204243)) (node (lf 12550774955) (lf 98967321215016) (lf 12550774955) (lf 12550774955)) (lf 17248542909) (lf 55531981545509)) (node (node (lf 6715326495144419672198) (lf 3424597) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686377) (lf 14362116182) (lf 16174686377) (lf 16174686377)) (lf 98531217821735768159698950) (lf 16980484301)) (node (node (lf 14832345237) (lf 3391869) (lf 14832345237) (lf 14832345237)) (lf 11437260579666835849238) (lf 5436448841) (lf 1728691))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 16912449543) (lf 127004935774371) (lf 127004935774371)) (lf 12685107381) (lf 120960977617098)) (node (node (lf 12013756563) (lf 3506485) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 1153025970829459616) (lf 128108608643239)) (node (node (lf 88520954929301) (lf 3490145) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550856883) (lf 17046683748) (lf 12550856883) (lf 12550856883)) (lf 1477224663142154248) (lf 16175194343)) (node (node (lf 12819095707) (lf 139269) (lf 12819095707) (lf 12819095707)) (lf 31339772715033) (lf 5839151171) (lf 1153058409375531192))) (node (node (node (lf 1417349) (lf 3408153) (lf 1417349) (lf 1417349)) (node (lf 31339370061861) (lf 14227767313) (lf 31339370061861) (lf 31339370061861)) (lf 9298010295745849426076) (lf 1135028616360984732)) (node (node (lf 99516071190675) (lf 3178813) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 131953610063926) (lf 3154468903) (lf 3154468903)) (lf 15235342531) (lf 131957033582760)) (node (node (lf 50031738740763) (lf 3195245) (lf 50031738740763) (lf 50031738740763)) (lf 33538661720085) (lf 5436448837) (lf 9372026984762097385646)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 101717107875993) (lf 186922681647172) (lf 1153060608667254972)))) (node (node (node (node (lf 1335431) (lf 17249018097) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 1105937) (lf 55528357437477) (lf 55528357437477)) (lf 11584834534455804051498) (lf 5839151175)) (node (node (lf 1695903) (lf 3522851) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 100065759117336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17114325151) (lf 6778806339)) (node (node (lf 84023517438318590189256710) (lf 3457353) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 16643981384) (lf 62125695672361) (lf 62125695672361)) (lf 116561924366468) (lf 62129722662989)) (node (node (lf 2214830101) (lf 3539315) (lf 2214830101) (lf 2214830101)) (lf 846777897163456660) (lf 7449731143) (lf 9445818464107210014928))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 14362001415) (lf 30239724216359) (lf 30239724216359)) (lf 846779546229620890) (lf 136903762026649)) (node (node (lf 5570207763) (lf 3244331) (lf 5570207763) (lf 5570207763)) (node (lf 12550758563) (lf 116559507521576) (lf 12550758563) (lf 12550758563)) (lf 17248542897) (lf 1603336999258325028)) (node (node (lf 1253401) (lf 3359063) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (lf 127008023109831) (lf 1135039063399170220)) (node (node (lf 2214846487) (lf 3506557) (lf 2214846487) (lf 2214846487)) (lf 100617327796375) (lf 101553901283135817486237712) (lf 25233924152))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 10200743953) (lf 100617059360931) (lf 100617059360931)) (lf 103916399665325) (lf 120410617757850)) (node (node (lf 29138736029715) (lf 3424567) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (lf 1597507) (lf 131407143526599)) (node (node (lf 119307817394327) (lf 3391845) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824083) (lf 139653412798566) (lf 12550824083) (lf 12550824083)) (lf 1486237360290627659) (lf 140203907735783)) (node (node (lf 2214846493) (lf 10200743941) (lf 2214846493) (lf 2214846493)) (lf 66524279119913) (lf 102157552558725185994768402) (lf 25502392380))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218145828) (lf 14630469649) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216705591) (lf 745503)) (node (node (lf 99516339658901) (lf 3309887) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 12482838586) (lf 7449468967) (lf 7449468967)) (lf 46734143692867) (lf 16040960203)) (node (node (lf 102815008792731) (lf 3162479) (lf 102815008792731) (lf 102815008792731)) (lf 11363446580124630417428) (lf 13758980293) (lf 62129722499121)) (node (node (lf 87650737709102135901454371) (lf 14630469637) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12416622745) (lf 1531270608053633044) (lf 141304358887615)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 11274616839) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11584834533905444192282) (lf 119311441748167)) (node (node (lf 139273) (lf 3211559) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 13060754226330580041762)) (node (node (lf 118207768879251) (lf 3342667) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 119860995244116) (lf 97318524526761) (lf 97318524526761)) (lf 47834058006599) (lf 68726792429645)) (node (node (lf 10805813403) (lf 3424633) (lf 10805813403) (lf 10805813403)) (lf 31339772698647) (lf 16040730831) (lf 9445818464106941382832))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 819207) (lf 56628540137507) (lf 56628540137507)) (lf 33539064504349) (lf 136354006204568)) (node (node (lf 82814444134824463330082835) (lf 3178801) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 126455112319016) (lf 3020251173) (lf 3020251173)) (lf 17248526521) (lf 56631493189671)) (node (node (lf 31337759301641) (lf 3490135) (lf 31337759301641) (lf 31337759301641)) (node (lf 3691405347) (lf 131956025983066) (lf 3691405347) (lf 3691405347)) (lf 1035945575865442438) (lf 62129856897071)) (node (node (lf 253979) (lf 3408255) (lf 253979) (lf 253979)) (lf 855785096552530070) (lf 131955422773392) (lf 141303956185305))) (node (node (node (lf 368669) (lf 3522835) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 12080021521) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100906021021) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 3178809) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 139650057355316) (lf 12684992677) (lf 12684992677)) (lf 5570617411) (lf 8781695141208057757862)) (node (node (lf 6789122479188201341064) (lf 3539301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579237) (lf 138555109113976) (lf 31339638579237) (lf 31339638579237)) (lf 13758980291) (lf 140203907735727)) (node (node (lf 10805829789) (lf 12080021509) (lf 10805829789) (lf 10805829789)) (lf 11511308765289750265880) (lf 14295916691) (lf 141304224653501))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 10920724719606218129416) (lf 15435874321) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216672799) (lf 1040463)) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 12483067962) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 15906463915)) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (lf 101716973740197) (lf 14832771277) (lf 13577312605488510795824)) (node (node (lf 15235063971) (lf 15435874309) (lf 15235063971) (lf 15235063971)) (lf 136901614280857) (lf 121510330785941) (lf 140754603065534))))))
set_option maxRecDepth 524288 in
private def p2468484 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc4aa8957107620c44c689130f5215342e185190c5531ae35b8c698bea319e4ad8989126131961bb8c63926625444674c59826e27444e4802b004e0094011840318b627fc02889eb05360cbc50189fb18b2277c62b863113de31862da85510bf2317e4898c5d936224b262dc02b004a1f24406881713d6283c50185b50e7615443fa8c49122131660158029004e00941bb88c9119a20c441a891312b6153435b85190d261b8262bc3fd0f9931565e288cc98a71cec3de8c518fea313e4cd8c49937a26ea35fc2310d7e31244ff89fb18831a546204c49805600944f587bb134620d448b854d0a321b843498c4c8d7f276c0158025189227fc3dd89a3106a245c4f5854d0d7e313662089fa98971c544fd4c498056009437389eb14061eec4d18835122e311e2da8550988b1b0c621cbef1335310601580290d6e2f543dd4c3f933e30f64d08984987722e40ba4c398a421b0a61bc6950d6d30d648b8989134530ce1a983510041306e4cc88a0980b204c5ffc3ed0f9124363a786dc921730bc3e4400597fe08c409e81bd0212016c4e78029004a00044e38005021e278c4858a07121a09fc45388a9107620c44dd88c91836279c0b9834f180a21ec1e2858b104211c424e8853141e021c17b87f498372ff461689de981f0cdc1bb490d8462278c60782e917fa277c02d89cf0002271c486808710a6208443d8173066e303460d8417186320ec473490d8b162432602c34f180a0f12486c9d113920fb41e18491091e026a485c13d00520094486890a980b27444e4849b0932026a486c2e9000a06f402d89cf0002271c33c808710a6208443d867102e9228e41d899b0f7520a6389837190121f92002cbff046204f40de810900b600a40128001138e0dc44f1811910ce21a44358821104a20a443d8855114624340b98005140e2ff44ef8c2d119220c44548c0504fd30b619b8c258052009c1bb4c2387da1f2a602c23117fa277c19b89cf138e0ba40438c0d183620ec6028c0f88e20fb41e14c0d8626075421d844114160fb440984d4980b0c4c0ea88e71376105c21d83ed185a1352002c9cf138e001411c8c0d010d242e13f8085984622b2002c02b005200940028003138e092404282e913d614bc13f854d184e22ba1b8cbff027a06f408483a5074e08ec11b8c0f184a281c4f589f300b6273c0158025000a00044e38371010e214c42a8821104a21ec4858c0502e90dc618981d50052009c5fc8911122620ec41888e713762324618841706e2279c4ef8c2d089e0fe426a4c31862607540148027087630b426a8c2f87f20ddc4ef4c2d901a205c5078a0318571d043fa4c25837a04f411b823b13d63094614c9cf0056009400289c7010e2154412890b0f7a14bc4d2854d184f20dc48c4c25827a2fe448b8c23906a268c3dd4c218a5216643614c1f87f2305640b87c8981f273c0158029004a00144e3827f115e20dc48c89eb17f21534043852f10aa301e4cc890a97ff06f4177805d00b6273c0018001138e2ffc0ba8c07182a27cc3418087181e214a60ec9eb0a46153260dc029004e231c4cd837113be2ff460cc7bb140d305e1f08c00982b0bbc02e80030002271c30a811910ce303e41088b50545301e02d81bd00020bbc5ff8175027a04244e7802b004a00144e3810f0476301c5038c0f010e2154412890b0f7a14bc4d18835122e304e2a689ea9823171c2fa4c0f827a30363de89a3106a245c5fc89ea981700a4013837118131eec5e9cbd31191301e4f989cf0056009400289c713d619cc0438855104a242c602c52f0a9a244c418892d180700ac01386430be32f942f889ee97f300ac0128bf89803119426a4bff85de017400188b990fe20a445c82a297fb0d1c1f383c097f711943f34bf98a9a16342a84bf792f622e25fac33708820dca5f9c335079208ec1bb86c717e3231c5f7c9bd12c12fb628286b697d71a5435a4be9836219b42bc85870e1d2f9e38d871d00c92f6e2bc8bda97cb176431886288abb16942ae4be3856e1c425f0c24f0dd21b825efc74f0e211576187809a8ab3202c3fc42b18d4a0082153c17f030e0614153802105560ac403c855901350a9e0bf81850aba158c03c82a701352f764de88a697b715ec3f24bd98f5e10943284bd78eba201c3fc4bd592ae2f4e4d8899c8227044c0888b8297a323645e7c98912cd2ec65d88656979b03542f94bcb8942200a5e4c1870ca12f1e2458432978b20d44ad4bc3821e0eaa5e0c5050bdd2efe11d83a8977b161c3844bbb90121fa25dcc7030f612ede35087b0976b207c0064bb381be17ca5c9c00d04362e4a5d8c5e90bce00825d7c65f00f12eb622f8b8c97570d541ab802097531c2c38882e30af601e25d3c48d08612e963b4876701352e8e4298ba180ca2e7e41088469037206c0064b9d8d4e15a43874b9b8e222e6635386a900412e5e0738b95801a2e4e032881b135221125c8c9bd11a52e3e4b086c2971b1cc439780789717159c3274b898692113c2194b6d8f5a2db25c3c4770fe92e162b184f2970708fc1208b81801a021c40f89ab10a52dfe4108b7d90a6021a5bdc7d316f320cc4d94b77931a26f44cd4b7589d2139c3844b738bc617940104b71849e1b825b7c1250c552db612a86e096d708941c94b6981f6183a5b3c189001e01e25b2c02f018606840c4808900f1) (ReplayFast.packedGroup 6 0x280c2da869518e533c64898cef9362255a673c73500f121b600281bd004e0094673839f029a21b443a883b106e26ec4d28cef141e203460c4cef80b6273c00089c70fea19fc33a82f718f5339e0028109004e00946738a0f101a281c1e98ced8f720534675c9a519d3254443a4ce78056009c2f883d3140e204c40b8a0b14062f944f785f9125624b4497883b106220cc4dd894913661fd434887730fa517c60158027004a0534436886f10ea20ec418883711a624b44d285f099cb1cec3fa4ce39066267a43cc9a910f1338637286eb13fe08ec4ed4cdf8b321fd22f8c3a90f721e9c2f88a0698f7021c0ba8853082726ac43d4005821204f40028413021e31ea66dc34f19b531ee4f181d518f633762498cd499af00ac014802504f627ac4ed854d0a4632e44ff4ccd8e2a2faa63dc9e30052009c63d8a0707da316c1df83c313be0ccc1a7835113ce3334505844106ee334e465883313661f5a666c9d11392204c26784d30f92119c17f828706621b941304c7b93c600a401380250f7226744d18831106a23244568c7b192a277c1bd843b099e13441f48313199931ee4f18c7b02d2334c4f3834f077e12fc2194cd399a6282a63dc16919ae33444ef8c7b06660cdc4f38cdb88aa10ca66cc7510ff5335e4048cd58cf6283a669c029192a277c6048bf499a311941f084ce999f0cbc2694ccd84ea276a665c45b086533261a783be998f00ac0138cbe998b15344ed852304aa27fa661c7670ff133064d18bcf0d8932fe2e285f498b70d1c1f383be981720d44564ba58ace195a209cc5b08e227cc09e81bd0212016c0158029004e009400089c708262e944f1811907da325443383bf13be208419987af06ee21ec46488cf02ea20c441b8913126630444f78631181618aa5d2c471037a05a40848ba4997b09ec4ed4cbb901a32e63748cb588061f225d2c05b139e00044e38ba51953283c23b847d02e621ec4108c9390a619fc0434ba583aa2e92641c87b1356219a209cc5b08e2001409e81bd0212016c01480270002271c5038c8313c6046464a886713be208443d8173082631e2641ca070746324c5038029004e32a46414cb38eae1fea654ca0708e207540b48cb308e205a465a83f5195132de33187e49967283c23b8cb2996b103c659cb8913cd2e964e889c903a62e944014cad87ea0754654ccad099e11946544c9f993e1eea658c99d195f26c44d74cad901232a63dc8a0b193f2674644c831135e1f5a62dc9f31912281c002813d037a042402d8001138e316c4f1811910ce208443d8c9f02e9328631887cc9937326c6504c9f993e32a44ff8c9d19570fb44068493077e0f0c3d7825d0d7d32a635e8ca11939329e1f689c900460d1c5fe8c950616098400d81f9071e0e4c23184af0202329631887ca9947232441888a904f532860ea89c907da203424983bf0786134c1a882ff04c1327e64d8c9d8cea283a608c02b004e304264dc3f103aa203424983c309a60a1c3e44c998c621f1a62dcc5b13b632641d487a5005600a4012827b115220c44ab86b713f532660148025192f234c41d88a704f531d61fc87c898c317643154c5b98ea277c0158027004a316c4ff86e907fa315c3e4863113de27ac40b8c61140531d60148027066a0ddc1d48b91118d31b640687c898b7100c63687a518b61bac4fd89eb18ea280a647c48d171131b60158027075231b44698631107627bc49585f8991720c44b14c6d93d627ec34a8c6c9913001409e81bd0212016c00089c7191e278c08c886710d22084412887b10aa05cc64589ff1912324a64ac34707c20efa644c25518b2277c19b8029004e09546444c8b99263254199833713be0f8c1df84931916283a64ac3e91916283c24983bf068e31ec4ef4c9393b632460148025010b021413d4c8b939e271c3dc899b107626ec3fa85991915323e6468c4d8f4a3132646c3a9190f228c4694801865e135235fc9d1139218bc29b86d90136091e24b8800800b04f40de8109000a1afc08782468d0730241b943bb8ea21fe2123c9e30c2a276c11881d5026e091c50383f117fa0f041e189df06660d3c23889e70d060eea609c5690cad302e28c8c128d072744011843b0882282c40987cb0fce1fa426a8587065201e4332863a8777016c4e78029004e000c00089c706f6231c41d88e7082e0bbc121889f11422084412887b10aa05d43418086848f091c4f189db0462016c0018001138e11c417a8243113e208443d81730826103c60589df068e0f8c1dd424793c6276c118805b000600044e38c87191a091c44f882118b221ec4ef833702e5323664387bb133620ec4dd89610f4a3084199805b139e00044e38c59078a277c19b89e702e6127443d8a0f10421fd44298c8b8e8e021a644cc591905234641c88d0990f31ec62c89de990b100c197829a990731e44ef4c81906231fe4ce87b898fb119c03c4c03989e1ee235fc9f3000a276c118813d037a042402d8001138e1afc4f1811910ce208443d817302ea31644ef833718f6281c61688cf106e24cc6014c7b8052009c63cc7bb133a26c4464837698b30d1c1f183c08d7f27cc00289db046204f41d283a70d7e281c62c86eb0dd227ac4fd8a0313fe1a5463a4c77906e24ca63ac02b005200942da8c738aa2244c4188c7192ae1ada637c8130f9531b60158029004a)) (q (ReplayFast.packedGroup 6 0x27cc64a8493081e283a000c109000a281c4ef810d10ea000442d86bf141d239e1fa8cce8d7f009401383d319ea05340ea81370f72266c4ce89a3107620c441a88e7125a245c48589ef0d7e2ec448c89db08e20fd4267843b19591afe4f985d9122e07544e889c9004627fc6178a0313d62fe402889db07ea0cbc37384d30536125435f4bf9922e2fe46488237185124660ea83d31762303461789db1406200421d844f0832279a400c3f51001216e0128027000a281c1e9885b13e521d648c89f2881f1ee401380251346269441a8837122e21d4207814c98e32dcc3d84919800a281c1e987b9134620d448b8919141e203c6178a02989b00ac0128c46985f00ac0128d10981f0d24227838e981b0f4c6264bb18476324248cc025004e001450383d310b71ee44d2883710ea05344d18835122e0424207482f87ea0cbc265440f80560094347867513ee17843178519081d1dde043882f10b500160028777176224644ef83d513b600ac0148c9d1972244c4ff89fb10621a5463849198212001408789e319ba316a439c961104b26f44884777804a009c0848005021e278c0008bb107da271c4f38825029a1ddc4ef83ed138e279c19b8029004e00941bb88c7119220ec41888e71152244c66b8c9d0462276c1e1827f08e2303420c4777800a043c4f1810917620fb40128029192a2ff43bb8493046220ec50789611a12276c13d891913d52096014802710de21cc4188835119222b448b8825181d24660158025115e20dc48c861b0a992ec64068cd48a971eb4385413d830e195a002c9f30212001409e854b13d60f1c01580250f922ec44ef83d513b632e43758c2f13fd2ec61e387c9176227ac31889ef026e00ac01380250bf224b441889130aa216d450186eb0dca276c65383cf13c530be50189fb0b6a33b4678855097630f1c3e5454b8a9618c44f789eb0056009c40b8cf91405152e4068a0f0cea2ec2002c9f30212152c0028c2e921700ac01385f8800b27ac31889ef000a283c01580271a3e17e44968933106220dc467890b13c632ac64d490b98e61f2448583f91a4531ce48988a9005600a40128ce104f631ca691c33513bd001631889ef13d600ac01380251a3e17e4496883112261a3c0024d218bc218ba68fc02b004e00940a6886f1a3b20c449685f8985f152c4f98109185d346e68d8376985f30644ef8c2313c60cd4015802717ca30bc4f78d1b919e346641b89330bf1345e272853a8a9727cc084802b004e00944068817141e280c68b863113de27ac2da85f9125a20c448980058a96146433a80050c5d345e0158027004a27ac2da8be513de17e449688311226152c68ac5190c59344e19a83769a23311c4f54d0f87ce1f32686c187087122c623287e8907320e445848ab934222aa5d8c0050c5110466348bec800b17844fb4001800a0424000810f13c610445d88a0699db00ac0148c36976305a467683db07b2276c4ef89d11392325462c848f092612441268a0f01362724011868513ee159c5d84d0b8e66339a664c493192930765bc88ca8823000408789e3000a042420883c71a16283c4068493183a316c1e1883b13be25841ea8cc913b5342e33d80009a131f2465c86eb13fe27ac50189fb0a46341e39d8d058d2a1b0a664c23104aa27fc4f589fb0a46331634a86c6983b0f1c488877713be0f5464e89da8eef255448888a7005600a40128bfd04621f2464e89db04f230744ff86e513d627ec50185510eee1aea60ec02b004a307264ec02b004a32e460e89fe939f1a5439d86c488230094013814d10e620d44568917104a277c64e886f1062232401483ed138e279c2088376938f121c664486d84aa1b72412c02b005200945fe823104f633144f5439d869e1274219405b99de22a2000c005037a042400089c7073a0e6408c8869104a2154436805b13a227244e789c719da0f6c1ec89db13be316412a8251192a27fc2498491141e026c2c580870e8e3402681c5a50f3d34063fa8cff937620ec67ec99b0f6921ee3b587f8881f152c4f5405b88e2016c1e383d9077e0d1c4ef405b8002016c0de89c707320464433882110f605cc2078471000a042464e8c9513bd33b6013802519d9303e60789de993b00a40138025029a0dec2f8886e90db281c02d81bd0002271c1ce83990232219c410887b02ea05cc4f98005021200ac014802710da0f1c64e87cb0c6227bc2fc8933106e233c33a8a0f0926316c1df83c313be0ccc1ea83790f92276c21d8287099933ee185809a99f317e42da892f0d2233de419894a993b203464e4cf392661f5c41b89b690db009c012814d10de20c44648c2d13be316c2498c9c874b1b943e343a38a321b0a1cfc3e70f950e764f98005037a009c01289e3073e0e741d383a3074a33cc4364cf590ea20dc4d287b899e700ac0148027004a05344378873106220d446488ad122e242c13d89eb18e7276c2a886eb18e532a6477844c98330fe43e543a5804e00941d2886d99da281a2f8c9b111910e9602d89cf0002271c4068ca8873f0014013802510da17c41cf83a5029a21bc4398875106220d441b88c9122e269460c89eb19c2242e014802712153386015802519c21544639c5b5140530be0148027185e1f2a2f8c86d000a04240158029004a17c41e383cf07a6276c50387c919721bac4ff89eb13f6) (ReplayFast.packedGroup 6 0x253e4a8894e9063022450c80fb01ea04ba324c48d01a320347268803106210c4219864901a22ee2324c6491cab061c72587b09ca732c43ed4831951220244184e5182120eaa71dc7af0ad22e74217865690630d24530834f14ca0f3450c89d517561ebc0358067151a19b42b486570f6e10bc4ce8b9d10621c4c71d4e4d943201ac03389d50fc239343d78bab084a304c3364e4d8fc201ac033866f0cda176c7264e4f856e10e2726c8030f62392c0c386570e0a10e2725ca1913aa2e62724c21914b9391e05480a707fe18dc7104e45901a02ac054849307da134a721c4410fad39062ed87b09c7302b40558e389b3f367c5344e3f8e261d443ce4e3d906238ee4d787d29c731d443cf4bdd8f5209ec5ee898c9c6f1f4c39c87130f3938d63db87151ac520ee21d8c9e906726ec4e0883b106626b44b287d30e2a2a1437586e514ba2a04719c6951b0138c65f789ac9c5f022450c8153018204ba716c779137638ae4de89809c531dbc3844e27869210ca712c4710876132a711c0a9014e0f1c1e683d314c229643198e2181f6059a70fcbf90fad38766b187b69c37110464f4e1988e2134a70bc12b173138561c880f51731384e2438a689c2332bc4a44e0f87da1f32706c0a9014e04941f981649c171ba452e4e0980420ac41a887b09c0f0d3c2184db18a3236c2700c0d51c01381607a83949b6f201c6db4e03824a3182700c4f50c1d37fe10c8bea9bfb086435b4dfb8e0610e26fcc63518b137de05680ab0f3e1f743cd4df58dca1e7a6f9c6a1150137c638986b29bdf03941bb4ded8d2a37ae11d86c49bd3100c52e4c8b84761ea43628c8b131d379e1d489c11bcb268446b4de3938237864d089649bbf08641b98c5517d937761e687b89bb704941f581649bb335643dd4dd18152029c1e383d91ba1375e35087089bab1ca43f34dd3815602a41e38c009ba329640928164982f02ac0548c169b9f01ac033866e9267057c31d48379266366441b898a9b9b24fc4a888da9b9708ec52e42b19432275435182b09aaf02ac05483c707a6355a67bccf7133d372621d87d69b8f08641bd4dc587f229826e1c7610ff537061ed87ba9b7f20d44cd40d18112019c068818a9b7b148c5364dbb80ce275406381049b7312a43e54db7815a02ac3a88db58e521e726d9c5c50bdd36c639c86c29b5f17a40c44dad8cb6193a6d5c7390ff136a61f68a649b4f0ff43e44da58b8a17ca678ccf10d69368e5ea86b496ef1ea45bb87ba9b43096c3714c478a0a311a6cfc33d07552de65bc89589b3b0f9c1a3838e9b3716d43bc4d998b6a1e0a6cbc0ab014e0fc414e4d958a461b1a6c9c0ab014e09541494d9188e211dc268845514d1363e1f084d49b1b140c3594d8b89f2146c2a64d898b9e206a6c3c0a9014e022450c80fb0726057c1a683470269361627a86109b071c4c3f64d8184761b1a6bfc5c90b962e526bec34b069a00826bdc0d5072535e650a89d1013a03640718b94987b30f44384bb58c6229b42828a70903f26ac40f4821904213fc5da4ba39746021a6bbc2c50f0535d6087861c9ae7148c5c7c5b50ef226044de8b8e9ae30cd41d54d6f8b8a29d26b6c0ab01520f346ab4d6b81c20dd265fc0e5197d35a650a89d1013a042c0868b829acf08c43624845908a019240ec675103935961ec87b89ac72dec4cf4d61891a13426afc0e50be5357628286b296ff2dfc423481d8c9e29e240dc81d1035355e6ab8a649ab71ed40728d59934a31dc2f94d578926134a6aac0e506e9354e28286b31aa3319c2f74d4f8bc22e926a6c0870e9221644a3897c9a97315435a4d4989ce15dc28a43b383f20ecc1c94d478bb6194265bc8151a8a31f43998cb69a8b1fa43f386651a15350e34a874f16a535063eb89ad107626ec5c34d3f819604ba69ec3e91a77095414d4c7d88d231f269cc75b04b21b7269bc3e9077934d65ed856a9a671fe43fe84970ab932b629b8cac9a6334b439a8733175e01e4697c4690fd134b63f287e708ce2eba695c3d51a5301240a64d27967218c45954d258cea2d02691c5e10cae193c31780c90cc206225d7c661175d347e24987fc9a2311941c84c618c663182684c74f0db533e668e899c99cf06ac2c38ce699eb0cbc2664cf197aa1ed2670c3290539337612683c099af17d4496c92d106233564ce87b4999f338c3da4cbd9312245a656c7590db532ae373879a994f0d245db4c9d84621b8a64dc25b0781324662e899c99031a4c11886dc98e710143e54c5987fe1f2a617c3ff0f9130a635086da981b1f4c5fccc4913592ec631a87cc93d720ec4b086c68ab31d442ac493b93661f4a42dc9a1127520d64de89368d7f1b94002c6bf13fd00060848005140e000408789e3106a0f6c1ec89db13be216c62c4481810e120447ac85712f623d2456c2310d9120d6000810f13c6001450381090cf6283c3dc8493192a277c0148027004a26744d18831106a2324456837706660efc1e283e9046232f24abc7290fc9246629186c290eb196c3f6400182120014503800110ea278c1ec8c810052009c4648c2d06ee279c19989c7090e0fa41e289db0462324243ac005140e0f64207c029004e0cd463c4001800a281c00089e30212277c1a383e10782103c1ed89db10b709544ff87b5133a20c44ab86bf99da27ea207c005140e00044f1810913be))) (q (q (ReplayFast.packedGroup 6 0x2a3415885e1011601a403389d5143201ac3378e230f6e26744cf899b136226844de89af1382234c3e987d70fea0ebc1d5871308761ce411d8333066a297453083f51c2a37da704c0f50721305e53a8c1707462a146918a91056229942f08e090c4e18bc70c8815152236d468048dd91f62372704c2b11a460e8c54285e10dae0ac45488e090e721ca45408519143202343da89a3133e26244d0896713821b0c3498b870f6214ec71d8a689c132a0428c82b10f6a268c4c489671c121f746da8e9a9c13022c03489d5143202346fb86a70a7537de3d887090e1615a41038e728daf0ac42f0808b00d2275450c85350dae1ec45d587290e9e1c2c10382b8982f0ac453a83a3150a178460b862f1c1214d461987b10daf1b3436b8df69c130ac42f08a19011a14ec2778eb8982f29d41d18a850256049452c8e170a32382440a8a811b6a305c74e87b89c130ac42f08e089c2f29d415885e1025602244ea8a1917323ab2691c3a3150a1d441d18a850c93203c3fc43a385620e8c32d8a8d0f6a26744d889af0fa61c5453e45fb88e213421d1c3a30562373c70b86490f6a266c4de88d30f5a1784045808913aa28645cc85fb094e061c22a86570e0e10da2fdca190d421a9c15885e1011a17ec29d862e8bf7299408485fa87470ac46e78e1714ca19243da899f134227044d1898912ce3ad434980891d7a2a4440180d10e721a843808a810746348a75ec7f51d771cec6f94eb58f5a0ac44ea8a1908e23ad4548847714d21154219818717313ad62388e4990121ff270cc47114ca02ac054847714d2115426581591b95192615885e11c921ec415885e10c5e042470b8a651b9e192405580a9011228641998d3f02b21ed44cd89bd11a638641a48a61079a0eac23884550995386653285e10c5e04240658a19011234fc0ac8e190ad2348a70cc33313aa28645d5802114d20d2c53083cd075611dc70c880915213ac604480671d5f033c0c44e498a3229c43da89a31312245c7244e178562373c2f08eb10f6a268c4c489671c2e3abc75a85e11d7313ac32b8eb30f613abe15885e11b9e3ac43da89a31312259c70b85e11d5d3ade07285f89d6b30cc3d84e1793aa286475a8e170c5d3ad63498a810a321b0c39d8e5d15213ac615885e11d6204943178535176e30ce4ea8a1918653ace0448067069e0d4c0c44eb18c921ecc31f4eaf8112275450c8ead8f623aae2f0862f02560d3c1a88d230ad2008272dc5e10f61374634a87151ab9192615885e113aa286472d86490c5204ac6e88a61068e3a5a6e8c5e10c5204ac54689d5143237443db899d136226bc7218a6917323aa61a787b09d4f1c4c751c7390e1538264ea8a190a6a382272fc7390ef1192672d8a8d0562397c3248a810f6a1784313853514ca26744cd89b1137a26bc46986a11d460f3474f8a609d4b14142fc4ea38d42042453289d514321f5c21d8e9f14c2390c19a8a6907562eac23884311b960adc08f80209d3f275450c8d7d0f613a661998bb68c93299472f81091cb62a3415885e10c4e3a645488ea10f6e266c74f89bd0e72234c40187f908e20eac19e864914d13a86033806b1c4619ba74fc5191d3b268c4c489671d371b0c34a8a7c9d33146453280ab01521cec3da899d1346267c4d88989134226bc4b389c10fae1b243fa8b87087608ec2388a6914ba372c748c4010995397e15885e10c51396e15885e10cb629c43da89a31312245c31385191c9329b42da85490a0a29f26e5c089143204bc69f8d9f819210ca2fdc8090ffa374c238848d1b3d0ac6033806b0cd229e472d8e9114f217ec53e8dcb151219d454880ab014e275450c806b0bb2397c31386291d322a0429a85110c1e1ef406a80c1133a0ac401089b10f622324199820306a20d2c0fe8e2f14c20a4c72483769d3317ec53c8a7d1d22372c54486751522176431385191cbe1a543db89a31312259c361873910121fe274bcb990f613a5610c8376927b2f3c49e48a391462582749ce510c51372e2fd8e931d2a2a443fc87510ff21d843e387cb08061bba6d4c6eb1b95364605580a908e236446d484d29b6b02b40558db49d2b19d453c4d91815602a46c84e9390263a46033806b0cd93a3e38a8e689d1b333c4d94e8b815a02ac3898e898e9e1e6a743c24f0db93a161a387b09d07388c6e88a649d031ce43fa4e7f88e20ef273ec9c30f0239ee4c489869b97372c3624e798a4639de2da85489ceb0d243d84e7397560ae2648c7b5192217ba738c5d90c4d39be2918d04980302ac05483f9180139b65c8892a874f0e9c3644e6b90aa021a734cd630f69399e291861c988b31143da4c1787a60f645328c1714c1374e1e38d6d1ba6298272bc7610ff117ee53c806700d619a433685fb0c66396a6dac7391b6917ee72b85fb151218c472d45fb8cea2a4452c85fb1cce2a1473488091aae1ef2734c9a3133e266c3388989134226f453a89171296234c536862f1cbe16d428c88090d22153c3fe813b08e239742468d9f14c9399e33a8e659522201c1dd4e63810e215c4bd888b03b9395e72b86751521396639c879c9caf39645348e5b0c622a2472f8e569cc3252c3484e57821239744048a650ffa0cf42388e569cbf388c5328e5d9012347a72dc67114e9386605580a91c31396624680d181a21ff272bcc87075539364d28bb98d22) (ReplayFast.packedGroup 6 0x38ac4b04f178a62189a49bc93716e62c7274bc56509e52dce51a83e9069e0ef44e3812b13e209345b98e969e2b173458f493787d20d3c1de8255164608c44e381090f6a268c4cd8989137a259c49b8b0b0a461b1c789c7a30c393c462ad856500f20084229817b08653c3e3ea8caf13053c36118810907853c2e21c843103462ea2784c2ff060a132c2298ba89e0f113c2654f058e261c2a781c319010e214445f49079352241a780c80d1dff19ec5954efd84aa0ef277dc33d08ee106277cc25b07893bde2ed865b0fd2351c77ac64f05c6068c5ed80789de738b45c34ef18a7216742d2879a9ddf199433180789ddb12fc25783bc9dd71edc62186c69dd30e4c1c781ad02013b9e2488121077d3b962c085ba9aa71a546a94ee38dd6369a4c7c98f0f513b862828b0e99f7010c67d4edf805e00cc3074bc18b8e2f0276ec337066a2b8276dc5d90c62183276cc57f0f393b5e10c8ed31bfd3b560e8862e80b7016c13d485193522142769cc5506e53b4601781ad1a153b3e01780330c213ae61588a8d1c2a29f475c8a850e2a2a34766ce6915113b2e24688029d732a0475c8a910c931d5c3244977935225da761c087022a215c4bd886a85630ac432d8e1501a23b0c5444ec9866e0dca6e9c8091ba53b1e2f78ec598ce1ada761ca7d14e23a762e28c910a0a29b2728c49d0789385674e8a8501a20ac470a865b14e217147288a8114da16d42918ebf14f93b065e883a89d7f14142a48ebd98be17ba75cc67b01a13ad640287f88fb326cc3ec4e159c2a2a1474ece9d01a13aae40b87a09d3b19ec2ac8a909c2b39445408e150e763aac74e4eb384621b1a70ac0d11ca22a0453685231c2a29f2756ce451521385654687151ca22a0434a8e150d853aae4068a909d4310ec3ec4e9d8e721cec739c7f9152139b632387b09afb275450c8d7c9ca3034433d8a911bef1d8470c4b7b8e2a2dea497c9a1125d373e21787b096f714142f78b7b125d305e3bc89bb9c7a260a4adc67b152120ce63386b28daf1f4c212cb790d690e8e4d0895881a30ac404489d5143229d42f083a315121094419863501a218bc36b87b11d5634fa36bc2b114ea178421283a31512034431787ad0d2604244198a6d0c6a296432d8a7113aa28645cc812b018229f45328bb51d6a1b5c5f6820d12b6298419a80e507960eac73685f892b71094412c46507291b5e4aa895b137a262446989310bf217bc07287a714c20eac1e38d1081a3286404680d109de1a8429d40d1884a0ac453a85e10116275450c808d0f621b5c32b8eb1085610bc5d580d10a6a1c445ce87290edd1b5e1588a750bc210941d18a890f62235c5328833015602a4045808900d2275450c808d09d614ec5d586d714d220946fb87e30fba395c25384d0904b29b454285b514320234275853b0a321ce43b08a9114fa2e1c5da89bb104a1522419c2b114ea1784313862913aa2864419812b11ae3a5a438c9a110e1235e75988d7186520ce1588a7507462a2421285e10c4e1464314865b106629c246bc4eb0cad20ce53280891432204c60087cb14c210142018a591a7e297407287b10d261a8453e8a8104322fca212c42507462a2453a806700d618c43374425982e29945468a7507462a2415885e100d2019c31481091b9e20cc5308e51084a29a42378e431366268446b8e7315223a742388e9f901a1ff274ec33507560f1c74dc80d0f9539ce5348e431366268446b8a65066a02ac054808b01121fc423b84a707560f1c2654425856229d42f086290c4e02ac05489d514322eac27584e50cae183c212842b1c5e132a728c2b1182e29d42f086291b9e275450c8e51023e3a5a72ac817074939462f086290112275450c806b025e0304307801d0a2120ce1588dcf07462a2453a85e10c52305c0448a191c8e04bc69f80c910662a443d886570e02386640687f89067178431480c914ca20cc23884771c3229a2419c5e10c4e29944198e23902e306270cc4390f621c1c32b4833951a146470c87f507f21f344198a7c9c332a142f0873b1d762a0429a8e9e9bfb1e9c2f94c17951a29d41d18a8905621784033806b0cde18c45f28c170c4d348e34a8dfc982f18c41f687cb102e2a143e68e0d14b2146409585e1182e348a70bc7151a0e385671887d29a47019c4ea8a19011a14ec68b84ef0c1e3a1407f4c178dd229b453e8a5d0b6a1c5402487d3122b153c4d983af934224521d1ca75182e1ed45468d23152226744d889af0fae10ec3e98713133e26844e083a305621784033806b0cde0ebc5308e4314d20d3c2438e5508650ebe05580a9011601a44ea8a19068e0f84265839108e203d43fa8739173237da1d1cd2315222a341d18a85075e38543dc85fb815a02ac054899d133e26c44d089af13821f4c3eb871308761e7439c85fb0fe938567508a64875f29945468ea1075e0e8c3dc8a85133a26c44d787d30e260ac42f0808b00d2275450c8e8b0f121a846fb4dcb88e239421d7ca651d42348c5488a8d0562178454083af0f6e26744d189b1131226bc4b387d714fa10ec532847714d211c434a87f3015602a42658a650d8a1b0c11d851914ba18bc2008dca875f0ebc0848d2315222a3415885e1011601a44ea8a19011a18bc3dc899d133e26c44d0853b135e270427787d30fea1c4c39c8df6875f2a045328d231522)) (q (ReplayFast.packedGroup 6 0x2ca422a87eb099e06ac2bc8baf0cd12dfe3408bab16fd3c2679284d29a2b245c1538a3514e227c422784cd099e0c4c19183290f021e0c5c487390e761c4c0e3819f1646026c03c86a117cf156c384491796560a9c3fe48f58a462dca423c335153a29bc4f785b50ef21e0438982c91e9a0c6446089ab108e3d1442a8be6854f24dc5728961164e2c2c1538b25101e20545958b2911ea0f1c20083f5153a2b3c429ce690f6a26744d889af17560cd44cf89a113821a044cd89bd11a6252c4d18989122e23241328a6f13de28cc78487f508fa19fc04388531356211c44d8d150fae111c03285710ae61a442a8813b02820eb41bb81e9043d3c263da8681133626f4469899d136226bc33f833517322eac53789ef1466021c42989ab108e3c2247ac93715ca258459382a7164a203c595881516521ed44cf89a113821a044a5899d136226bc1978a6f13de28cc79187f508fa19fc04388531356211c47a8acf17561f4c3eb844700ca10ec2b884cb1e4b075434848f5946a29c42278349105e23d45c484310612071c3a9809a9e4724dc5728961164e0a9c592880f1656205459487b5133a26c44d7873911ea2b3c788c7b5133a26c44d78bab133626f44698335079a2e643408a6f13de28cc33f808710a626ac42387d31e1334545904f018a9e154426c850c9a2b1c7c3908064975711243eb4b9985f20bdc1d448f5865e28d453889f1089e0d2441787d30e26152c7948b89055e0adc15a81e101363c443848b9901860e42153c8f5054e3db25bfcb7f17cd259e35086e2854f23d44b08b0b1756100454e893715ca0fd456784bf054d2156070844906e90a9e3f88b271aca266c4de88d3133e26844a589a31312245c4c3899d136223243b888190b6a215415348a188fa2e8a42ac5b5066a0f1c5378a330e721d0c39d874116461a8434881d9010e21544cc88a112ce1b7436d82310a320eb409d854e92cf2c8c19a83c704ca28cc14486e3164214642a7813b02820eb41bb8213048923d64b08b271756100454e893715ca0fd45678d65133626f44698335078e102c5378a331656259c58e810f07560eb417a867d0cf223d24b3cb0b0b6a2eac20089610c7e20245948b27153a24dc57283f5159e35944d1898912ce261c4ce89b111920cd41e3826514de27bc7a78f330f021de440182c90ec22c8c68a8f2f04823c925d5cf0116563db47808b2b1eba25845938b0b1ed22ca422a85b50f6a268c4cf89891342261c4a58bab054f0a9c3bc4bab946a29c44f887390e762c8c35086db0d221b7429b853503aa3cf4784809b17563c8a7aec961164e2c2c7808b2b1ed22ca422a85b50f6a268c4c489871eba1de433d82a716393d7622a8f5d1edb19ec58e4f5d8e762c8c350873912c22c9c58587b5133e26844a589a31312261c2da8a3514e227c434881d509960c4c19182870f061b8c38985370a6a152c04d8bab1eb93c8e7918432909b01944a3884c9ed31dc44b08f010fa220627afc7a30d653d7621982b71e4706040104f0190122ca44b08b2716161ed44d18989130e16d440187391ebd31c631f86288b031e642c0879e92c3100c78089610f912e3e4c38989129925864f88a7108063c047b48b2918e22c7458586e90dd62c845918b250a462e3c5958d0712c625844d889bd135e26047914b8f8a461a544f88a711ed22ca438a87fb0e722e3a790c961137a26046cd4f0198e23c0458e4c7188063d747908a7113e22c2c6388f5d08063da45948f5b16413dae28c86269eb716d47ad4f6988aa1f9c3f484cd099e0b742c381ab00f13d9e2018f658c6a1f2a787cf0f0ef13d766388b0b102e2c942da8f5c9ec718bc118810907593d8629a862e9ebf1de438a8b209ebb204c5948817164a2c847adc715182d31c62018a7113e21ce46388f5b164a1bac1978799099a1e7c22984510b0201e27adc7390ff62cac39d8cb9164531c639c8a3513e2203440b8b2b164a1cec59186e90d421b6c36e8535049e2eac6384f5989be1b0a7abc6951641240e26c89029eab20fc40fc81f0019240e3bd8779063215bc4618509128e240a7a9c5190c5d3c9679283191356230268ac99b137a234c4d1898912ce0eb436481091a293c9638e8f249ea30c645cfc065173e23022a5c54b086124064cc8900854f19d458f85e1146a29c44f887131ea20abc5d7864f054e19427a8c431173a2eaa7a7c3c708062c9c49b8ae507ea2b3c3db899b137a234c4d18989130e26744d889af066a099453789ef10122ca438a88030e721f543bd87790892111c2d98065108e26ac46083191e9b0bac17483a89e9710ec2184f49887603541ba4f478e261c547a2cb291e8711543f34f41818e1ec279fc1fb045d3cf6101820108613cee28c86da9e73043c54e4f37841a08c414a4f358ec2200a799c73910053cc639c8c289e5f08fc34e86c49e5b1cf439f88f5810e23d42414f2b856e10c2794c4331e3a132a793c34908613c96423889b17ce087c07083769e471cec38a877b0faa0c4c21d84cc9b3f0d5c6cf4f1d838e067c0f24f1398861ed25b9cf130d8524de5b98b1d07d224dc5938f011e3a3c865928f1f8dd61f2278ec34f07d20ef41188255164624dc5938e9f16562dcc58e8f011642273c4b189b1135e1f2459083e9069e0ef414384cd087611545948f1b8e2a1f5278cc7791c57) (ReplayFast.packedGroup 6 0x2724010409381260082020c0410041019647c8064801b23e400648c591f22312043c947010d20ae4a3882a911b251c4464843928e210a425c97b109520b64bd882c904f25ec41348239332208a44ec999113921a64cc886890c7266443148419332210234fc9ab0d3d22464d58890924f26ac4b748b5935622d244dc9ab113521864d58860911f26a444748b3935222ca44bc9a1112d22064d08880924b26c44c748839362220a491c9b1128923a64d888e8912b26f444a42fb937a0bea42ec9bd10b9213e4de884e91f726f44a1485f91f6217a0cec8fb033902fe47d80be91db23ec476487791f621da271c95109c521664a8885891fb254449f41f7931207da3d4c9970f5122f64ca87a8912f26443d44895931a1ea2449c9930f511a7e4a9869e8baf249c2eb4891924a175a447c9230bad221649485d689c723f427142fb917a0bea0fbc89503ed220e44881f69103224c0fb485f912e07da42ec88f03ed0676442819c90b3220c0ce48579102067205fc85f017d213e42e80be810f2164043484b90ae021a032c84f00c921264248064905b212c032400d905a0032415c82b0019209e413800c9047208c0064be38d522f8a78ec73b1e591b5e38a86d6822700e40894b8380762e0a464c0a911913bc60228ef09a6701146994d31902a34c2775c6951dd50ece1a883b29df30d4477c4ee787d63b9a665c349199534e63528d389adb0f1c6b6440f879a103a08bc039022d0c6e051831a97bf1a845ef431d81460c720eec0a103b903ae01380ea8633028c18c42218052088210ec0290439087e014821e823300e408c411580720452122c03b0489090e01d8242849300ec124452b807a14aa297c03d0a5d14b601e852c8a1700ac285450980561422286c02b0a192f863528be0809b0094026404b804a012a2dbc0a50b6d013e012804e81d3009c0744f1185a63cfa772c8131e85394e1fc8c0e9803204c6004e2d815a3b92706c6351c19345e0228d169a7f010469f45bf815a16fa29cc0450a7114f6022853c8a7f011429f453b808a14ea289c0330a25014e01f80528b8302b42e045bb815a16ea2dec0ad0b7903fe01780fe820700bc0814101805e0402082c02f02090cc6055833080a300fc02841e5815207922aec0450ab904be020812e826301040984133808204ca12fc04304bd04d60208134820f00bc08342638086098a130c04304c1145601985148a2300cc28845178066145a117c031045d08ae018822a845b00c41164d4981523c724cfc0331a9125861a78efc920714dc371428592060a124acc22900f10a165938285091a2cac23889611a01240e4ac8903197125962018f1e92b325641e38403164e1ee44cf89a113820a142468b2b08e225843fa4959850a1234595847112b225843fa89c11342267c4b2498783c613524b2c7b5164d2586142848d165628d453884890916026c39c8a3513e219ec4b0495992b2240c78f459f8f32167c3d0495996462c94585890316423d1c34a8285091a2cac39d84710fea27044e189a1131225644b289870d66341c2a08778935f11c43fa4903850a123459589af12061b9c5388a350916122404d86a1195a3db25cdc231191926be4d78b27164a0a14481848d165628d453884890916026c58585b517361ed44d18989130e19d43bc8b1f0e26339e2b386a10ec61c225cdc903050a123459586a1146a29c4244848b01363db439c8675163e353c2b3842d0e2126be142848d1656205c59288131652240c3748a3514e21224245809b08e22c8438a8b0b0b6a26bc71687f4935f19ec79885371639240e1428903164e12345958a3514e21224245809b08e227c43da899f134227043fa867b0e72258658e8675163e159c6a7842d030e2e6a49bc5670b4d240e5918285090e2b942468b2b08e2099453789ef102e204c5928b290e761fd44e089bf138626844d8898912b225944d7898712062c8248bc3cb1785240e39d89cf0d2a1c545f58d0704821de435987d5059616d448148d39ca61ee2465c2310a321b82429c9a111951fae3428b1e854f067c2674285854e29c44f88285164a0cbc4698961164e2c2c3f58401153a0fd4567893715ca0f1c429891691a72ca422a84d111931f9c67387e8908f1cac3968078850b25845938b0b0fd6100454e83f5159e24dc5728d65133626f446989a31312261c4ce89b111920f1c1538265050a211a784cb8d0fcd2dfe1578430850b25845938b0b0fd6100454e83f5159e35944cf89a11296245c15387390e762c8c3508b7f16523c2414882850db93c2622a84d103aa34562da869096ff245c4b08b270fd6100454e83f5159e35944ce89b1135e29bc4f78a3311431d043a18b7f0fa51fae4b08b27122e0a9c49b8ae514de27bc5198a7113e21ed44ce899f136226844d788c913821fac592832f099a10ec227845508a611445678b2900f20cd41e68f1106e61f542b682cd0d022eac3fa867f1141214642880868fd724dc5728961164e2c2c3da899b137a234c4d18989130e26744d889af122e0a9c53789ef146616d468a8acf066a0f343f587790f020c4c7a684cd08aa2ca433f8b7e8fd725845938b0b0f6a268c4c489870b6a3454567899f1342252c4ce89b1135e245c1538a6f13de28cc53889f10e721d0c39d874116461a84784831306521e0c389870916fe)))) (q (q (q (ReplayFast.packedGroup 6 0x40bc39c87f31f8e2d5435087b120622bcc1d48b990462021c518897d0ee21d22818cb191fe60d441a98aab1322012429a8c9d04f540be59b899b1892268c6058e7b14162a2c52787f5170e11e45798b7d10a22e8445f8ff31f9e0c6c5558f771631409e20988b5054610740598174a00701242a84fbb9f76409a7e7c7170b661de27e3c2190d2a37fc3a390029f773eec7e783d71f8d3f3e7dd865b0fd210ec7e3902d0bb6196c7678fcea05b08646048ec8a0571c4c27a86baa053086435d4fbb8cb6176c7678fba96cb14b45b28b29158a2d8c2ed90290d0219fc33d8b370c6232645f287cb021240ac5a687cb2052282c5458a4f066e08647dc83ed15562bcc23b8b87075623542f88e0106ee1a5c34c869501ae207c5aa8b7d0dca1d0c5ad502b866e27046f283ed1fb22bca814c3c907aa2bcc7e08aaa96cb2d945488ef716552d965b2902698f70bcc63d4ef58fd21f9477a8650a04f27c45388fad9f4a197c3308fac96cb102c2ed865b0fd21f941718ef700d6409476d8b650ca1409633d8a749def196c3f285db1d9e3bda296c52d20173f7c56f4fb18d361a745c0452d9f623e142968a0f14a62a3c5638b2b168a171c8058b6107ae1ee44ce8b4f204708647cd500b9656171c5638b4f066e08648078c73155914b67d88f852012402c33a8b1f0a5a2cea810c3d71fc70cdc7f1452d87ae1ee44ce85f119de1ecc19b82190a5a407e1bb901d8f4617b435b501b8cea2d0a7b2c3ed1ec9402e33a8b1f1682402c59d5019809214042d78550a02f1cec5c35015841e08546bf500b8cea0cdc805821907aa03941bb88cf18ee3b842fc501398aa0dda808c3d51a37039410c85051a35403e1ea8c6581ca31946af500d8b92172c40d500b954231ce31a8c72a01319d455d500785d22142802c7131b313ff62ea88229f633ff47d850038d6e2df42b98ba0a00319945c64fff8e4a01944ba4ffd8cea27e27fdc0491cd6153c2a88c071ff313642974ff794fe290c5d14ff5843238027d8cfb116c5380667785f10d6e38041bb4ff38bb218cc7f8c1250c513fbe2e989249fdb07743484feb847208d45c04fe98c66182a7f3c3eb1fcb04941df4fe3887a08541b9424984fe09f40f482489fc317542e9816f17013f7e33a8ad29fbb06c43344fdb98462b9a7ecc47707553f5e2d285389fab249466a4fd38b3a16ea7e8c3150f013f3e53e8fae9f9b11ec23c8ba29f971eb41df4fc987ae1ee27e3ca0915123eba4fcc9f914f23ebc5a14fc5973e0c6a7e1c6e50f913f0631b8fbf87e61f2a7dec17117293eee52e8fae9f7318dc6394fb790c621227dac31303aa134a7d9c5b50a9d3ec65088a911f5f3e9433286631f5b2e3463e87e69f571a543b08b008a8329e400c8015002e250a296c9f7147629dc55d8b4104320f5c3dc8f9b13391386270858d0be617bc06f85410ade14b27d4c33712493e9e48e85549f4b1f943f48469171914b628588ff120e206c34e852c9f4721a47354fa186a209827cfc7130fc93e760ee882d11153e6e19b8c5d0be224941bb8ec90d2e1a6407380df087a206c4228f998a0e17ba7cbc99d1f2b1a544924f9395a619c45684f91963e3e3e3388b1c9f1b1ee47c5cf8b07a20f5c5644f8b955e0f345584f859f0a3e2633a8f878cf62cb27c2cb391f0719c45a24f81867a0ea27bfc2a90e193c2e15b8f0a9efb16cc2d68ba29ef703f423183909ef33de455883db152d3de61e983d115253dde1ed804904fd3dd612c86e29ee70adc423870a9ee3211c3844f6f8e2226ac15c4f6980e201b43368ece9ebb0114020862a9e9f16d4024854e9c672d3c5638b571c662bd27a3c031005e0e4a7a2c6a906961ec279fc7890f1a1c22798c5dd0d4e1ec2796c6a30db53ca61c88397069608aa029c0a700a53c96307860d0b0619b40d5805302cd3c8e5048a8900f13c7e007801106b13c465758a171591336e550810f15d1295600f82070ad61c42528c6a70d520082526ca490cda182a524c60f035e182a522c34d0bbe1ec2520c12b077d28f6273850f1431283600d834d141928e672187d3146b1c5456a4a318de61b72516c4410e2a285c60e87d494530d64020804307852896018802f072d288602280430dc5287649286c70c3318641d64a198e1226ac39b4a1784322fd2506c0f5139b0e4c1c889c985be08aa4dec5110c1526c62b484f293571c2416b87109353085c5f548d78f5e235a010ca050041265e4fa8996932b27c44ca499393ca264a4c8ca0d1321263e504898e931b28444c6498993da26224bdc9e112f525be4ec896e92a728044a9495193fa25424a3c9dd128d25164f48944928727e44a149a1890e336a04dc9d5013524fe4ea893e9253274c494403f805a00fa01ac9cb006923e601188f8933300c47884053805a014a028c02d00a1013604f804c8097027c025404f813e013a026c0370099012e01b804a809f00dc027409b939a026a00cc0190135005e00b809a802b005404d4021949200824cbca390041265651a8020932728a4010499194a200824c7ca4d0041263652a8020931328c4010497b944a00824b7ca1d0041254e522802092a329040104947944200824a2ca2d0041250e51e8020927f28640104929942e0082048c0910041023e0478020808b011401040438086008201fc03f004100d601a802091f3) (ReplayFast.packedGroup 6 0x41fc6958b18a0ff06fc0ed81750b96403a83dc0b902313ed6238847715e60fb41ea8b19009234ac7da827e9e1b3c3410c8b4c9e1b0f54072833706ee233c6748c77118e31245c888cd181610f421f843b14162a2c5278f0d0fea1a0433f907b15e60eac1d48b99021608cc83ec8511cd6208c27d8844a0f70f541f68b19009234ac13f907983aa0c4c26a4f0d88e211dc57983ed099a133c18981d504ee3c340a3503781ca0f545058a8b149e0cdc3208d65133a17c47f1903706ed103610082b883e72b140f983d7081941de2f8867b166e178431a862920ea049457941f38c822b140f9840d881a2d7a83ac8d51d2541ce0848628881b31cc13ac67b166d07ce3dc899d0be2282c5458a4f20b23b245058a8b0f7226742f88fe3149e04dc82c906b08f211ec7dd867f10a2211441e905708ee2bcc1f584711346302c62e83370876103449284cd03e60c4c13a85ef0a02013282cc7b9133a17c47f19037841e4162206c5c5166e1e8c3dc899d0be23f8c7dd899b14162a2c527833720d611c423d847708f21034579867f07d6049482b83c3046221722f6cb650a5a17b481b50718b8a2ce2832c89512aa1ad281bca9114223eb22f6c5ed206d3ac655e8ab50a0a1ed44ce8cef18ba17bc2fc87a306da2fb22f6c5ed1d620f5c832506f84b614dc81a5065951228247d650638a0a17d22f6ceb1066e190481b90630bda1ee44ce89a3134a17c4605894f184a3eec7f1837701ca419453d8a3f20d611ec23c867f10a2221c42281dd0d2216bc588506b866e1ee44ce85f106ee039406f8fe31f7630944d2894f133631244d18c0b11d21fd4340867f2046415c4288b7d107a221c45f8845082607740ba8691083e16bc2d981ef009a0c6c13a5065866e17c46128d2d1f3600dc01d827a9a5b027c051827e8bdb17b4238847b08ee11e48318d2c9e470a8420e4d2d95e22a1c525867f10a234b446688cf178a31dc8358b4a9a5b2a1c5448a09140e0cdc7dd8fe31d920ddc422843b01ca15b455483eb099e13340f18f2305ba34b22f6d06320ca1fd433d867f0d0217b2836c1690ca117b65a585ed119a2f144678c7720d7419c58b5069882e0a7c38550678a0a17bc3d18bec8bdb2cd42f08b4b150e292c50383371f763f8c1bb80df01ca2aa42f688a911aa244c7d18af1024a18bc28c8b170a0a15242d78ba116fa408e17682f704ed17b65a58a8714962a245048a0719de17b4811506596962a1c5258a891412281c19b89c1137e0e8c42990230bda0dda831c641005208641078215169629ec51f9059a0b21fcc82f50578f72267462e9056a0bf1ee44cd8c490cfe1a043fa899d0be23eec4748c5d041e00a419b904d20be17242f7906189ba249282fc827104621fc735817520bd17b63d185ed0d721c4c696505f85e6107a824c2130f7226742f88fbb11d20cdc826905f06de412282fc7b9133a31746ec905d8bf240342838844a0b7214442285070bf141663dc899d0be23eec4cd8c4918ba1fd4340867f08f2415e4288e6b108a13ec82688229f3717c467783370432407c7cd504d8b96037c6ec44fb8b9213ec2f7504b866e292c543904b118e2e4461883ab1f4602e420c504b866e3eec1ba80df14962a1c7d1904b11a93e8e1d58b991f46045a825c8e92093106463d84169d6340dc75883c907aa412c33d8e0d208e2e346964e0d94ca29647068a74a08316d4588503f8a0a36ca758d037081640fc82686810cfe19ec3f99049208238546da8a75150a178475d86511d621ec2820c33720821c4c82b89f518e62764072900f06ee1e8c6a55049866e1f9c3f290490876119c70a88c7175e2e4461880231396274c20c841705e6212c735886b20b241444fe505987560ea405c81170466208c2e4900ea0a71a84385504f8a0a1aea826c21920821f9c3f284671c2a4132820c9fd14fa415a81fd0370d0219ec81f90410fea2e1c2388d91209e0cdc828871320a623345e28e7b1bfe41640078011002627945008bff0dca28146cd8988a0b3414482bd04b1719414e19b8ec906ee10ec07287e920a6133416e8baf13ea27947b289d8a0a710141f68a96a0a31f9c3f2904908ce233c5d78c77001e004400989f513ca0fb43e5863513b22624821c0e51d49410619b89c11386214c73d8c251f763f8c764843b0fd21f9c70a8661208227044298ec908761f9c38987e91c2a0e8c3308337184a26fc5c689cb13a6410a81fc67b206e086481f87f5170e11c46c8904f95d60fb45ff87cb209e41444fe9052a0ab34ac4c450539dea17845975051a0961f8c26784cd05ba1e441988baf012a27d431a81e4a09f1f9c3f28467209b27f45d7503fa06e085410c80290cf61a0419b89c1137e270c42988e91cf63eec82489fd209640fc70a8a750fd2178421d865102d2364420c504b8cc234ba824c7e70fca10ec2338e1506ea2ebc072904793ea31cc4ec5045954631cc59750438d6a1e8c7cd504193fa40fe3898d0b147e29ec5a4903d8ef61de418a8f7ca0771aa4156870aa073171444b503793ba29747d64fbb866e10fc073837496cb14b45b28fbb205e2d8a81ac019002a010a817d02f165140ce1ba8193083122464488924a063012413e502f8cf62cdc33f8681158a2d7c2ed83d70f7226742f8902113362e444d18c0b19de282c5458a4f066e2d3410c902d087e)) (q (ReplayFast.packedGroup 6 0x26cc4298a17169d3f6e175827c8a3f16ac28f854e85e30bc41514c0998120dd263dc1150c8207cc7ed90cb156e435c63d50e5802e251a86bc3c70cf62ae48688ca5158543467c583d9219b43445494c7ba066287c52d833708821a0433f8e43136626b44298c3118920dd420c84170fea02cc63d50cba19643341e383c907ae0f5486b50e3802e263a86bc67b218242e43e550c1a1822bc2866cc3b20670cdc2209032881f103c4f14c3b8c820cdc2208e43136626b44298c3118923b247f183750832105c3fa820f01660bcc3408c3aa197435c86690caa0672eac4d989ad10a630c481950e1946629bc32083370cf6390c86d8b1d195e2a742f090df8c6a41d2865ca3314de190419b90cb21b643765d58c1d10a9436e33f8681066e110472189b3135a214c6188c4906ea106420b87f501ae31ea86cd0c9137d3ede7db80eaa1af2c9c86ac3d71c353f6e08a81f308ee3f6c55b8ab1211a2b0c1f687cb0c62434e33d8ab8857f07ac15f82a298c318cc63050d18cf63fcc55c50cf933a43266578e429fb704540f98fdb2192433c23b83d521a23ee454b50d1984619ec85c50cf9fb643361ea90cb953a31cc7b650c983e604547ed83d7164e11dc863caf107aa43068608aa8a18b035430650c3842a0de2630c125077e31841e1835106a6182c2728042a18319ec7f98b349fb7429c23b8fdb14de298c1f687cb0c6242fe33d8a729fb711dc2388641215a21c44558fdb217a00e401b803b144e052c1f681d509a60c4c13e50bd88820cdc429837510aa3b241078fe31c8626b46189026a177083c1514fdb88ee19ec8578fdb217318c431b8a9ea16f009c0128001029142d62b085baa16715d42dd50b194663ee450d50af95ca2a748518b1ca15b26cc72150a79c8626cc67190a70f722a1a853ce431366214c4d68c3119c6378485350ab824a058a853c33708ee102c3dc8af1214e2154854caa907d6422a853c7b908823b24107833706ea3f8c3208a4b204f11e423d8337088219fc8138b7ca13f1544535509d88f211ec3dc899d0be23f8c84dcba1192517b643f817489c3001c00585d6890b302481041158c820cdc0f984410bda283c5298a8f158e390c4d989ad136e24bc42d8c31129e22e41e483d707aa2d845568c73167217146d98da51766225c26e80e7022a106420b81f5104621f433e8174822b07146d280e71b6613745d985c5066e1214178841d02ea21f443c88691046221c08a869903ba18742708690890b121447b8679010d22e672189b319c6214c4978a8f14a6283c19b84410f723b247dd8fe306ea2d8410780df01ca2ab46398b390b8a36cc44b84dd103621142808b1a8bdb07cc2f688b8a11f0cdc4d989ad10a6225c6188419082e07d4151805f042a05d406f83789d631104425887f1c860cdc4d989ad10a630c484e841891730cdc2208e43135a30c46248419082e1fd41798eb11c8626b4624867f0d021fd422083371862105c17984191366214c497864112162ecc45c8a5b143e212c5be887f02ea039c1bc85f303d641fa45cc92f176619fc34087f505e619ec4298641066e22e41e483d5211e295c50d909aa11f427c84750a581ce0de284fcbb30c82427c8518a732137212c5be887f2135428e2f090a18c6a3fc284fcc73146d22e634087f505e6214c3208ec91fc6427410788b89d6319fc3408e431366338c8488ac31d621ee2848c6412121427619b8fbb06ea037c0ba50919c8626cc429892f066e1104485909107ae292c5438b7d08262ecc84dc17501ce42661bc85f32127083c83f4bb38b962eca848ce43136624bc4858ce310a60cdc22087b91d923eec7f1837514962a1c10780df0a5917b60f985ed08f211dc23d86410882390c4d989ad136e24bc43888531862253c8489093212f287c4ed8a5b0f660cdc33f885116fa39ac46f841310d20f7c0728d5f06f217e46d285cb20fe04640f5841d02ea076c55a86910a8e0512849ca1f13b6296c23c847b066e3b247dd837501be03948498213043614b284ac7210e3e2e52848d09107aa390c4d9892f07464254551821920ce2a6a84ac9b3125e0e8c849821920ce19ec6398b0ca12719ec82250919c8626cc429892f08f211ec19b8441184a3b247dd8fe306ea083c06f80e521213f6e7ed8c23152d3f6e6398fdaa12319ec8488c73146e29cc296509194ae286c296508f98e62b9a2f6c5ed158642367468e428bdb11dc2058e43136637842f683c707ae0f545788aa921172824238867b0fe62cd42f08125077e0f0c317835106a628a411885190a6a1b245a945ed9c8626cc6718853125e11e423d833708823b247dd8fe3184a0dd410780df0f72292c543852d8cfe41f20f9c52d03e617b2844cad90e762b5a843c85116fa41fc6ec85ef0a0e13fc42280dd103d4216282854ca1071a545f645ed8bda2b7281bc85116fa3ed483f8dd89f6b038c06c884509f6207a786c2c3083920865b288950d6e0d0c4104b658d321a5c40f45ed94c227847d641f38a5a2d942f68ac516c607cc555903716be03941ea8a0b1516293c19b8f0d06ea231c4678c31189231dc7da820f0d0219fc8408b7d08f2105c17987f4a103357c83fc5c90b96207a7dac0e5066e0f54320903716be3c341ba88cf19d2231c6248c31119a302c5458a4f1f6a106420b87f5037e0bcc33f8b7d0826) (ReplayFast.packedGroup 6 0x8645904145822a05143fa81f383e63ac605280a1150e33de3488cf71f9105162058145215202940508e6083e719ec19b905910a60ebc6718fc916be2aa459a85e1024a18bc28c8b1703e610fc0738fbb06f209cc758854e83e741646718fc90cf62cd455485e1024a2c5c31785191496281c5af892f17660ebc33f86810c820cdc0f98949102a23a45ac87430b6a2df42a484130a0205d45d0843d0831416639c867b066e23ac82c843f2032105c20c8b5f15522cd414f81690bc2049432886570c5e1f7427585a120a614ea82cc64120b22aa44eb8a1b1fbd41664a581f38cf619040f98b3513e628dc7ef41f38cfe1a0432085e1024a18bc28c905916be292c58b881516b21d0c2da885103e541661eb8fc9133a268c2f88cbd185a3f7c01b8a4f145e20547d98a469fbf0f5c82c906a828b102c8548fdf028942a66f08ce31f9242a27efc67b20322aa47ef8b34a0330f5c3dc8bd31f753f7e073843f08e2102c02983eb0bc20494317818f12960efc1a88353020a057c0ea869110ae05a432b84eb131228a44c885b5117320545024145929605142428a4b15520fac45c448587ae121245cc94b08f219fc3408851110e077434888b907ae2d7c58b8eb18b6a20545ac48b980c60174205909d1fc62fc4845414588f219ec33f8681028a2cdc4f98a37102a214445c8b3291af3df47f64145828a00ac0138a070bf20f5c6318c2c828b11e433f8681028a0fac50d819d10a222e67be81f3910e3fb20a2c5e10fe611c42058145007a272c01d8a4b14360f5c09287b9077e18bc4d1835106a628a45e785350d92290a0a2c47908e219fc3408fd910a22e8444381dd0d223df42d78145033b2aac40a8aa6828b178409283bf0c5e235c58c89ed1a622c5208ac11515be3f7c08a81f315be0514567819d11723ac44e050098546107a161c4430faa0b0c20b4fd18e863f427ecc47b08f22df245cc11503e62b7c0ce8145159e22e44d98eb19bca3ac27dac72113513ac633d8ad10c622f943e58109078e0fb45648c8d867a3f6245cc145159e19ec7588ad1170e18c46118ac8833b04540ce89c119c61052440c48f216910563da8ada833b045456d81f315be067433f8681155e0f6c3dc89a3197a302c4ce8caf14be288c4ef87d70fa6110c22284150fea22045be8ba10ae215cc8018acc91030bb417b827d00922b3220ac67f2011067656d8e8d15b6051456787d70fa6110c2228a9514be288c4ef86810cf62b447f98ac91f160cf40ce8b8684db08ec646419d8f72266c4d28b91129e2e6485e41459fbe2abc8658adb028a26fc65788b8828b432c56d8aaf215a43c41e78ac914be288c4ef90e9136626dc4dc83a3125e0ebc4a7867f028a1fd434090fd15aa43d45be88512032248403080e303b617cc2fc86910f4641fc28282110b6e1c5435a41458cfe288c23d8a5f08f239ac4348b7d10e224bc1d183cf13be19ec87b8fb5088a038c0ed85f3033a1e8c3d3907f082a41ec0a2827304da2202874caaf21962b6c45cd0e9117143c68658a9521e22b6a758c7d70fa6110c2228eb0a1e719ec8518ad0a1972abc86587b4a19f1f5c3e98443088a333c4a590bca15b297c51189df155e433c56d90f3215a26cc4d689b9195e0e8c49788711bca0ebc624867b0fea337c568868121f62a5487c8ac9067a0eac7c08b99021608cc5be8e6b20fe208c56684f70bdd43e63408a5f14462abc1cc90fd1cd621a456a90f521f240663408aaf14be288c4ef90fd16fa2e8480c8acca1fb0fb43a3874315ae3f0c56c50fb8bc2428c31a8ac9067a41d285aca61002a006400b897aa15b2abc8678adb21e622e2758c67b15a219fc340871314be288c4ef90b51d6122e633d8ad10cfe1a043e987130fae11142218a5f1446277c45c8ba116fa42d43fa89c1074624bc85650b58e721d1c3a18ad715b21a8437290b4a1e72abc87489b313720e8c497887121e619fc511847908f6297c735886908ee19ec87b8fb521f3111407181db033a41ec0a350f795aa43d610b906715993ed65118a5f16fa277c5d088b915aa2df45d0885120b6141c06c8fb516ca084435c50f3952a43c6639867b15a143a623c847b14be288c4ef87d70fa6110c22288b9213542d63848797195a42d2867c7b92197267462e8caf0fa61f5c221844519de42b652f8a2313be2b348568ad4a17b19fc428909b110e15c47f650ada0ce141438f82111afe17ba804ca5f1446277c23d84791d632df45d088b98e3e2b5208ac1f3022a402456388b9165643a48658ac6917322e41e483d707aa2bd45b08eb11559402608a900918f60f541eb83c9022a349433a8ae915423ac67b28f8498f70454804811503e63ac433a90cf0f722d0433a8a77147640cc63d8fb921b62a82758cc7b1d6219d423b8a3b14ee2ba48568fc1217a2a82758c6751d6143be2ec860e9d63386c5a04c7b866e110463d8675147629dc58f8e43135a30c462484170fea337c17986811d6143b64d98ce30f72349263dcc7b21d719d458f50d796461cec5924c7b866e110472189b310a630947648fbb1fc60dd4107867518f5284e2aa891f00ca284c0064c7b81be390c4d9892f08f211ec51d8a770a59045608a8c7b158e2cac86b90e987920f5c1ea8af516c23f0455650e791a226e472141bd837a02e40ba50d798f62b1c0f990cb9c86))) (q (q (ReplayFast.packedGroup 6 0x3fe42a841f587b217c46b58c2d11d20cdc32d8d4702d2107c20c843b0fda07d4050809f029a0dbc69641f585e6196c2ed864f1a8e3b3c33d867f0d0207d451b8a7516fa22d41518569171a079c0be899683eb0bcc33d867f0d0219d42f58f2320962df445a82a3000e002c0fa88909e4740247918815148d3c8e02483d90cf619fc3408b7d1cd6021c3948ba1180e230c2d78f230636153c2a88aef04fa136411d852e99ef12141ec87b9133a17c46b58c2d134632f46058e7b0cfe19d408a87f319ee406451d8fd9102a2e8459f8fcf167540661ec8d6b185a196c2ed8ecf0fe619ec33f9019146e29d47ec881517422ccc2b685b318fa360c3bc50198fe611e423b867f0d0240648258fd91efa40f48248ba10ae6400c571504b807a00dc7d98a2ea093196c6a385db1d9e1fcc33f86811fb240f45d087130ada3c8c3f68a6d18f9406632d8d470bb611e423b867f201201248078f23174223047ec831b007609f2807c81515dd402640a8b149e4704dc02485af1d27153c2a8851909ea18bc308812b034203fa34fc5db0cb63b3c3068d4701aa0684061818906ea022434f419d833a050234fc43b171a1fb20cec67b0cfe1a0433a8337022a33dc0ce8f8514762aec5508ff307ae3f24574899d133611dc34f8b86833b19ec19b85db033a2b145558b3707ae3f247f9863313362bcc5c884771d2506762ed8cf70cb6351c3278169033933de05280a119ee296a0cececf0cf619fc3408337033a29744ed8a1f21a22ae454987b91fe618cc4ce899b134a2ac4306860b11d22e444a78b8717323bec07c8577109610ec21f843d00f2222c3f6873511ae2b020cec67b066e0f5c7e4899b1722067401c803b143628dc1d68ff3144d06761eb8fc9133a17c461689a5129e23a4242867f0d020cdc0ce87f50832107c21d843f05e61fb45be884b1742222c0ee88d70d2216bc3948b14833b19ec33f868108ee11e47ec884b111622d419b8815033a235c21f8ec921761072758cc7d1b0506760ce88eb95de3fcc5994141822a0504040c6750d0219fc4fb8a3b14ee2aec5a18b1f168202042428fc920323c8c4d28479129e212c445881503ba2cfc7be8690828b14642a78a6a828304540a083370d0219fc33d814514b6276c50f8ac3156e2ac47c587b908ee2e1c826899d133631742f88b911f463e045cc80e51abe2df41bb81e920fd051633f86810c820cdc0a283d511d629bc5198b2715ca35942428477170e26744cd85f111d22e446b583ab1f022e64085823316fa104c45a8175201123ae1ea867f0d02190419b80e520f602045af8a0714962bc423b88eb170d020633f868120d611e404041458cf619fc3408337028a29bc5198b2715ca0f5c23b8b870f7226744cd869f8be22e447d183ab1f022e640038009016202ec11d8b7d06ee249410c869e828b3ac433d867f0d02190419b814516be281c5258af108ee0f245c3904b087e10f440a8b590e863f7e4288f7d110e0774348894b125e37945d98fa2828b0cdc80c8fc913362e440a28f23007200ec1d88a269e470f5c7e4899d0be230b47ef414587ae3f244ce85f1185a26944a7867f0d0211dc23c8af3144e2054428909d15de221c2d98fec828304540a28641066e1a0433f8141158a296c4ed8a1f15862adc1ec8d6501ca26744d18c5d0be239ec2fc8fbb06ea0ddc21e881515821dfc3fa904915791dfe33f868108f21fcc7ec88511efa2e8445f857306321dfa0a0c67f0d02190419b83d51e462ca44f78a6f14662c9c6b28485133a268c4d285f111d239ec605894f102a2c946b5900f0fea1d0c5be8f7d082622d4348905907aa0cdc06b814102ea106420f836f054607bc13d500f946629bc33f868108f21fcc428900e9ad70cdc21f8d6aa01f29bc4f788451f9e2c82791c3d50cfe1a04320833701ca41ec80787f501022d7c5038a4b11d720545ac874311d624bc4298bb31fc63eec1bb820f20f923ae32083d501ca41ec0408a0714122a2452588eb0cf62cd42f086810cfe2df47918739066e1cec5a986a120b6063c21f8b8d20d1416e52583d501ca41ec5be88eb140e190419b905f06ee233c63b905b1695417e45a8413066e086410782a320fe420420f892b02ea2254004869e810303941ea867f0d020cdc6b2906b133a02042f8905f06ed41ee05280a1013e1a440a688711295403e23c80e507aa19fc340833720d6281c5258fd9201e24bc4298d5f21260dda807c67f0d0211e48358a4b1cd621a407283d50cf60e64807843f03b63eec42b88cf20f633a40a3500f8d0219fc23c906b140e292c33d8b3501ca0f54296886f21593c8e19b82bb087a08545d7900f0ca241fc0b48f22a15b178407283d5026e31c4084814900922c5a296c33718ba17c45d98fe306ee083c296506b81ca0f5419b8d65090a26744d28c5d0be233a46168377041e40dc01c80370291051608a8145158a2b0c5498a1f14b61a0433f867b15721784092862f0a322ad483587f5215a205456050ad8b6a1d0c3da8851134620f465e804b0a9d41ae33d8ab90bc20494317851913ba102c23887f307d63d841e187b5157e08c44d18bcf0d913d862f08125077e3be41a98f611451051619b81150cf605145948b27153a2c741eb81250f7226744d285f1129e014c58583eb102a2c942da869103aa057c06a905986ee) (ReplayFast.packedGroup 6 0x27dc33f8681066e0f5486e90db0fe6390c7ec89b3136a214c73d8e951fc61c6c81e48eb8cf61a0433a881708820cdc2ed8bf720fa23ac81383c91c8640cc4d989ad10a637946188375075610640598117190606f2813c67b0cfe1a0433a8441066e409c82d8e43136626b44298c311892106420b87f50e86021c42588bb10fe40bc0ba805f03260a8c1078378a05f001c059902f054523ae33d90b9066e2ccc47583c91c8632bc83a507d8cf611dc3f988eb1c8626d473d907d0e2a2cbc5758be5024a2a8a83ec67b0ef216d454d8b0d1fe62b8a83bc02700520de282dca1b144e3fcc51b502794ae298c7f98a7291d723ac5534bf78d0219d440b8441066e0f5486e905b204e390c4d989ad10a630c41ba8bf51fc6106420b80d7041e05d443f8bf718921fd43a182a2a04f0f5419b90dd0882390c4d989b5135a214c1d78e7b186230941ba8bf51fc6083c82587f308f21a0433a8c3b204e41ae0518780a0bf083c813505b866e0f5486e81370bb619ec33f8675148e280c5418a85140a2ccc86d86311ce22f9423b8fd90a322bbc09581f30cb2197472180ff00f226cc30782bb075e13d45d08b15209316bc2a45015880a33de33a8aa0987702947be497392e61c8a296c081022a14b44098ac48a5b020408a8c3b10262ca480d881716b6282c5458a4f0a5a27044978853075e2c642da9015155633dc57983c92091405619b83d501ca35ac80183770a0240546af4fdf8b6a1cec3bc452d8c82205c5ad8a0b1516293c19b86810cfe19ec2968aab19ee2bcc23b83c9170e41dc3a18fe31f763f7a296c67b0cfe1a0440b8b5b14162a2c527852d0fea1d0c39d8b7d0eee243c58c85b520be244c2f888e920b5417e024905e8a5b19fc340881716b6282c5458a4f08f21fcc7ec8b190b6a14b2834d07f1249417e801854f09ee14ba82dc0e507aa0cdc7dd8fe320be0dda82cc7090fba193a296d05b0b6a03941ea894b130a1e0418b869103b614b45d0891320b1416e42983af1d2a41662809002987730ec82c901a9d2b0f546b58fe3174130ee0408337022a30ec82c905b1382214c6f283af102e41a45558637080a33dc57983c90756042402981631d2a2d32834cb5b20d218c413a5069963201242da854f0cf614647388b36a0b7282c5458a4f0bb60cdc33d87f519be1a0459b863120b62aac7f98af3079241d483b88e91fc6205c5ad874316fa2d3445a82191c020ddc34c8b65054602cc20f505b8cf62cdc3188e7117ca1fd419b83d520b6205c5ad505b8a3204242ed873b16aa1a8429a87b11632032c02485b50a9e2644488835117220eac57950598102204c08a4cf78cf633da817c337087a430a61dc115010211dc61d867b10262bcc5558cf7a1462cda61dc4770cf604dc2ed881315e62cdc3188be51ce204ac0f986590cba03fc30781f589ca14420f9cedb033a351a0a0c81315e5020604081f3158605041e383d507922bc40fa8b271a4a390c4d68c49186226cc6f08441066e30ec3fa8419082e337c34082f3212130ee554840b211507d60f98ac3010205041e490c682832b0c0a08d2483e742340404141a14e40cc8538c3a810305044e08de1022a102c0fa8cff15862c9c67b83c707920f545788aa90cf6020484581f316693d4e0738da499ef07d408a8081022a05040fa8cff066e2b0c59389c119ee2aa433d8b35150e292c5038de10816412457890a903e707cc7a9812507d617845448a09205e3d843178ee70782123c83750498cfe1a044298fbb1fc63794497833708ee0ea41198237176641f2817c12506a60d443178535131d3d4e5a981251ea6406634a8b4a9ea717847a986c299ef270442980e506ee08645a5469f8bd20d4c3d841f5828227041d78337022a102c33a869f15862d7c5a081f50bb6196c67b8651102a04dc0ce8b590c2213d458b90098b6a400a34fc1411382338c80c81411382338c6b2867b0cea214c19b840b201243445498abb157218cc34f4e9581aa3a5280ccfc91589402680481409d9f196c2ed86330c1a03c43058ecf024a18ac2728f0d008940264e08ce31f913fe61eb902d205210ec6c14f2380921532786c3511d631aa43d84e9384ae0ef20cec1a1018603fa0a0c1410cea06745af8b4114122a242ed865b0c9e351c2b0856918fa1fb45c685110342184267bc6751682176c33d8b3521822aa41e486330d3e30b62f8907483eb19d45a0865b1a8e05a433d8b35150e292c33f868108ee11e43f98fd921822bc41ea881516b207d419b843d062e3f8c46688c71cf630c4786877a83eb196c5438a4b1512282450381f5119a233c73d8ce9185a03840ed8d2b162d30b65d0903d0ada3ac20fac3d5026e196c6a385db150e292c5448a09140e35ac5d08f7d0ada2c5c63e80490fda1c4c81e8985075e3a4a0cec675028217ac0ce902f168506760ce83d90f7226742f88d6b185a268c73d88e90cfe1a0433a8141066e04540fa8a5b143e2aec32d8d4702d22ad467b87f5083e106416082f308762df404387ed1742230c38988150b5e0c643c18ac099ef287c52d867f0d0211e43f980871186205456084858b6a1de43c082c9063107d60ce83d90f7226742f88d6b185a269467489a3197a302c33d867f0d0219d40a08115090a33dc3fa81f5147629dc40a8b3f0e761d0c7be8e6b180e2c3c448c0490a9e)) (q (ReplayFast.packedGroup 6 0x19d4340867f0cf62b4c56885e1159a16d451a8c8310a21ddc7fc890f136626d44d68caf1bca0ebc73d8c490fea1ce439d8ad70d42224454a90f321f618d456486270c520cf429a85370212048c08f83b1216a25ec13582b31e0a1e0a641c743062a320a51ac5b50cfe1a0452f8a2313be11e43f988511ff226d473d8a350ef13fe620a8fd99d262114792c71b0fa53a4e22287d6915b0d447494881862e1e0a20ac44304931c743ea4221985a1f440f98adf14be288c4ef8aaf022a2b6c40c8771082a19d4340867f0cf62b4c56885e1159a1ed44ce89a3133632bc4748c0b197a2e4462487f504922b247c5833d07563e045cc82c3021208cc5be8851117e3c94314862f0a32088454a8f9b0c662b3a110c89b00923ddc085854d044213e440f42498f6a268c65e8c0b133a32bc33d8ad10cea2b4c33f868114be288c4ef82490e8e2df44288927117e3c9486783db00923ddc13e86c10a9a153c2b787d70fa6110c358872284930e642f08a5f1446102c56b824911022a52124c3db0092092417682f704f909264288e6b117e306c7928248882b1dc456d8a5f1446277c557847b08ee11e433a867f0cf61fcc5698fd910a239ac56885e1113622fc60d8415133a268c4cd89a5195e302c5e78ce9115a2a541ed8acd00923c947bb824904fa3a547fc86950442110c16687d49ff3012436185190a3a18bc7f58109068a052405b88949e4b0c6c1648e7d88861f523a4c97f0e9130b60f9811515ba204c6164c839cfa1fd2616c1f315ba2b7c08a8c2d1e4a320a7cdc33d07563e8c7b0c5cb01623762792cadb159e2abc3da899b18922e444d18bcf197a267462e840b102a2b6433a86810cfe19ec5698ad10bc23c9454a88ad0fea3d8439d8f8b15ae220609288810a6e18ba7b0c81515b21ce454a8ad10bc2297c511840b18a62b5c35090590ace2204564833d07563e8c2e580b10be522064f083eb1ec2124444048ad8bc22784205847108ee1fcc56483eb024a3d8431783c315ae14644564f258b6a04dc024863f1ed6153a767c23b1f013a5634e82350d8938463058d8589ce15dc2884c8383e62b32616c1f315b62abc56f8c2d1f160f6c54a867b1fe62b42616c1f315b62b7c52f8a23155e045456687b9133a266c4d288e9172231244a7867f185a2a5440a8ad90b6a1a4433a86810cf62fdc5698ad11d9e196c3288ac902d20cf45c38b991df606647314c2d8f72268c65e8adf026e205456c85b5200619d45fb84f515a6196c46bc6511143067430841f3822a0cdc0408ac703e6110486a8b6111420f54556881716ba2d3c10c87150faa26cc1d1885320520de427a80d511ae276e59588eb8a0a2c6a46bc63717ee183a450cac721aa2d845a78a2d102e2d72445ce110d2107ce040811516c6204c0408ac7151e294c5078b6107ae07cc5958fc9133a3e6c5a7452d83761a4226ec5b30ae61de2150c5b5163507ce0408b63022a20540408b63158e2d841eb8a8f14a62d743db89a3134a39ec605894f17ee2d3c10c902d03e610fc32d8b450ce619dc58d85b50d220a84731831520461e020f9c3d70f6e26742f8833704320ddc06a8cef03e50a865fb808116c22b1c1eb8b5d0f6e268c65e8c0b133a17c46778a8f14a6283c19b8b4f04320ddc06a82a1168a19cc58d85b51eee400c18a85031d2a2df2150c65b03e736147fc41758e361de2040c081066e14b43e884410542296c50f81f3156e390c4d989ad136e24bc4388853186231244a784dd0cea106420b867b19be1fd40df82f315722df42098abb0bc205a455b86510cae15e4337818f176605d226ec33708f611dc23c8ab10cea19ec55d8ab921462a4c072909706e907ce150852d010204540f984dd102e2b0226ec6751576176c50f89db14b60cdc86c867b19be1fd43408ab90e861cec3188e7117ca39ac55f85350212306c35087b10196251c0f38351048a2ac41d888a1195e23520f9c2a108ee2ac486682a10102045440b8ac108f211ec50f89dd14ba296c29681370cea19fc33d87f31576214455c88bf03e6196432e8e4300f226d415d8e7b06321e042da8ab4854314b4040811511d60a8433a8441066e222c340867f0cf6235c72189b3135a32bc6f28c490fea320c6168a7714ae29cc26e85e10c6a0f2483a4c83807200ec51d8a1b146e0ec48518a26985b0cdc4d68c31082e0bcc20c89b310a641dc043884b16fa22ec43f908f0b9641fc0ba820f2149235e445867b0cea2c7c79283c920664382445c441066e235c873888a91af0f54641833721ba19d451990da91170f546aa42a188ee205c33a867b185a3c9426e82a11476286c51390a3146d137653b8a5714c6428c53942a188ee19d433d9027066e110472189b310a641dc4d68c31125e19fc23c847b1fb239ac209901501be039c0ba841d11160a8483f8823112e13742f7488b866e390c220847b01ce19fc23c884b111626cc4299077136e253c46b502795de2a9c59f90a31665405683b90989e4b42bc58f4c2d88820cdc1ea8c83185a28cc0728e43183b30741ba4c8394de039483d4c2d866e0f5486e86750882390c4d989ad10a630c45fa83751fc6417a5fbc5d914f3176c7c248eb810214b422087d1066e045440b867511d63e1453c8b3f0bb218c45fb901515423fcc7928ae901aa11dc1e48c2d06e92fde33a8a771476) (ReplayFast.packedGroup 6 0x452e2f88c5d19de0ccc4e58023062627f410c837704fe039406f901d124a2d9441f906700994526008800f002644cc4bd914713362e444d18c0b133a17c419989fd21f6251c10c837306ee10ec07289d922920c4c13b82310026004400789470fe225ec3d68c7b128a0d3c4f2823b121a28028a4c0130022003c87d89470fe244cc4bd83330f5a133426a847103c231ec4a2834f0912279404d825f075208ec50087590db943ee016803121f5451e0098011001e20dc3da898e9b4708646d187b6a28b07440af514397a625ba8a0c7af006600bc0098011001e184489fc65b227b19d44a15133802600440078837131e289421d8465132243f66448cd4a1f70cbc14e4837906e27841a390fb0f5e275487e8a11215e203469987fd0c5e125c69f50fd906e27841a489e9001e00440099133144a11944c8843b21f643f43eb89ad186201c4036866f068e27943d78efb0cea05a43288942a27714142da8b871de6270438c83a31bc2225c35b8f2f2273403444c821ca26720dc1fc89e09cb31a5411d8f8111aa23646778c0b197a2f3c359827d0aa21b1438983130b523962892c21913a6272c011826b226a2fb268cc6970d32206a41bc00f0022004c41b89911026003c008801321f643f44f891250f8e1f244fe8635078e27b44b7850501ca3464899840313b944ce4f6833318c70864631512593fa27b40078011002643ec87e89f10c2a141482380e5224a0f544ee86eb004216d42fc893118ba32f44a4855102861a42893ce5d142144964f690fb21fa27c430a904701ca14140078011002620dc4c8833313aa01b40388d1918c608644ee86e912a61a5435987130fca1f9c334910107324142631c50517da0ddc3d18c629a47004c008800f0dca1bac4a98d23128d346668c895c9117101c3e548378026004400789892266449441b90fb21fa27c4199802f005a004c008800f13fa44e43e0912701ca27640b381d5102e008438a85b511161f4a89cd0fb21fa27c44fe9125106e1854199904701ca449a769ced3205144ce892883721f643f44f8833300260044007863513da25bc07289fd224f004c008800f0a0a17e44988935178a23441bb821913ba1bac37480211ba2254a892d125226627b2892c3c7106e43ec0098011001e1f2c89289d9215627941e489dd215e205c3748a11224e0082892d12513f942ae017802d215544960098011001e0f544ee880d102e1ba45089125004144ce41b90fb21fa27c40098011001e18d44b783cb07aa264c4ee834f0dd61ba44f489fd0042254c2208dd116f21f5a41bd0fb21fa27c41ad80130022003c4fe8837078e1f343e4863513da25bc28283cb01ca264c2fc834f102e24bc4f48021136628e241bc9fd21f643f44f889ed0a0a20dc4678c77226617e289bc7a30be944ce87d90fd226627c289ac6970d322e5241bd0fb21fa27c441b913381ca2764898c635225f10143e6483793fa43ec87e89f10a0a0ccc01680130022003c018837704322774201829d06260cbc01085f90e2a20da896c505131144ae36d86e10eca097a894c6e9224f27f4892ce1712a5448e3948708a243141410c8ec6a1f727d400780110026448487d8990a2131d9c04d50fb8cf6284440287fd091a124c78f90fb221144864fa80130022003c4f689fd0cf628442ac80210e2a16d43e989b51cf6447e3bc87391c3144762468e9ea23712543fd5119901a347a88bc7150041445628384ff1729444e38a89fca22319ec508510f8a0a27f2886c8951359442e24687fca2130fe451251078cf627d2882c7631edd440e017802d03c204840af50fb9e3e0df487d51018022003c232845506b143fe3b487faa1fb1ebc3188edea1f73c7c2328a24a1f30ffc87bc0fb072124f630e893d0d8d21ce439854e8a53149c2948b80a1eb11ac23680788f5323743d450f38b8e357a878c10f155943a621982d508713c7619a86951bfe08ec4aa8bef17221b141d683a903823c72870c779187e1eda86eccef1305436e1d1885321b31ad4868c7a506e5433e24e8430a18f14142e3889391261aca5c9c213172539fe4e787f5046239fa684c6a11a11431622387210fa938ae34c83391249385e70b8715137638aa854c3e707793d6e01e90a89c571cec86285951eb600f43fa8e2b038a1a5438a905f0eee243c86390cd8d66432e5e289b50fa5431e2ca84d90cf614aa862c7151819430e46083189eb71cec7ad50a9974242a2715c73b0e2a0bd417589cf1c561dea85dcb91112a0eac1d4869b021604345c150b987ee303a857c80d18e542b60e6812ea15316540e28b7ca14f0eac17a83ac8a37173c28d861ca14b09541f88298a13f035c19d83749edf1eb47b7509d802e00640205099805e00cc30950978b4a345a849c0a5013e427a848c685165d423e06080fea1170864862837697a703946b28bd306e9420638a878293731c543bc4973909a25ca476c8ed137122f663b88bca0c7171407290629043042c410507d89d641ee2d0853898c7318c2fa4893978a224a83bce7b0ef141ae01b803b147e086413d505f814a41aa82dc47920b31d0c3fa50339a5a086453d502f93061de2816c83d0099405613f8c8384f60ba418d4a35866e10fc852426b8a0e1c5c8144115822a088440b826a91231b943e6426b844230b40f98adf14be288c4ef8aaf15b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c7c4cb862f10d60ed45084d339f6627b2435c8091a650ed619980130022003c5128ea313362e4472483ab18920a44010886b1856070c1da486b826e0ccc0098011001e20dc5128ea313362e4472483ab02121ebc78f89970c523d848a0863e876b0ccc0098011001e2894751899b172239241d58f1f134639ec1da82910042274c4e581171f4621ac4f6884b0b6a44067a687809e3f3d841cc910106662894751899b172239241d5810f13b245348888f6110123c7a8afc04913113da62da89889c933d842388f691c922842889c9d313962df442891129ed3004c008800f1ec211f423b847f128a0d244bd9157002600440078a251d4626742f88cef13360a4401089d313963da43a08b7d10a227f4889c0130022003c1da829100420ccc4e989cb0046444c5b287190e2e2254422907f01ce084c1bb4f69802600440078a251d46266c4d18e7b133a17c462e8cef0522008419989d31396008c4fe867f1f9e2df442891130e323da40738844a2270ed419989cb00462d9444a86b5042641fa512c3991ec2004c008800f106e263c1e383cd13c244045124f618026004400789912226004c008800f106e39a44c743b5802600440078837131e3d844c98347069e25ec4f483b50f7a2674657915f22c3390c4c8515f802600440078f6113263974007801300223d844c98837131e0ed43de899d18ba0d1c4bd8a1122822ecc4f8515d8eda026a1dbc44111a50ed64ea806d00de01c4007801300223d844c9834f078e20dc4c7834712f60f644ec910316ce0f5c4ee87af005e00b401887b522ba057c09283b7076a27d414983230ce219ec04d89431422195c2d18802a2bb26944a780110026003c148802103aa34544f6515984a2123c1e14f61802600440078837131e0e647b083c7079a2784512843b2202264488991559d1a1f527b0c7af0026004400791550222042c4cb89d91ec226543198ede9ec3004c008800f106e263c7b0915580260044007833322aa3a8c4cd8b91075627f44c480130022003c41b898f22b227c42e5915b8a0a32428acc471002600440078291004220dc4c787fd1422450471a8990a2ab004c008800f22aa28448ac880913214566751899d195e1f4c889c0130022003c1489113004145563f883990522004c008800f106e263c40c910122aa0f1c1e68a2513c1455641b87f1052220640098011001e45548abd141132945560098011001e20dc4c783990fe20a4440c91010b96376406f80d913c227648a6c3f714490a460098011001e0a448a68815132145360098011001e20dc4c787b5229a284419989d31396008c4ce899b195e31245c887d70fa610ec16789fd0e3e19fc340915513d2110474989e117423f345be8347144a1fd44f283c7173145568a68a11133631244ce8caf0fa61f5c16789fd0e3e1a0433f8b91002600440078837131e0ccc4e989cb00460d241a7897b13ca0f345d59153974245465be914f88fa2e643fa514d901e0a428a5c5670135452615a870aa287196c30851338e522642148c2910776284231cccaf0d561f4a1bec7131c390a460098011001e18e41e3833313a6272c0118ea3133a266c6778c5d195e0a444f889fd06fa26443e987d7059e1c7c35591330d6217e40cd836f108a278480683f50422251a899c00f002600443d1905597da2622355cc5d124a1aac2f74f6986ee1ac42fc437d802600440078837131e18e41e38ea313360a444f883330e521f9c21d837d220225ec1f591429eb7076c3484ea380260044007883718f71ee44c742918026004400786390522264439480130022003c3f883c70fce3d0c1be910113d225ec1f48c7a85232fbc62480130022003c41b898f0c720f1c3e887b9133a268c4d28caf181633a43e987d70e260b3c4fe871f1d461fcc4fe87af1dbe004c008800f0c720f1c4e98023052219ec3a78753132e254c31986950d8a14ec4b786c305ea18bc7ad81090332066c0a34ea38fea1ce4148c7ad0e161c244fe87af1dbe18e40098011001e20dc4c7806f00e23da433d8567132e18cc4f685bb12de1e743cb831305220c9c4a382b91eee0d2410c897a8c73004c008800f106e263c3d689d3004644cc4bd9055142218e44c887b5133a268c4cd8caf181631243e987d71c861c4c167843b089225141a789fd13ca1c7c1e68ba1229211c42148ea30fe945264e989cb0026004400784cd06260cbc4a382190cfe1a0413b823716f918e60088013001e18e44ca90552282284282ad1331d4e336231cd1330c72284478fc7fd1d4f12342498f1e8c73004c008800f106e263c899897b0f5a01bc0168031228e26744d18cef179e18e41eb83cd13ba264c19790fb0dce0d3c14989ed12a608c412889fd0a0a1a5436282b91d4e1aca31cc011001e004c8a389a3179e267467787ad00de00b401891490c720cbc37389fd052627b44a982310a0a1a5436286b30e721c4c385830505720d3c13146398022003c009913312f6451c4ce85f10666251c31c843b06e608644fe46398022003c009913312f6451c4ce89a31816251c8a589a519d213540ea863912de039482a46398022003c009913312f620dc8a3899d1346302c4a3914b099a13540e5847113362e443f885eb06661eb4017802d18f625141a7848913ca097c04d83a904760eac50081090eb2058c37185370c71) (ReplayFast.packedGroup 6 0x66c2268063058e0b3c13f8da320521a5c88888ff1eee151c7f648ff91fe20f402680e50a1121e600780110026264410c83cd066a272c01187b7133a17c41bb837310f2368c34c86971036037c7b448798336003c00880131322274c0118713059e1134479884d0e2e281440a87e682e708641e683350816274c01187b7133a268c4cd89a719de32bc2f88c0b172243141bb83730892443c5d088451092230443c89012222401407280d702e63e6c3d18da30d6e1c5426d85091eee3d3418d511188fe070c1d5510f8e3e1f4a802c219200941a60598172a00b0f343db899d195e431401183350be20dcc22489d30fa61c7c424886313360ddc4d2894f1722272c80280eb0162429c85e500599de40743554f9b866a272c01189251c561a5c40d810b01ae02fa124c44704913c7e23f810d075536fe6df861c85e70bcc6608a1113ca0f3419a89d31396008c3dc899d133632bc6248b910fae1f4c5d586810cfe111c4fe871f22a50bee0098011001e3c7a179c26513ca0bbc6608a1100260044007899108aa0bcc4b782fb140a375640a8dd485f7003c00880131322102c17d8f69932a3d8689e8ef7806600bc76fc65b17a7176c30842fb879a1edc4d2894f19d226742f8899b066a03945e983771ab61a04165867f05f620f44778cf503b6113267ac691029a16d402742fb9722274c4e58023201a21440f481eb08fa3d345cc82fa896b113441688f085e727941e687b700260044007840119ea0084177845513ca0f3419a87b3052201b4017802d0062268c4cd8e7b17220bcc0af81e11dbe0c4c25a83230866026c0c585671dee0a6437686a10ec627b480287089def0c4c0098011001e098c35087630e121c4c7b487829dbf00440078cf505de11544f2829100da00b4038803105260a7411883a908e210cc218818b060a026c13185670ec61b542e085a699eb0bbc22a802d002200c419790fb190e0a4c373848904c5321e40a8cf485e7266c5c8840105de11544f283cd066a1ecc148802d001e00c408483ab075a11c4118843305320a4c0e6832f026a003c0368455052210cc0e6818b0bc21ec435086ec85df279466089e905e60bbc76f89d91422004c008800f131e2644412897b079a321c23b89d313961ee44cd8c49172219ec34087f519be3e6a643c011001e004c412897b079a284423b833d005e00b44ca80810802321c1d5810902c618cc8834edf8026004400789911dee3b7c4ca4ef7801e00440098991104a004c008800f131e25ec5088ef713f934764ce85051a393bde07283d308ee0cf44e989cb004635944ce899b0be231245c883770fea337c1d583a903d2070c5cc810b16fa2d948344edf942200cc01780130022003c33a8bf71ec10bbe6608a110cea0bba699c6310bb23b7a177c9e519822844007801100260bcc4c8882512f6204c17783cb1a650bbe007801100260bcc4c8881313ca330450889d512863bdc4f8882512f627a417780e51a6719ec8234837805e00b4007840518e6059c413c16303c204d2177c81314220bbc888904685df00440078013104a25ec4a18477067a0a4469982ef1abe24ac5c8889507561a4c0878e5b132d0bbe19e8375087a0ddc7dd89ed05de235462e883685df172c2e4833d13a6272c01183ab075207a480688271056211443f88bb0a0206f42fc892b1862107c17782be9a67233c63b89ed106f443c2fc42f3998228444f489e508ee0cf44e989cb002600440078d3312f619d422081f31c8635044d989ad10a637946248c310d0219ec66f8419082e265c1798b7d082620dc504840322860f2c4ec90470c6a205c3e691290041450e1ba83ab032606f241bc8371c3534ce148802f0026004400780311a660e4c1ca898f078e20ea8a0c3cd1c35444e6e484329f6723741d644ad805e00b425684a902bd3d868a18942998333044f287f90022003c0098f6112f620344c788370f6e267465788030026004400788091322123472189e89ec30a44017803107260e547d987ff89521ffa660ccc11ec2278424b8fb30ff9442641688f108953ece148802f00620e4c25f83949ec327940098011001e3304724898f092e0f343fe8809101e264478fc0211c6a27f2753c53b0c5d3a8e02781489c93125c74f4d33852200bc018877e99831da48844c2d84760f4466087b696cf1234512c45508612096148802f0062209241bc291078e0f347a389e08eff0fe41c943b5889e10c2148c0130022003c1da89931ec23974007801300220ed44c98f61144a451c4cd8c49134639ec4ce85f118ba20dc4c7834712f60d3c4f487d10522008419989d31396008c5088c2d0fea19d41328943228219ec4f8899716ce25bc1ec80e51ad62f4c2fc843d0efd2d9e1f4834f0f5e2754037806d00e2440c0928b6722b218bc32b85a1013528968a3899b1892268c65e800f002600441da8993069e27a41a3897b0522008441b898f0f5a274c4e58739144a0f641eb89dd1c92284482d86810e761d044288a01107a095402586e30a3234ca512c7390026004400783b513260d1c7b08e49142228948ab4e499ec2202475387fa944b003c0098011076a264c1a789e9228e266c62486810522008482d834712f626742f88cef0e82444c4fe486b87b22f4a1dac333002600440078a251d46266c5c88e49075627547b081090f5e)) (q (ReplayFast.packedGroup 6 0x1ec44a185d90ce227d28b8c4ad13fa1ef44ce8caf18ba33bc148802f0026004400780310a0a45c481489e1104a0e347508990a2e327f428280130022003c38a8719132220944bd821917da1e8c2fa80df01ce4492759c231053112b60098011001e12b44ca9179131e0f1c7a3897b07b227641eb89dd13fa00b4018917112a61a543da8eb313462f3c8bd829304621b1c8be863313da148c4fa517d93fa004c008800f095a26548bc898f22e2254c3da89a3179e0f1c7a3897b07ae277434a802d00620f644ec8eb322f60a4c11886c7006642ac4fa8523131145ee017802d065e13248bd8166a2e30f1c0098011001e12b44ca9179131e3d1c4bd83d713ba0f644ec8033052245ac77e4eb38026004400784ad132a45e44c783c71e8e25ec1ec89d907ae27744fe802d00621a543da89a3179e45c4319917b13da27d419785231d660a4a8b8c00f00260044256899522f2263c1e38f4712f60f644ec8033215627d433d9170a2f727f434a86bd005a00c431989ed0dda27d42918eb3053145e61e380130022003c7a3897b1f3625bc1ea89dd22e745a44438953004245bc69989f50022003c009917313223bdc8bbc671128545ce4fe80331c2e45c668f8a10a2df27f40098011001e204c40689911c2e284273fc0331cfe308a7cdc0331f8218dc73fc8131f3512b625689b319c61ed45048e7f22de0f1c0098011001e45c44ee916912a645dc4f6516f878e45aa8a1d179006539fe008800f00260f1c25689b319c61ed45048f4712f600cc4d68c491bc227f4148896f07aa27748b488872286254c0108e7f142112b61e389fd00660a440098011001e12b45048f4712f645bc4b189bf22e628448bd896f07aa27748b4888712a6008473fc73b1cfd45ee8b98a11095a28241e3803300260044007867b132e45e631a90aaa2ef27f434a803305220efc1de8109024a08c44fa85c50a4624f28b9c4ad14124464019514380660f1c1488493077a0efc4068011001e004c7a3897b00da25bc1ea89dd22e60a1c26981c903c9279600889e5228545be008800f00260f1c7a3897b13fa45bc4a3821918ba33bc4fe906713d945be256916f141145d640987c8a2e70f1c6365171878e0a4401983bf0022003c0098f4712f60f544ec812513ea19ec74f8a109e8f0a447a350bd805a00c414c823113fa00cc0098011001e00844e790bca2df27f4009800f002245a44a9869518ba33bc1e3829113da14145f68f4712f60db42fc5169806600b401890a58dd24292256c7b5133a45a44ec84ad078e0044007801300620a44017838d12f60f5c4ee8c5d22d645bc3d383610be545ae019910300da004c008800f0926121c2478a110312026c33d8675132e353c4a144ada2d227641e380130022003c8b5897b07ae27746e4899108aa27a419b916f006600b401884ab095a0ee4149516f93fa00cc14880130022003c77e83bf12a6049434a89f50b8a24928b6ca0519b3203c66c516b8876004c008800f104a1f5c4c85169878e0a4401780130022003c01883d913c220941c68dc91321459e1c989e0a2cb10ec78d51638ece200a8aec7610dc5455e1f59153824a271a8a6c30b04c1451e0ab81e4a2870c34130513d861a200a89bc61d13e944a611883c4a20f09841e250df901e437a877c43b08aa3b244f450df89261fea85ec493142142661a085cb124916de348858f0b6d425628291371ab9417622d8394a0ab13fc2f750478b8e17ca36fc6a10dbd40162da87809fdb037c05f4d4b8c6643ba660c5950d8527963b5915c906f306c1224833856a127c21c42f38d2e208a177c6e90f9905ce15a843880670bbc007801100260bcc4c8845502e6282440987e91dca00c4729897b198228444f28033005e20cc41b896f1a96183c2ec91069a970f2c3898335052201b4009801100e2003c4f8866901ca19ec4cb85e10f961ec42018693128e27f410c8d4b06ed20ce22a88130fd23b94008800f002600c4729897b052201b4038867b132e411c31889f10cd227b407285e10f621a4c38989fd0a0a20cc2fc42f38022003c00981731412330450887d105e626547cd8631220d3e6e0368033005e01c430790990bb619b2179c9fd0022003c009803105de05cc5048e5312f6330450889e5066a274c4e5802305e625744af8bc519de31dc4a788d1136a3e6c4a383c904320ddc1b980e701ca111c4ec89ed0a0a1a042f78db30fa642f42e1899708fa437a7cdc0130022003c2018887004224ee38a87d285e70044007801300620bbc0b98a091ca625ec4f282f313b210144f685051276277444380210e2a1acc7b4c7a316f524ee282833513a6272c01183c904322fb463190290d321a5c07380df21290bce4f28011001e004c01882ef02e62824729897b066a330450883cb01ca0bcc500893b128e318c4c4493b81ca0f2c19a89d31396004c0088023001e100c37490fb00421c5447f8449088e24ec1bb82130fa626cc497905d0be524ee429893a91ff30743ea42f39c2e281417989dd0806221e37590fa85e71a540098011001e086482a417385de0a44017803102e62784227839482e727946608a1105de004c008800f05e6251c0b989fc90f31c4c3e941738816004c008800f02e6264422a887911de221c10c83cd066a1edc4ce89a31336269467785f118162e444a7837706e6) (ReplayFast.packedGroup 6 0x4c008800f07da0f841f4898f12f6251c3da8da3133a33bc65785f1071a265c037802f0f2a251424388870316164a443c0330522004404a812d220d1e560388a10805f004c008800f005a00cc1f6898f07c225ec1f5896f13fa0fa44a38219095a1ed44ce85f1005e026e0098011001e264477b89f101ca0ddc3d38d5a805f003c0098011095a00b401983e112f60fa44a389fd07da263c34a8da30f6a267467785f100de284438986bd1c2e28143ca809b0066003c0098011005a0f844bd83e9128e27f41f6898f0f6a26742f884ad142e2514243838d132e1af41488261005e209609683c4813700cc1f483ed0eaa0c9c3788798805f00cc0078013002200b41f0897b07d2251c4fe83ed131e1ed44ce85f1095a285c4a284870d2a368c67789a3179e01bc50883eb12de2694674899b189232bc35e829104c2026c1e2858b021200bc0dd915f02951e56019800f0026004401683e112f60fa44a389fd07da263c3da899d0be212b450b8945090e1a546d18cef13462f3c0378a1107d625bc657899b18920a4425f843108660ad40c2809b0b161a04017406f8066124c4fe80130022003c03789910e2a45b2037c80900dd0e364fe80130022003c016803307da263c34a83e112f612b41f489471b460e345088033092627f40098011001e39743fe8991101e445a1c6c0130022003c016803307da263c3da899b1892268c5e7899d0be232bc67783e1095a0fa41f5896f0d161a143468943005f27f40098011001e263c34a897b128e368c10c80330732274c4e58071005e0e3436287f5047212021c6c73b071900be4fe80130022003c16790c506f62644072802e871b274c4e5874716fa249c4fe8219186e15cc0118fc70e4a0bee22480e106f501c63f8811480df27f410c8dff0e2643bc3f340319c2e0082017cef7132900b625689fd0026004400789ed00de263c3de899d18ba00b44f88505005e36cc4fa402f93da00b44f880130022003c037898f006601c4855896f13fa141425687bd133a31740098011001e00bc4c888251d6e25ea017ccaf18ba27f4148802f0026004400780311b923a941c680e512f501c6016806f00660a4403883bf024a18fa038d16b0c7d00b6256802d00260044007806f131e1ef44ce8caf00663d1c4bd888705f6121c24989e9142219d403842fb8026003c00889d500660a4403683bf025a079417d8a110f2a3d844c847958fa2372426784cb0f2a206217dc03305220bea4ead1030065221e019806f13ea00b4148867b1422124c17dc3bd0066124c17d45939342444c4c842fb8ffa200c40786d30dd901c64a18ef722c101be01689ed095a00cc14880130022003c7a3897b00e226546998f9b1cfe1efc17d859300de271c1df89e9092607ca037c03300de00440078131077202540e4826109a61b94198459380660a440078543877a0f04248813085f7004c008800f22e501c64fe8011001e004c7a3897b0a0a01c44a382fb1aa227f428280130022003c69182212052008407380df0e324492038c9fd0a0a17ac008800f00263d1c4bd803307322754036807122d2221c4a980210d2a45bc2da85431ba21acc4c887131dca27a419b87e50cd241442e285231d7d150e4fe85050022003c0098f4712f6257463b8c270a92148c4cb91431d6e25ba110c21918c61e945f6402d93da00b45048c1504410bee4fe8011001e004c7a3897b0f4e171468d899722862762110c00f0022004c8ba899100663d1c4bd89fd05f6251c2568021145a25144e3848700de08845008291077a0974198854302121c5410c87cd0dae1f4c34987a313661b6c42d85190c4644da2a1c73913fa004400780131e8e25ec17d8947043200cc14883bf077a150c50885931026264438a85b50cf61de44cb89851a660e8c82789f08b2701b43e784d30392451a2a1c80d13ca072426942fb802600440079169110e254c0108221a2de1f22016c4ad13fa00cc01680130022003c01887bd13462f3c11089dd0532095487d823112a600844e78695217a284479986c484430a44017803122ce27b417d84ad13fa1ef44cd8835134632f4605899d0be232bc67780130022003c10c8fa70b261414281899504422fac35a8a0122e24314899917c844327f410c835b0e26003c009801113fa27b4282899504ca00cc148917d12a608841de82311dd6150c13d42218f6600cc2438493044227a28bec9ed0066004c3a786a11a121b74118827704f60c4c0248ef1220627628b8c9fd0066274c4e580130022008c00787a30f4a1a6434a837306ee28040cd8d09108a146440d80d70162276430e8997220718cc855459393fa086481486b7186e1c4c3498a010e9e342436e85190462152413b85a906261e6a17dc265095a27f43de899d124617c467780130022003c0109171132a3d1c4bd821905f61c4c38b87150e32264477b85931f4f13e434b86b68b27003c0098011128626444bd89cb004645f4881837706f61e9c19d8339032a191441185931f4d440e019806d00260044007819b01c23b244ec89452206062c4d0517d801e0044009897b13a6008c422882d11e245ec8bc8372a2f7272c011833b0672206a8bcc00f0022004c4c8843b089a1f9c404811485f7004c008800f13fa008425687bd133a33bc8b889951e8e25ec10c82910d6a1a4c17d89911dee))) (q (q (ReplayFast.packedGroup 6 0x35460078fae9a8b003c77a4c61801e318269ac00f1f5934ce007906e9a63003c81a4d23801e3e92685c00f1ee5332e0078f0a8123003c0484cb7801e3dc2047c00f011d010600780408127003c0494043801e010a63ec00f1eb9011600780449443003c51048c9801e232263dc00f1ddd211e007884698c7003c7744bf5801e35125d7c00f1a152eb60078cb69753003c63e4b93801e34c25c6c00f175d01e600780789453003c5d44a11801e2e32504c00f175928060d881a5086927c63d786111f7203fa4f6c3c91e3927763d6915c898b27b450487e91402003c4f68a090fd21ebc4ee8a050c22010c02287ad13e21b844a989510e2600fc3da899d19de2fac1068a1101fa25ec6ff8947052e131414c4a11801e277449f8b8c9413003c3d789ed13ba2814308893f145127c650489ed13ba1ebc50886370f7e28144f887e8945306b45c64a1193da28443f489dd0e2624fc5c98a2893e318440d689f097271ebc3998ed113e928a60078989131e1eb4021804500421bb42da86e30f6a1ce483b89a29423003c4c789dd0e261eb402180450f1a1ed401089a31cf6262437685b51cbe1b8a504c9dd0f5e27b43058a058b0a1442500c813131d27d6288861093e30e0c07f49ed801e277449f900093bb003c3d78041008a27c44ee865b22ed278600787af13c127763f289dd0fd927863188f5c93bb003c23284af097e115451449598e721b8a493c00f008601044938959068e0f024acc00f124e2774404881313c21194048899313da251447989f513fa1fb44c6898f12b21c2c39c8cff170d2566007898d131e00840488093127e1a4c3d686a10722254c3b781af0e761c34616857912b2251a4fec2d3057127d600789dd101226342328927008201141c787af0cf627c6317899693db249c4ee8809131a204c4c789e1004211941a48c0f072233fc0078349011e24fc47987ed035e27b4238867b0fea265c39d867512a6250c3508e5a93db003c1a48ccb0862062c1698bae924f2774404898d1026263c4f0802108ca0f1c1fb83e10966264c3de899b1892249c4a289ed11e61fb24f6c00f0692332c047893f13da06940c58431175e0b4c1ca4927801e010c0228477170e314c39c892693db06bc89f810093d311940d587e893cb069c26849e1902a277623288f30fcd27660d581e493a706940c54683879a0cd434148f3801e24fc5c6846d0e520084398871311e6003c4ec89d3131e24fc5c6846d035e0e441e387bd001e254449f8b8d0e62267462e89dd0cca2ebc4ca89430b8e44b42f749dd801e24fc5c6846d0e261cc439488f30041276600789d3131e24fc5c6846d0e520084398871306922764479c7e9101223ca4ecc00f0666254449f8b8d0e62024404987dd0cca2ebc4ca89431a6a171c7b787b5133a19d4492898d0d2a1d844a949d3801e24fc5c6846d12a21cc438980910126274c40287e90cca2ebc0d78995128634d44ea833306923dbc3b089530d2a431c4c449d587220e541fe822a93a7003c49f8b8d0e520084398871311e7003c236898d011e010c020809111e6263c5fe83f910261fa40d581af099e0e444e5c349094d23ce007804300821ed44798993068e0f841e048f3801e010c022899d133633bc62488f3128a2e1c39c873b124f259c4a948f388da0d2447983f504560e540d781a10fd212cc66548f3869225446078f7b041a265489686ba9173107c443c1ef048920ae28384ff17251e5611c90230d89164e10b8211172912b61f4848712c10dee007804300820ccc19a8337132639444a2429184260ce41bb406d87d20f0a019c0e5071900b609683be80471bac3e74013a1ce2fd2008c6a10eca4522007c033005a003c1f589d8801f00cc016800f07c22782007c0130022003c2c9899500460dec4d989fd043600cc01684ad0026004400783ed07d2263c4a387bd133a268c2f88c0b2042251403690c5132101b60198487052201b40078ef708aa26840c581cd038e0f14118827706260c5c45c84d086f700b42568033002600440078ce307da31ea04dc1cd026100be373886c8047003c009801113fa00cc01684ad13a6008c1f683e9131e251c10c87bd133a33bc2f8802f06f60dcc07087a50d6a1adc2b98794805f12b40098011001e00b401983ed131e27f41f489470f7a26742f882190b2626540178a010522026c1bb80e101ae20ac2e18bb6905712b40098011001e00b401983ed131e0fa44a387bd133a33bc1ad8887124e1c4c49289fd1396008c34c8697105623cc8bc4927801e004c00889911dee250c4fe821900660a4435a86930f6217644fa8685224d221e25680130022003c016803307da263c4fe83e9128e1ef44ce89230be232bc6778219005e28044e989cb0046285c4a28487110e1ad434c8697221e2e52443c00f002600444fe8a17128a10ec14887130e2a281421984310e9e1a840b482b50e12154c3228943030a452a04dc43b095a004c008800f005a00cc1f6898f13fa0fa44a387bd133a17c4677821913a6008c3d286b50d6e1c4c2b9809b08921e56422917b1f4e262204dc0110026003c4c8809b0fce250c40486751421164e4fe802d095a00cc0098011001e03941f683e9131e251c10c87bd133a31742f88dfd06ed0e362828c69044101be6778bec805f27f434a86bd005a12b4019829100da) (ReplayFast.packedGroup 6 0x22c044881d216a1aa46e2810715121a8454087b5133a268c5e786a7127e1eac3498611018603046a385411bd229d42e68925066e37445344de98d4e1a843d58ea69ba31eb434985cd124a0cd45328dbd0d8e08c434283c5093a2a426e2c06b22cd207635386a9127e041c54487b5133a317440e87c3195e1eb403483f5045637241ca4d978e2a2a126b7c7ab17912fce0838a890f6a2674677869317e51f0e53e810715121ed44ce8c5d19de1a9c354893f0f5a1eac34987c3103a0e4c10686b709ea18445388bf397da29b240ec7ab0116022404680d5018603d43288a71208e15023e1ca7d020e2a243508a810f6a268c5e78c0b133a17c467789a70d4e1aa449f80af0f5a1eac349808b011201a404690b5045e1f0c38f8721103a297413083d7142e086435b879509ea256c42f84d909fe1b1c538823b0c22299406083c090bf274404e8849142a217c11a882292b732bc5d5485f942a02744e88849108a208c4598339054a217a40eca81127e1eac34980ab014e022c04682930462098c536853b0d8e148c6b78a748f87041c76647858f5a0fa41df46fb8f6a2a221d2c7152199041e53e83a51c2a1eb4349808b011202340358107150a1a8454087850c62207453a8a6d01aa148c35486a7127e03d406090b50df61f0c3e286eb14ba449410c8bf314c91bee046808b01121e140358e15074a207435486a7127e030c3188a750f561bec32a8ee88f8702b4055879b0ea2256a3c2ca7114da041c54287c3074a1efc34980ad01561e146cb879c8f0b041c5428e150ea21c043c28a908f87041c5428693015a02ac3e1879b1b2f1c4c39487ff15191f0e0838a85015a02ac37a8eaa820f38543d5806b020e29848b387c314e2184407a8e4a8f871f0c546871514da1a4c3ff47c3820e30045304107874a385434980ab014e01a41ad81070d421aa46cb8a81045e18c45da8a6d14e21acc35b8dd10e2608645468a5d0fca1f0c3df829c9b2f29d4540810706b60e943498a15013a01a44e8806b0d521a9c117893f015e29b48b385231b2e371454687151f5e33343598dff0436084c27c8a5d10463bdc424823108921b1c71887da9b8b385440987e49b2f2a04354806906b608bc1d28e150f561a4c0458089011a1c4c37d86b31bfe141452e8a711dee18dc3088263033a365c32a8f090a821a145484da98fca2a32083ca6d00d638541d28107103a29c44ae8c270a0a36a452c863514ea16d42a485231be536a60358e15020e2074538850512ba309c63b835b01ca17d42e28a750b6a1524801851914ba1a841d287ab011601a435486a7127e08bc77b82631adf04ac317481d8f56459c308410792ba309c63b895517de0d6c1d2869300d21a843548a81045e29b408386310c6e29d452c85230b6a1b1c2a7823100923bdc52e410780ce0d6c53680d514e2041c28286351ade17d21d2c6a114fa36a454283a5150220345488e17103936a640b83a4903b204c54647858f562072365c1870ca90e9670a87ab00d61a9c1d289bd14e10e9653e83a5150a38543c28a8d0fca1c4c3658a911d761a4c5368d798b6a14143bc90dd0d651e163658a91074a2a1453e8e171be50e9653e86cb15221f1c3e58e150f561a4c05680ab00d60e943758a8114ba29b48b3860b14e214143c28a8d0ffe1c4c390871f0f3a1ce46bc86b7043237126bcca6d0dd629744aa895d17de31dc33d8da91d2a1b0c2fc8e0d0a3a35e23c2ce1512ad1b2e3e38e150f5601ac3658a8514fa29b48b3860b14e237a454687e50f0a1fe26f4c6930ffe36e605680ab1c7d1ffe28290cc8d971f2c6e28a7d0d961ffc54687cb078e36e46f4516789d214426dcca2d14d2358605580a91ac11b2e3ff8a8d0f961f1c50a809d011602240348067011a36e43fd86cb150229f438a83f9216a11bc7228403081629944f68a5c8fff38543f487cb0fca1bd43ff516189d228128afc4d3091a11ba8aec0ab014e08c411d8a5d08061bac14d4e13866a0cdc7098a649e7b3cf412f514b81f618328a3c6b70f4a0dda8a1ca8d1c2e2a12783c0ab01523c1a89fc487226e06845c4513787c20e42899c32f0f3144b62348a10a24f1bac1f887c89e4f116c79346198f4e1862892c3c1229a0efa889c01d0201441e15b870ea2070d241c790fb88ae116403c50f58eee25fa877c35506ae264a82cc2eb20b1315e3748c568d5b0b341b38065124a25d43568722a18f176486350e78d422bac70b8aeca18f18c430550bd8bca193a855c587036201e27fec5d31ff942761a490f6a0df11743f350518fd21f9422f8bae88db284423687e8a06b1b9c800c2530db93ebe38f8d8c9f4b202443d8fa51ee63eb624b87fc9f4b20247cdc76d22353dce5328017002a00644c94f71902a0cbc3d04f61869a1a841a58a21068e0d247b7857b09d61b6c371825f1ebb1b9c39b4f47805600a435d4c9d88ee2e1c1d4873919393c8652c8017003200544b745438f5e150a78ec1ad01fd3c2e5988ecf15f53c261188a7d0dd22a0453686eb150a3c24375806900d63ad439b4f098e261a5439c8f08818f0e4c0638c629e133c843624ef78156029c14b87c5052512a621d84710156029c22a84a9092629a45328edd1d920ea410682191deb08c41498a5c9ddf022c044808d0bb63ba63388540801f003c87a4e7f801e427272fc00f1e11)) (q (ReplayFast.packedGroup 6 0x1f4c3898431171236443848e8d8e721d3c6f68a809b23022c044808d0cea46342a04d8384de2a240458089011a11c43fa867b0e7229d433a85410bc219442168e8d020e272e78287d290430f8478340ad80d6019c1c085eb0cde2a341378a89015602a44108a6507c202b439c87f508e2272a056c26f15123a3c5428107015a02ac0458089011a1bec4ce85fb195e1f4c389879b0cf619d453a85410bc21c2c8c88f3e8df709bc37d482184de2a2453486810fe202ac054808b01120e645c384a70cfe20841e389cb899620c621d90fc904311dc19e826f1512285404e89d10f7226744cd8caf11d22e443e98e9305862e6438f8ba287030ac423287ed04de2a241c08a710152119405589cb09960f1c3dc899b1892267462e83e114ca0fd452e84d1102a2a144188a59142a027403389d11042360c10b82111e820e5408080c3086629a45c386811b213d063dc899b172231244ce8c5d142a02744e8833306923c7c5348b871b23416c3a090369b071c4c1378a89070229c405484650156272c26583c70f722674677904f14d92086389826f15120e0453880a908ca02ac4e584cb078e1ee44cd8b911892267467784d1102a2a141f08a6507ea20c452c8a15013a01a44e8820d06fe08ac67881fb0f461e94218868114d22e1c23b905b0e820eac4108b7c939720c41c0846505621fc408380670bfa22c425983911e820402418c38114e2119415887f1015602a41fb84cb0bfa0e4406a8d8304de2a243da899d18ba33bc84a8a6c8bfb022c044834713950e0623287f1015602a4045808907020fdc87b909d09960d1c253438188ca0ac43f881070bfa13d45228381127e181e5fb8f448bfb09bc54482b10fe21ed44cd899d19de20c42328bf10d661aec3d28695041a2a043038107148a0e0449f8d7d1e8a17f41ca4381815602a404580890bba3cc4308834706920e0425384ca8c0f2e446248465020e181c1cb8395078e0f841a48d7d14ca29a42728c9c97e30ac46c14831856219ec53a85d90c1601ac28884e5011245bc31583471a7d09be5f88a711c2a019c0358d911ebe26f47068f9f102609bc5468e8b0cf620c2706c6130c1a17742884831811a022c04490b500d638544de80a9014e019c53a8edb218e035407f84f5026e376c7068831066a297410c90290792404a137ca6d102e2a142da8d9110262a34745806b1c2a2fc45388f5f07f2391c3e68a590dd22974024867b14ea176476d90c701aa13d428890030a6a244c48d83af0c5633bc43b898502121aec6cc826f02913d7e5f88a710c62409264bcc97075936466c88a80922f0cd448b4d9197e229c46c88f5f20493e7e7dc8c1901fd26f600e85df13793d7e70a806700d63b6c31890c718e630642888ec1803a03fa6c8c813102e450a5f8cbf1150236445468e8b0fa626cc1d1892f14da14146dacf5f0bdd36465f88a81102632e452e808d0116022460090b50fe202ac0548d9109aa115408a8a689b230f1c1f6840514ca296419a8d1b14d92fc66c88a8517e22a344098db50d2a38545368f9f1af13646046808b01122fc45468c01216a204c6c88db50d2a1fc405580a91d82134c26a8e13087611542538399224e297453682191bbe2fb41ea89551c1a171444a4ec1878e0fb4532915d066a3b048c54bf19b6a022c044808d1c2e2a1440b9195078e0fe41f68403080a42d45328a5d14b20cd410c915d1bde2fc48c55195815602a426984d508e210ec70fce1f0fe936d634a80ad01561ce439d8db5150a2a3440b879d0e261ffc53648918c6e22428c9c507192146460458089011a19d42a0918d0ca1463e2b88690a31b15a48bf518b8d2a1b12854c347215146260458089011a178433a8540a30f0d3c72d4e8b8e2a2a143728e8aa30b07e411551838e3221126dac73b150a20446da5181853a0a6c0fc822ea2ff0224033917f00360adc0c4517f811601a449f8187057145f6275853a9c5f1d0c3c048319c2a02ac053808b00d201ac86385d90c623b6c288801f09ca18ac71788310f9a08bc8bdc6e922f3098c149517781aa0dd407d8a60a2e7023403585db0bbe17742b58be3127d45c63b7870aa2df041c3d84f07890e3c1a8b6c5010bdd45ae05480a700ce059c0b280c102093e861df8fa1078545a638987089beb02b405587571be9437631c850aa19b1b946844ecd8bce1ec275dc74308fa1fd2755c3e91df92f262f48bc89d3b1d1c3fa4e4b86920e5271fc58f0b321de26f9c5690c9d37a64588a60820f041c6f94dd18a0a37125f9c3930182318a083cdd10d7a1eac04686ad020e189a356c4ef0a75041e6e886bd0d5a041c046863f0d521a9c5f9893e90530ac44144dd194fa041c54486ad14e23a7453a46ad80d6459c3564dc58f6a2f5435b46ad8d5a2a3415887ab0c22182c35486a7127e03c4083808d018237a431e481d89521fea356ca7d020e2a2435680d10cf61ed4548899d195e20743e94d6f830e10da40ec715150a203c6dc47c390c603a2356c1071512022c044808d14fa1a8435486a7127e1ed4057899d18ba32bc2f887c3078e207485a8dc514e2443c3568a7517e6296407290470a8235bc534833708820dd25f9c7ab023e3a9a356c10715121ed44ce8c5d1b4a039c2e28a15013a2744356882b17e51ab60738cef0d2602744e886b30d6e1c543564dc5811a) (ReplayFast.packedGroup 6 0x22e43d78333068e30cc1a990b501fe346c53886110ec2139437148b9815a2a441378c7f0bf602340458089046202b45488493077a0f8485a821904ca09bc3d986bd1d7204dc67785f10df629a445c843b097e11548688cb3151a365c35a48b9815a2a4424983c50d7a3ae4083808900ce358486784331b3e203c0c581310de6178432787050db91bee10c80ad1522285c7648a8d08762eea2fdc2310156029c0348a5d0bf60d1c1a8822f07d20a4a2fdca5d046202b45488381892634da179c0d508760e42137c3c707b60f6452e8a6109260d1c77e41f38b861ec2068c3cf07a6297465d8a88815b1bec4d18c0b133a17c4046808b011202b485a826f151202744e880d114b20f641c08a5d043207cc3d187a71b4637141b983771bde0b3c2b984db08760384032884d17e224144618a8d0a121c540248c831eed07ce046808b011202b485a838114ba086437d899d195e33bc50a809d13a207cc5468bab218a443c715884905e60cec4118fa714d90bce4e8809d04de2a24046808b011202b485a80d114b20f6437d899d195e07cc54690c517560e0452e910f109238ac10c85f1142a0ddc49280d705e507ce2fd8eb904de2a24046808b011202b485a87f1070207cc5348a5d0432034452c83d90df626742f88cef08aa22e41bb8def01aa29c43f6902b1787184430985d90c7922e61378a89011a022c04480ad216a1fc41c081f314d2115452e80d114b20f643d28bf11b4517ee046808b011202b485a87f1070207cc5348a5d0df626746778dff0e2617ec54682b110bf11543f645fb8bf61bec4ce8cef011a022c04480ad216a0e0452e8dff043230dc2b9869513462f3c6578a15013a27445d590c51c562494422833b1036136436187450d023f1a2fdc6fb133a33bc046808b011202b485a838114ba37fc10c826f151230dc2b989a318162f3c0688a5907b21a543ca87f103e617c44d387a709b60dcc1bb82cf01c2035c42f43818df62674657808d0116022405690b50702102c19b85fb0d2a24942e188b914ca2f0c7218a8c97871af4158808b0112019c046867b0cea29d42a086510c9e0624095917d0c5d22e61378a8907021bec4ce808d0116022405690b5066e17ec34a89251336312433f80d114b217c41ec8d6b0d022e444748a15013a11dc5c383ab1f0219d45cc8d6916fa136c20988b51b8a06f415f841e8bf709bc54486fb133631241c0867f01a229644ce85f1011a022c04480ad216a0f646b58681066e09945c888e9142a027454085fb14ca11dc5c383ab1f0219d45cc8b7d1cd6104c60d81bd117117ee1378a890df6266c62483810cfe1a04046808b011202b485a833701a229641ec899d0be233bc50a80ab014e027403489d107d234f46c986e7041a08bc5368a8506ee3e9c0f3905b01ae2e021c0ca690cfe09bc544808d0116022405690b501a2296437d899d195e0e0454690c51756266c5c88c4913462f3c50a809d13a21f4c38f8ba10bf629941f48487069e3bf454089f50d022df24fac74710431fd417a918a8bf70f6450a809d066a3c7c8a845ad95123a3c546438184ca02340458089015a42d41378a8901a229641ec86fb13362e444d18e7b133a17c405580a9056211542fd8a65066a3c7c41089f509a220545428c9301aa039406b8a7117e216b41c0877b178633d610d82c706e50e0637d899b172202340458089015a42d419a826f1512034452c83d91e3e26746778a15013a274439c8b9922e62df43088b650701324e37d899b172202340458089015a42d419a826f1512034452c83d91e3e26944a78ce9134639ec4ce85f1142a02744e8837706ea086c5f885ad17861dec3c18b991efa39ac0cc884119e92f0e50a809d1e9a3c0a2d6c5ad0e8243824fac2b109661fa2410c08d0116022485a84550bf6299419a82b1015602a4053806900d6132c2388bc3075229d41188293041a08bc1bb8def003e0354538918913e917ee05580a907d2121c26540d1811a022c04480ad216a034433d8a75104229c409b86fb13362e444ce85f119de09bc5448a15013a27446c88a65079a1a042fd840114ba08641bb80df203a24945b28867022e429c64945fb84de2a24046808b011202b485a83cd0cf629d441086fb13362e444ce85f1015602a405385fb041a086452e829304620ea41d684710212132c7a4815e9b2319ec53a8a710df6267462e80a9014e0fac092815f01aa360e7528a6c90430ccc70983351fce2992068c0d10c6640922fec1fd045d17ee19a80ab0152029c3418377087603542658dcb02bd034637d899b172226742f8808d0116022405690b504de2a2405480a70cf629d406885d91bb63a0c53283350bf610048458a5c8bf702ac05480a702ca059c08491771c4a0eaa056c26f151202b466a438189ea1aca056ccaf07022a3408387d30fae1c4c38a871f0e4210ec54286fb1346266c2fd8bcf18922e4433f80ad078e12cc1fa83e114ba29942fe8a6917123a341a484311b221c222fec681142a02744e88e93170e0cf44228b9910a102b60568a7107022a343f880ab0152022c0448067011a132c2fe867b0722034433a8bf701ea360c2a081890ca102b61378a8919fe09bc5448381151a3a3c542806b00ce17ac3378107015602a4056844f069220845328d83099620bc1e38a5d0f7226744d18caf179e)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec1154269815a2a4413488090b5a09a405687db152127b6282820d0bf2274606a8396937b0adc38547db901e2a12134ca89013a296405580a904d22a3446987db07ee135421d91548fb702b4548808d0116022485a8d6d151a027452c8067080229743ed8c7e80cf02ac054806900ce457c26a47db8be232bc46980ad1522285c3ed426984d229b240ecc5d19de36d2158c24d07790a260568a9105622eea134ca89015a2a4415887e50fd21c4c21d826914ba29840568a911ada08643db899d19de17c486c4269815a2a441588a89137a1f943898a850b6a022c044808d04d242d46b687b7133a268c4cd85f11cf62e443bc8739103909a61348a71015a2a4415887e50e26027452c80a9014e0fec07d81670c66361c1068cf10d2a395c5404269937a2a1415887e50e2637a428285b5015a2a446b687b7133a268c6778c5d197a1544282809d142a27446ae9029212a1a6434b804b01be3d5204ec289013a2a3446990cb04d1234e0568a910e2a36e454248c58e2a27b204ec269178a268c3da8a89015a2a4414482b10fca1fa4462843b0e2609a44af88d1013a2a040458089011a119422a8e45216a29a476e8ec91dae083452e840318650a261348bc5134602b454887b5101a2a22134c09d15021a540568a9105122a14134880f015a2a446dc86b484d32ed45468289150a02b4548808b011202344078db9105209a485a821914ba1bac54483d911a509a61448a85015a2a4440785591512355c5da8a8d015a2a441448a85101e328c534809d15021a546dc86b3015602a41348a890f6a26744cd8caf17221f5421d84d509a220041f0847114ba3b3c5324ca3889e3582649c751101e2fc624687fa91a70edc4698a690876203c6b04bb585122a144dec0ad1cc920a60568e3915210a261448829151a02b4548880d13790a264148a8d051226f67478a888fb71f6c534843b1ac10a2604e8a810d2a20a454687150d6613d4666820d026e041c045808900ce023470a8c93216a37fc52e89bd05121f2c5da863b17e21ec430880c513e1324e04e8a810d2a20a454687150d663334134c0ad1522083405580a9014e39141fc8e531832134c53284d514d22ed4238833d087629d43ea810f136637941d583b104d23bd2414c0ad15220ac44148a89100a1f945dd8713013a2a0434a8137015a2a440458089011a42d46ff8beb0d6629741068c33137a0a261f88288937b019c0358ef714da14145388e0d137a03fa144ca65013a2a0434a8107011608c4131828904061f1c3d88bb50b8629d40878dbd127930ce05580a70f923c2414945af803616ba462c08b01120234722846514ca0f2c85a4829815a2a446e980ad15220ac45dd808d0116022485a88290e721ed44cd8b91133a17c440ec0ad15220ac4404881d0fd120a661985eb013a2a043da89a3179e39ec34a918b0d863f3c4148dff17d61acc3bc877b043613642da82e90a1224144628318986702b454882b1186629865308bbb88ca2eea414c0ad10522a42619ca710f6a267462e80e51b05027604e8a6c8df7006c10185af83f2318a254c7151b6909be19a83ac81a314141d2409d89522a240568a9101a2123404e8a691d1616bc54640d1815a2a444068dc2813b12a45448c9314ba02b45488e4514ca0344406809d0d7a3ae405580a908e2123453485af151a30cc37d8a6107f2135421d87d513660ebc3b0826e992702b465d8a9084df29a42d7806904de01ac39b8a850b6a041c04580490a9e1464371840d0e1530ce4638c0197223e022d7c0ad152212a45448e4514ca034404e86bd1d72022c044808d180232ec85a8a5d0092086465186fa895309bc54285b5013a02b454885af1ba620243de899d1346266c2f88e7b172212a43bc87390ff611c4249848d14ca3e0453444a9811a022c04480ad15221af475c8809116242d46e987130fde12a46e145af951a02b4548893f0b5e299249fc7611173124c40145af84de2a1438a80ad1522034470e426f815a2a4440780ad15221d5c0568e72846f124c6e1410d868e2eda059c80b1be902760568a9104de29940688a6d0462041c45c86e30dba146449f86e70dca29745448233046e01243dd89a3134a32f4674854f0a9a16ac2d784f9013a02cc0a5409d942a02744e8810d02162e02059c7bb134a33a44cd8b911346302c4ce88e9009202b450a809d13a207640ed8b7d010e2e8440f88f7042e042c1a08f7702920eac16382bd016610742414bf18bb23bbc53a493f94da2a142da8231020e02b454888b90dc614641378a6501a230cc54487b7134632f42a4850514e21af475c808d00d624fc38987090e1613ac29c856b0bb245fc328493f815a2a445368a850b6a08c408388b90dc614641378a6501a230cc54487b7134632f42a4850514e2140c27c899d0be233bc36e86f304ca2fc44c286bd142a02744e890e10f060bdc64981d903b632cc33c8a750bb214d468d8245113e2e8440f82c7015e427c49f8f4514c1346e34c81e90d6932ce50a809d1905324e5368a850b6a2fc47304c83a1ea1d32619c8b9015a38645484bf194da16d41188107015a2a4445c86e30a321b741378a6501a20ebc671854f0f6e01247058a88917302b43b08a9084df09bc54485fb815a3ab2137ca6d04621af475c80ad152204dc083808b0112019c046826f0bf6) (ReplayFast.packedGroup 6 0x4142007c067001d39fe0338e7e9cbf019c72f4d5180ce35426a2c0671a8934d60338d349a67019c6994d2380ce348a685c0671a15332e0338cca996f019c65b401780ce005a00ac06700290066033801898f7019c63d484780ce211a768c0671da12fd60338bf4975f019c5d74bad80ce2eb25d4c06717512e4e0338b92971b019c5c6405180ce01422aec0670ab901e603380789453019c5144a1180ce2842504c0671411422e167910893a710dc21881cf13a541a62e28b76a07f17242e58b82a06f086c5f582cf06e540d60338a59002a006400b80450dbd40ae394870ca04b019c32e865900f1404e07d81a9035643dc3d7860c9fef0b7c1174feb80ce01441494fe780ce00648714fc78b0a161c3084f9f80ce43ea7cbc2e305c20e5a7bec0f707ee3ca27bac06714221c2a7afc0670032439264ec06707821b8464e86dc9eab168c7a6c5e10cae34843278f49834a35f2654c0c1025d016e02d8c368b5714842d5854e92bf0f2411d869504321adc4aa895f17de2e4441c88d123161b1c1d483ad0f2a09dc1b983770b2e0704163819b10a232a27a0c7ad0dc23cb4186825e9e23378c8c54f098cb21952783c3f504553c0e3b4911a9def1c3c384830905713bd60338017002a00644a24eef8e121c343548ed7860e0ae2767c0670cbe19840078e5e9d7306bc1c84ead80ce204c69a40238806205c011416b8b4213ac2b540dd8dd21b7205fcba1103e03740b580be9d1b04ac1e24e8b86ae0d544bd4e83803a04c273bc76d100535f60e68d7c9ce7195c732c42d0e1d398e34a8d5c9cc30c3c183870a9c8f14142a44e4582fe10da71cc3d3159138be7cb87b49c4b08ec11f821c8b6316c428185489c3319140df90689c2b1d743fc4e13892e125485a4e0b8252023a6fac1d101a537a62cd90b29bb711dc19e83b08237046c0474dd3822a2b2a6e5ce1715b134de1288d369b7b17146a94dbb95960cf45644db98e2a36de2e28da9a21a1f4a6cfcb0315fe2acc5808a6715c228ac4624d9795fe08645594d939e222ac26c8c6570c9e06940c44d8780e619ba6c1cb030e2a2bfa6bec0c9031135b65898d698a0a39da6b0c067002a39fa6abc6950d652e5e2e48213172d16f62de86570c9e06942bf866e8b7b166c2ba85bc9a63267c32b864f034a160c3374cfb84a20ef2659c4a321fd328e0338017003200544c84c9d83a2157263fc20d199931861868a5980ce296262ac7150ea22cca619c33d19392fce132807081030d6c0404a4186a62902335c067034201e2333c66700ea19aa2c9c0290b2520ae014882a8a5300f42944bb586b60452040c7f101012a4601d8fea951b0f5c6d14a898142398a51ec4e9147929563d68a5493ff27fc7fb4a858bb23182540c75b206929f63528f7494eb1aa488349678ec2259a538c3e922b11036182840c94db16848be49fd83f627f2534c0c9215929960338017002a00644a9409b8192026a530c067002a006400b8a2094bb019c67d4a59802e34c250bc8771269285622a87e881570d1c1f080aa93bb11dc7c048ff8bb21ec2469c0d706ed20a682c8e2e80cf019c53e4807869e12741de47ff900e347a3edc347024a0f941e045fb824a0fac7d04289868e318c5f9801b224909c622088fe84d303941e58374820f03ec1fd8392819b03ec31e40b388821f52056c3f5071d029e31b84070f9902761ab87b0811b080c12f408b84061ec2044cfb312d501ae4068fb880cf02b45488269101a019a034c6950ffd019e0348269013a29640568a910116022404680a7216a033405988290dd62a0452e8a6d1bfe257463b80670c6e18d4538903f14e9019e0568a9104d203340598a810d2a019c5368a8d00d201ac3ff8a7080d701a4046808b0112029c85a80cd105209a43758a5d015a2a440598a811bfe257c46882191c2a027452c806b1f8238343e58a6501aa0f1c68940cd84d2027452c8fb900ce2a345428269019a029c04e8a59080a45aa066c269013a296431b863514e229d453680a98b8a2dea053c069015a2a44134809d14b2391c6178c5914e218d453a8a6d0b8a354c2828a81103a17bc05986e91226260c4988a8514ba2f146cc85b5209e09c42a84067815a2a446db826900ce041c3d8809d14b20a240538fb91b75029e134809d14b210142fd80ad152209a403381070f62027452c80a9014e02243e587c902be18d406686ef046e04d22fdc0ad152209a470a87e500ce041c3d8809d14b202a40538089080e1f2c3e4815f0c6a3c2406681350157124c1de406984d23854389806911a636a2034c269015a2a44402880b1b2e2a32033c2691c2a02b4548806700d20e0c05587130fda2a3438a88d310162a12055c067015a2a44134809d14b202ac4068c588157019c1a5808b0bf601a41c280ab04be035404e8a5904d2391c5388d7d069202b4548863514ea29b42e285050bea24c45e286b30d2a2a043b089dd0bfb13ac7b74069813a2964134806707fe0d342fd80a9014e02240af81670c6a04d2033c5fb14ca02b454882691c2a027452c808b011201a404690b500ce20143f287e90e2610ec7dc840508aa29c45348a6d0a0a1f6c52e85fd18651f6e1e4821920523154764406784d202b4548880d04d2027452c80ad1522101403340ab84d2027452c80ab014e022c203917b053917ee2fd82688b5b)) (q (ReplayFast.packedGroup 6 0x496640b8c22a4af0fec1c85255845a0b92929c3471a214946327924f8bce17a4049522780320054913524d902a1e72925c20d052549260619232a48f179c2f48090a48b385c5ac523f844e0b92909d213247e491c9228016a48f073c6a352458d523982921c49f0942005a920c7f524361cec90f523f803e144a91ec1cf0ca548ee25284a3002d484e90985db171548de91b9239822a2c1a91bc11516122bfc5808e17160548d61a8922f01fa089c03c5233834206226cacb3916ae365458d408b81161b8a909c567242504160b18165034e04128a0c5c5166a2b9c8a08ad0a4532c942e28b32a427484c914523197521fb2917d173245b0f841c7522b95f6171457c5229812e007c00d8653244f062403a8514896312cc258879ca44b0fdc87b495f969a293c5458b55158a2bcc56e833512bd488e13a8b62a44319ec597521f8cf62cc290eca8f14a62b1c5a78b5715be231457a521b96ba486633d8b32a42f2d442918b14a42b2ce46d98b2aa427159c53a52118cf62cd2907c32905c9483635287b0a4170e3c1ca83fb020142ee22f80789f6342ec44a847d1f6148268e18a65002a328c7f3895111f224a401a87b5133a268c4cd8caf179e31243e987d719be1a044fa871f059e2e8a018c03112a1481e1a4870b0e56211c722cf9f1c8948160e881cd087104d60e680c90269433628c8523219a2d5a451c8a3231537ce2f38df2a40711cc23a8b7c838707640e1814aa387005c8e152018e2a33c28ffc48f09a52e5e5f68bb30bf22e5c2f751fd88d61cd43f3505d869241728bdc07922e645ea8fdc345112947e63d6839282531794094862ea3ef0d341a591daa3eb0ecc8f9c633229547c631991e101f618342c18c7b001e47be1148396a3db189c3148537024635828f5c54f008e0a4a8f0c0fb1a953ef60b68fbca35b0c2c12f51a7823e034a393c06512ea1c9a8cbc35306a21312746cac51cff2aac7a78b5a8fef39fc3fb8d1e9cff006c8e08e7f094612948d74e7fa3820d4c40186d91d191fde3fb880323b23be48ed862f232e1ebc02183c48fef128c25287f7235a46bc73f80930d4647841dc86e29cff39fc8d351e9888202cc4768418a3cf0d4404751e5824a0fac1e140ff8c1e292407f51e38c22055430551df87de477a8f0c0190a62465a8efc4a523bb04841e151db8a6a01128ecc12d0ed9475e8cf91cf008120962528824a3ab318437051d3825a12441e251bd8a6e124424791bca3a3012478051cf8a6a1b8a8e6c3e922ed472e2438432a39309541f486e72389471e095919ea38b327475551c3802a00644c651c18256179431751bba3760f028dfc49114ba0d1c1f0848f1ac20f028dec017235d46ee37191b98eca1d8c6b051b78eb21d6c6b051b5913a21228d9c5691ded46c61a383e31df946be29a8537002a01128d6c25b0d4a005c3b58902a357006400a8017132d46a61a383e322ed469e81a8a610d9a1eac31751a584ba34cc31751a388c607928d0c1af0201467e35286a300814676631810100e608aa675c3db00921ef46758148a3370f6c0248084a3330b64198459d8b3a14e23b6c76b0eda35828cbc5e30c5d465624e8802a3232be45728b23095a2ada14bc20303fa0a5a8c6c34d069626328c4c5871026462426884cd0356101403c82d71a9210d28c4c58705ba01e450082fd0e520cc28bfc403099a133c19481ab00f10826386870904120ae28bec3eb138d36fe2e28dbf0f6945ee07b8390a2ef09541e0517388c6118403c516f9db6431c0d6858500f1457e8af8650a2d7176c6a3915f8c9e05fc8aec56100f130be3778c2ea2b318c4738515188ba2dfa88dcbf522362e563f387e50cc6003a20dc41f08360d0c1a2844508862e528a1c225071d44b63f487e522371ccc007510392762cca7ebc6dd1fae1b827ecc8131aa11a1e6e4838e88f726744cd8caf1892416c7ec868708f6272e20a89ca9fb3266c624905b133a32bc20a8cdf0d12272e4288fd8876717641d98b390bb619d459643b38bb2177c2ee89970f5e272c4d98ce30f6e0f1c8818ae709260ef41df824d15720f5c1ed8ad1153e03ec1d949cb8bb2272c88d8b32a2070f1c2ec85df0bba265c3d783cd07a60f445688a9f157203ec5b549cba25a0f1c2ec9103166e272c57d85df0bba265c3d787d71c8610ec5688cd921ee0e3c24982251ef144b62ec85df0bba265c8968b33101e336424a84971c2a005a896c5d922062cdc71a8b2ea23717648818b370fa61c5459751078566005a881c5d90bb62cb433a8b3921ff20246a850fb8cea2ce287ac7af044e11ac1ca50e58a721b8a84ec437039e062a7a5c489002d31563d780fd0729272e2ec89cb165d2e9e229845100f12d9e22f845d00f1272e5fb85d921ca1ebc4e58b67166d272e872909d133a32bc2ec85df0bba265c3d789cb16661c543ea843b174d272e3d789cb0eba1d7c62a80170faa12847a549cb8f56272a872c5d90bbe177415b8996a1c30adc105509d8f6e17648708ae7079a427456850e1878e17642ef85dd132e1ebc8708ad107ae2ae412690e2a1c30f1c2ec85df0bba265c3d790e121c7121c1de50e1878e07e4607509d878e0f4c54f844f213935363fa8cdf1a99436650887eca19f10b476b50b38ea61d5400a406780ce44b2855c067215542b6033910288db019c236505180ce) (ReplayFast.packedGroup 6 0x3f6a9accab307a22b829abc4411a814d565d391caa6a71f4c4da90778b6a41da8e5c34f23954d468128d46a69f10ac2b18656a69b16e43ce534b8936126400b4d6f86ae35ba9a4c5e70ad213cc38493478b4a4c82606cc0d0fe94d168128610a66f061c5e490e90866195c81281b10af219ba8bdc3f722f53f9e00a8fe6a65f19ec8d54e678b8a399a877c34f21dd45263aa91489d4f29b43174dcf803235847534d878ace1d4c38440cd8c160334308499f8e8e214242ec851117e0c6a107c20f067208d442e451580ee361a16ac515265e160c28b865d0bb6361432b8dcf0a2200740c481c7204a267c5ce82d505a24ce26e7d32f0b06145c2ed91671b0a373a28ac2ab133e3cd428a530fa2e60b9295dc5e70032061432b4515a65e145432d93428a2b0aac9978583133e1454987801d0bce139c32b81a5031201e40e38b9d25760b5416893368a2b361428a82ab265e409435092ac8a2b4cbc2c18514a687160c28b42aba65e160c15585168a2b14542f38d30a2e316d45854e9f956e08ec57242ab933e45c474f82aa9b9f373c32b534184520e4a155d32f268219742ed82ab261e007427384e90cae062404b932085574cbc9a0899f204a0aac1578b9ca68345c46c285db0cae4cbc2c191670a2240944cf8b75173a4b843a9878b05aa00640e39338a2e34d0437642ab8cb6409415587ad0d5243a40c3931a85574ab4157864b0ace0aac874917108694d0699790250bb6267c98784e709d2195c378832d173a3cfc16a92e8a67f0cb45d382e4a67b2b045ad8b4916062b64553821907aa004a99dcba708694ce626887c10995056e0ad84caa66f206426842ab86aa0aac21c5335865e0fa4265532fa61e139c9975333959e086455b533184a20c42997c5e70c9d10be217870e9b9f373c3874f2b86aa3caa8b8c357084602448b84e4f86aa393a125c24b06214cb612683bd051e082a995c04100860f1c1e683c313254ca60c2843888bb11743f652b1a5622b12993c349089e489295dc6e725754c965bf8078a64727d45d153218e124b843b744278ca6109c387530fa61e144a98fc14f09954c762ed864ea6370244049808f00614c6670b8afea62f09741de5315969e2d8c5ab8b5d26271a541d2531181022b6456b8aaf152a2b2411d873b079e11dc6f38b869c534b845c58e289b3f367c565530f8bb64aca986cb790d6507fe1a383e724c21ec40ff89cca61717147634c2595ee2c0457c8b03184a2bea984c395071e0ffc08053078f5e193a982c67b132d4a463d79290a6072d5459b8b5b1cf22c62980c1211ac1465e8cb87b0a5ff30d480152fda2e602b297dc43b01aa0e5297ccb0301022b62064c0c9008148469088b60a5ef07343295071a0e22caa601cc03170d4bd60cf8eaea5e703e4306432185520c8417252f18082010c03652ef868e0f8c1c752ed879a302296bc5e1012e4b5c32842c98f020b243bc42f1883a0bc420c4c258b6a148c6d98c5f0a910a9e61289de8347068c15349e5835a2792975c0e519ad4ba626684d1080235228dad1b504394b9e19e8af094fb298453e8a20a5cb030402052e387ea0e4a970c70906121c3a96fc3cd07b22a5a96ecaff170e2baa96dc2070f6100c600a8ca314ca005c01891c2a5b31c3404c82b8a5af02543b78edca5ab02543b752d39606390c56c52d18306023a8f3c35323cd4b3e38a80b2a59b08a41c752cb95d6385c57752c987220a3c1ca52c786964832962c0fd01ea45cc03c923f011d4b0e220841ca58318ac0608c7ca57f1aa4883870aa57b1aa4156870e9dbb05e40c18edd00f14aee6c286f10e9e375a76ed03b011d36ee76e8dba84af0efc1de804104ae358295cc47715c94ade583847715e5209e0b38a0d104d4ad619e84771df62e1c64691110586337c2228b9900722e8a959cd850a22160c32752b184322b727bfc015031139ce1fc8390845b0d24116499f9efe267c27484e70bce39ca957caeb079a2b52956c2af0e1d4aae33d91c2a5531ec41ab835518f94a9e534862c845b0d5411649378ece24da952cb09254719ec57d5265a4ca2ce2950c1151de94a7e4068c18a53b2c147218adaa5370e3c1cb834d02014a665d28014a4fb179c93e426d87a209b294bc7b11e8a0d34047527d803a15a493e5295822a2c22949cb290b8a2cda948c34b069a31f2947caf9165602045674ce3936626b46718c490f6a1fd45b0528d835e06c41ca527f812e49fa945c3e324c14a2657d810f153148be1a3922ea50f0f94930499f933e160c2884f7f9efe267a942c67b16c5496e1a3925a9eff160c28b8d850a22176c32e8657003a3dfa941d17307214a0612a86e2a4ff0264253527da4f2195a93dc81318e549e60d28f7f839e0622732d21d16b9267e93b8f7f133e193c32987ab1cc9484e2f48b8b00293dfe9098f7f24ef176c922cd850c9d48f65a58b6116be49145a9522795d60f4c5514f7f933e48f47bf9251133e489c00c86550a2a1eac03b8ef69eff0c3c7bf8eee8d9717a4365527596c249743db5273a2e638161a68e04a4e30cdc8f4526f8c5e189c31a8a68a4db2c145b08bf3158549ae5838bf315893c2e5738f0b157149a68b98394a4cf22f46d9526595f6020456850b7a16e275a746ce8d1631498e8ed862aa4c30d1c1c9525f9b2e2b2a92ecaf5079a2b7a92dc3e11399))) (q (q (ReplayFast.packedGroup 6 0x1e40d7828f251941261a685e90cae030c964428f851e0e424e8c20d13a13dfe00f86a723653c761b7899d195e1f5c378835b0fa63814222871f059e10ec33f8681006a08941a5928d1dbb0d2c112920a806b266c62489a3179e254c01a892911f24c8a702c71f133a317457b8af913ce299c28285f90336422a538c755257d1e1616a836f0de20cac3c28b4d15fe48843da899d195e29c43c491e100a208a46e482e506424bbc1fa917894e32bfc5a6924b0f13390c56a478580e60aec16a836f0de229c42ed878916aa2c649118b070d2a19ec33f86810f6a26744d1899b0be223a465e8bcf18922e447318e0515ba0cdc76e8991015e3c7409583530c5218bc536853b0ea642f42ed86050f0a034a78ecb07066e2a2c5278a0b15e64adc5c383cd07523e8c3a38d6b0d822e0c5be84f920922e823c2cb0702d2192c6be870d196e0a7c20f84710f0a4ada76ec6a9055a40ec6c387390eaa1fd46518471256e479c9964e0580ee08a470292731321398e353856909e636c465b4e058bb63d123c4c36f14e20b543788e051a8e398c3da899b0f12030c5e947899a8e37cc195807300ee0b540c492091dba073c0e382e50f12134c2008f1d17a5398e2ed864f0ace351c6f9832b00e601dc91987550e0a2f4c9628f7e9c0b0dbc53882bb0de238143da899d1346266c6578bcf189233b63eb87d30e3e19fc3408ced1c86111456b8a5f13be288c9914ced93ce2b2c5158a6719da2c02702c2290f6a26746578dc91c0a176c1958dc91cc61a9c2b4927d1e7e4ba432b4a7180e60dbc28a8a7124461784328864f1afa3a9a538c6f10f6a266c5c88c49133a23a465785151be601cc9259305241217a4328864f02d235f40c18a6d2166484c154870b14e21a4c6dd88950c5e48ac8a08a6f13de4d94572937f25694c161958dc905c9492e28a8df30de20cac03b82291cc617a4328818324260aa49874e63845237241728e62a41325ec047894512a60cdc0c48695112a170c32842e584460ab4172515f9416293c5aa8b1916522b7434a85051ba21ed46488213133a268c2e585c91046403462e881d197a25c441e85f90e4a03949cf514980961542843c6a70ad226aa731c03f00860fd4149436f86de1c4c396916b0f6a26746778caf10f22d34722cb551632398c594436f8de24e941b78b4d210e45ac3da899d195e3912843c36f169a1bc49d287b5133a32bc91087d70bc210ec722915f210e0adc15a89512496061c33785610cad421e8a48d6f0cde2544725c56114e9391603b82af0fae10ec99f8d6f044625421b7d3a50de20dbc8b582af1c8a2d543da899d195e01dc3eb843b267e35bc11189529c8b45ac1578077274245ac9cd82af05764e9472284511add39164bd803511f224a44c8867f0d021ed44ce89a3133632bc9bf8bcf189233b65d5932286df1ed44ce8cef18ba32bc6768b1316462d5428287d70bde17e421d80d5203a08341b78e4b15ad33b637887b5133a33bc62e8caf273a266c62493a51c8a33b48af9087056e4c12843c7af0f561c2c38787390c9a1fd4238843899db1ed44d18bcf0d2a4df44ce8cef19da266c6248caf18ba4e9490482b7056a4c14925866f0ac2195c0c390cf12f626544c4892913224cac33f86811ba227d48628213210d4c162f085e92609492e0d7817f0cae159c5368df5011e010433d862f235537d61ab93371bea0052904d3a5229219bc2b0870d0e1e1d4c3aa87ab0cae06146e7932ea293063c0bf81b1140210dc6b784710f5a0d546c39149011e4822722c6f10f6a26746778c5d195e4e749d2924b1792457c3d585e11c8a0adc9824e459c8a158438753a58d4e15a46c391492575492e378832f0d2a1bc43da899d19de3174657939d133631241fa8285089e4e9415b93a70ac2492c2f4813ca497262401f8043249637429d3c44f06923ae403c53a586923914218856108e23a0438653a382fe195a722c3491c8a01e29cec51506564e6c6f9939d16262c8c5aa8ad70a0a17bc3eb85f906de40729cec2af00ee1a549ce53a184464cfa9cecba7273a0a129cfc04b0ae215429cec2e51ade08341118dd113114e6e22b832b055e08a417253998bc24e5a665c6a906aa332a9cbc357266d4e561a383e107794e4e33f8a871496281c23887f3270e11dc4d98af11bc20d1c1f0918b04620ef2865cfb50e42432a9c8ca75030e263a9c2d385135e2a1c5258a070e721d1c5be8ba1031e01e4337903b1792263a9c7c71f21964de28b5d02522d54e369a28078a717455c56552339a8e37cc9b88bd31dba48ca7afc0151ebd16362c686c2a1774e048a890baa713003c3f653879d263f329c2cf9f06924e06219843102fe4e02811d0230fea0bac17a827693631a9c4d8538384721d1c8c55325a2e60d1c243913f26494e061578078a6ff32bc887537d807a00ec363537b971a457a6f8c5610b110aae27a8df1055516b616985aca6f3141c38f86b2a6ef165430b84df0a554dd655e8deb15d54dce8df83bea6e303d45e9536f8ac248c29b6cb03170e2bba9b5c11d00814da607b83969ac71a6c3614b698bb62da247ac7b50e26358a1d3c523074e23d2450d351204a22829b3cacd079a2b8a9b2cacf079a2b929b1c04915594d162ed80fd26894d860be8650a6bf110419b8416a6bb0454580535b87ae0f6c54a4fdb8472) (ReplayFast.packedGroup 6 0x11941c78397069611943f68a1101e6193c2b48926a3d30fd4232865b171a1984114929a9d9f3b3c4584035806a1bb28f3c9ab22d51e262ed818706ae1e228d3cf9720490d9e1b386b685632904158931a9ae30f346b8518d8d52082a731c1a703520e42676cb251c2e2ca2378cb331c2e2cda09ec0b701d500d65c9803516c22d8c09e8b090f6a267465786f113db390c56f46f1806a2d3c5ab869516c21bc43da899d19de0aac4d18bcf13da04f47318bd301fa469c2308cec9cc70fd42ed86950cba409423092cd1cc646328d3c847234d27b601a813d16122d8c5a78b570d2a2d8459587b5133a31746578e430fae27b456f51b390b22112538cb2b167241c493349ed88761bc41fa89ec90b340348fd881a845b1464662413d806a04f45e48a711be62e9c4c682238e56392a09ec035027a2cac812865908a21cb415793a51ade4cfc8d9898d044608b421b413d806a04f45b18b57169e2d843da899d195e1a54677937915be294c5078a8f218a39f458d413d806a2d3c5b08349089e04f45388b570d2a197481287b5133a268c6778bcf0556216442382af236610da09ec44f006a29c401a8b2b089e2d8c5a78b570d2a2d8428a87b5133a317409e83c713db2c6c4f68dd0827b00d45a78b610f6a26745ab869519de4de41ad8b1b00d21c8464f840b141e2a3c884818f108e4e940c7819b00f237642bc8e4b0b8604f28d9c64b030e4af44c6413d827a26328d3c5db0c9e15846a38df305aa48cc3c5870517a64dc4335923f131929c65e48df3131a0adc1aa8f2b086e073c0bf884714e145e61aa8436a2bf0cdc44a4daf8c9e36bc32949578cb6255a8aec73508ce1fba80fccef0be2407c49251418036040289ccd6501ca33e285ec3f504520a4a859c36719ad00d65c98034a0930fa481dc2b114824bc278ecafb066e2b4276ec67b1619391e05280a10d21381635b8ce38ae61c925cbc1db1f990ac61a882b090b3176c2b48e6302fe197432a4855814a027c53985230a9d1e161a784870bdb2e9c9c0459184260bc220dc5970b22391a159c3670be9092e1479386806b00d45af86f10836176c2f68adb0f0a2c1419b8855204a4d446f9864f02d215842b3807902f205f47f3898f0eaa0c94159824b14e211c438991e890ab2c1456d85db16962d4c34a86f1162e01cc396832b05aa4a744d983a31bc23ebc73189ad186226cc42989b70d0219fc90882bb066e11042ed8b53150e292c5038b9719c62bc48608ff310aa03840ed8051078e0de442c820d02d20a4c32b8d4f04a2093452c8a6d0252263a671c337088211dc6a08efb26be1d1c0c9808706f222ec15f478981e2469a3c2d16b0e5a0cac9d287888bdb106c2ed85ed204a37cc32792b30ac24e322f6c0350de2106c2f68b050bb62d7c5a58b530d2a2c5c15d80730e5a0cac11482d524224784028878513660e8c6f08faf1cc6338c39c8e0499c74e4c6714e0580ee40ec939898e972f21147e688510e8e338a3c2d10f1d261a0433f8a871496281c4cf8845138221446f08747231608c4120829307c62bc22f6ce0522d5106e01a8b5f16962d4c34a8b17164e14143c2841b15b617b48628721261917b65038a4b150e2c1419b86950bda26cc1d1892f112e3ebc5f685cb0b92084c411884901ce3a922f6ce431609106e01a8785160a2c9c5af86f1162e2d2c5a98a871496281c132864106b606fe2828695271e01a4390841b133e26cc4d683a3125e378461881be8837141434a89c1137e0e8c4978de111d206fe5f685ef227217240f481eb23161fcc2cc841b037e17b23c2c035164e2d7c58b8b4b16a62a1c5258a070f0a2b6c410c5050d2a19fc340938f00d2208439089b3074624bc5cb48218d2a43145d5884510a21d1c73e8963137e208273ec50519de31745cb478988a21e22722c5f90bde039c6bf4785806a2c9c5af8b1716962d4c3c2871300d11e161a48035162e2d2c593850516be2d4c34a938f00d21c843c289c1137e0e8c4978caf17da17e43eb820d25f53816396939a933f19fc3408e93270e21144cf87f48f130abc6b782e5131d1e169d292110cfe1a042f093850ac24e4432b436f88ae08a41a4838e851f1c8473e4035806a1c4c1478e6916990a3e01a88470e5a1c4c14785db204a4d4432781a11b0a2f4a147c7b5133a33bc65787d31c8900d61b787851efe00d414785db204a38149a8428f86de00d457f8b4d0f6a26746578789006a0dbc3c28f7f2442178414786511c0b193c2b0807902f205f45388950851f1bc43da899d195e2d341fa87d7087638141a6828e9c0b3dfc4a88225072e06bc76e40358f0a0b541b786f104ca1dc4676803516aa2c6459486951ba21ed44ce8cef1c8a0b34702835b22bd38165948b1916aa1a546e887b5133a33bc72282cd13462f3c4748505160e2a2c5278a0b0c8219fc3408c910bdb1e9c2e5913903d207ac8c587f30e8e107c20b884b032a17b2676c5db204a4d4432785610cd62f4a01ac7b506de26744d1899b195e2f3c62480350fae1f4c1678cec806b1e141b786f11e3a00d42f486510c9e05f48ae403586b6381433f8681133a32bc7bf8e930fae1f4c21d82cf0e3e00d4112834b015929c63548d8714e2005a702c99d195e2bdc57c8b0100d238143eb4f1d8de20dbc3c2899d195e3dfc78e87d7069a10ec147d0490ac2)) (q (ReplayFast.packedGroup 6 0x44ec29f808f008600fc99b9025045248cc1cb8605253d309682281bf27820ff42ed81ff184a49266c292b305aa193c28787370c123e5a612d3c11b0e0ff42ed81ff261e14fc612913ba6e20d3407a9341204914fe4d881890a7d41e696e8b4e984b3d1498d487390e61b0a0dfcc25037e2ca48228b1904ca2d3434a81ff16b64f6c5b1873b149e282c583835b24922bcc19e913a837f30949ed81ff14e206fc5a48b4f0e764f048228b1107fa07fc5a493db169e49249ea8aeb25ba1efc6a089c3138a16d421d8e7b129e1e0483c8690a7b717849e093d50f7e1ff43fc938519860c3c6e75315a5ca27320dfd04504ca07fc5388641037e385c4ed9314837f0d6c5ae8a03148e2a0c59281bf162949269e085e11e8a07fc1a387b10d4e4c6c8e0812b14da14ec5fe8657012e0a0c924928a94e329c45844c2583fe30949eccb4d16524f5e59b85c516b62c649c3c5230b6a3afa6efc80d0ffa1fe43b393b2984b377c0ff93c1270e2be457b8aff0a0a30929c3cf0b1b7a4c6640687fd0ff2125424b8767261700549c34dbd901a1ff43fc8495092e1d9c00a80172356006488b89891b7a2652785cf0b169d47e640687fd0ff2125424b87671de941160ff86ee9e171a545ae8b2b20e22ce438a8db70fa60cf44d98af5074624bc1f38ccd0be6083406a92609bbf07fc2d54a71a6322c0a2d5d2210fe2385c90d41ffa78215640ff8b570b5623666c3921e8b5707fc9e085590b562c049e086eb022916ae0ff93c10dd647e49e0855904af487c5ab41ffa782156437580530b562c6c58482570bb6361c59c8523252a2ce456381ff15ea209c719833d04762ab44b583cf021e3eca12bd3c10ab216ac5a78b1b1656141434a8b6316121bac563825715be0cdc22082192022377c9858aad07922ce48518af484af4f042ac85ab16562c6c5a785050d2a2c24375881723f2095c57a833d14e116ae9e085ab11b2361c13a48d98b564f0458385590dd604549e086eb23f209d2413c0fb07fe18dc41345aba78216ac6c39221278216ac6c388d91db9361e31893d491b32364951499f9c02258a46cd3c1102e16ac2ed85590dd604540ff8fb90cf62ae44f98ae7153e11dc72c83cf0a063c2c46a88d919de32bc5e78fb51d26267a4e8c89512aa2fb2410c5051cb11e3e2828411066622544aa892b17da27442fa44118a0a0e441c780d5041a104235fc1f9008516ae9e088170b564f042ac86eb10424a8c08a93c10b56208495182571dba1a54375878f13660e8c1d78de10d7e3ebc53f937d0d0219ec55c8b1d15ce4e0c7da8477213611140f5478f8dd61e3c4b18e93051e1a543e9871f133e00ac01489f3261627ba3c7c6950dd633bc35f8faf1d260a3c3c7899f8d02434c34a937d27064114291852114e62e8a3c7c969179e309c4e18a7f0cf628dc4cf425787f21bac611834703fe18ec3d585e90bce3b9c29e82570ace1d4c6c3878f0b4d095e1a391bf04ad4f562f093d50c5107fe1f381fe90434f042ac86eb23f204544f38a6715f228ac565882115ed47e62f083f91e8a07fc9eb8a6d0cae193c0d28515108e08ac7bf8ef7008a030c8fc53d78bc23d14698862f24de26c47a4865125ca158428a866f03623ca2822d37d1b021b0c5318745174516ae9e085590dd61dc45888aff022a48849e086150bc22af457f8a7b147e0fe4822804903fe2bac23b833d04760f3c7c088d511b2236c6f28caf11d2302c65e8ce913820b0c13e85ab0386217417692dc83ff3d141a381ff0f62449435392e49cb3012423b83cf1cb101be0378912a5734ae457c53d58c4e29b47a44d458bb6196c6a253d387922b6a7a4c64f1e92195a9e8c10f079e0eb29e7c49510054af624b88028c8f2e34323873125794f366f993cba5a21942415c0e7105540e681c8b34a793196c99b4189812e00742b181890cad34d64048d34a78f2b5434a8ad6a78b08a49774f558b4a3d529e1c56713554f0601a86eca77f3bd45328019002e46ac00a8f73132a254419e85c50d2a22529dec56714314eee0e581d102c94ee6162877aa22f005400b911712a14ede1fa8225072d4a0e1fa9282a76b2d4449d8b46a73b48a49ce8aee977b15845de53b3892a125c65153b18652132a9d7c0750b0e36ba9d6c4a1011e4e5e2f49396a7570abc8b553a99a8e2f4c0e79248a0df2e3439a906ea3cf159c8f353a7892e125470a8fe6a7431d7c3fd539f901e38528d9c8471b0d07ae34a87d713660e8c9bc89ad186224bc2828bed00d217bc2fc87210f4e172420c8417032607ac8d9539d867a249250ec99b1722268c5e7899d07a208ec19e8a1ca7370cf449285cf272717449c8c67d170529fe53f885514d54e1e00b801912a14e160e881cf1d4e195a9a2c40109a54cfe24f8ccb012149de93b93378bb619449248610a65b2b2c3418ae0806b00d4995c80f077539b6354870b0e12081c736530f80e64d124d8c5e713614c3608f8040a60b2f3c73d873f23160ba43bd452d8e7e1dcc2968b7ca4e70abc9398b9d131920ae06f882aa5f71c5c72252f1887a0b1476452b58d2a4ad2964ca110cc228243f452c58ac2193a95acbeb10561aca94dcacb07b22a62939c2af1add499e32f8b670fcd492e182820104c548fe0c38092a4670b7c16d8292a4571a546784f139e26273a905c5a30edd48261c787af23f7) (q (ReplayFast.packedGroup 6 0x292c54389bf0cfa30848c48b7ca3831c6410d8beaa313416c39f8b610d8a39741208af0a2df2cd42e28e7d16be2e4c5ac515d8fe249022a1c5e10a85447e00d911e8fc71f8c7724f7d88c63df2851c3fb22b93fb619d8feca04f3ae4851445988b2409a05fd07f017d40f682f903c9beb061c6fa511f86a6447a42ec0a310b9022e352808a8fc71f8c8c44f7d80e63df25f9c35b17e537c634e8df0a22f006488b515d8bb247c27a0c01f1e8109c619b82709fdb172c7f6513f8ed24cfa85ec3292179083e34e820ea21b0cdc96150aba4fa37ca851c2e322dd36863528da0a08b18548fa4f098bb63c22813c347227d27a625c89e89a6709746994d0b8d52342a7b4c81522b93ce61f092529e17071c97a4e8b86923a2a75cc2e321553ace5d0884516fa37c440d4e7d866e44347214df18e7e08f436245578e7a2df2271c4e30cf2155a094cead0251377e5958b5d169e2ce45ab9071270e2c6a3d0d045169d167e3d0859f0b751d7e79c8b1c8b7b1fe43fe8e150ebe16f26dbc29d05320c8c1314bcd9b922f326c4c5d11b11364e6ef92229aff19ec5844d678cf62d5a6aac4070f9d2fe6106839690b71ce43c040b18b8a24bc42d8de1112e369430e869b0d3a02c4089881f0d921cfc5be4bd1a5c24cda019c3d5006516ae35883788953083475941298252377c094880d0ffa11c488c84a90b560f1c1fc8403080a367c5cb8d9f1b763ae451c89b310a637945e88d931f0208ec5578a93088235525cbcb21159e2c945168ab68b5704a440685aa8b7b17849c28dce89531564094cd67095204a22d5c0310f9112a61fc8403246d04a60948d6709510ac67b480d08253359c09492370b562c1c5058a4f15162ca45a68b6316b639b456e8695066e488c6db8aab01ca0ac457983cb170e27044df89c310a6225c80f8e7b052235ac10d8fcf1afd0ac65948d67244617845ad8b63169a2a2c5278a0b163235e469885bd0e261c6438b8b971be6193c6f882b10ace4b5c2478ca2972f145473e8f7f137e26bc15845ab9ace04a42d58db7172e2d7496e8b4e972f359c5388ced172e3ae439d8a391c2e2fe483c4eb99b762b645778aa725a611041e580e5183936de0188bb0972f359c676861514e219041cc90a3204e1cec51c92dd136626d44d689b713f628fc53d8b1115462b544978e7b1892253c2da80e50fea17e433f8691059214045cb45ab94e216ac5958b5d169e2ce456f87150d2a0cdc6db412982523c2c911412982524b641a391c0825317847a28d670a2a44ec7bf931b069a1ec409485790cde45cc75c4f0b9ace29c42d58f0a99db33b45904543868e17a42f385430d7e318a6b3d2d526e2100c2028d6726b94dc60188c14a683030c0d08100979b0ccc3d38bcd07214cde4fe870ea6331a542828d86a61f161c2bf87a09acf04546b38afea5ab00c460f52498b8a4e1a499c9330f9548ce32f8b8d001e0b843f3511f82564492822cadf16362b1c8088aac9b0f22f42f74d678d2a04546e98af915662bdc92f8a990a0a40443d38ec693e32b7c58d8ac720e2448246cc5051d8d00c60188ead278114fe6f89388806323649e0803116aa07fc5a88b01168e1c5429f8ad7016626d473d8b130b6a447a29fc1ff13e223649e0853f0ddd23660188b5713e223649e04bd1968e2b5c55f8a2d22320f2457649f1806207fc254cb5516462d445a393b513660e8c4978b130a0a12a20dfc3c907aa2a5a018d3c10062361c9e089f1037e377a48bc53d0b4d06fe4f881bf26324f020dfc917278200c44f881ff0dde06fc8fc8695101a01ac20187fd0ff2014424b873924ee27648128a39065226cc26a8de11ace48ca48bc03113e206fc0ff8b49162a411456c8aef27822ccc406806b0ffa1fe455384710e72245c5e88e6e93e3488c0df89f103fe29c46de8dbb0d2a486c38a8e17141e2a3c56f8b3916362bd405989b31bc2225c48c8d950b9e174439e939093e327c46ded221169d27c69e0803103fe1bbc1f88265037e1a5453889f1204a0aec90d87151c2e0e9451c8a0f14a62b7c59c8b1b09f226cc4da83370dae16d444b8e7b260a084c3c185d1103e430a4f8c5db1a8e49dc327849102f2060c0e68d85077e182c3df89f0806300c49ed81ff27b200c49e0931903fe00c46de93c0a08b44649e04c25802a2542018d249208a00c46125249a4924b5296ec6951c2e2cac0688b1aa04f2c945a48b15204e2b64969850501ca26cc49785f8984b07fc9e08c2525b31784328864f14da49ba96acdf303fe4b7461291c19be6178432787b114da1aa431791c100814926822924900613d2618582629cdb2d6c39d8b628f8b2d2439d8b4e8407025c96a4031a78206fc0ff8515184a4f543e287bf0062080a094c6a90bc23d2431786ad0b4a4b62018d13b1efe1aa498d93d50c6a39b42b38a6d0af204a403c89d9006206c419184d49cdb4f5431a85e11e92195c31781a51a921ab4237927f099d080e9ea863500a244ec7bf85e10f62080c98d8ef701963a9a101c20703fa39b4101870f0b460a4c181876ea5bb0d441a9931aa49341149e083f103fe145461285e122763dfc1588491091e373c2b38f491dde1694317513b8b0e1cda612d3d90b562d745958b4f163602a459c41bf83fe06fc8228c25278214fe1fe853f0bb6492229fd3c10bb63d141fe93db261e) (ReplayFast.packedGroup 6 0x2a6245855c813b04a435080a90252027453ec5670ec62f8a52ec5a30b42368204ec2590152493c04e87b1269e024a054c1290d420964054848b1e9502a675680a90bce17a42f0808f27cd02a60948ead04b229740c28187085a02a46f992c3173929760948ead04b2195c32885790ad24b0c3378e61035e37d404780a9932602a242ec5e70bd22f622aed3d914ba157436e409d8bd2027212cc85d20de4e5c09486e50d4209643ac86db0a66475212cc1290dca29f41aa874f04b129f683781290dca29f25ecc043008a1b8253ed3970b7a29f43a7884714c228840bf92471825217609493eb272e4fa442e85e117b2025c29b86270c5e18d48c3812e97b304a49f5885d0bc24e5c09493e12586193c6f986f71996264a42ec12927d24ca442e8bd8970b14cc5c24bd9a65204a49f593970b7a4b0c5ec53eb8fc64f964098cb8a65304a49f4932927c94fa63508128a7cb4f949f18bc90b7a4f9e2f380a902514f96328818527c62f240948df301514f8e4098a14a7c34e5c2f085bd00224f7e00c801713252176673885d25854f7656a833515d54f6e5958b1b15be2b1c5568033169d4ca65e487631be64756665809294fb4e5c2de80110032005c0228a7ca1771e8c1d24bd9802200640544a7da3aa29f2054c53914fa1d9400b916f231246ac651930b0152008212cc6dd04b208049949034884f109c42ec65f16ce2e343308a11055e2172213cbd90f5e42ec3978561084e1fb25ecc7b126f62f6439887eca7b31b8463086daa7af168c2d086daa76b1b742d286e0a74f4b2c5554d0d86ae34329d2c2e1045d4e8e57f8b0116122c0c70b8b06a743069c26a539980a20a72919d233166109a619a8268a5972a945538e171545499e57a8e7d15d916f61118185272e393c0474223812a025c96b4129844613c4094880b0b7904a6278812924ce4b2c11184f10252499c9cc85e11066373a9ccc097227d4b7604b92dca72328e496944f189e204a29c3d16f1dea46247b991c31ebe3c84532882126154dc65ae8715169d372e56b8adf15ba372c56a46f1864e123c37852d980ea01cc39b4ea7861a1c42520c9fb147e29ec5d14993808a010431744f19d5a290475384f092df26544a3898912a2264c4b7933f12f53a9e11185e125b23ac475352d98bc24dc2753c2231d4e158439590ef274a0112278cead0446178475884f09d4f088c2f08ea725b14e1656e8af3066a2b745798aab26370f2c6f74d318d2a35e2278c2230bc234c452092d9258613c498d9371a732061c24584891a9e373a278c4f126913a9e337817f0cae3a9c2b480409483121c1a783ed0446358c52085e11d52081476689f08fc7204c3f18a14a1072d548418b4c89e313c427790eea67f0cd480853378f4e00ca937c11f0c55490e0968d60a1df178493786569d630d547584de78bc2189c3148a6d1bcd432e1ff8bb09f3f101c5d84effa76a2d52725cb0916562b7c19b87a099f70d3c24c8cfa9bcf29a432b4ddf8bc2189c536864e99bb049466e4ced8b0a145a4f8c04100860f0242ed0ef2559088e3d98db913e2088c246926724851bc626984cd03520792111c9f10f6636e4378885d15a2394c111896519da265c2d6822b0e5a2e7242ec9f116721bc45c98b370ee22cc45978695163a28dc7258ae7066a259455c821921960f2411d901f1152258c13b918b27061a043a2885c8de327c45978b3916623ab43784d679bce1fd260ecc1d0fad22f645e8d5e93e31ecc6dc8ddf13e20d24729844f1ace12347cf85ad0861359e4f887b31b72377c2278e5304462594115872d0cf649ca4f8cddf102e1ecc6dc910b1ace3bfc6ef896525ea1a5433d89f092cb205c4b24e4b8f6636e41a784870bda1cac72583ed077e358c40b912718463b341308091023a18ea97ac67b169d4b269eb8b4ca40f45fc3f14ddf8f6636e488e867b1bbd3e7e4058ee29adf0d04411422386921aa415b8d6f240e1d4c00b8185086e088c7cf4d6f8eaa0ad49034ced8b5a08ac16f8d6e931b33b459146cb8d962632921c83322c6490c8d550ef8c9610d2728ca59003235847b990ef1ca1358e1a783bc842b149c6b1404d907a2114026821504fd3d3e2918f4ea4cf201496492670fc944fe2509242984b3094921930b106744fc1ab81871065490e0c28e4f25b9309624f92430942006461252dd812a4eb496bc569257544fe3b482b5227e1a9c96ac5690e214b2e8b185670ece2f8c92792510cae145489d842d0e194b0e28a913aa0df204483790509d9b1a9c76652538ace4e8c8d952338de22cba73ed2cb15e533b66768b2a9b7304a490881291cfa2b6c6dc8b34816319f433c861b022202c440d89b31ff136e65828b270b8a2d4c5a5869524a62bc4249834719920f8492083bd021208c449e8db910122eec2329233071d36e65ac8695150e281c5af87151b721f4c1a28343136a4c1433e8528a4a72d4c69a833d16961a5459392411b732d7c6dc8b58a483203c9d387fc9c5b06f477d4bcd98ba32bc5e689248f3f1bac6aa47998f3e38b43cc51f5892a47d28b7c015003245ba8fac80b2741462600a8019002e26228b7c0171329457e16d879ca033007400f83589cfb04a45a9901902522c9c5828b350b8a2d4c5438a071cfa2d7c8af8955125645bc7d48963169646247cc91c1174247c607385f2a313))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc6b98e6f0e2a258c4b48b5f0be2309c76f87ed0a92035421d85aa8307176c0c1865088bb00d443d8b5908ae2c142ed8b4b08ba02645c587670ace170432d86571252200c5af816915b611c438a927088bb21ec01a92531fcd115e01a887b22d620cc286845d031344fc7f34113932e2bda01ac1130ea2200c24b80348307073c401403582264e7c0898c931cee21ec01a875124ee197432c88470b76203c3cb41139cee176c929811308ae23e49ea8f450c6625ec3da89a3179e062449480971ca2060c8128263257a1ce438087b5133a32bc3eb89a3179e32f473d80510bd62dcc22287d3141a2d245778695217a37ac5604a0d8576417c747871b13f62a8c42490bd0b6a24048e88abc925339dc2ed93d51b9e330c5c58d4f22c619743028eaf095e12cc1c841899cee176c7a2892927aa18cc0288189012e39440c1902515e6098c9d990bd10062b145a687391bd9062673b85db1e8a24a49ea8189194525ee73b85db1e8a24a45a8897b16a906266618b8b1a9e159c0c491630126197432c86051d5e12cc9418a0c9253176c32d93cd248d23e608984571cee494c2e088f91252060c0da8a39189a1c0658a8e8f1621060e2ed88b9068e3c347989297011e1c040c18656989b1ed44d18cbd14fe2f3c4ce8c4d1666280c581921716922bbc66286950cf24e6a626c7b513462f3c65e8e7b133a32bc6a2904b189a16d47fc8d81165e1c543bc93050e7a21426c0d04b0a463a3c33c8aeb10a21cfc12086c89a8b1ed44d18bcf1cf62674677835b14562bec6c18aff15c2148c33c8d99260a2fac6628e6b058a22747124a399cee23e45a8897b9d1e2d1a494c7b5133a32bc88b87d291f321ec08984571cee23e42e092530bb62d546518a0b1516293c58c8b3716b606d42da85230f6a268c4d28cbd179e25ec4a793030a9e1ce439e873f09ea22e47358851019a2bcc42090250d220aec5a686950b62360442281db009523e62ed865b1be64acc0664457822645ac22b8077069212349c0450d8ece159c5f18d908227494c73b85db0226351428693d50c6624a439c87671b9e23e43da899d134632bc2f88e7b179e28e46cf923e9ca337cc328853b039a34826cfc73927222dca46bc5db11ad2dce58185b51b061de251cc1b515ba282c5458a4f16322d6c5838aab07b235ac5a689378b6a0b24802869511463f3c36182e9108a148442849298a1a39dc08993d50c6601446a2803124a6176c45c88030ff2125c25b84b31b9e1ed45c58d4f0ace26744d192791e9a32bc65e801b0a32098c14d933d1d1a28e46cf450d8226351473b89290e7224dc3da899d134632bc4bd923f0f6a268c5e787390bd62dcc3da89a3197a29fc4ce8caf25a61ed44ce8caf1d26268c5e78cbd1cf616d462687790e2a1c6c5978ad50a460854286854896e71ce44cbcafb1cde2bfa4bdcbcf16322cdc7378b4c926f39dc0898d4512521ce447ccb1316a22c045aa90ab0b6a23e47874929822617046a292530f6a267465792bd1dea328c85a91170165170673b85db1716159c0c486590a7a170449b48f98e2a2d1a089d2531cee176c8b5845d091a11442de93971e5636444bd8a65003239448c483cd1d96373c494899711f21ee439c85231346266c5e788350cf20854364811316e5117632d873108b9494e3b493cea48f176c32d92452791143620a80b310921c54480850ca47f2b347218af69a8b20246a2520d81f60e5a8f3c7b517aa355a195c32b053a0b843cd50ab95ae11045aa502f969a2b745468ac49cef40bc2ed8f3521564acc79a93a90ec23cd43509025278639dc8d3c49714c144765ac8b4b0dae2d7a73bc4951ced44662818ba2970b1a8c5c280189d230784748502f8bb62edc3b086a11d6220cc1ab8d9125ae28827cdc35124193d2e04d83c49e33128c40148a18bb622826c8c5db1b2139261d18ccc9b231d9c2b391e70cae1a9c91f497ba5ba20cc2ed897b216a1a9c3b391e6933f1a5419a8d810432267a4bdc833275a25ec85a818717490d6600e801f06b23cc218fc2a9063e0c425b4c0f10c1d278631b85db229603ec1ff91a70c6e0ffc5b482d50f9926266c2870d12a736148b08710911718dc44548dba2c20b5243dc80d1c92236c7cd887b0032005452c80171e95251e67785b5205d236e4068cc311b639244068f030029236e46d880d0d521a9c4a987f90ab2294435386a912a220346a889910e2a024c78186930e7239240229159235635cc4c448db901a392446d8f031986005a46dc5db0f62392440688db019e3c0c94c48db9c92176c46d80930ac644746c848db8bb61ec42ac8e49101a44646a88f030032299465189e10042265c46d8a59007e251c98591170d2a46242da89190e721fec24683591ede42f42b08d852719246678c891891b73dcc0358f21003227844cb810f06660f3c11d83ad11b623f48c491d58112148c3d18d748113148c11d83cf021e02246c047578dca1d5a800c7652001471612a83f1238946769eb84eb27b1461e67682d4a0df46744e650358eca1c420c4c6570c9e06940c447578eae40d27a5c04512cd37d600c86a117b134e640b8bfe982734e400b4a7da0e24f6a184c30506121b7212cc2af0e5a1c2a054c3552419027609486a11826027409486e504b229f40544c13813a096409486e51826493c9294c138252) (ReplayFast.packedGroup 6 0x32a289ac6312269222e409888aa2df19d459e513fa59a01e2445c63119321f2c44586e907fa0fc489ac0ff17ca18c42ec91351a2f025c68b9158a26b32a4097860d003a198c28840ff8bb2183c07f80c117c944764d88db19b62421a5b4c6370bbe2da2878c7e70fd21cc463d5043a086333c5b050ad8e2e460a821c8eb16562d3c49790ad04322b1c2f78b2b20e2171c5a28cd90c6a410c55650ad925e2d3c59588eb215a0e8c5f650ad8f4617ba855c125020940f62f5863721e2349a809c51d0a422e027bfc4d90a553d565f5877b1a360b1413391b48d7f1ebc2f186bf071d3d3668c87229e7f3ae45ca4f0f8dd21f2277ac6a11d971ba48e24ea7881a3a9a761c29b05320ca41174eaf8f5a1ebc2794e8d9012125c267492781de249a73bcb410ce22cd2621c7b518863312737c5e30c5536de1148db69ca3161c3344e398d4e13ca718c7b516bd38be2e385c5165937de1298323053537b61a683909bbb203c4004dcfa2e647bc03c4db9a4662ce26d3c225049a0a626cfc5851ded234e1ec833b11a536461fc8f7a9b0303f41ff86372026059a6b6c5c7168934d623288130fcd348610c8ec7071a037c07391349a1b047c8eb4cfd880e0bba66cc40305de04a2651c349072242b407e82e100f132063d6928094ab081c3d68a550e1615ec3884c25806a2bf2138cb0504e22b6a5e6c57900f106e632d867515f906de0dc81b707552f2e023855091d72cac4758b4e974721ec5934b97893a1ff25c5c92519020ea24d3c5c5079a37744ce8cef18ba17c481b8f531f3219e433e8ba2816307849a24035806a02c46fb8128931f2e5c57c497b8dd2369a3fcd28d2611185e275853883130f2c60e40b18162185c0c48f550ff2203c4018d350bc200d42b38b8b0a2a44ec7774427884e2ca230bc0b10bc234d492980bf227e185c24b8cd912f600d431f93d492f744fc2f0803502463484728853b123f145489d8f7e8d832d446b68b468c2f494c05885e1017e138e24b8f34847b186c58140bf802a4f7a058c035031202c46dc87610d421fe405f80970ace339c9e1823d275e34d439b40bf831200d4058898f1b7102c60589163092602fa11ec5670d422f7c9e18f3f081a1b7205fc0b10ece1fe469a880f0c2e00d40c48d35016208f43b391630ff212cc40780bf0ace1ed44ce8caf1dfe138c2e28a610fa63094721916915aa1a4c5e644e3806a109e5908e8f164902fe8b184710b1600d43208b29169a17145798b5516b61ed44cd867d1722268c5e78e7b133a317467789a7134a2c1c19e8a4f14162a2c7cc89970eee2df448f84e31b7e0ec429386c1017d08f60c48d350162159c3b380970d42339c32493af277902c669a8189006a494c0588427092633644018739047a185e59b8b331d1e2cba11ec7b5133a33bc65789a31cf62f3c77f861712f626944a7899b106a317410a8cc714c219e49648db31d26391c72187d70fa6110c88b85731742019442281b516fa241411e8ad50a1632540848e66847b1a548c5823d10b1185e4f78a6f14662ca457c916f16422c9474981b523163f3c20a8715199a346c059903d236902c601a818924a6263c0588497277e33f2058c035031234d44c78cd90f6a26746578eff01622cdc57d8c25165d02c64c780351a6a494c0c48cd90f6a26746578eff134a253c4cd8b9113462f3c62e861712f6331c33c8a6117964efc6d987d71d2606d472387d3088615cc5d08b7d184a2d24575852d1be20cf49018241042a02c41d84c258d2a3a3c9ce4bcb831234d43da899d18ba32bc77f85c514c219e466389a3179e39ec67789a7134a25ec3208a8b16b62bcc5a6867d1f32265c3bb8b7d123e138c6df85271e6602fe19e8f2f017e1c649dc8bea932f1cfc4cb4a61960e2bfc7478b028c2f494c01a89ef14de2c7457c8ae522de2c8c590833d036a1a543da899d134624945e78a610c2e1b1a530c5d10b9e19e45c14a0d867a38ba4c7d2531e6a1d8435091a68b7b080412f44279e6a1d8435084a514c1088e11d827c8313494c01a85bd044606243b3856717c6493c92886570a2a05fc0c38079141a263a111cd0d1fce088c2508427179528363538bbc8b7b123450693970b7a494c8b188030032005c3a8802119463a3c6124d0d8ece36043fc4427830a393c213808f0e0634326c0c56717c6493c928937b0fba0abc3864d4583f2098a626cae7079a2b425b9caef079a2b6251cc6a513992836404910a932f09048c5497b807a00e46df8a3692533a1c42e48f98a0a335a43dcb170a0a2d2a419c5191ad1186e57c8aff1ad22bda271c67d0d2a171430d81110d8e2e0c27f84e28e031da478c45c18bd21a843858f750fba4d82237c0391d850b8e35086e9200106a626684d3174e45cc17181a908dd16ae8b88b248a1b297c8198a5a864b0c94998445d986e2d3222bcb4d1a0a2d521c0ce31198909461288380883b4b7c71c8a9483233524265418384c60a5201ac87b006a490422e81b510f600d458b8b590b6a39dc5a98457160a2a1c5258a0716961a540c190250cb60aec5af8715074a44743e98c170a0626b44db87390e7a1cfc618894f11722df457888b517421a4419e82bf088a064420e41839cee21ec01a8b5316961a5422e8097162e2d642da8457160a176c6f9864f1ca24acc59a80cd0a462b6c19b81830e72)) (q (ReplayFast.packedGroup 6 0x14419490bd04a61b540218eaf0aca00545ec84e310312f6626a81cb035127f65b08b410d0a2cd24a9c19f070a0d2c07e8a1101f603d435083f517b2328c4a989fc99c31bdc36d4ca38b0a27f603c805119c1254e35090010f5e01dc2bd8f6109e61b640288298833f1a840cf8ca32002254c7e389fc99471ebc2ef85dd25c608945ec49fd87ea3e5c94187370e9e3d824a9c19f07ea3e5c3508a1100ce1cbc63d8d11072e4edc65187af069a13144fe861109ca254c3708763050231840ef8a218366073c265419f87ea3e5c7f3819f144243fc50880670e5e31ec79c83970366328c14684cb039e129a510cfe70dce0fd47cb86a122761cdc51085850ec6184400a8a450f5e17749718225011d3f9e37383f51f2e1a8404c876504a63f9c89d87370b0a18442ee85d921c93f9e7cb86a10e5e31ec68887af0dc607d4308419f8dce1ba47f383f5002a1d8c5108a1100ce27a4688819f276e389c1a684c50aca3dba510c6e707ea3e5c350913b0e6e3d842c292e30c2208942ef85dd14413f9e1fa8f9703be07845088dcf227616145e14fdb9fb62d843da87290e26267465787d316c53f6e7ed86e70e9e44ca7edc81516c63edc3898e6916c13f4e47592149f6f1b9c1978fad8aea1d3c350879b1fa61b6a2bac74f0d421cac3cd85750e113dce12a86e712191f3e20286350f9d304e3758637224e0144609829a89e31c4c38a8ee516c5016e40b8c7315ea2d5c30a8817155a13c45958d27004630643e58b1b158e2b7c07f83c7169e012411d84f50432016a278caf5067a2d5c2f584f11ebf2d142e38b1b26322d3a1bdc6e506f51d6e3ad875900293c863428b429dd32b245578f8b04763baa6a7cd4f0ace178432781a50ec61a8467389ab2366284489d490d8d4224326cfc2d1066113a6274801f00ee367a745cafb067a2b9a6fac3e51fc935868398c8c98cb07e412f4c2f8426001c148837303363eda5ddd0250c9d299601c803b04de289a52cc6e9010127c609489d3a3a22ba2252c4a50029265663d85ff21e9264e1fc8c6e9323161430547f987ce0e4216bc81305ad19ae305860d0b0a19aa16bc45b0fd21fe416b865b01391fe622d87e90692006c72f8073035e275216bc45b0fce1fa42c3834913a60b5c63d80790ff206bc0fd89d492df0d2422d909d1e4d254607e8a10928b20141fc8d3508ca2eec4a28805185d25163fe8497092a276426a82dd0661250e4068f03198623f67d6803e88d711ac3f343a786ee0dcc0cd82cf096904461e8823b13b901163a285950d9100663d387a31bd61fcc136401793362e4411d83d113462f3c36287a5075a0ea40e0869b0d923a5441a8c0b074e043c0888529103640b47ed40158032005c00a80451326470a3abc41f1df60b0415140bf8b8e3192022c03f1fce1ed48c480350a82267462e8019002e005402289950b8e17bc282930a808b00d42a086712356176405f403f807e46ac955803f235600d4774403f802e005400c9277008a18d447e8943128a00fc374896f0eae41ba01fc045128a1efc47e8f73002e005400c803f231218d47909277132a299409485410b8e25442828d530bde1c4c88b8935132223443f3843b08ca09a485a49459286005c00c801524ee2514094854118da19d48e14945802a005c6fa4943808a23f431a8015002e006493b840307f225ba47ec017003200541f689f10eaf1ebc05f40458032005400b80451ac218b21bdc4050f9100fe01f80350a820dec33891aa86f700fc3ab8a650032005c00a89510d2a462493c8f73006a150493b89950b8e14146c38ec706f60cf410690b51ca6251201fca590032005c00a803f190a3d7c40b92791ee6475485a83f9230646244a888fd235637e493b93871d1641ba47eca650d2a08ec8e18019002e00542918cc512d223f4342894302523ee479080890f4e35d2642c6eb190947568e19281251a02742a091d50d0a46aa8ead189002e006400a91c3251a2654940809d0a82171c7af835b007e35844a880331e42101431a81049b9b08ec1e48335021e47546e6826ea51b005400b801924ee4cba940c35b254149e64b28d6114b20fb41e18493138e2ff495052778c62176463e52538e26355a4c9c67b0cea46ac4a185e1132549468dc92d4a49f183c6a2c5831db5304e6a2829c823f048c08f8c13008148fe4bd923f248f19d45a7524181c617ca91fcdf9248248fc33a8aaca48319d458d523f8b8e14142da85ef126232f48018675158d48ce282881ca42f17645db51c78696476c3134d819026360286fc6e9068e46a48e391c4a1bb2c7c85dc505168642ec5bd499f81aa03ec2f98b2a86df0fd41b74891902e18dc2028c731122008c59c8b1b16ae2b1c291899f169d1b2e6f986ca9e9b00d45748b3f0ea2437a05aca77006a2a3a004ccaf18ba171c3eb87d30bde0b3c0cd8573108a20b40328865120a25d490b800901d20d947a689248013002405a90dca42f31742e385ef0ae6141439151d78cf619c457a803515d1474633a8af49b03176431b8d8113c247848a585830cd91f6686d87d8a037406c5b151b582d61c22060c9cd018241ba8d3c7ab0bce17a45ec824f1fad41c643b814a9e2b41c401a8e2f9e2a38bc58e4cdb99b62cb23f7cb190a0a2d32080c101035e1fba78ace2f1e29460e3728c1ea2e319d45744d179a2e) (ReplayFast.packedGroup 6 0x3bdc273808e9fcf133c26a830106613bf63748f9e9a070d5c047459d8a721674681411d84aa1b9c77e917703a232748db919f0d4a1b7c095811d0b3a0144195822f05313f5e1f791dc9f8f007c3528fd69f2f205c8934f6188061f327afc7530eaa00522c6c73d0b1a1de2122c6950d3209127aec81f09fa2e827aac349086d1ea619e87a91f013b5e3d58ed58e16168c38749038ec6240a2bdc7ab0bc6178438587110af615aa746c5a10e2139de1a48e53089e0fe42d683910862129c21b84870912005406181a12682062c3188d4f1bcd39be2f285e3011d398e1f489c69bdb160c3074173893205ca5b3cb671022198c8284dc38c6e44ba4a5d1c10e323d52179c94b129224bc657904705e61f5a056c7f10cea02b41414d31962a2c645888e171625338659f8ca3a1ba2cea63acb1517822d22333c09d0cce0a1420184551dca204c389858722fe32e4334848d035613541978c7519462d1459f873b161e34c41414ccfa00a2c3a651c09d0cce0b5c142881319723b942c3845522fe12342438c750cea2bd456f83351ebd31d659e867516ad2f665d38813240d2f5622a93e31dca204c3f1872f22fd2f265d3843294430cd498d49cb8d02272a4fecdf31792023a4ead0eb1655254673181e4924f0adc8bc48f38e8e11e43fa485d8d363fba2f4c1c9036514ce170822a818f1ebc06344eda6da2d72191d1db0a6e0054227848b0302389a143c6a10af605ac6704283969e19d459d42819e8e27ea0efc7a319ad010e1fa828101de010c047834b2285056e59d80ad967e4374587404380860a0427680ad070a2eda056c04309d613b429a809307ea02b43b086d10db20a54194913b0c9e3e12056c3f500860a0435080ad0dba0e3c2758533003e1a8404983f506921c444d58f6f0b0a2f64191815a815b010c275801f04a602b41a48f6e80870a04077809119da1a841fa81df0ec60a0c371824f00861594757838e83bf024c35083f50bd21b6c37186e904a60a1c0ef801503c2125c40c84d48bd30a040488ced0dee1d843b280150d420fd42f4838f0f5e3abc94b45e981de1a841128385011e1ec476685e31f09129e245843085031a841fa83970502078425382830b831d8c271c7650029129e14081e107ea024c96c8dcf0af60e5c1068f9722764edc0488713094e02643b185330a6e3d84047921313aa39dc73484e2894f4edc1fa80150b820c8c17184cd1e6a2062140c3f501264b646e7857b072e3e5c89d809119da1a842538323051a0a0414586dd0dc24ed40af81670ec2005497b86231f09129e1fa8ded094d0a0e36d82830dc517063508585206a0052253c3f509964edc25383908b0b3b5c183855d89160052271cb5f16322d3459487b517aa413a253c08f0d420d249838eaf1dae476c38887611f0903ce4758c9081270fd4232809301e61cbc508873103c603dc8bd8397276e3ce41a4834d011e157440487dd0366138c26590cf039e129c0c685692069138e191828d0516138c0e6815e8abb13542678323051a0a2c8a284e283bf094c1438e91002903ce3d686a30d4a249c688409387ea03cc049412f839649fc2ae4093825e024c23283f503be0e5c1c893b7069222c4047858723d2373c0d584d506460a342718e8d1f09077e0498091234211b2097c12f04aa46a48d891bd12a604ac8cf87630dc504be0cf809103be161431f812e8b0b024c232809107ea11b42c391a1072e0e449db8dcf0f5a476c0d586e1050213520efc3f501e70d3468880f3142105e655683d315e9024e0cf809107ea05e431f81df012604bc00d801d069a179468887b10d9a4b02097c46507ea04bc2c2838f044a023c8ed8e6e8b0b1ebc1a59262825f11941fa812f03a20724265828d071e1ebc8e3409388ca0d1c8d492ef12a604ac1128093233e178c3d841df90123e143ee846507ea482411281df052717a42f3808e83bf1f7432785690dfe1bdc2e088f2834f2bbc1e98aa682f305e43ee846507ea1a8450881df01e6069c1c787b1044a178c47941a794221f740ef81a701e603543509001102a20240cf846501220fd438987af06960d241a388f323b6138c36d87390dee13cc27a8ed509960c4c1498985138216143bd936c8b0b1dec5ae4293925e333c2fc8b2683bf1a848008a1108ca0fd41cb8391276e0d241a688f323b6138c37081df050228820bcc7dd101211941fa86a1142240041498391276e0d241a688f309c6077c0d981791f090a4e40487dd07ea0a4c3d7838523f63e12271c6a1002a467488242938d42202423283f5071e1ec4112885d1f09067e374820a8123067c262872f0121082e4098c748123067c26285850b0e27f41fa871309c610ec048824f044a1a94083820b0df203743d885db0bb2014414984c10956370c4a849fd81ea177c3084953a37e46c24a8c9fd0f6a267465787d516862cdc3428b6289c7067c1fa8391071e03d4112809189c6023e047809089c7067c2ee86a30f6113161fa8f7b22e644fa0cfc953098a138c4a8819e89c7161428886e71eba28f40cf86d301f6014485e44c58dd20d341a587af0f5a138c03b857b0b0e184407d838500a213145ec8eaf252e0246049809100292f661fa86d50da20a4c1918f60898b0d341a587af0f5a131427991db0199138e8b986e90dce0d341a583f5033e03f407d8a1100f2))) (q (q (ReplayFast.packedGroup 6 0x3f1c761422fa74a08bc03b859e973f1ba41f88b9e98c7475c5734bf58c6e33f25f0c5e10c6a2f76091862897af1ba41f88f9b00a22e7e8528d3b05b208ba5b5c7ad048f0d2c1234b6787e20bba585c6a30d4a023a4abc5bf012e36ba499c3fd16d5209629a8f2c9023101c78747a9806617642f085c324f642bc056861f965613c65ae8b6310222c6a193c0331cde1ebc1f9832719ba014a193c6350bb217941f990aa83cf100c30f4033928617640198b2b1cde1784193900b168a2ab48798c5d12922c6c5ae85b50d2220940f387a916ad079e0ed8b2b21e624c465e8e7b126a2c6c5ae85b5151e294c50781e70ef20b245a788eb09e23f3c6b490ad0aa22c2428e881b02763ef47f64825928600cc55685e10bb22cac2e1832720162d148798c5d12922c6c5ae85b50d22076c33b8673151e294c50787a916ae1cfc4288b4f215a354a3d4c5d9128600cc59585c30bc20c9c58d8b5d0f52406c408cb7b169d1ea64a185d90b86204c65c93da806717842ec90eb0bc2250c193900b0cea2a842f08b0f167e16d453b8a3b13ee17642e18d5f125624c462e8bef1cf6252434886810cfe076c0198abb0806187c1418b3d222e1cec4e790ad200e1e02019c0331675187e7378be10c3e0bba3c5c67515bd02fe5958b45155a02fc57a462192ca0452193c3270c4225944a185d90b861e2c1f689c71ba6045457c8a9915ee2acc0198afe8f1717844b285d917ea250c2e1867527b50c9e4b288170bc217644a185c318460c9c9ed47698f5e1eac7654623a74e2ab2269c825069b1d9c3b48014863748ec29b8da0817f0cd405f42db99860052123c347069a476c8954157937e244c2da8c2b1ff504064088d51048e20440ab8957163e04047b28f8e8203055c8be8af9219e2c8416d86eb26662b3c3728b23156e2c2c53789ef02021dc454e8e4b07aa012419b86951f522254454896312aa231c13f93830d6e3f8c6b5831b0a062e7a123c24702ae255c93d8bad1f21091e26982db0dca2044123815722362c8a269c2471022446c269455988ee1ea2269c24705ae055c08082db0dd62c8455b8ae5153a2be474f8695079e1ea42ac917e848f055c08082db0dca1bac12384d316ce2c2c55b8b2315ca2a7456793331d3e1a541ea8049066a2f72269c15705b61b942698bad1645134e6dd824702ae040416d86eb0d2a2eb45858ab7153a2b3c9998e9f07aa01245ee424782ae0b6c37286eb15aa2af45888b4716422bac55191351b9a2cba0abc24712ae055c93d8f8482af0b6c08090cf048e1bac2f593db02ae255c193c67517e9055e40882db07da0c9c3f28c230bd6255c37286eb02ae3d9404a8fdd17b615fc4998fa1025a188c00a89d90b4e1e2c269493385b620441f6832709223d7c76c43278e661e445d488c909a9055e4ab85eb18c60fb44088c2305b618ec5eb832702ae24cc76c87330f222ea426a493390220fb487a82db0dd61f8c26784d317521e445ed8208864f2f5c1f685eb12ae0b6c37286eb102224cc3f28fdd1db215fc7d08327249924ce4088c230bd618ec5d781e305b61e441f685eb0dd6014c40889331da2135276cc5eb12ae20443f387e51fba12ac76c4bd79022308c16d85eb0c761b941f686eb17ae1d4c0904bd7861e0c3487a81570785048600a812109223e82123d1f5048e2f5c00a42479022091a080c957233a38bc93d8f690b8e040416d8957233a156437286eb10222fd416b91449ed30b6c4ab919d23421bac4088f6926660fe423290dd0fcd3da68ce82db0dd61b944ab91b302023a7c57289ef2356467c717881118e63da41e7804904f622a47ff87291a6a44ba080c957233a20447178f651ed20b6c375919f23561b948d085591ada0fb488f8101225e46dc8754fff92ae467453782db0dd6467c8d0821907aa1b948d991ab0f4e1e8c3b887d119de17c46ff86b706e60ddc28182cf01c23ffa8dbc7a7202146ce59e85c7164546ae58785c71615468659d85c71641467e55d85c7156d3da654e85c71541318e03b80730cd23da2080cf39068e43740808c62995332a4307519d902235428c4cb390b9a2d128bfd2b9165545f63948ee492af0b6c372881112ae04a28bccac915622b9454b803315c52fd689d8ae8848f1d441234b6790222d9c5fa5145968a2cec5878abb15422bf458f8ae910422cf289dcb3b161e2aec5698aa1267e2c7a897cad30b8e2b3a16dc72905b5449e10c80be9c97156472540d381a6023a88bcb3d161e354c58f412796120cdc56f4041824e01023d0c7a1165535b66b68b2aa20b2cc43428b3c8977424459d42db90221f943f381b1097601e416d859e897720443e484bb261d2db63748b6c97e320345f846f18692116c82e8437018606844b74095812a1bc2668c347077e33440e489509e330f1c7c58aaf07b22a4c78c8035158e441408a8ab3069e3f948694f19955e441488b812523ca45f455981150fee3e841868f18a22f2aec3388ab8a20b124c2438ac701022aca87ac32723fd439644a895512562fb47f7c36d0be93e4e1a58fee9ca30fec9b44de38fd239443f34ad195a23e4c33d803515bd0e2e6f18dea82030e2c08050dd88ca2ebc39a879127423ca2867c7291a693f763f28fdd0fcd42d61a5834d011d427607b83e5072141be39c8f74a0a34d041c8502d9cde39d27f7c349069a) (ReplayFast.packedGroup 6 0x18428eac3e7068e0ef45fe81d11d0547461f3834704b647428d0c3e70c622bec1a386050722498416f902523410e7e53883e71a1e0e7c8ea85ff0c1e3e6e1a38f9b0f621a8c04745ff868e17fc3678eed0721475668783e7068e431c305818b0d9e47461de8bfd238f074409851c39e8a023a8bed17d160d46de85a8e5aa36742d43d851ab977e1e946f551a782562f9279fd0f11e7e22c2538c94314e1468e01a91a18ce22bf28cfc4f501fd29c69528a71233e18c492c91a09af708346bd51a194e225945598b0115c208ec8cf86310bb229c457f91a1021218ac28c8cc512c634347118acaa34329c4580919f15c208ec57b82650c62205c6398c190f962a646dd925f078e012464b4a71960229c45838fd9233f04a457e8943233b19d4584517f902e1f2a8becead15f944d63388afaa25f084c8558e2aa23f03d43d8511b8cb648c2612ca1126dd255e33f8673184a2c2229fc5b51b361e0c71f82ed10a101d69c4853f00ea15844ab51178e32085c82748e7865e203c2498cc9222e239c0e491a2a22f124c1f484cca1eb038c6ec50efa6fe4c8a86ecd830fa5433e1528882a19719ec7f98afa801331740049046a15f0cec06f8376a1571e8c3d3901e9ebb2d9435a86b304263d72852c6a30d4a4b92850c0b311db23b49af46cf8d9e096c84ec18b0f61425e2da8b5a9d674df4759494b80c6252a2c6c6950b191b2e01a86caa0cb00d4939500b806a4d22714c0351c512eee2ed8bbaa00f42d498a4e3b8bc6189a6fac5e1234d33761a88cdc9b63176c6d84933869624ca5ecc34721392e165ec93e28bcf179c5c245438bb6150a323ce3b05a105ce1a781728bbf0d1c6fa43538ec2375a0c6c6470525062e2ee818c81eb0d440c5408f81ea023a0bdc17b011d06060c0808e825704ac04740ed81da023a078c0f1011d03be077808e830f061c04740cf819e023a062c0c5011d032e065808e831b177c04740c38186023a0c5c353011d02be057808e803b00740c54103803a063200dc01b02053ffe00d818a8263006c0984ffb9eca079e86f81e717ad3fd6562919b16313fb62e3850119213f8e83b89a29e5b0fd47964f219e422d1267bccf715593f764a1901a9f431a145994f919f0e2d127c7cad301022bf27b4c5c30b8e3aa457e40ad815a2a9a790cb3f167a3f7c5874f03968638363388b36892f169438842db8ffa3c0c24b82da948b2914798808e9a073c8459b430189aa0c042674d0196c639b46804cf19ef2387234fc69f1e1a023a671c40305dd2e363da899d133619fc6578c4920b6272a0bec17d011d0b461aa8d0280430b4456c8021066611941c7820d16b21e943f6871319e22d22496c0fd21b1008619982d115b211941c7820d1a221f445ac87a5148e280c5c68b03067a0d141a18aef125a198c63d80f5246a0aec0108b4909ae208c6788dc512e2338a496cb2506660b4456c8d1101aa24b45ac4b8d81aa2d644b78b25125b24b46fe496f835e31ec32d80f505a625ba168c333066e0cd45818aef08aa121c4d08a251c1a20245ae8f69171a0b442658d491fca486a5c6cb8d1da13da619b8b03066a2bbc706880916ba11543f6872f0f0a3b42706c48708aa285470687e69db3119445887e7035e2842706c587099e13340d582dd00f1377e3d683c1040a4492669c0f71e710c06180919882c718543388b3f006a486a056c0ad06ae334c31a8b330252058a669ccd316ba02b41ab8ed89b6303e432e860c904f014c4138d819b0237e263ec0fb250d0d5e31b806b16ba3f646e1835700ea03e4706865d1da12da631b87cc94a336146ef42d585aa28f4502435786ae31f459f85db0f62294446d8b6898fb01ac33a8b5c86af02b431b806b24361ebc3d6835718fa182c6c28db11bbf28f450287089b63425c3134c7d8cda15e42c38709268e189a1abc0ad00d63da490d839916b62d445a4869500621ebc3d686371d620d5c63e8ddf0ad2409495687130fa626cc8778de11b613da60358b5d15de3da490c86371fe13da62ec92189a1b0cd434a83c91fe9334e2028e9a82cf491430540ad815a059c90d478998ce40a2188c335043241920b3c0ad166600d40b1c671167d041624684ce815b02b472b880d015b18d43c48c5918ae014c6c088130c6a1e2462b805316ba04147b28aef02c6059c23b80ad013a2c0a0b1c63518ae432c7be83ff18b218ac0b181650a6e1b5429a86d101de4a441884167962a2c943c4863518ae432c5a4850516b6014c08286bf18b20ffc5ae812319a631d42fc8b3f01aa059c2618f29072e0e4416992512521334e091892b125e31244d987f50fa602b439c87130c4e339c95f86d51a191e2677e840516ba334c97c40a98f1202a48ed915899a718d408287cd0d7e2c2e2f292a88f53334c1b946bf96161b3493745e58a6a189a082c4051cde17943d787ab020a048c31291b90dc607e410087a90d7e0e4c0d68a28820b176431a8efd00a61f2c3e685e50f5e04140b1816501ee3da431685370da20c4626184b903c2132498480150b5a0c427b4c5e509861afa7b2c3f3024a42843d78c9b1cdd3d868de84910dc20ee48d24f2d88c6132a76cc1291da319d459f4be182522f846a782e300293b2e8798b248f331bac2018023102e0cbc60980990f313a7e3188f609c131eb47048b0a9c9734ec25b91b09b9b)) (q (ReplayFast.packedGroup 6 0x46fc67b8adea37f0fb41ea80e5029217e4084892f138e26cc72180d099ef0fb448a8b2b163641cc5a28d6d19ee17bc40b8fc312622d3c5ab8289178a46fa839d1870251343e62e8caf0bf2035407291db15bd24568ac89150c62343c1f692590dde3282687c9151a1e13942ec90729a1f24542ec8d0f0a6a41ce07a8bb69a1f245468792190ddd24568ac9213158e2d3c5568af5079e2c6c024851920e6431c3318b63122a2d7490cc6311c4603fa48ac5b5122a24ea839c5190bb218c458d8aad09ea160c2a68edb1236035443b9072a42745645638aad15ea0f3c2ec86311636012428c921316ba16d42a7891112362fbc43b8e330a6a144430780d520e741cc0a452138a322b1c5a78af50bb218c47118adf1caa2d5c7198d0d12c5476e8ed87d6a41303c4306520795ea2ce490387a301131e9c044520796722bd40878523047635d449e89410f4a23748fd4a458692291415b8a29124d15ae385870f0b4615aa4f4c4310936126400a41cb90260fe423284cd09aa072c4f481e496d30fcc5b451ff811e0e428fdcb3927a22bd28fcc7ad0d4a1a8c0478a38a3eb0b447204fab8bb218c476d8fab0c1d334635186a5011d0c5e18b871d1b310c061a38cd1060212444a851e993fa19643c251dd9cda2d524fec5db1e1a27f2134c44104d1402606a91da99ef27542e385ef126232f467b8675158e40245ae51b78d4246da8c3c6a11cb642d412385690a6a461c75751db88761fe28ebc4ff0d6d0c062328301071d47463bc8783058a0bb47a851c58b6a26d473d87790f060b141768319117e19f429f4e419c8202728dfc20d186d468e3508f4514891fe61a387f8a3431c6435a5189822a027406846cd8d9a14d48d9517d96c62d3c5ab88eb2625446635092a8835b06b421a45578e7e155a0dfc1bf152a0f3c56450f99542039458f407180e20342476c8ed1c85432e59c8b572152316c118826103f20424729893d006246227d5c58322cd0bde36382f70d853e6e1f290f69a1f18c43e68d0f07e603fa711c6311c453da61208f809c2b0e8449248fda3ea385447e4ef1830e034a017c6e7005e0cbc36f86a31de13c3e6d0812b07721a8c37146df8dce095436f4eb5898a4a0c0d7866e96e3189c3d58b711cdd047e29a8537023d12ae8b984ab2699392e40b8fc29c43123c24880149b1f0d1c9b94d83a37e177a230c817068e118419689511b1d35fe6bf81cd1ffd35fe06481cd0039351609586288d772114856821b0d7533063a28cc0996332741de4c6d8a0a1e8c6e28d5d0432086c109900d107a21142b885f90aa203940254c15959603445828ae11b764bb25b6c7b519622eaa538c3cd066a44423e4c7451871186e2248c9e86c71b9c1978de90f3507de34a8cef195e249466683630fa9079e15281f681a329c43e48ae116da3d940f380d082af437c5eb40d182ae2be457b8aff0d3e2c0c8fc8b090f9229c4570861b156631b43508f6901a230525b6d1f92549186e34f8b0302ae2be430d8b09006a2bf457f8fab15ee2f0449789b312763ad4583461b95fe1a4c3e48ae10d3e2c0c0ab8af914e2351455986e9238a03d45b68af70a3214d4282861b15f6317c6d94d458f462bdc636c69f16061f24570815715f229c428285b50bde24c465e90030cf62a647b28afa8f931f240ab8af915ee2bfc282869f16061e8c2e383a522f930567568b068f93055c57c8af715fe14142f78a710f921a7c581815715f224c449789b3197a2bdc57f85050dd22acc2da90031532250c58490dd0cf62c1c93d8afa8f932bfc3e48a990d3e055c57c8af7182a2b2c072933f1d4a2acc4978403136645d486e8b06982b1a7c581815715f2082c1588b06976307545dc47c9880a31b45d892a48d3f1a7c53886e5080a305234fca9915ee1f244d9815715f229c43728c1f1596039440b8101160e1f4c389869f12622f1457f874f22662acc1ea82208d3f055c34f8af88f93055c57c8a710dca307c56580e5125e1a7e7528afe8c031a8434f439f8dca24320abcfd9073e180454c8a7102ae2c0c372881712ca1f2469c8c9915ee2acc92f83c715c236ec02492891393325c4bdc2311219055e538815708060bbc65d86312549055e57f839f1566497c0ab8dbb0c022a641cf8acb07aa2c1c38a89e714ce28ac3e987a91366111c22483a310a61aec35a837701ae3464422850315ed055e3008a99073e2b2c55983d50ee229c40ab880d046d1806300806b21962c22300caf714e22fd4559839f15962b841e48dbb13ce299c515806b1f722c2440b881316062c1c57f925f1b0616d460b90dd0f521d043a189b3088e11241d18de52052444488c439f94e20e7c3008bf5104d21c639c8c0c8c030fe454c860114e23c3c559839f0f9618c457d918323462b841e78d5102ad180653886011566315c3188afb1afe32ec5384601953220341cf8ae1079e29c48c1881302af2c2457b8049160616d453886bd14ce28ac5838d8321ba305c4d98caf0e8621c40e1867b0fe6055a1cfca71073e25ec3008f9a92f729c41f385ff00a20e7c1a3839124c2351431891d113921ba4725897a9a8b0f9c930834707220b7c62b822b003e47446a285108bff0f9c1a38bf50c6e3f0487c8053098638821cfc3e714e20e7c31b8fc101f6343c30985ff0c1d0e7e538839f0c6246848e8818b1f36) (ReplayFast.packedGroup 6 0x2d3c3c2865b16c61c5481282bb00b609945298641016a0a5c5ab869505be2ce458d85b512321cfc39e867d10a222fc18c85e79376366216fc5e70f0a0a5c3188de6852f00d402d86a10f0a176c3d886e91d3e2ab432d8b63204a179c57a840306520144347829d052e2b7c10682e105be0f2c009906516111e1601a86e116ba2d3c5958ead16c60ac458d46e1806a24b22f3c03500b63e5c01a805b0bce1ba409486590f0a00c236bcf31011d179e01a805b0bce409432c86d704520d1c97e45e7806a016c094809d19b21a8480082550ed2447c37093430a6a179c93e8fd70c751b5e01a805b16ba0fc45a785db0cb640945b48f0d16c601445cf832916ae0a7434a820d0dad267e0c38436925b259402d4779802200522b7caf507a22b1a27ec00f071e0e541e380d519f21ee21b2c3651bf90a860c28bc684cf10fc17841bb96ba2a440dd82a116c22d743da89a31cf61de453e82ed00be267467786b5041a26944a78c5d151e283c529869103b6075c71f8aad010e2df44618319151a084456f846507ee0e5c07d899f20fe2caa0ddcb5d16c21ed44ce8cef0d6a083435989a5129e266c5c889a31cf62a3c5078a53125a018c2b684fd0ade3f3c3488a7d1c7e06ec1768a891cd6021c4618319151a08441ed826715be208c9178af50682042c1d6492d96c22d743da899d19de1ad44d18e7b151e283c496821905424742496cb5d16c21ed44ce8cef0d6a1acc5488adf13b624b427c8b1a925b08342328bd515ea17ac3da899b1722268c73d8a8f141e294c49683c707ea0fdc5638aad042e164c4248341021624041d6850904ce16d453e492d841a11945ea8af50bd62a3c5078a53072e035407d892d155a212448085090b6a47442c9810b19d52f561a3922c925b119410682bb042e31ec56383f5125a0e5a4edcb610f6a267467789db0d652a465b08b6316ba3a3c5a745ed89124b842b085ec94fb1ed461f878293db1a641a1c34311290a5612a8294922b317497d881c896b08641eb84b523420b1c68c804c919f4c5c98083be914306640cd814c912303c430747f993da2c223f5c01f0d5215aa25dcdb9097644143428e1716851e861418ed10cea406c70b8b3c8d3f36ec98844ab8fd62c72230ce6f0f610dee14987b086af121c5ea4131826224ea0b3c2d10f6104c672489b2812b16bc060405b958e2c6c02d8357155a059c56f83f9169e1a3c5ab8695240e02544888bef1b2a08c45fe90a923aa12440989006812b059c56f8ac71636016c1ab8aad0d1e2d5c903834707f21e846c88b4f0d2a2ce429180491e9e153c2a68b5d0b5213d440b837b1a7202548658e210922211c3a984ab08c21fe403c86050ab61622347d18309e2147e8c186a116362d742da8b4f16723f645b187151f06176c3d890b50ad24c1c32c8c170e7228620b3c35700b60d6c53e8ac706ae2ab41ea8b1b0092016c59c8a8f141e2d3c10c8fd916c622443b8816712ba22bc467827f04f60bec11881c31bfe0e7c5ab41c385d21c7c3908fc482cf2c6c02d8b39158e0d5c5568b4f04323f6444890cd16c6059c1ea835b009233a4613854f0a9a13d40e1871317ee3e143478013029a052c450869f01aa042481e82af0c8e2bd45ce8f0d1de1070e02d8f8516362b1c1ab8aad0092016c59c8b4f184e362c28f8ce91fb2224486683d506b62a3c50785db122a2d5c6ff9207252a25547868ea917de1a9c66281c3015e2a4248acac704320d5c55683d506b62c6c024805b0d421b943d8890d066608c413d88a7172247ec1a7929491232d8c1ea8049151e283c5298b5d0b6a28b47c180d1062e309c7a785510a9e2d5c27a85190d4226c48fa43178e2a08641ea895d136e262c4678fa70d6a40a418b8bab0f4a1a64281884906ee035c4114167958e2c6c02d8357155a2d3c1ea835b16720dec5ae85b50e2a28b47c180d102ce4874437c6ef1c1d059e35081671c8240941688c170e72421a1bdce5524b2481c5ab435786f60d5c31b840522fd0d5e1ab837b104e18dc02d8b391fb22d8c94a840b1cca1a847c18e4105a215a40b3865914321d8c3b292ba82cf176c0b3478f8d964ab4812437b80b60dea1abc05b06ae0dee278881706f513c678a8b2b167213c47568f8286f72ce41bd878e8f432ce43c7c1291f051afe08a80d086af016c59c83570d423e0c2ed89e11d524a521abcfc1102e1bbc5b4405b80b618d43c78b2b0bb23fc402d835724f62d8a1abc05300b61e3c5958d8115be2b1c57a83c90bb218d41ab8dc311221afc5ae8b4f145a0344954853522b10d5e029805b0f1e2cac6c08adf158e2bd41e485d9022a487444883568f1f2b1c5a785eb0f422d8c58d805b10de2d5c0948695168a35b48908bc115be24bc1ff89b30fae10ec3c7486f958e17ac3d088eb169e2d8c58d805b151e283c5298f6515ea21bc5a28d6d178213c4497918313662b7c88790c507923482437c09d230e034456f8e43208626ca3d0d27b00b72c6c5638aad122a2cac02d81011d5a2d745a285b5169e23ac5e08c5f2005016e48a805b06b621bc57a83350f41187e68780d080b721bc48a8b2b15be41cc6b6861f07f22c6c40b8fc3169e2d5c02d86950d3e113c3c7461f922a2b7c8398d6d0c3d21be48a88eb10dd343e2208c1c99ef4cdc808486f922a2d8c5958ac716362ab40248d0f10de)))) (q (q (q (ReplayFast.packedGroup 6 0x52e350826502960f1c1ed83d107ae295c5318a5f19a60d1c79c8465142243643d880fb071e06342d686690af21c3a0a5c1d10f6d01d60a58075150d052e1c1814b078e1a8413283db07a20f5c52b8a6314be119479c8f7d068e0e3c5088ee70b5a0c3427886d11ee901d61c1814b078e1a84372839314be0b5c2868a63068e1ec42368ecd0a86176c0c68ecf0a2601d450887df17b111b62328fd91a6a204c79c8de3035e11b2286c265079e295c7be8a111a690e4e1c1814b07920f545318a571eca3ab4539867114ed0e0e02b805900f601f403f80551482028c54581f3150e1b945418a6b0e2a179a0f9c7b503a326944a78e46829717b45438a6b0dca2a0c02b805900f601f403f8055148209940a5850d115e22ac61389852126141453783831fb22a2a0a5c5ed150e29ac3728a8300ae016403d807d00fe015452080a3013e02940a5823104fa22bc4558c27130a424c2828a6f1fb24204545414b8bda2a1c53586e515061a8404f80a5029622bc4558c27130a153c28c851e829b1ce482f414b8bda2a1c53586e51506015c02c807b00fa01fc02a8a4104ca34b4106814b14c607440f9820d029a0e520f9ca6b0dca2a0c3d790b503e6244c1d7898507062a2c1c988050f7e008c2f290be87271f9c79f8713246629ba1c1c0a3014a42020f9c34914ce29ac350809f014a424c2a786b10a321b8c4b380230e723bca0e8ca6b0dca2a0c350809f014a07443d790b5070607cc849854f09ea141428c89b114de1b8c27986110c1e1bdc38287bf172a2fa20f9c43b122632bc2328f1b1515074610686e515061dfc0a6ca6b041a052c35080a3013e028405280d503a2424c2a785050d62146453786e3104e1ce452b877d187a05320e8c0d5013e0284489891b18ba21dc0a68a5701f629bc28281f28297027c05080a5068e367485483e717fa07441c9810909e214642a7891b10ee052c52b81551dda308a2f6c7b71346302c3d982650146027c13e82310f76268c65e86f30d42027c052874f028a1b8a0f9c1f30be9147e4ac905e89e31a848dd430d8d421b4c12d825d01de00542b2870885ab416418c42c580462a42150c69524010a5e1a3913683070b941908182846b42d4262422f9d2a08d466285970a5504fe1fa8c0e80b704fc35386a9030e08bc02d8f09204a2e9c832422f8d4e1aa40c387ad0e0e15845d38436827f04fc2f6822f0ac2159c5d382a1002908be53a878e827f0b441aa85690f1d016e53a86ca8047016c0118ce3169e04fc7ec822f16723e0c4968b5d16c61c545ab8695045e2ce409f8023052e176c30584f50d6625746138e79163508be5ab813f125a2d74011805b1d3e17644458b63169e2c6c38a8695045e0a5c30582d505561ce44a3422f925a2d7402d813f16362d3c4458b630e2a09945298a8f168a04c49a98e3d0e7e1cf44c18d9902870b1418c88bf0cee214209fc13f125a2d74011805b169e2c6c82189b31276100c6378b62827f24b45ae802300b62b7c62b83fd18de45f2011c023027e18c40a1851f15bd050e0a183130046016c20186e922ea2d8c09f892d16ba2c6c31b8051155a17ac693863106b62d3c6e687151b3208c412a898515ea3794087833507960eb20a1c023027e016c20186e90c6e014455685eb1a4e34ec14e829b15ea08340fc8231021e062c0a18adf066a0f2c1d688d50be20ddc7c180d5052e49145e94143804604fc318851e804704fc31b805100b6100c0118817065e32143cc830d1825008e09f85eb1a4e18dc02d814300462b7c7c182970bb637cc32790b50ac213120a1c13f00b617ac693814315be0d1c26280771f0615845dd4143969e04fc7ec8b6316ae2c6c5ae85eb1a4e016c1328a53151e1c547c1829713fa2c2405989b307464714666413f827e18d4278413f96362cac02d8a0f14a62a3c556822f1d5a04044098b4f11d62d146b68b5d19722f042da8d2316ae24ac4988935125e199c34a8d531d7e147429088fb197a23445848ec70e261c5c38c85511a6a1f9c56f81270876039410983751f7a050c09f884f0c8a215c509422f80a22cac5b18b1b00b62d3c05f82b116b902fe2018817065e1bac6428ee3053a07e4117402396ae2ab457a8a0f151e17ac6938b1b0a36244405f820d0a460d6c02d802316ba16d42a484f51f060a5c46b40bf95ea02fc2f58d270cf22c6a05fcaf5155a0f2c09480be8cf318545ab8aad0796016c2018335141e2a3c291863b0a36231c488837706e610ec33c8817065e1e644ed84cc8cf303545ae85b50a9213d47c2829717a5146e291810f07962e4441a826f1aea146c33c939289e324b427849db861e304a4ddd2ff1b810a561f482949233032431747f9808200523c2c695165d1b865258a071701008e01186eb08060cbc31b93988d1f1b9c899467d89b64182203c3470fb645347f242df8f6a267462e8bb3192247c488a4297806a2d3c02d86e116ba1e1432d902516c60a5c2038bf516ae1a5416f83a3075e3784666820d065219f459c8d95163608c42da852323d519f601a805b0dc21e1414b86370bb6196c5ae8b4f17ea2d5c5b1871505be0e8c6ab84f51bc21a54812911d11223a7c758803085bf00d45a786e116ba1e1414b89e10c6e196c5b18715204a176c4c289b30ff20abc7588b1b1b361ce4843898911210a5e01a86e116ba) (ReplayFast.packedGroup 6 0x52c3a78a4284fb00e4525803b006e1e5c3cd8313096e0cbc50f827d07ae0c2451143838072292c1eb838287e30e045d68287148d0e0e01c8a4b007600dc0424381947e28cc01c8a4b0f6a268c65e8a2f006e00f484242f3868e1a1a143c03908da292a110c0391496052c52186e708da291a01cc039146e08845298035050d088601c867b146d00e60a58a4305e632e41c08a1b0296290c1798a2f147e287c01c8631146633dc5119183148e395c8c3923f147500e61798a2f147e0e0450d8c1914460f5483588a919de00e451383ed194a28cc072822080730e0450d83d520d6229c5c8803b007209ba1c0c14b14860bcc51f803b006e00e47b286351bf2289c51183350706287c1e4838087071ba46aa43818432325a179c81305e6293c51f8715209638f4489414b82961a5451f414b87060e040f98a3726fa258c4b58cef10720ff41f88a1f029641ac1ea87cf14350fc61fe937d147e25ac46e8969184e0e0c1f8850d145d0fc61e383f114c914360f98a3707060e0401b803d0a3d0ff69be8a3f12d2309c0f98a3707060e0401b803d144614341fe8a2f0a3f32948428a328a1b0e0c511937d147e258c677896b070207cc51b86bd143e147c51383e70a1a32941068a3317da28ba28fc38103e628dc1c18df91436237441c803b006e00e41e783ad04f60cf41068e5301a114366fc83e7194a0a22236c7b5186a412a1c9c3ef19b90c261ed83d106110e061c08383949600ec01e8c43147d0e06179838114a628fc70b8382870328fc01d803d100a202c5278a47070224ea1c1c813149d0c2650d85df144d0bce40b8a46850f19c451d41f38ce228ec01a867b14a5052e0a586bd0ddd052e51f86950dd628bc50f906b07aa08645f68817216102d619f8d6e81470d1c12a91b107c646a464e90a5072101fe15b82af030205dc2af807880fb01fc03e8729102a1f9c3a787290d421c2440a8bdb175101fe0808b4a80fb04043948815162e1f9c0808455160a1dc45c9807b102a354459385c70e522fec56d83370a0a2d4c34a8d8680f72cfc0808b4080eb1a8436d93bd0c2e286202ccb8718c5015e14d829d049e3fda02ac14b00f601f402b807f00aa01640f98a8700ea296c20180a3151e02d44068a4114d6329453785050b8e3af484940a380ea296c0f98a8701462a0c37588170f9e014405f40a380f601f402b807f00aa016414389ff01461cec5358e47171e4012143c2f314e619ec14342f385e62a2c03a8a5b03e62a1c3748403194229bc535896515060ac453d42f380ea296c0f98a870dd245d403a8a5b03e6100c5434287951e07cc54380751976296a13cc4551ba9088e0bd807883ff0fa408e86a3239107461128e6e831b014469d414d9c9a1ed20a2c75912a502962fe80f48143041c112818a813f0d3c8714095868e1194916407580ea07cc543407580ea02845474075812a2a2c04f8a6f00ea04a453b85c714d60404132894514be029453d40a180ea027c094867514ed027e04a8a8b013e3ab453b409f812a2a2c04f867114e618c44c9409f94be028452b83d5013d0286050867114e5028604a927b1515027e03a809f0142295c3388a730c6205145f2891b021241c20a5ca730cf619c405a4095812a2a0c7238949195e24ec53d4145a126467c53f40a580f601f402b807f00aa016403a89ff0d2a448204ac81700ea028404a8a5f14d602948498a7f09ea31cc90c8a5714de04a40728a771a56285c82340a580f601f402b807f00aa016404a8a5f1226246c864883914ce029453183ed090e358c520823103a1029603d807d00ae01fc02a805900ea27fc051809f0792088a04ac07b00fa015c03f805500b201d44ff809514c629ac11d88171482051434a8349014a23f45338df91c462a3c52b882114dd051603d807d00ae01fc02a805900ea27fc5208695012a298c11d8a6b028a029204ac8170fa201d41a38bff012a121c2498a8f028a29cc34281ff14ed05161fc8e2314de04a472382f314ed025603d807d00ae01fc02a805900ea27fc520869514d60d1c1fc82652152316c11880a50bbe388c04a40a594e6215429189eb122101d60a58a8b00ea063413c8a87013e02943da89a31cf632f40a286a11a121b6c0a68a8284f3028c05291831506391c4a68e7b0f061c5453d418d82962a2c051807f00fa01ec02c8055014a015c0c68a8314821c543c1814b1516297c02b805900f601f403f80551482086403a86a10146027c4c2898311564324819827914ce0f1c1e4823114c64ed47108d62831b29ec143818d14be01d43508265121a0c24100825f02962a2c03a890d0462074445490c914ce0d3c60589a30d42121c8e58fc9150e39041f68817138e0c360d18d7e850f297c03f807d00f6016402a8057148201d40a58a8b0876243411881d1191222a20c6c74f14be052c54580750d4201fc03e807b00b2015402b8a41050e0634186897b03a10c3645490c914ce114c514428780ae016403d807d00fe015403a8a4102962a2c684890d17be13ac11882d103a2299c86488a8831b015c02c807b00fa01fc02a807514821d3c52f814b15161a840c6823103a222a48648a67086e2f7c385884702fe0a1a0e8c2190146027c13c418d80ea24320a5ca7b00ea052c54391751fb23ab4602820b078e10145378a7714c6297c52b8335224d)) (q (ReplayFast.packedGroup 6 0x1fa665a879f902e1e7c0cf8b1f0fd22cf43748403101a32847c247e9967e1fa459d48bd8bb218c48638a490cd91fa670b880d00451e7e4098b428a432cec59f867b00461a5438a8dab1ae5067e515819f15421fa458785210bd633843cf86351f0d1fa63f48811902e2cfa3f4cb0f0a4217ac65145219026067c5508b0f0f6601ec59d88111ece2cf49248b2c833f148456987e91686067c2908ad30fd22d0c3d9807b16762cf434a8b0f1286008c39d88bd1af128ae4a18022917b1c4c69a47e9961e1fa44b28b3e90733c443fa47e996761f4485d4521967603945878ea50a421fa45a14521967603945878ea512622f144b28b3f197a24ac5f78c490a0a09943d9881319720b5c59e89431ad2034434a80230a421adc340873b139e084c82d8b8714511fa649789b312ca2cec49d8b3e876b13ac298932085af2d049f18ee50b0e2e142438ae905ae11540808fd91cbe1cc433381ab1fce101489d43319d5e0b42188c349076906be40487e90fce1c4c6a88e5f0e622d2c0c781ab035e2b6c4498311091a280437c87fa86232d4c34a803516822c9c2e38b050622124c4a5883886230cdc01a8b410b8e133c268831119660fa4198431196a61a545788311117a2b0c2008aa8907325544958bb31071224e4048e56835f00d45a088091aa22c9c2e387e91cbe06940d7818f16961f9c3898297191e224c72b8b5291270a5459386951296224c4aa892b09fe141c5f5820d072e0fdc1fa8aa9158617cc06c85929453153460d8242944f0f3c5df43019752483a146c6711541072e08083e7012a204c0e5828d0601288e68b8be4943f019448242fd86a20bf250dc0f50256449250bc58303eb07d48ac4a1381f631ec3f083fa932b26540c549fda2ce198c306449d868e3e6a1fdc3fb23dd0e7624e8f4b073927ae35089db8ec61c424e5c7dd25e628420b1c1631665023604c87b1011a4ed24d8c6a11d51269e0c591b281431ebc05049938cea36b45a0497b8316093c7e344a59732215a251c4a309490dc61b887e70cc62ea24b9c0f9036525ae354870e92d31ce48294159844a04fa0a9c15902a6183a4a9c48b12a606142ed85690c9e3c2481282af267525665b08b4f11462d5a4a9c18505a24d4424590e8929b0adc8c6494b852a22524a3cb35242219c401a8b40928b3e2c56193d315e125061568078927b3d5c59147858f0a2cc234fc69f01a124de5f78b91235524d62f683f0925b150c1f8491b8a4608ec08783cf1aea24f44a087a51f6512ee10c8caf0be2443c1bb846b01ae17f20a1cabf1c2e2af205acdb90d0a12ec59f4037806e02d202ac03700aa050a28dc0550a351b8602a86e0922b01544b942df806e015416f48fd80aa3e7247dc055006e245225ac055006e12d246ec03700aa31b2004c03700aa002235dc0550d75070e02a81c28aaf00dc02a8556862f00dc02a83168a7f00dc02a853e91af00dc02a8b8c91a3015401b8f5c890300dc02a8480918f015401b90ee918b01544a548af80aa42b2453c055185d21de01b80551395216601b80552025005e01b8055002d215e02a80371905215601b805522290e9e02a83a690a3015401b8936909f00dc02a89a688df0154237484d806e3622425c0551d65212602a8f508e4f0154393404d80aa0132422c03710b1092e02a8037049520ae02a8037105514b601b80550a5920e602a8037256920b602a910883d7015401b81ea9047015401b8e449043015401b8d4c903f015401b9202903700dc02a8fbc901700dc68c4805806e01547d8447b80aa00dc23d47df80aa422a3e7c055207d1efe01b8ffc8b2700dc02a85928f3301547fc452980aa14a23cbc03700aa23123c7c03720fd1dfe01b900c8efb00dc5b24777806e015482b475780aa00dc7e64705806e015484d46d1806e2a22365c03718751a1e01b80551f45003601b800c8cf300dc40f4645806e01547f045fd806e208a2f6c0371035179e01b805516f9153601b80551cd5150e02a803710a1147e01b80550eed143601b80551095021e01b8055010d138e02a882c88db0154426406580aa0192235c05510910ff602a8ba087e30154422438380aa2e0a1c0cabf157a385c5604309889e129a17ec3c1238e0ef214ad2e7160906ee5ab8b4f0d2a06ea143c90309c509f63e984ed0e2a41e2110c67522e22e1c57e416183c2048c0b041ff9afe18aa05cc055006e23a419e8b8708ee32348a791110b323e8c04380b911761d5a0f9d30d0c51068e2328fe7007211aa082c80f006a0fdc2278349191e123408281a303c200747ff80ef072106f617e8d9e820b113c082419588ca3df486c414b854600f620b841f032a06f201dc5c71bb100e626a82dd1fcd00de01c8a4b007a1eec01c8a4b0296290c01b83810076288c0488a1f050e291c1e383d1144e0d1c7bd8846807b267465780370e260fc43e98a4e80770fc4527814b148600f450f81f3007600e452587b903e70a1c523803d143e0cbc0a58a430dce0d6c01b803914960f34513829503fe07f49d2403d8072292c1eb87bb0072292c1eb89a3181641aa01bc287006d00ee4ce899b21922e4451584ad14c900de5238a2f147e00e4525838107e2293c3da81f3146e00dc01e89a3197a153c2d4854d09ea302c4ce8caf00760c2413e8221143e1f4c358919b0706286c8f08a228613) (ReplayFast.packedGroup 6 0x26ea110c3f72419079602d84650fda265463d887521fe2eb40f287ad216a1c2c387820309ce168c00a8e6106420c0c1c2837f0c1e132c4ec86331f09079602d84650fda198c63d866521fe019c43a82ad1fb22eb491284c5044207949348f39041a0aec2b5869307120e7c0dcc1b91da10e7e5b08b1b16ae2ab45638af50476466a1c4c28316c22d5c5638c2d15e90aee02d8bad21fe11943f682ad0cca31ec912822103ca3ce433184c510ea019c7ec86a70e161ce41418b6116ae2d3c5638af50d2a30b2141c16b1a49079604786a70e161c3c10185a303ca005419083030712132a110c4650fda0ab487f8d51175a12cc688808f0d4e1c2c3878e612415019e2328d5106920aec033885f18f60abc8a886f1096625bc688406786923544508872f1ef603f426284b320ba16b4793405b9fb2016c0338455057634945d68d510506016c033845505761ed44d2894f073e3b443ee89a31cf608845e78675161e2cf455089f70c121cec1ec868110a22cea1cfcbad00ce11543da89a31cf60aec87f885f0e260e7c79042bb8cb643640bf8d4684432b6433a8ad310ea1c4c1104067975a016c0338ed11fb2016c14180670cea0aea033c05b050601447ec8bad0cb6019c86c87ed031e1c4c23c8a0716b22c5c56d8b5316962c1439d86951b3626144c083a31bc231248e08d570f921fd4281875688f31ed44d18e7b097e11e41108ad8897f2bdc5818fdf160111e63da899d19de0a044cd8c49134639ec2f8833708f22c545538b5116921a0433f83d911e6479c81b85430a060fc223cc47907b22a6c7ef8aa488f32fcc82d86810cfe150c45f84790ef61e0c39d85b5162511e697882d485772c3c59e8b4115a62a8457e85b50e7635941ec8bf31346266c62986810cfe39ec62484790a860b243c088bf05a9019e6a887e100ce2ea425f8469087643fc7ec8bad0bb64f042b08f09057638a46be811524da497c6ef932c8c13115443a8b0f154216d47ad439f8cea016a15dc467098212fc8c04221959a42246cd405b8506014487f8fd9175a2d7456f8aad00b62d1411082bb0e2606ea15dcfd921fe2d845ab8b1b1aca26944a789a3179e32f473d83d9175a2d742da8a0f10be31ec33186730d220aec157867703b60e7c5639003169e06ec281885109770ff4296439f85762d845ab8d6513462f3c4ce85f119de2d745078301041a234c5a781bb0d2a3e9c38b884a80b73f6487f8d51175a4f040dd871310ea016c23384c1097e460494a4283a1fe3f645d6814f02c60a0c5b08b1b16ae2ce43da89a3197a39e433884f5168a3b7c2ed865b01f22844962911a8507053c90f8edd0e7635447ec8bad0cf62cd41d987b50cea268c4cd8b2d1cf6312432d8d9b0e261fb488d885f08d212bc25f85611e122bec7148d7d1f960162110cfd921fe2d8458d87b5133a17c456f8bad16ae2d143388b39029e2ab41ec8b091ad6268c5e78e7b141e19cc33b8283037622bc428873f0a8506e639d916e82d71ed46278220829f17646a890ff0c66272c25d839f18f6198c32d816b029e4a5408a81b882d74ab40b58e70873f35442ec89cb21fe1fb4306885f087612bc25f80d5029e2a1408a8c14829f176425d814f0fda182c3068ba90a1e15dc07892db0e1d053e20085d909760e7c6a88c7b0cc60ab43f083290eaa182407887eb1022005473092e1276205ac0a7862c90233a4424883588fd714c474b47558bb2352c0f984e516de0d6225dc6a70d5203c44fe8890873f196c6d88c2526390cc623280930fd90ab63318c7b0cb60ab43f542d787ae0b5a196c26324961d54385430d966e440c59742fb8d52224216bc21918f105960e381cd02c909ee0e587b51681072e4a1807a838701dc19682af0fd649520cfc3ed138e121c18691ca80f7072c59f815b163e01ec5698e231f2101ee0ad8b1f03962cfc587819f1576205c7dc8aa100922cec3d9807b168627dc10c83d505ae0e8c455885304f609fc17d8231038637fc1cf8b3c85af056c58f81cb167e205c7dc8aa1033e2aec1ea8b3b04322c3c02487b300f62d0c4fb89b3218a2eac88783fd118240544548cef1f4e0b5c35b84f524323e1216bc3d50f4a1a6425d41cb8046067c16b8f8f033e2aec59d82d715a6008c0e58b431c2e2cf40ad8b1f13ee2c3c2da86a11022062c84e816710662a8418b8049184e153c801851909ea0cc42af88bd1f0920ce0118b3b1686385c59e815b163e18dc33d85e5165920460ad8b1f17ee3ac216bcb0f033e014c0e58b4302b62c7c16b8f848bff17fc41342d796761c540cf8abb1b022a8471e82d687cf1d042f342d7809216d4489854f0a3245620e5c15b1fb22c7a0adc15b0bd6067c0e581a38202204c1fc8465034622c40d58de2851320cc61941cb8046056c0cf8f8f0f66204c16b415b9f0a2d0c59d815b167e0ac4587415b82b617ac574819f102e31cc89d91831cee45120adc5eb1f0a072c5a183e715422cec0cf8abb07da056c7258b0f167a141467b8ad30512083461b895d178a31dc4da85f920121f5a1f3c023167618d47b28fbf167a385c40841cb9f0a28ac93d83e7039645d2515cf8515a62c3c0cf8abb167633dc93d8aa09447012c4fcc8410a991fa68638a231db51e7e42683f08a431da45eb419f8fd21ba459e819f163e1e7c587896508063294596852113f1))) (q (q (ReplayFast.packedGroup 6 0x17ac14580ad0bd6055c86f80230cea461c0ad41578bd6055c8c4826984d2008a0abc0ad0fa2008c2f581571eca2f843d04157864e008c2f58157051704a413440ad804602b4134c675039502b63e885eb015a02360468074815b17ac094809d01a20a2c1718023060629640568ae305622bba056ce431366214c1348075015a44c41588a9a8607027431080d085c72b34158811512ca2b62145c02315d617ac04e80d102521f4403a808d15aa04547218a591366214c7cf8269154502360949183011a46da141c80d172d03767fd863b16cd02a634a8c8a814f06042194089849a2532038c94300e2406a03dcbc1165101c6038894300f6029c0449188814f027409482831ee60c0a044c07b068e01c4094894316c63bd4044407b814e02a45a68b1900e22ca457980dd158a2aac99f8add014e18ec8398b4d163201c45948af301ba2b14555933f15ba1fbc4a18b6300f60fe45e08931178a32f480190972306205c5aa90831cb208346078b0681bb250c80d807106f6029c31d83210dd201446fa8d4f05c6005403886a10f62250c5b1809d256e03443748af316522594201808d216a0d644e08b870e720374127828b27950c86038832086f7029c054c9430c6a488a053c0a701520dec67e8ac486f701c41bd809d1fb90dee1bd826512860dfe5da80d086f702a456e837b168601c44a18265230e488a1bdc94305f7190480d40a985f602a456242fb80e22ca44a1812900f6171c5a68b550d2a029c5b18af30fde099411d82fb15ba257c1e4855885f70ffc62c87cd102e1bba053caf3014e2aaa13ac77d0bcd029e05380a9880601c41778320814f2c645a680711652250c5b18ac5267e2b74190901b0113461c13a40719632022403882fb014e02a4155c7e9142e4862044c2fb15e62d340548b550d2a01c45558b3705562b14044891a85f7029c17d8b370c62496217dc943250902a615580a915890aae4b280a68153029c37280a91a722bca054c0a70dca307c56e8b4d04320cd40388aab079e029c372881719322c6459b8049021e2722053c0a71b2602a40fac6e91d3d02a66c980a701520fb465081f50a6a46f436a80f5077907d68ac8d928153364c05385d90c6202a41fc8ca10d9a39c2054cac500e22aac57983cf12862d8c6c98b190c62029c5a68add256249ac19a91590bb2146429a8e7f2552244c3498e00814f250c05387a116c5029e0388943244618c4053886f0bb63c3405491a701ff143c0fa40a98c62431c07f8659068e1312053c943244618c46f38071928618dc03880a70152488c2ec8fdd1e62396c46d82fa8153250c80d8071014e1bac58c8bf512862d5491187af0f5a02a45798b4d23ba18dc5b182ab1a0a146473842ab96aa1a545ad8963179e378467789c3130a0aac5c38d9b160e1c4c8058166815318dc4a192230bb23fc2038c0a907e62da44a18b6306f617fc038834f0d9e027a1bdc0a90c6e49644a1837b246e278480d437b92862d8c8ab8b370d0a47a45a140a9958a18dc5a6894316c62bcc0548b5504763ee440b8b5b139e258c80d85db13c2343456e40a98152250c5b185db0bb2340a054c8271286045458392230152406a1accaab15e62b741e588531bca4e142548f808643250c094901a860b0c142de41e583f209820b4c0351e0501d64a1802300ea250c7c28129013a03440b491830c4105a64a180231f0a0274068816915a243244df816302521a843e89221060601c496786e9135a30c41418c63170e079439c828b0db90a0e3b4860083cb250c7c281290dd2008c04e80d1219226fc22086a108ee2e1c1418739125105a60b189431f0a0274068802307f2488438a83210876118c8b987d50ac226b461881e51b5e194c04b92f702d2363c77d8c6283cb250c7c287d1011a42d40b1802324421c5419091730ac210ec09486a106f61ec41fc809d01a24b0c5de8ce717a21c3c39c80c7220e35047738c62811b02741814075a442079406887f11f0a1f442ed837f0d421ec404681630e2a01d485a83470ad237cc631865908ee21c450c4075a4421fc47c281e50bb60dfc04681630e2a03443e88ad12192110405989bf135a30c40388bf50dd214846318477170e0a0c39c865900e90236350918312ca1b946848d3906b2023429c437f81a21fc47c2921f0062385c90d8c1f0c4107963f88f85013a45ac2ed82af06fe487c70b921b102e07921bfc6a102ce15a44ed903525750c8601a80232442058c70b921f07f21f4404e86a1060642d4739838f0f623b7406a820d0b863db42828c69209d0c0e48f8df28577037c0738934855b3a0c97242838fe23e14836828285174b0c28a840d12d10a0e74c841884c719ec3388023006a072a0f2c9530bb645ac7588f5f0e5a0abc84386470e1a267c6f4915e802f005c3dd4103975a3f646a8805b08ca019c0f287dd14221cbc39880fd1e72098c0ca92251ca20fdc85181e312e608d43d781350c22057c273828b1e5a073c6d6810284c703f43768051055a2f0c8b0851109ca139c00f85dd0a6618341fa863d0506132414d8ea704c50ab607e8c5524d20e5c308860d216a131c272863d050706cc534862e83cb016c033846521fe3f645d688750fda0ab463d81e505a60aa404a82630442014485e82bb03720a0a15dcb6116362d745568b4f03762b1c1cf85b50d62) (ReplayFast.packedGroup 6 0x1a0433f899b18922e448a78877104115b63b0848d199515ae90291b88abb37241a386a1194e39bc12d82b7120627a22acd1f70c4d15560258679107d14e628f87488a434d0482e44199542071c0e58b4113ee2c7c87c8d651bb226742e4841918ba32bc2fc8bab051514462388c50897f323478f810b0705088e19a914e80ff0ad4157807f002a156c2b2822286b3071c1ac4461891215721fdc71f07f90bce79586a108c107ee73781cb16820f8406385af041a07ec59d83c1077a474c3128e2109e23b5c59e871324550b8664a84591afe2e2214bc1cb1682071c04287b913462f3c1a382970b861e8c71787db024a08c4773862f234a14643638b3c852f072c5a081c7010a2c7c3dc899d18ba0fec2f9814981aa0a5a042c347038e072c5a08085154220ec912408587c20d1c7bd8abb161e0bcc106808522e601e414b85ad05c2089c06a8149011d02160e58b41038e2aec587804905e608340428231015612fc5a287b91346302c7bb82e9026e27dc2b68c9f062610ec16381c907fa162c34085e6897f1ee44d28ce91142327a179c1cb1682071c3dc899d195e0f8417941c987c20d1c71084cb12a207246c7414983962d041f081c70092466c6e08231134a33a4353814902120f0c71085650e1d0a8682d85430f31071e59d84bf038e072c5a08abb07b60f445748511163e0f1c3da899d19de317441882a08a232a8407d8c7d24b607e405587db1f0913268de8262838f071c59d43fb8876072c87e8b40838f072c0e38b1f16821ed44ce8caf18ba33bc25f83c70fae10ec150cee10bde17e406a8bf92039071e0e584bf078e2d040e38ae907a62a8499380fb16761ed44ce8caf1d1e2cfc3e987130fae10ec92b83fb276e1eb43d790b51f263bdc8f086110abe2cb46e7867b035637745a241c7961e12fc13281cb168227dc1a381c7167e1ed44ce89a3195e39ec2648aa105422bf42628e93082a15b423688c3167616d438a89b91b320bb418c44c9897e0f1c87b91651675071e0e384bf16762c3c0e58b410f6a267467783c7068e3dcc59e86951f5e32bc1cc826506b627dc09b932721ee0f7457e843b11c63a4c3ea872109c5071e1e384bf16760d1c4738b4509922bf42278487266a2e240e389508a17352499a44c983962d044fb87b5133a268c4cd8caf179e3124749828f0d023dcc59e84c78d2a330446342a1897e0f1c0e58b4107a62ba4607848712c22cec10682a1167912fe1e381cb16822b4c1eb83cd07b22aec5508ad303962d0457487b5133a432457e9153069e121c7c882511dce458c00a43698d6a0da43ea44a995fa43244ce827a88f320dc2a6433f9a360cfc1d44403839639a45a043bb833620b21bfc69d0bf90d660e587b916810c5e0e58e8f16810bbe5ab803516790aae59d8035169d0a361aa90e084c739bc317410f8bb6170c1d987b9133620d430e810f051906fe387870b0406168c63041a38d2a331417b8a2882832bac87f932b15de01ac5788e8f15e501ae0df806b0c62318a035c26315e601ac57a81a315da2bac0a08ab1101a4a7c564821902620eec577406b80d62bcc131cfd9037d01ae0df81a315da1f4473e806b04c60aac573420b85de2b9a0dfcaeb15ca02b45798101034604a457485c7028201ac377820b22f1068e18b8c6302822ac40358a9715c601240d18813101a205c5798af515de02b42da8ae50c6217642018ac9037e15442a784f50a32183c524908f0c5506fe48990c901a219d44a981ca8347318c0d181010dca2bcc64c837e83472bac6318141037e100c57280ad15e63ab40d141bf862e2b8c0a08ab100d62a5c5648cf715ca06fc57784a9145a03444a9910b13a50c5e18b8ae5015a2bcc7568fa513a50c5e1ac8ae308f212a40a08ab100d62b245778aeb152e01244f185b5062e309c801854f09ea146463186310bb232a431544a99fb22bca23ccc6308070fe40a086311d3639c48fc8af50a6a19d485a8e5b03950d660a0810115e602b457286e5121a0c1468486a11caa18c41ac8bde85df19ec57a414198c605043748e9f15ca02b49f28af28283318c20182ef0c62050465042ef95ca02b4579894305dd0dfe0568ae485df2bd44f8867b11162b9a0a0c6eb08063a6c263406b828218dc23c84a90f8231bc035881706fe0bbc933437f897e2b240a0806b06fe11e440b8aef09521f040a0863718de2bcc264806b15ea439c285867b15cd142e31b85d9161513260a08479102e01ac25487c10c6e131e6379266897f0504413814115d603ec23c84a90f8218dc37582ef12662bbc576818b0d2a452c3078a1309ea0e9457944a99b86050223ccfb9028310140a087cb0c6a318a0a0cae5015a050220ccb1f03962d040728b3b07b234743dd4025804a00a413f43ff87b640c21f9c335214d0e7e03186731f9e1c5c2d98a7d05da19dc18c8389810e230a1bdc401130d0d669eb861686831a9435180ef14710c9e10c8a20833f249c2198437055e16120b9c3ed090e067c1df83bd08a635fc727817304c10c8601580270bed0c6e2aa8e1883db1a540f643039efa32da0f6c5c712761c5409889b3136a36a41d281ed1bc239ec982834109fe19e42c682e38cee179a145ca1f0a15056e18d85371cde3c3c31741578ec22edc79a831b1cdd02b64a18157015a008c2f58d390dca0a2a0abc0750046)) (q (ReplayFast.packedGroup 6 0x19ec5a281b91a3d07462058abb02ee072c5a081c708be2ba439c873b232a2d120dcc34f0e0209844038eed07d60e720bbc08515a61e5c59d416b88fa3a72083c2cf11de24844b6844b00c2066c0cc82030e4502160b58b43010a07ec59f4085a6562d14340867f1f0a06e457e8349089e02143a98f5f08c2129c7958703205902169958b4502d62d0c0e58b41038e1a0433f81b915fa3e140bb808506fa041a042d32b168a05ac5a181cb1682071c3dc8681010a2cf433f81b915fa05dc2278f850ee2267465781d10d4e1aa4123825d055e097c0478b1f040e1f5a12fc44f06920e54783839084bb3d54386817b108d091e35486a70e0e168448c8f5482ef113c2308f2b06222e2415a807f0a8206040bb86a7196d06e60428b3d02d62d0c0e58b41038e1ee44cd8c4913462f3c4ce8caf13ee3a4c0dc420783962d040e38e1d059e1ee44d2894f133631244d18bcf133a31744fb8e750d262cec9c789f5118e150c0cd81991242080e2fc85050b6d02161018b3f0c923e140428ae902d62d0c5a286bd0b0a2bf41018b3f03962d040e387b9133a32bc43c874f0d4200443858709056e0d8c12f83230dc5080e0b58b4303f7072c5a081c71c6a2cea0e8ce7515f902160b581d1127e2d140428b3f03962d045a181c70f6e266c624867f133a32bc4fb868105423e142ae8afc810b074449f8347073205ac5a181cb1ee6021414b8f85040607ec31f825d0c4d07460e88f8503a22cb40b58b4306b226746578cef167a0d1c1cc8f4d09263324170810915fa3a4c20a820701160214798808f167631fc945420796860d644cd8835133a32bc62e81c703962d044fb8b1f1b663c946df8e671c6a136414541d183a22d140fcccc9025a0d3445c41d1967a05ac5a181d1090e0d2c57e41d182d62d0c1ac899b18922cf433f89a3179e267465789f705c22bf474986810373081c59d416b83962d0413d8b3f07562d140b5809503a206e411881f91cde043459d8f13167907461d58f8482d70eac7c283ab03962d0413d8b3f076e091c35080930f6a26944a7899b172231244ce88e915d22d1458785b50d0219fc34881d115fa05ac82d833d08ee1ce42f3870b08260a7c20b803d033232341e986d083a30fd473a81d1181d091e13d8b3f076e1a8457483ab168a072c5a089f715760f443de899d133631245c88b3b095e06545508f87048e1ec42e18e6f09e22bf482d833d0d02323433f8925021609d2278c6a108ca3cac15b848908c21bc46328902895f072c5a083b715d22aec1e887bd13362e4435083ab168a12bc6a8866300ce1f7457e89dd0bfe08c48da86e2895f072c5a083ab15d20edc59d8abb07a21ef44cd8b9118921a845a28b1f1f0a091c3d885c31dc23242123c1cb16822aec1e887af0692091c3668c3315f90ede57483ab168a09ec59f81cb16822cf439d83b715760f4411d845f91462cea1dbcb3b07ea09ec59f83ab168a2cf439d81cb16821a540b58067181e2c7c1068dd1161d0eae0e58b4121fe202458f8bfb0f6a2cec389899d1dc2207212ec3e10a6e14d412d825d235e01046c7420395d202ac5a2939507c2027c57e81b9167e38841a391d304062cf413d8b4306970edc59d427b88ca37520dcc3e101562d149ca8e2108e20d1c8e9877104f6266c62487f50372080e29b84f0820f39bc15b8ed68117117c87f81cb16822d0c0e387b91686072c5a0845f0406022c59e81070b862cec34a84af1faa2bf419e849315d1041e59d899b172226740e381cb1682080c238808b167a1aa434a84af15fa4324569834b1d0a23fc5748b2d067a28741d58abb19b6089408344af88be1234101445f97ee007c22f86a902cd117e0e58b4119fe022c59e820308e22d1457e8b3b076e2d0c3fa8bad03710ede0e58b4113ee071c18bc7b70d0219fc4ce89a3133632bc5e78c491d26081a101cb3b04062d0c1db88030ea20c5c59f43b79676022c59e820316862d141db860715a50ede0e58b41038e1edc4cd8c490cfe268c5e7899d195e27dc8628bab06a71a044634203a1fe2fdc78690ff04f6266c6248b4501162cf45748bad167e405c57e8ccb1e56393c101845f1ffd081e657810f851e231a045c56b1e6a11c42b5893f15d21d840e58b411cae022c3d785d9040e14642b68be306a62bf438985a31686071c1db84b3095e043c87b8ad28b4743fc2b5456d803e41ea103c56b127e2ba40e58b4112ce08c41278abb07a21ef44cd8b911f0215b457e408b8ec21aa45db808b040e3a3452a456b8d7a1aa400f81cb16822d142b584710b462d0c0e387b9133631243fa87391f0a2fdc0b38afd0b0a2ba48de8da08b47072c5a08b450d52007c2d187b9133616f457485dd02ce2bf42ff86008bbb19ec1d945bd803e16f22d1c01f0b4616f457445a3839618245a0456b968a072c5a0856b15d2168c5a185dd0c130f4c1e883cd15422aec5698465044a08822eecb450ad62ba42d18b430396177457e8b410bfe1ee44cd860183962d043548b910cf6277459683b30462240c52a87b08bff072c5a08b450e72300a2eec355056e28922d1c1cb16821af40e387b90b0a267457e8caf1b923caa2b5c6a9003e0d4477c825b077a16f45a185a315fa332c15b856a8b7b2fdc8cb45a3878e072c5a087b9133a43241f08ad28b0b0cf423b81c703962d044fb90ed0f72) (ReplayFast.packedGroup 6 0xfc3d682d1084604cc31880f082e7161c4c841339fb20602078cfd90266143c51e8b7501e201e440b860d03561f1c3c893388267182c526858704b903c67ec850f147a2dd403c881713ca1e443e3403f816a332c06482b5031600cc798909d0d421c1c0b9843301e20b840c4860b0c1a459c2be92e50fd214f409985a703a600fa0c4cfd90c620602078c0b502e610cc665818b01920abc0d88c7b00f203c41ab818180ea01c2078c0c9056a03c401f80b5199605cc2198f3125ca18140e98133897a130c3e540f1816a332c06482af18f601c40b98433036201e421d909d0e0e1a840c58f31006601ac04b813301aa470c97280f117e22f941418dcb0c460cd40c44133831604cc0694173819202d4665909d0d421c1c0c58f31056a0abc0bd80c3030201e400a835702e615fc48b4173816a332c84e86a103163cc406180c9055e05ec03c8357056a060400a87070c2215f448b40c9816a332c06481730f5a4b5416841739e62061c21c40c9816a332c06481731e62030c21c417382e6032405a8ccb03161eb41a482d10e22139c30586371d8206740d64173816a28040e18173142219b20b9cba70a95032606481730387161c2bc870c82e702d40648a011fb219b2064c0b51996062c4c48610816b05cc215844b213a1a84798818700b6062c0bd80c9018610b42108fd908c2123473980b51f56117c4b288471312070c3868bcd0c21117e01186851b7102d67ec80230ea62f9405a444b9d6217642468a788833128424f803e82e712340118173076f19d402d413383160d5c09986371bda0b821abc631249d0a0e2dc891682e7176c5d28460806700cc8f4828302e50b860c5863724110a36354828c82e705cc1ab807082e70b841a783b712ca205c0b943b785c21f443d08022875717641a78f311d6204aa170c03307da027c12d818b136100ce1ab8071015a027401982830956008a019c3ab013a0d3c1f6848722ae0b840198ea9176e0eda201cbe700f10ffe35386fd02f610da1dbceb10d4e286a1d5c35700e202b4142439d81a22c121acc02316c10d4e7e783f08697086454682d706e6066c4574323868e0f042d7912485e71f0c23542eb8d5226f2174d18f0fa50b6e1a3800f17b244fa05cccdf067a02e4003868685431e8c3578cd68397215464841c798ba33bc2f785f90f46172c074886509c60b2c16786b8801b00344424177867617f2042c2192045016e16d805b167a021456981771686072c5a081c70f7226748648afd052e0a8459f874f195e2eac5a286a113362e4462489f70d021f4c3eb867f0e260b3c21d87090e160ff415b85e700fe472c1118ae885b705dc5a181cb1682071c3dc899d195e443c59d42a182ee2d0c0e58b41038e1ee44ce8caf1e4a016c59e8f85168a1a040bb8b43010a2b4c0e58b41038e1ee44ce8caf0492266c624867f1756432457e89a3181627dc1fe85e70e863aec82c87f515d20bd4256915715762a841ff8b0e852f123479a417780b62cf44498f8502ee016c59e808515a6072c5a083c7079a0f5c1ec8ae915762a840e6c255024a337426491e482ef016c59e88931f0a2d14042817715d20a5c08a81cd15f90a5e02d8287167905de0e58b41010a2b4c02d8b3d0f72266c5c88c49133a23a44498b450cfe1a0419a817715fa020423b89dd191a453c13285e70a9a104c60d828b910e00f20bbc05b167a224c0bb8f84850f1a8412a89031c423aac03680f5025a46e48e741cd80b62cf47c4845502ee2ba4243834f05e505de22a805b167a072c5a0808515a60cd41e6808b039a14dc29a8176839b3cac73783cd0d42189c31781090f72266c5c8826f04621b8c14381cd024610d415786f910be31ec31f41779e560b44219843103020ad42a0408b8d4211c42308b9b1205016e0bb805b010a2b4c59f8b3b163e072c5a089f703f62c3a02dc08b168609e402d425d8af21c22123c6c50d921a6c295405b81162d0c35e8085048e016c58f424783962d043da8b3b161e14140e58b410d2a2bf40428ad313ee26746778bed0426081c41e877f1921081e34a899d19de2fb410c89a3197a17c462e8505040e012c1ec92eb1ad62372103c695133a33bc5f68213043635744d18cbd18ba14142a88571104507ee28286950f6a37444ce821b042623ea0e8c80905b505de0458b430d7a021402d408b810a2b4c254808515a627dc0458b4506b226744d1899b195e2f3c6248bab0cfe2cec86283528117022c6498b3e8117072c0e38b410f6e26746578f2503962d040428ad301162c7c10181c70f6e267462e8caf02ee26944a789a3179e27dc0fd8abb0fa6256c1f883fd0372074474a877e8407111c38e915483f7072c5a0808515a6071c3db899d18ba32bc0458b1f02ee256c4d2894f13462f3c4fb87d31e4a092471a83fd07e2106420081b903a238bc3bf91531e5e2ba20e8cc5d124a17cc34e869b057506e639e852c82ef0d943eb408b8116021456981cb1682071c3db899d195e09244d2894f17561cf44fb84030e3612ea045c17704ca072c5a0808515a6071c3db899b1722268c5e78e7b133a32bc667817504922eac04541758b6605d2045c08b038e27dc235884905d237c417586c50f4a1a6c1d485fd15d202bc1a78f3082ef0744118840b157605dc574834f090e1af404581b9078a3cc409541b9965a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7849dd816503a516f639d87b5188a3f544d185c90b8a172c2ca8681179e16f230fc5610e11185e40a832f1ee21ccc5d78ba906f5183e0bf805a8c1b0d6c1eb842e8c1306241ec8a9e84c73be413143bfa62e490c1df434386862112303c01f0d4614d473784f280db095403643cb879604ca300c12d097917fe2ec8fe88bcb15c42f245f7834a168c11385e58ace01e22f1c01d0b4603ba2eec85307fa177451a82130f1d17860c086268bbf1f9c3f2856717511776073892f10a617dc3588a348bb70f5409944a381b20d520fcc1f90b71056e251876b02b50f9635286a3068e0f949b591770139149e2938aaa8b7b14ac484890f0cf237c428f45b982a61ed49958ad915aa26742dc8caf12762b722dcc8090ffa384c4048cc2894f0d6c1ec84a721922aaa2d7c6a504b632c2185c7db0616177a18ec5610859015602a878285ab0b5418e404d80be01322d5c335109d000e19c8002876b14d41da407185d601c21b8c80906e1169e32086688b4719047ff401d8c82007202dc65500b51686328805a8b0f4b4402d4187830e016a0bec17d00b5158e2b1805a8b0b196402d45778cba016a2b8c66100b515b6325805a82ff05fc02d4185830a016a2b5c64d00b515a632d805a8acf197c02d45618ace016a2aec56900b5152e2b0805a85270a4c02d45418bc2016a117c5db00b50176351801f0a6a44aa026c05d11890096012804c8017002c117453d9a0206c2001c003114d02b605681b084470f3411143b58d4e0ed200bc3d1002d14b67a388d08497443c12545279fea06c2090c3eb0241143e7748152884f109c0bd44f194c20e72277d02f036113ae1ed8d28860301dc18042bb804e0aea203c3e5080d13a62f185e486ab00ac42a4351891e34da06ec35101b90b6e1f282da81130d5404444e78d4e1faa26cc5d912f5132635191ce86130d2418444c3869e27a225ec3e11b1d12ee1f18da6895f1eb47c944ab8aee13a21f7c3f51b9d07361f781cc881f103c12e43f9a6560fe2254cc4d0311129e94d839c893f4d9c0d64499a55e03fa22fd36502f5112e9ac839c887349741ac443598820972217cf1904d104763ad811c885b193c02d442b8cae016a08ec6e70dbe21b427787ad023910a607e80c4817f02fc06943bd877a0f841f481148047008c4a2442380462562210c023132506be01181ae8833008c4a5440980462f0a14ac023052910160118c7087ff008c37041bb804606ea010c02300410fe60118fda84e3008c13843ed80462e8a1e4c02310f50ede0119038819b008c0664391804649d21abc02324790d06011929c864b008c936430f80464302170c02314610a0e0118d4284d3008c561425d8046281a11bc023081108560118af083ff008c5ac41f5804620620d8c02316bd06b60118b168357008c31e418980462cd20c0c0230c7d05ee0118b2682a7008c56d413380462aa2094c02316a5040601186ec81ff008c5a540e380461bca06ec12d1935029e29380a70429034611f8f2f1dd6165c3a540c5940a184205fc0c50f6102b65aa8af3141a2d32053c2f70e95025e9778391044a02d2046c023128d01fe986862e80eb0b4405340718e1601fc384406b8e96147c4bf4035804638c2019c2b509320c92018c5ef0be6038c42a402380d600d41fc8033030218c42ec8ca122b24a7c011867500b61b34018406b928601ac056807100463ab41db406b8f66062403580711d5a43aa035c7f113aa1f44046803580d600d407f93e5012d01ae0388075006603440388129015a2b3c864894911aa0cdc05f85ab01fe008c01a81011dfa037454e806b0d220f2c64681390c3d04060948071015a05ec07fc0bf025200d465d810100d604cc03880ad159e2adc1e480fe8267224c01a4101901a08dc01a40bf806a392c2028129020201c40568acf164200cc0688441066e014454e80bf26662adc1ea87a8825304cc4a18035006603440fa8114806b054c0948965006a025a094c1530066060401881288303054c75681808253054c01a8023025200cc6e18ca11d3e0fb434f418992860d620bdc033251d054e4a1826881ff00cc03880ad131d032633f8876818700d402d40b5870a1b5a04ec7ad0681025e01986be80e71464439403f8d4e3bda019c943004600cc03880ad007e027487540339dca00fc4098a1500e6282450880c300661ec473781a5086e1be45f8809d1f0900ce5088813142a0694504810100661ebc07f86f9086a0c3c0a9817b0192025c2d280b481931bdc168803f01921dba0bdc03f013a03fc5088813142a069450486f9086a3e140a9c767083103fe5088813142a00fc33380731412030c16887e3085211842b2871081e30c148d68434819314d46768eae81871eb41ff40b58c4e18bc31a8d3e80e73b945048a11124e06949f1403f9fb201c403a803f016a17647588073018605ec0a940c38bb218c407f8a4880e701cc2ec8eb1007e02d4064807906ae030c078815385a237ec0b340f18bb201cc064807906ae3cc4353850f0abe0d243f592e11d8200540918be48187030c79886a70abe10ba064c0b50bb218c40398451055e10c421a87ad05a24ab45ce84eb03fd01ce2ec8631007e02d437a81730df2409c73a8167086a01cc03c82dd01fe183c0ce8be502a64c7a039c073140219aa01fc0b51996062c06482af2756) (ReplayFast.packedGroup 6 0xdb611789df0e420fc4568818f088a18cc56581f39a160db435381f286db1c2412c82bd8a9601e20b9c047079a16e456f836d057a0f2c8448bad02e50f2e24c836d008e0f340b8846907962dca234c02302a20af439c83631bad0f2e2cf814f15a10dee3408704857b0af43da436d86da1ed215ec2bd008e0f3487e8add133631242dc8adf170e2b2c22a815102e219d41e5860b00f2011c1e680230b722b7c5c38acb08aa0f1c4d793b0857b0af44d2894f06f50f2e2b3885e86f707545b98d15093d0db615e845f0657011c5b98023079a16e456f899b18923aec4d18cbd02e204dc132867f0d021534420804b0932311c24f42bd808e0f340a8816d02e743f456e416d8b722b7c40a84d482a305440118047079a05c40b6825311ea2b720a8c17102da4cac0a8802302e205b412981b102a6126438982bd02e6117a15ec17102da10e415e884701f219d45fb8577085a361430942bd82a2008c0b8816d04a606c40a984990e2605cc0bd8633011905ce3e989b3074624bc2f785f90f460db435c415182e205b499583c7004605c40b683ed011a18cc2ec82bd0f1a1e4c3c3843909ea19d408f815114da211c2bb842c82a318cc2ec862d149205cc6a5807902a20caa08fcb71023e18a215ec2bd011a05c40b683ed1d7213d4319861301f2211a15ec02302e205b4197837b108d094e1978baf102a11a20b8c047083a0f2c0a9416d82e218540b684390a7e06b40ff813709321c4c0118265057a1e8c12985b5029e117c1f685c91af21acc39d874112ba309c6b485510a5e012c483883c84a705c40b684390a7e06b424c80230362094c0ff42bd82e205b421c853f035a07fc24c8023057a06c4129c253056218cc0bd42bd8a7e06b40ff8023008e05b421c81710b6a04dc3898265057a13a448989831b361a043a08543029e20f41f6914889d314fc0b881ad02a61264389814f08be0fb424a425383fe16d40a9813704ca06c41ab82b10d4205ec2ec8bdd0aae005417382530eca13a437185190c42432488c839c8c43244c2a7867f0d02288a2abc5371ce112566778c5d1fde413a15ec7130e863aec83b89c282e314fc0b6843902df19ec0c4416d8a7e023429f81ad093205b422f81d103fe0ac40d8416d8bb218cc31081b1018607fc0a9871312764d4c4d989b50e720e8c73d8d99100611c42468495073a47b493890a102da04a40b8816f057a14b42ab4621835e05cc5d4461783c6182e2b880ec86d333bc65783688bff171c6ac87b481db05fc49381b3052603b42ae805a8a7f008c1328047079a04dc2dc8adf09322dcc24f85ff0e261ed44d18cbd1cf616d433d8681095214fc0a7883d08be012c28285508bff011c1e68b730932167e7478adc8b03030c33881888aff3f8c3da446988d20dea2bec5750b75135633a85de898310b42a58ba880af1f4c38d83fc808f085402b8b73008e10e424f84991592278c01182650f6a26744d18caf1cf612e42608af30e2a443c8628bab0d0214fc1f844c1842a127c02b8b7315921ed44cd8c49134632f42da8047087212641ec841d004609946158c630d02053c22f85050aa21fd4025874313f112e63da899b1892268c73d83898b6a0a66340867f0fe61e041649059049f0e2416a4047842a011c24f84990186093c57988090f6a267462e8bc121e22b92127c21500ae2dcc747849880af015c9958af482bb152c21640578932085420e83c7008e008c19787b5134a253c4cd8c4913462f3c4ce8caf1592278c02b81d503c219fc34886810b5205746438af3218a1f4c5d58713118e3d7c6558aec82bb085420e81e300460cbc23884b902ba2ebc740924c82bb2bcc71b87f480af126410a83c7008e008c19787b5133631244d18bcf133a32bc56489e309961354238881515e619ec66f86810fea432488790c50fa62eac25487050e722b8438988c705ce0bac2458aed235e1b9c61440478932008c023805715de1b9c0ae845515c2127c10a87b5133a31741278af501862eb45e0845e849f085424f87b51336312457689e3159219fc34088f30a8620f4103829880af011c21d849f042a126456483d9004609943b881010d7a1ed42da899d1346266c6578cbd1892093c22a8dbb15c2318c30a8893087219fc340905b0a86153441e8c07009615442a7867d0a5d011e21d82150932015c0238b730c422bb424f821513c62b240fd829982062b92023c49900ae2bb434a849f042a107401183c70ee20cbc0ae900f0c2e2ea423385a90afa15fc2c091810e72011c4398523095217fc22f85050aa2244c4888cef17de2fb479b86c482bb2bcc21d90fd0429015e02b849905320574011832f087608543da899d195e13042cf8ba90e261f5457944c180460cbc2ba415d893e0854023843b083a008c5b987b50b6a26744d18caf197a093c2a88ba909ea141457284d90cc6057214cc49f042a011c21d841d00461ed44ce89a3195e32f414c8b730b6a154427a850515ca136412787e102bb18440ae860a85331304564881515e643245708575174d093e78d8af280af10ec24c821500460f1c6fb805706260cbc1948b730c5611a431a824f0d4a0a644cc821516e6127c3da85b5134639ec3184635893210ec10a8b730c561154234849f05721ed42da89a31cf61a84318d06f0f0118ae10a862195e61c548aa41658246)) (q (ReplayFast.packedGroup 6 0x9161d489251716091413280e2893f05fc4934499856e01d223ac77d1fa9099e3388b3882ef0ce40bb415b866e1efc40d88b704ce11aa0abc5d902ad02960528c8082af055c0ad80f5100614d48ec862e88d3084c6e244098e2e3632052cf0d014a1ec20cec4390b4210b4319819d1b0a102222fc6a70abe1c2221fc54b00b6032606481851ebd10e61178e11085910de52e89ea884b19c487d44198ce22cba062c5d901890e5679891c30729105e53485e91a7d0f9e8b08cd10c210ec62ec91f2875f0144080829c873717640c580a1049b093417e43838d2a1cf461c437184b60bf21b6c3370f6e30244cd843f189222bc340905b06c719fc2a141d38cea0d620d0c675045e15a426086750ad208bc21685a10ad208bc86c81a11b0a18420c3c7ad0d521a9c8ff41718f5e450c0c5415180e22e22008c44f02da00442308015030a389a064c17f06d6342c0c340478192011c046406f86c61c22023c06f2656011a06dc3830a9a376c4348116808f0324011817102a201bc7db812900fa06c421c81ad02a6097402381d309321a5433f82c90cea036c0f986810bce0ff48628721043610921b5c55d0d4e1c22180cd051e5e146428e85ed015e15745ba8e3883e711f43a382411071036e5d589ad189205ac5d58681066a1a544d9889710a60e8c224818f0cfe18542f3850d03e63e9c1bc8bed01b6175a0f9c8b504ba084c15f878f02f618cc0f9839d08ee23b20f9c54103e50b268878b791f5d074e03e81b10e723d7c3a9935703c2048c1ce846103a619d40c242a98d4a3a1a14fc14d1daa046a0a6c7ad0d4e061c21b40b38a820572037c0b3019201bc0bd814d087205c40a7816e80df053421c80c903fe0b24059867506da011c06481530cea15c42b380790bd60cd40a886a102da046c1ce847705520a7c03783ed060101be0648151008e19d42b3857100f21a840b6811b073a01bc5c34301938226fc49788e90bf20dac20b42a9819206b42f585b5008e054c19a815100460c047ba820d0e7212641f68b871de627044df83a3125e1aac80e85f882370abc95684610ada4cea037c047019206b40a986750046159c5d4857100f2054419482e5052605b435085eb0b6a0cd412e81710e721c24385855d055202bc00a8681023612641f6808d02e61df43178d870a321e3c2a4821300dd0db616480b302a217ac42f816d0b7e1fb45d4854b0b1212ac28942c9829a10e405980c9035a07fc094810308be16d439d87d10192054c12e8171026e011c011826506da0b244e082990fe90b2639d85b506da0b2480283b1125e0ebc6f0839b17663cbc073837109ba13ec2aa855086db16d439d836c876316d439d8d9b06db26144c58681125e37841cd894f1766039c348836d111207721cdcde1125e1cec5d985f30f461a040eb43719092265c393414d81660324449812901860324059815106e2117c0d685c7008e054c19a931901fd02ce0a680c9036207fc059848d09321c540d881ad03fe3ccc9a940b3819202cc07f436d9e5e075c34d85fc83af3cbc36286c304822162059c0c90362054c1ce90c91306258c0a680c3035a07fc12e80470e2a02cc4d989ad0746075c09489970b1a1a545f58d570832084c27c85d50c8a0ffc23a927083af03240d881ff0e2a06b49a980c9029a054439c8153073a06c40ff87150d421c2c14f90a108e2200a0a6c439019206b40ff804702a605c401185b50cf60534340867f03ae179c75d8bb91389075e0a880c902a606c421c802303ae07fc0d685b504ba099460b871b0e3a0ff42248bab1c3e26d44d6832b9cf6312414c42bd80221a8417587090ac215742a58461002a2e9c03a41d78cea07fc39c873b0fe604a435087090e1615842ae854b053e23b41ce807108c2071e1688bc882e71d0c1f3414d83620cd409b8265029a017c2248bab03ae065c4d989b5135a214c6f28e7b06f207fc6248ebb035a16d433f808711860b546cc8c491d7619fc2a6889d10d21c5410f800703d2045c14c83b0829b06c40ff825d026e1a0433f86d10e8611f4606871b0e3a23f2064c047079a0324565814d08c216e456f836d02a219d40b6c6a10ec6187a0a6c047079a008c2dc816d06da05cc21d815102e20f1c0e384cd09963a440fa81d50eb61b9c3cd85a90299071e24f8047079a008c2dc816d02e610ec1e3832f16e607d43da85b5099e2ec44d2411f857a1c22064c0c908be05cc02383cd02da2b7422289df02e204dc24f84990a0a1ed48ad899d0f464e3c0e340c9819205c4011836d0dce011c1e684d915a218cc08f40c999fe2dcc0b98047079a05b456e84450886008c2dc8adf13be05c409b82651d761a0433d86cb0952127c06486331ce232bc28c862082db011c1e685b915be05c40b6867b029e12a20b6c45f02da0cac3da416d808e0f340a8816c86db011c1e685b915be2b5c1b68b73211212643da89a313362f3c624839b139d0db602383cd15ae0db424c43cb8a3e25d42a187d3059e041c3918e930da2463a1b6c047079a16e456f81730ee2277c0a8836d08be1ed40b6899d1346266c4d28add18ba32bc9bf8bcf1892253c3e989f50cfe1a04390854307e21114083436d808e0f342dc8adf02e605c40a88bad0f6a2b744ce89a3133619d4657937f179e31244fa867f0d02150c3e9836d0e72462c1cdc39b0fe9) (ReplayFast.packedGroup 6 0x33bc013899b1892268c5e7867f1d761a0401285430bce182c477805882372844350885f02da159c08d807880eb115430b40598be2317419a912f0f1e47c47ea859f0ef900963db899d0be233bc0138ab7159e1edc4cd8c491d762e444d18c0b1cf6267467787d1066a29c410c82d70a861a0c0cd88ef089a0b1c457806304fe1e0c81485470049013633a829e806f1504065401b806e006c0268aef15822c0c19e8477022a058c1368675046e2d42026c03700363de403a804d15d62bfc23b8c53168e19d411b9220809b006c01b807500b22b840c28ae518c63de43db899b189219fc340905b0a9a301c2f38a971562278c4d18bcf1cf6267462e8cef0c2a19d411b8aed0e761a5462989cf00163f3c026878f24821d5a0c2c059003600dc03a8c63019f11942ec86750ad2061202cc01b1ef21edc4d28ce913362e44624899d006e01d40d090b7019e4a8c02c89dd191a0cf423b867b0d0202e40b9875f02162ae43be82330a5d033e7bc87b71336269467490b7172231244d18bcf1cf6267462e8cef0c2a19d4340867f0a8208dc067824320b6405c4ee8c8d067a11dc5c380b90bce2afc119810b0f1e11d211bc5410d4206463d880e316d506163f690d9085a157421440759ef23e346dd8115133a266c57f89e715962b845598a991b2e17c46248b911e3e234c33f8ebb0a860d2c2f34037832200dc33a80f0806f006c0c887b5133a17c40c2801b03221ed44ce8c5d006e2bac5728ac9152e2ac40728dfd05ad00de00d81910f6a26742f8867b006e2b449108b1d15720c9c54f403780361ed44ce8675046e268c5e78c5d05c200dc9ee8aa315aa2af403a8b470032357a01bc2e100361ed44ce8675046e3de401b8a9515260cd410c8075215617a201bc2e100361ed44ce85f10cea19fc34082371ef2269467490b7133631244d18bcf18ba3aec2a682ff064e182c01b807485ff006c3da86810cea08dc7bc89a519d242dc55783350aaa01d455f42e18036064433a8237159e2adc19a807521ae2c8c49e8c2c832319d422d418596922bbc5608b2515b20c9c55340f188aa0d24007849f0ae2159c03c82af22a23d54259905081172d1c39d937480eb150422a8f790d42022c79580f105c217040c2811f00e903c679e82ff032203c21a5c77d0695116e2b4849e881f2b9457c901716450a2e80b89dd191a0cf423b828a8487001457f8ae115322c0439d8997231601343e792410485101657f8b0315962c04014c73b0051047e2ae842a819f1ee4572810915f1032e18e85a1030a005200dc7b51336312400d80cb0cea033c90d92a300b21ce439d921f01270fd423286a101260cc41b58571216a4b3408f40cf8cea006c1fa81a1030201440ed8101019e15c42b383ef00f245046db42e595fe2be46ae8af683b71504350809306624d0c3d883b52169044e57f8af917822bda065c01b07ea0684028834908b634449a08ed9171212dc06580930cea0042065c1011e920a6a00dc1a10f6a26944a7899b1892268c5e78e7b133a31746778265081e19d414f801b2436032c951805920b619fc34087730a8619ec3488b2f153e076c45740cb9892032c172873b202e044a172cdbb008e2e4462480cb24424a8c71f905b13ba44442a68d1b106d032e3128ae48037068433a829f003615c42b38a1100f22ea419482e50196068433a818108090ed62a0855d076a13ca202c5410c4e18a45368a690855032e2a086a10f62406406584048037068433a801b0c41042630a899b18922e1c23b81088c4b2bac5648a9715c6039484a46218302033a20bc1fb15ed033e2a0842d0b4229b4953401b834219d42a0829f0d4205743d88ba920321fb486c80cf0036105c20240cf8e6215040678556853f0a7c24fc4550c42436424f8292853f11542b88567142201e4157832905ca0a7a310c4550fda4364307855d0ac21bfc16884611449187e6c2842c8c274d6c21745e9954a2a8c54a85e9152d16a62d485f48c17011c56b8ac9278e42243628c53038a14722f9caef15b22d442f4c3351f2916fe28288f90b531aec06f880a8b3f1f4406f90af06ea0b2c226459d89ae0ffa2ccc67910ce179c08b83f289a71ce48c5823109a5148611f90ce86ff0bb442b437790ba0dfc49242a185760a841bb445b88b6249c11285208af71a845b586db0dba1ec429b83050af50b8e33982e28b132c0c5068b508adb4904251455f811a1504283406b8b3201aa2acc6950f72268c5e7899d19de330489785550a9a1ddc0bb821b23ad155e28385a10ae201e22aac6950f72267433f912f1faa1e3c2f3400b801608446e840378f4e415401b45498a8208b229fc5cb0b92268c5e7899d19de0fc42c989070efe2fb4005452f8f1e249228ec7cf1c2908b63ed8125046208b43174109933a266c6248b91191a02e408481370809144e89691fd0bc9141e2b3815c87431a84737825b1b421b7431291a901c500a60fd87b513462f3c4e7899b18921a54340867f0fea16f41d082f5066e1202013c02b004e00a48a389de881f103c4ef44f7998e27ca007c8b10ae2159c0078e5e8687140427b834307e113ee2e391f089f31a8c2ce44e9a29e208226ecd5b1559090e2f3854307fa22bc2838d5683e307c412144d98d2e0aea260c7af0ab10ace6778c5d124a0acc5f644a98b8e3e6208fca11023d))) (q (q (ReplayFast.packedGroup 6 0x266c44a871302321fb463d9228809b001c553801715b235944ce8c5d009a4be4049801b1d9501360038ad9009a2ccc0038aa71aca267462e8b4903422c548318b24809b001c5538ad91aca266c624899d0be20f645a48a03002e0a1c5a88195164a01345818d6b11e61a042ac4195850e040a003c007032a06fe00b80951e720d1c2328bd9093a284486c81bf0b5a09cc113896b0af245ea139c5ad01de08ac35380770e1e169c2ae41e5861607943ed41df83be09b671088ce837f119400b8bd921b20b6c33a8566832b005c00383e1012a3ce423281950466090c3da899b18924574238867504c606fc37d82fc837f16b41a385330182377c0df83c284c7119407e856921b1090e1f08347020608f619180c11e8a19d42a0423387c20d1c0ef8e2103924c5c8cc41df8d4216b476a84370a65037673783a101ba17020cac017000e3ce404a8465278a089406d86750526040c9a0855682333ce404a822501b611949e280d507c239bc08c80b521ae4d042ff8556823308941a38e6f0f621a9c3da85112075036e8d891a9050e124415640a5872639bc3da89a31fe6019a003c017000e029456a80db15fe04545f98119168e1ed439d89a3133639ec62487f520820a6208cc1cd2441036e0678016814b001c00b81a1014a045406d82650f6a26746778005032a046433d921f0f0a2b4419b81fb0b79046608c8ace832b1ed44d183931cde019e0928bcf197a18bc28c80668233266c624867f20b61a042a68c070a8622fc4d18bcf1cf6267486b8b23127a341c24293771f51036e1328137039a1ed44d1899b197a312482d86810cfe150c41e804b1eda311c76e40a58342005c00380cf13ce2b2c57c80a5080a4a8c35087b5134632f409280db0ec638848f286d904c5036e0718f3b0479029657c89e7014a105c58040a5839a4a8a022ceab04aa01b43d780f51fae46e40128c81063e139463d91e2800f005c1cc81a1008a2a8c56a8b2101ca0f6401d800701262bfa003cd65134a33a44cd8c49133a17c462e83d901ca2fcc82d86811ad60cdc33f85e70a8615344358def113620f4434843d043e29046d280070bf204642808ea28127115424389a1069e3cac8a880a4808b06843da899d0be2317400b8045022a024c067c455090e26841a78f2b22a219d4052c17f0526141c03c40938c26497c9478a99159637bc0728dfc808b005c0d0804d0f6a26746778c5d008a00144d18bcf197a019c28c81810f6a26746778c5d13363124022867b0d0201d49518ad1243e2c7454f8f1d20b60f642aa40758cea150431340679a0e1b045914045850e12b433d8ad125463b7458e8a9f01ca42544f983d906d900963d786a10149006e24384551e56062c4d88102802f006c09b8017004a280c5a48aef160611dc0228b150f6a26744cd8c5d18922e4433a867b0d0219fc0d0936d164a02e428283d1158201645a883310ae2159c2fc80d507dd016619e869511e63f5484c85c901b5011600b8025008e058c5778b03008a006a012c02515d6005c57f8477003604dc02c87b50cea26744cd867b0d0231245c89079202e1ce405c8b4701260f4455e4059804a2bac00b8aff0036011c9108045829e1ed433a85410d020422012c01b004a005c09b8059008a1ed44ce89a3133633bc62e8cbd189219fc0338ae115ca2b8c82d86810a0a16d42a18551107a012c139906680cf005c012801b008a1ed44cd8c490cfe268c65e8059026e19d41e886811d76150c41e804b00ce405c33d8b870e7201d404980e30af62ae203ac40f188e2c4a022c3f708ca489407d8221030e040c02290b51e5216b40718f410e621c3c5b5907c80b3006c01280170f6e26744cd89a518ba31244a780590cfe01d44f18ae115ca2b8c82d86810a0a16d42a1881d0bf21a440cb88ae80eb1edc4cd8c490cfe2e444ce8c5d19de04dc33a86811d7601d42f380cf08ee19ec0c2c0b9170d033e4f38af915ee022e833915b04221e3a03ac7b713362e4462489a3197a2674474867f0d023aec2f385430a9a104c41e8c1b0516012c033caf9188e2bda02cc3f708ca48941108187020601140fe80cf01c616b4299912b20fa1c3a022cd510206284c1984025802e011c3db899d1336312467785f1004e06840128ae115922b947dd905b0d0219fc8978777087a086c76440258342006c09b8017008e36ec3db899d19de17c401389a3181631743e88025022a497c9478ab315961a0c85590af1f3247c4014cfd50b7e12d2012c017008e36ec0d0867504ca1edc4ce8cef0be2009c4cd8b91189223a433f8ebb2222150c2f3854d11de104c60d828b1596016457c4017802e2d2400d802507ee019c1a490b9162a2c94688820d0a0a03540ef8dd0804b005c5a48aef0036011c56c83350cea116c14f8075164a3e34560811b133a08645a88695203d005e00d804d030a0094575804d157a0f444fd840b003604dc7c693dd15aa26744d1899b18ba17c45e78b910cea116c03a811b16422d1c045873b126e3cbc11d87a30d36005c23e847f008a47c42cc854311de167a012c01b009a00940c28046804b013400d87b7133a33bc2f88185004e0094564867508b601d408d8ae500522bb20c2c4551efa065485c8a110b5a0c441848f5508c217dc33a814d1da9009600d804d081604dc33a845b00ea046c3db899d0be2) (ReplayFast.packedGroup 6 0x19c02280250ffe2ce40338045029e1734197881500fa2eb413d932b019e2cac56f8f5f092202c426e414f80ba011207cc2070f1e20fa02ec81500b9019e0338044819f1ca4067832f102a1e746f4912320561eb43548dd506a2119c15c40cf87d211542438c868127001c23281ae80e7001c0464045800e0234012c025008a205423288c91001011601288151aa201cc0228025265601f404980cf15be2d3c58d8b2b16ae2f042e3869511b231744ce87bb06be4c62067c02500e619d4049c253102a177a039c025265601cc1ac8adf165623ac89c8aac80e70094033c8150e52135202ec5df0e6a2ebc2f28d2e808b0114012404b87d207340c64045902a1d3c394868e804b011402580250205012e003804502f6012c00380ff02521a540ff8465035e0d6439d83f5035a04046bc87130fda01741a393c50822171c2f2405d88ca1fb41fa86750bca0ca411481828097001c0228465035e0d6433a81da808b074400d402182fe4cea00dc01b0042001c1ac80cf064900860038153003609a407f821906b207fc0238215064a0cd402e817b004204a411d8695139e407c4b14021800e0d6400d83250cea008200dc00703fe0d64022828702521cec1cc826501fe1a5433a8541003603e409b812507be06b447285b5108618bc02580728037001c1ac804502a6006c0bd8287025203fc33a8093073a150434a81ff0e76097407c81ad1af219fc38b871900ce23344e18fbb0eae1fd207cc007003605ec0a9813301ca0d640228287025203fc33a854103fe06b4080805107d23c347618ea5046224ac5f789ce808b001c00d817b02a6011c10a8045000e07fc1ac81290e760cd412e80ff0d2a19d414f839d08ee405c6b389c1138608fc1d18853112e39ec8e08fbb0efe0d4a022c0470036001c0a986a1000e085419a817b06b207fc12e80ff035a0f2433a829f073a011467785f1225e00a47dd87a30efe22bc359404591aa244c4df8288805333bc62e89251f3247c42d4401b800e053c1ac86750339001e0e8801b08ca001c0148f39012a0f8406a80f916561ed42ff899d18ba011409a81bb0e261fb42f285711b4a089c59c82732226286a09ac3e1068e077c119404588ca4f142f2804481f302541f08f3908ca127407e81871422436463d82d301e70b6476a81c88053001c5ae8b4f0036119457a8029158e0f443db89a3181603cc59580f9026a2d5c0dd869504761c4c61687ed0e721dd42b3836b04ee42d410686b109f904d607c800701e62cac5a78af500522b1c1e887b7134a253c4cd8b91133a31746778b5d141e23ac58d91170b6a00844dd8b09067a20742fc86910e2e06dc0cb88fc81f3001c0798b2b169e2bd40148ac707a21edc4ce8c5d048503ce0038af500522b1c1e887b7134632f400d846501e615a411787ed02362ab438981bb158e2d7458d80e307ce16d42bf873901f1046e110922503fa14ca07cc0491e76153a079c103000e00a43388b390766006c0718b6b234500a6003801b08ca00a407987b5133a31740228b2b0ae2159c1f780d511d617e2079c4650ad2011619887ed0e2606ea014c00700522cac2e380f28053001c00d81030ce22ce4012c46507ea38240b88f450662269c33186650a6a0fbc30286268037001c00d8029004a4a54049915704cd00960038b5d169e009459587b5133a31740148adf0486024c0938b1b0f6a268c65e899d18ba33bc50781fb026a2d5c7a982871671009600d8029000e03e41178093252a040c0228bb70922123c2e0802481f3001c00d814f04cd006e0038adf155a35944ce8c5d00362cac87985f107b200a40498b091ad606fa00dc0070052006c94a819501f215a40d5843881f306541334029800e2d745a78adf0722268c605899d0be233bc57a8335008e283c3e8811b026e03e4595815f158e045410c82d704d60dcc85790ab01ce00a20afc007169e046c07c8b2b03422d7456f8391134632f44ce85f118ba33bc57a8335008e283c14f8b091f762c6c09ac8dd1faa3e642df40f98342001c5ae8adf0722266c5c889a3197a26742f88047029e116c94a8265080215a41178af5141e2c6c2da815d17521fb486c8713031e078c07c81b3023204d42818bcb02bd06860038391133a31740d0827f9656090e5e08b1a8343053c212411b800e2d3c56f8391133a17c457a8aad023606845639295064e116c59541a18236001c5568adf072226742f88047053e2c246b581a1037f2cac4d18cbd133a31746778b4f141e23ac58d88dd25d5068608d819d8ad208bc21c819d0355046e0038aad15be0e444d2894f13362e444d18e7b133a17c462e804715ea19c48798b391656046c94a805d8bb2038c081805d0d42059a08dc00716ba09945a7839f066a283c58d81030b6a1af47ad81190e320ff433b867305c6129488041198b6a0cd42bf8a7d173233d442440db89c228a2026ce21077d008624f85710235005e182907d0dc5001e01081bf000e005c010804d25f2455c0b1404d800e005c010816304ca2b645a48399029e0a1c1c981251cde2c945a887b50d2a268c3178bcf0a321a0433f8b150346084c6e84021800e005c026809501b60f840108f3908ca2d241198b5104861a545998fd50b9a098c91440db802e013404a822508ca4f1400383e10042083479c8b4901b62d443da86952456)) (q (ReplayFast.packedGroup 6 0x960098047012605ec0a780fe80274cac003809302f606b40d8815301fe0974012812900d203c430a8013042a0cd498c85cb0b92039c0894013800e06c403487210d2a0d649c7825d023a0314081931901f20fc4099877f22ae084c009839c804b001c049835902f60fb40d8815301fe053c10a8335004a1b9c0b7807d0b861a843a7890d1f6e2094118871302ce1f4c1ce89b31bca277203ec0070dce03fc0d885ef1b0e24bc349828313660aa441283411cde059a012c00702f606c419a8359035a0fb407f8269010201f41ce808d0b86171c350874f0049053e1ac81ad02a619ec0c4811d022f0fa408b411d86b209a40408cf7073a455c0994113800e06c419a8c1d088e1104081835901fe1a5412e938f03e6044c1f88213052208fc45981e7119903e600381b1026e039460e843b08820e7424380cf8a16472a062c00707d21a540d887a7066e0ce419d80cf073a258c4df84870cfe1a044fa859d2075024e0038093159e2ca43da899d21922be4062809316424cac595800716522b3c3da899d195e43145d589ef221e432457c899b1892268c6058285156e4ccc064d02306f5024e00387710126011c06489fb169a2b541ec8aa30f6a01144ce82ab219248848ab8afe8193024c02383c70192183407c8117010b0f6404287b516da26744d18cef18ba432465e800502fe18e446e8af722ae2a6a08bc00f022e014207cc0070126011c06483d90c1a0f1c5558117000e2d5434a8b1907b22aac3f78a0b0f6a267467780852106455c109835f160e03e4872411784aa04742488fd68193001c9958add13be2b7c56685050f6a456c4ce89a313361a043d18c5d195e20745e78c49271e17e43eb87210cfe066c41688c7022a3dcc56b4093800e1dc404989fb169a2b5458887b91c3626744cd89a515fe3174657895b18922e444a787d70fa64cac21d84470e2624545a78501231e1a0433f86750bf2032407291cb0da2088c5754093a656001c0c187b9133a268c4cd8cef0be22f3c624814f01261414013809516c62d5434a89f505661e9c08b414f8306065404ac7b9133a31742f88caf218a053c67780270129053e3d2814e832b001c3dc899b1722267462e818314162d8c58c87ef00e644bc7b98af30d02063430a8195026e456c826867f0b9216620cac0071d6e2aaa0c6c0072445060e003932b15ba277c56f8acd0f723874282915b133a268c4cd86810e421c7c64f87a30f4e172c2e48c5d179e31245c88dd10bf219fc0cd88c707fa164c56b85e7155e453c7b98ac882ff0d841ae8cf31bf9024e3b8932b0f72267462e8caf0be2024c862817f054e053c04ac0950f7105fe3dc899d0f4a1e9c0674093800e1ee44cd8c4913462f3c5058b6316aa27d404981178d021552049c00716c619fc3d38337066a045c5838af30c2a455c0498aaa829f1e8c34c814e82e31c4c0afc74f0579053e34b8f99054104d60038b07095a2bca08bc0070f7226743d387a5019e488a073c0e501ce1c8438f83fd0576219c897823f11aa09bc1d481c1022d049e3d3835f06c231aa089c5cb0efe0d541f885f918ce4de2081c44901ce3072078c007031217141ac81290d2a06c412e868b019e24e44b189bf0d1a27d42a180f1076e22544d98955218a2eac9bc83f081e3171434a825d066a0ce419d852907fe18740d184ff08de08647628cbe819f33bc62e8caf225e24948628bab06760d541b385f4818b0a1430640b18b9e174403283f1120a17b42848468815305fc42380c8810b02a405886950f6a2db44ce89a319de317465e8005010a38ac2e288dd161902c65988b130b8a456a054c00725262c643f78b550d2a0acc4ce8034812b267489780848127001c1ec87bb13462f3c4ce912f0be2317434a80e514162ddc8c985f5067613fc0bb867912e2227c4848f7f198a0bdc0f88da31b8e0b3c39240858f6a267465790c519de2db49bc83f10efe3f5419d835521663712022c0450f6901f603e8219071a274434c869705761c7c3c48f9880fb086439084471da501ce0038c5d19de2d3458c8067800e4ac4833405d84460214558404580122672012c2bd02ce33b400dc55d0c0d003e19786e71a79001e00d800f004a2eb40038359011a19d42af8bf70842098c2b493890aba0312012cbad0125003e02e817b004a09a402282150036119407f807d03fe06bc1ac800f052a0e7433a8073012a04a4033808c812b1cec054407388ca01f40d78359004a07fc13482150f4617140c4806702521cec1c5901680cf009411b400f803600941a48067001e127c07887dd0bca15c41fb90b9044e09cc688406780360174232807d035e074a02ec01b04f6001a00dc1d100ba01f400d405d800e2eb4003805d000e4cac40a8045008e009408a87b9133a31743948f4302250116022827b008a09e40228bad0ffe019c01280731ba6183433a8b4f158e2c240938b2b0b8e1edc4ce8c5d0be238ac355881d09f62ecc810835480e70174022406780fa011672e800706b201141a38025012a0f8423281350cf6062408181e504790116003801b808a006c0c440458c2a01ca012c067008a0094058932b167102c602280b1004a4cac21240b18162019c02288150186144c1558af5008e030c0228bad165620542898adf141e0d641fc829f05de2c243dd85ab133609042398c008163) (ReplayFast.packedGroup 6 0x121c81d8cfb013e271c118812d1146005439c80f589ce13d49298b7481e3186477540ed800e2d8c0108b550f6e1a544ce85f119de2b745058013256213bc08a923908ba1c4c2b983a7066a2bcc0c685d90cea02a49aa8585087d039e2f9871503ed039639087d505961ad206fccaf051e1a546608689118d035600385f119de1a54505851f0a9a25d40bb8925206e1efc1098e0517d5009619a8d1303360dca010c007004a00845a685b9193e110414b8afe804b00943db899d195e24ec00387b713362e4401085b90026018c2ec815715e60cd4064853727663cd2064cf6312cd018e003816880bb001c7064025804a00842dc87b7133a4324995829716050096003802126562d6a010c021004a001c3b882c4804b0084012867500c603243db899d1346266c65790c91cf631241248bab15fe19fc58885b510523874389871b148206d402e40c980423a3c031c0070cea00843b88025169a032458c90970cf62cdc00382650f6e266c624867f1722268c73d899d11d217c4505828715e60cd475d9111010e143445288c310fe0a2c58380d50f060b5402f8063023103563898719057a0b5442d40c9800e00845a687b7133619fc33a899d0d422e444d18cbd1cf617c43b88013045e009408a8ac5256249ac58c80e3212e19ec59b80c90c66189c28c85b1000e3f44505915715e60cd488886831a26179c0cd83fd074e2202064c00716322b1429388cb1cfd03160038b1881271c6c70e404997223582010c007004a004c024802116c62d7458d87b5133a268c65790c918162eac58483f9000e2d8c5a790c5141e2d745638219221e11b44619015010a4d8a02ec16d0ef10086024805d0042001c5a480931699008602e8049004a00840498e1d02c6280c390871f050e2bbc3db899b0c3631245c883f10d02088c1b140938f72267465787d3065e1b9c389857502da16ec7444021800e0094024805d04ca004c5ad811715e606343dc899d1336024c6778c491722001c11186810d7a0254583815f004215dc423409588ee277466f833f08f1024e003804900ba00945ad811715e6266c6248b91000e1a043898b5b0d7a024c0af8b068127088c23b8820810b057c3958847174e15dc0f180ec80fb1574388405d8092017408a8aff000e2d345a481711c390176003802500ba2d6c5018ac10f6e08644ce89a3133632bc6058c49218a443c5d580c880bb04540248025010a1ee44ce8caf00ba1f4a010c15f006e1cac4238489056a008202ec013045e1c4c390871f0d421d3c0af836b13ce1edc3d8899d1346266c07a895b181631245c8805d00fa2b82042c007022a004c024822f004a2b1458387b7133a33bc04284ef20521e9427a82d702be035442385770c2102160038171160d0126024867507f22d7203ec3fd00f902063898fac8093491c0038025002619d45b187b7133a32bc3e9800716c62b1c3db899d0d422d743a787130e12154c657910f218a283c5d5846d1186268c60582190bd6405458d87b7133a33bc657910f218a2eac271887f08d6248c2f890d504323e9c024817700060b5c3df8e1880fb29c433f85e680e306643ef402595aa00940038e3515b90096003878b0f6e266c0128adf15ba387456c8b9118922b2435e87130e9e0af45658dbb08ee44442744025800e2b7456a8e3515b2045c00387b7133a32bc56c8add1ba61f4c0038add0e261a843a780711076472a009c007004a03fc0d8801303fe05ec15881ac80e7111c10d90da804f179c0b9858f137100960038013084e001c0098025004e27ec5a68ad516922d1c3da820316da267462e8caf21922ecc3eb8f2509e20d94235807d01860aac0399221008e0f648ab8aa280fb171c1bb4073800e2d244d2894f169a267465787d313f60ff40dc8909133631244d18bcf1cf62d3c97a868118a619fc52082f520b2019e8028246804f004c012807d00ce009c042804680cf001c009807d004a282c5ad8b5503f62c62012c0070d7a00945678b2900e6001c0128b291642004c014ce35164900960038013004a2d3456a8081000e2d345a487b91c3626742788caf12b609247928029052e2d3a014c007169a267465787d70876266c624867f0d02290475d8aeb0cea019a012c007002601f401280290103011c30684ad211a13c2014c0250026009e04a807c804b001c009807d004a011c30683d9155607340134025800e004c01a899d16b6282c03e802901860092014d12f124617c462e8cef0b8e00ec27d84a90ce6413464882df105613fc8d090d10bfa10f443e891d06350096003801300fa00d44ce912f133631245ad8a0b058a19fc0128af3066a1a0475d85e70f1e1fbc01440258026009403ec00715ba3a3c56c407387ae0f34846919080cf26c41498f2b056e10dc9a54027800e1ed44ce8b190fde2d6c949849511f20acc71587170e321362012c399004a025400387b7133a31746778b19050e019a012c00700261edc4ce8cef0be2009c4cd8c4918ba025458c87ef16b62d8c0399293166e04d42fa82b30d161a3482d80df04e9004e99580070026011c1cc8093036205ec0a980ff04ba0d6401281290d2a06b41f68069024e439404687210e3e172c2e4811d04ca01f409983df22ae23841ce83410bba26ca03ec6950cfe0394752892b126231245f78bc513ea2fb4340821307fd)))) (q (q (q (ReplayFast.packedGroup 6 0x39ec2da867705c606e47808691200a075447e813b06260c5426583f3157a0fa4575406780062b54010800d168e2d245a787c5000e314c5a687b7133631240e2899d195e09244d18bcf1cf627ec33f867b175605d4520846b20b20bd46038066801b4cac0064061800e1f4c5a6400d80062d3c0069220806703d40548ba7267610cc15782d100f215742bb805a801b000c5a78675000e000c5a78b4d00422d1c3db899b189219fc56a899d21922bfc5c880130bb218544fd80f5015200945d3892715d64f74006816b22221a6c34e85e7022619e2012c0f501524d52006c00700062d343db899d195e00845a38ad5002617ac57593dd001a111c3ea82cd0d0500360038b4d0f6e2674492899b189219fc0b58b912222143427085e7113621846578bab134a253c4d18bcf0be229043e98019043e344c05b80eb0bae137c8c781030d85000e0038021001a000c5aa8e3526562d42001c0070066027c01087b7133a32bc00685b90186004c00186710619000e00385eb01861edc4ce8cef16b6470400288e90be21a540538061004a2c1c19b8d6b124a2174001815a804b001c06187b7133a268c5e785f10d2a020c5798335132e0094492885d0426175433c82e2814f001c3db899d19de2d6c8e0800513462f3c73d8695018617ac0538337124a175405885b30e2e4c1405740b18f6e267419b885d0d2a249467791c1134a253c4d18bcf11d217c423583fd02b624041098df100061adc28483831a2a07642f340a7800e2c1c67791c10d2a030c0418af3066a265c49285d5014e16cc38b80af951a14b48618782814f0cd434a846b08da1efc45d82130a41027e01080330f6e26746778005001a16e406187b7133a32bc5d5869519de0394864899b1722268c5e7814712764b4c235846d0ce222ec599808301ce2bbc3d387bf042608fc79783a911060be41524083869e134c8ca4033a65600360038021001a00cc5aa8e3516a100ce003800d058a00843db899b1892268c5e789f50d2a330473d899d1b9600cc7368b5b0fea115c34085430a3e22fc48780830816120419a8c2d124a12149bb4083800e008400687b713462f3c4cd8c49058a1a5466089f5002617ac6e580331cda1a04286867b244619d411786c50fea48e49d18265013e11dc06d4033800e0b1409387b6801b0084009800d01aa1a543db899d19de32bc00280e501f2432409a8b091756051c0198b3908da25f41f8846b0f6e266c4d18bcf133a17c434a87710bd6020c2e185cd0162213405480f500064d5428d8af48107249461080a702ed00ce0a387b7133a32bc5d590c916121a5467780e5000a266c5c889a3179e302c2ec8139010602bc56380bb00662bd205dcb990482108a057c69504321e52041c6950f6e26746778caf01ca2eac0a3846d12fa23dc45d846b07e2432434a87b7133a24942ec861510c62c244cd8b9113462f3c2f88cef0ee217ac152811d158e00cc57a808308e211841d48d710b1608fc05d874b1eb217f2041c08309060ea46b8823f01761efc2fe80a901ea135c0e34083980e1a543b881b501063d7c3a58ccb0d863cbc26f852b0f7e17b418080af108e15742bb860e8067121c731812d1ebe00ca0a3c71f1c3904e619a8af5090e0ccc3db899d19de00144d18bcf18161a54235846d07fa05dc4be84d720922b1c10c879509ae1edc4d18bcf0272179c2928eeb1a0a08c439c83c5199604aa09cc771036a020c7af874b1996108c0959128823b1e9c16b811d027904d63db8021024f267467780050d2a32bc072899b1892268c5e78bab01d903d62c2872b087d00ce1f48033207603d400a411d8432083c61b88d309b617b207cc00d01aa1a543db899d19de32bc0728021000a266c5c88c4913462f3c00985eb15be33044fa811d0b861e9c568861501f23a4c56587d7087619d405491cb124e2b2488885e70a1a049c44d84e104ca087435b84db0226175a093cac90f4e2abc287823b075a137c05d85d6823b2b7c06a80210f6e26746778005195e1a540068013124a0ccc56885d901f23a4c56587d7087619d40548433023311842b0842a81f32b7c34a87b7133a33bc65780e5133631244d18bcf01db1a0426340d5801a00845ab801300422b5c90f85d90f6e26744cd8caf219231245c8910f17564314580867501521a0433f842b13fe152c111935515d9003600387710042004c2f58add16aa2d8c34a87b7133a268c4cd8cef179e31245c88cc113ea03b40c686150bb2027c3d380d5081619d407c8af322221434054800d1aae136c2eb80b7181210ec4938113823e02ba006c0070f6e266c624869513462f3c66089f517221e9c888851f12ea143427088f110ca267467785f1206e26944a78a0b0e4a01842268375016e04f400684df231e3414081c1390fe635c207cc3e90756271a06ac00716aa1edc4ce8cef0be2176404f87a7206e268c5e7899b189227d434a8cc1172223a458386810a1a021c43f88bb01aa2bcc95b89dd191a19d411f814a81ab001c5aa87b71336312434a89a3179e33044fa8681010e22ec286899d19de17c42ec809f0f4e40dc30a8265134a33a447487710bd60e6406a84e103460a8c28c84df1c06175c55580b7017a02ec84f8147083e10ec0ea8471266903562e980d4813f001c5aa87b7133a33bc34a8fa9124a2c1c19a8af307d2) (ReplayFast.packedGroup 6 0x864134820d0e2a003402383c7002606b403683ae81af000c0128138819f11445bf406d86263662011c28704d1001e5cc91008007035c00180f902ae008c00180070043030c3fb805c800f000c011818d039a455c093400381ae000c06785b90046008430684ad000d000e0118003008e0082001c023019e16e424980030c1a095403691df0eda22e2085c90b13dd033e0858ad10f6a008c00180470c1a12b4012810b019e06aa085c10b022a000c023860d2716184a085c02300060a1c02340578cfe015c2f3408582162012011c023010a03e40abc0eb07b2000a042c023010a10740014085804605dc04285b90186008c00181570ce218220abc5b90046001c249916300cd0216012808502ad05de3098002810b00940d5802300060f649654023810a008c07c860d000505d68ab818c804702140ba8023000505d6042817502ee124c1f5834f100e1c047738261069a332a0bbc08502ea16e430680c302ee06fc3dc4177892617ec89e91e482eb021408a81750c1a2b2c8ab8ad082eb00940d5817722ae2b448ab87b9133a32bc5d580850382092490f87b90cfe268c5e78e7b0e7619ec0ba868113e62ae438280651fa208e448785b5048d0706012816282ef00940d58085022a0e6497c935d18a619ec238926512ae1a042fd82e70901021604280d7808e000a042c085018616e4249801301ae0d3c7738117869a200a06bc05d037e1ed2009cff30025021601281ab01ae0214568802515b2277c8ab88d71595035e13280c501b6009407081ab0f6a064c0ca89a30656266a067c99d21924a8a042c02503561ed44ce8085219206d48ab80a58cf605da042c0250356029c07080a5031900ce4cd8c4922ba268c73d816307123b72013d35b0bb6054a012d32b004e0d640068025008e045c217815307aa0e641878012804f00940068047022e18342dc800d004a011c08b860d0c2604545658adf002619d40424025a656009c046802715a20034013804700261ed44ce803301aa2ce48648671004a2c22019c18d0f6a267486492a30cea0092013c03302520d640068047002603fc7f9867502a6003409983d504d217642f5825d020618540238399035a009c1ce848700ce033c8248563174e161421640278d2a19fc19b90c90882258c4df89f50d02179c28688b5004e26cc4d68853112e30c427081a310b2035c05e837904360bc2019c0330f16003400981c10c26011c1e38007069e00b4243806720921a9c7af8565196e114c0674007800e3352019c013038e277c56f8ad501f24f1c56b87b5133a268c4cd8cef195e2f3c62480e501da00cc56540ed995e3a4c07641c78026070400687b5133a00cc00341c1801a3fcc02341bf933a432489a402d893600b20ddc9270526067a0dbc5410152067c2d0842b0af22e9a067c48722ae033a0cfc0a9085615742b082d1033d025612c840280e7121c70340558e2a24ec4d983a30d6a26d473d8d9b1b320bb402a400d800603fc0a9800d012a07fc0db8129020603fc0ff8715018624ec4d980730fe206b40dd8a2d052e0e720ddc93b136a39ec38a8d991b360bb418c88bf12ee19cc3a641b78186040c38a893b13660e8c4da8e7b260a33346ff8de10b1a06b402ac5b500a90256995800c804f43148878bab07f90036001800d011900961178024801b000c07f800d0272054c0db810306b207fc38a826904321f642248447087602541ce811904ba1f4c4d989b5135a0e8c73d8c49205206e410a8ebb0d02009c1fe8503035906e6243834f22ae472c2188d49037a13420dbc0ff027202541ce81ff095a085419a826502061c541ac81ad0fa626cc4da89ad1bca01cc73d8c492222366c6cc8ebb0e82093a04ac10303fe4b3c8648a2d136623544df826907460a1c1ac81031c2e1c5410a868120b60252033c34f1cc60d44921400d8006004c1ac80670006004c07f800d02520d640a98103073a432446a81150dce045c486821504622772003c007094d06d600393a2815b001c056407b800e01ea0d9c00705f506c600392d8835f001c18641ab800e0b120d4c0071d69068600391dc833b001c5284197800e188a0cac0070a79064e00390968307001c698417f800e1fba0bbc0071b7105ce00381a882e3001c2134169800e13c20b3c0072585057e003908282b7001c9334157800e372a0a7c007131904f60038efe8277001c28a4035800e00d209cc00706ad04d600392b6824f001c91c411d800e282a08cc00703e9044e0038af28207001c0d840f9800e2b72075c0071555039e0038b2881c3001c5ad40db800e2d5206ac00716c502de0038b368163001c33740af800e1cda053c0071699027e0038ac48107001c583400d86b217ac00680678cea00ce2ec803301520462006c0070d2a054c0d8825d073a0cdc864844112c626fc66089f50d02153404385e710c622ec00680670faa09c43ec89b3135a0afc44b8c31221a064c09e406788820cdc3908061175626b460e87a91862064c2c8400d800e06c40a9839d0882097400680610faa09c43ec89b301ae086c1d1852c80c31c841fd400d88820cdc0708c1c8007001c0018b4d001a2d24010806701862b545a387b7133a32bc8648aff002617ac030848d1622001c5a68c9f08761edc4ce8caf13f609240498bab08d624041fe89a5129e266c5c889a3197a)) (q (ReplayFast.packedGroup 6 0x4dc078800b01861edc4ce8caf21ba03e408a811103f2051a08ac003001603c406183f701e604520a3c7b7133a33bc002899b1722268c73d8caf18ba03c400580c30fae3a4c0b884430b8e01148b68bc119220d0c2da83fd15d61e9400382e281f303e458841158f6e04464ce8caf0ce206ba07cc93b162903ce00180fb0c6641148f081610b06459c1a6819c81e34cac00540ed87fa0b8a06cc55d0859035e27b89ee81a3278c23d8aee817b15748d940bb93362e44624899d08ee0612042c6810cfe0cf405e8b8680773a14001400b801606340058dbd001a00ec005808516ae283c59c8b0915ea1a5419e87b720d226744cd8a1d165633bc657892517222b1c07285c30b9a03c411f884d113238945f58ccd0e262d746e480d6810b002c042921e807700ec0058dbc8077002c12b803b00161a543db899d133633bc657800501ca021405d8f15165627b444a8e93068a072a05dc00b010a2ce4001834707c23dec0d588470ce202e48b984c5245e01e424e81870b5a03ca05cc22f0b0a0572042c7b7133a33bc00283170075019618e8e2080774a94005c03b0016185405c4047801a1f5c1dd90468077003400580470f7226744cd89a518ba32bc6248b91129e00ec5a38b4f15fe27ec5758b2111e61a0446b867f067a277464687d707961f3c042403b8f72266c5c889a3179e26746578cef0016011c01d8b57165606ac5078b0915ea1a543b88e93028e0cf4072806507e202ec492897f01a21dfa01dc7b913362e44624899d195e002c01d8b0115da0a3c7498681028e19fc19e815280771ee44cd8c4913462f3c4ce8caf19de011c34a843501ca03b408840318b8e411c4f680d90061002e023803b0106036c06a80a701ce1ed44cd8c4911e619fc340854d180e179c4d18bcf133a317467786750d2a047430a80f90e720684074809f00c2002c38988470f1e26a40c78f9907f903a606d80a701ce052c13280a701b61a541cc85190d8e068c06281e902bd00ee001803b0f6e2674677800501d22d3c57f8e1d11ae1c4c33a8b4900c23d7c3a9860081d3003401d87b7133a33bc0028caf18ba266c0238615022a2d5c5958b09158e3ed434a93791d26138c29f886513da24946ec8c91068a15b4074411580761edc4ce8cef000a266c6248caf008e04441478e1d1d2619fc0a386750e261d5c740806180060f841a3836b14361aa4384870b0ac2080471083bc8077011c3db899d1346266c6778c5d195e32f45e78005022a2d5c59581ab16122d3c3b88e930d2a3874072806112f205240a585c7007601144f6856d1921052e00185410a9217820a4c6950a321b0c17b8b1b08361d2a08ac003008e04443db899d19de00144cd8c49195e317408a8b47164223cc70e8e930d0219fc64f85e70876110c1fe8573029217e208ac003008e04443db899d19de00144cd8c49195e0f8c1478e1d028e3a4c38986750cfe1d5c2a087f50e720dac81d8e21063a158409d8eee822300343db89a5129e266c62489a3179e26746578c5d036a2c0457c8aff0ee227d43e9867f193e041c3408542817b453c29c40478c2a011c05c80bd0222052c8ce41118f6e2674677800513362e444d18bcf195e04540888b5715ea0aac5638e330d2a0cf40a38e931f6a37ac5df83fd0b2e207a088c7b7133a33bc002899b172231244d18bcf02ee2d1c55e811115d505de657828f02ae2bb40a38e930d020cf48a7870482af32bc009411580061edc4ce8cef000a26944a78ce9133631244d18bcf036a2c045708b0915662bfc3b881f304763ed40a386810cfe228c46385430e72063c4908847193e0dac21d8199033642d49128a9909d616da05cc11d01b6020c06a80a7022604d434a833d03e61edc4ce899b11d231245c886750fea337c34089dd191a021c28680b9097e22ec43f867d007a0afc6e240bd808e176408a80bd0297491c3db899d19de00144cd8b9113462f3c64f8443088a19d45ab8af503561a5419e8771028e02ec492846b08da1efc4be80d0817b011c2ec8615000600343db899d19de00144748caf13360fd413285eb02962d5c57a81ab05561a5419e81471d26039444a84e308d611b41f884e1113a22ec10e8beb0d6e1c4c33e80d7111e10ec05e82f082971edc4ce8cef000a266c5c88c4911d232bc0ab8b4715d623cc33f8681067a277464684770bce08fc1618413116a052a0abc0030f6e266c5c88c49133a32bc1478c9f087611140c387b106660c5c57681470d0219fc0a9d14f13fd049e00180fb076215dc2c283ee822b06d458089e716122bfc34a87b7133a268c4cd8cef195e2f3c62480e519821a04463818f193e10ec423867501af000c1fa8187065e1ec47a290b5065a15745e882211fd5011e2ec804701ae01b207cc0030f6e266c624834711461fd411884710779035e00180d5068e131433a8022808f011c2ec806c812f000c0f28c7c80db000c1a38f0d1e62023c92d404780060f8c1a38c9f0876025a013c003068e009626280238b0a02ca009c28f01d900361ad80038026000c011808d001a1fdc0234023800602340018013001a011c012802700450096009800d008e000c0e691570649004e001810301ae030c0948025001a07fc0a980ff0d2a1c5449d813106d226b41af8983002606242e688948027000c0a980ff004a07fc08181290262) (ReplayFast.packedGroup 6 0x18e2a080990ac210ac18e813b034a211c104400f80061504004800b00020f1c09387b502f226744cd8cef195e31240288005001e3d14012873900c341e43fa867f0495009600190b50aba1eb41978f6f00fa1c244d58ea7060e1cac0b9878d0535003e01280028013002c3b8800100c601843da899d19de00140078137012e002406c400f8f6a491c007867507b62b1a030c063001600041e3808700c101b62a08f1680c3000c2a0834700da02cc2a087530ac2018418e842b034a211a059c4bd1c42008445680c0810f000c2a080630fb604946c18407040a08043178a6d092d018e3da899d18ba018c923867504fe000c1a384c500ee0d4401088f50ea6156c1044085800618cc262914b0b064782031c00300020d1c1a88021065e0f1c2a0802700be060431386290a6240ec09583b9044a3faa02fc003068e0d442a080210fb604941c9862f0a62169407780d302fa0fbc03b840d007b070c05940218006490c25e400f93ae26744d1899b179e31246578aa5155a3a4c06f400b801a1dc40008b011612002c2258ae107a62bfc54c86950f6a19fc0f9899d134a19d487e8cef18ba253c093868115f20b942a181068017000c1a38001078e19d42a087b11e8a1a9c50d812b20760d4401384bd00ca1d4c2b0813b03521cac1044001801e0004031800b0002003c06280830042044c19e87b713362e444ce8c5d007a24942e18003019247dc5db403d8006185405380c30d2601ec1d988ff23ee0322007c001001e038406a8083023a002c05387b7133a266c4748c491722416c0428113026a0cf45c389dd191a444466f87390a1a021c2a6887f114a22ec01e82450c861efc0f7841e807b0cf401e81ef05460b0402f8e2c810b000406a800f0176002c0428685016d02160018347010a0a1c07140bb8016000406287b7133a029c0c280e700060d1c62e8cef07c205b4389904f1af64252007c001014e020c00580bb018a1ef44ce8c5d00f6039c3de89a3197a05fc06a8681031a150400781090225003e0628541005e049407580510302003c04f8f6b1e4502ee00080d5001619d40bb818c802f1b9c197804b002d00ee8fc803a806300343db899d18ba327c1dd85f8805f000c1f083470782325431784911a65005e0018145005d001e625828080030004018815d002d0006001803100161edc4ce8caf0d42001c0718b6b010a00043b086dd02be1f4a000c003001600c400380e316d60004042c0030d420f842d780dd1ec232541df812b0ec62092003c00b00621edc4cd8b91134639ec4ce8caf18ba005c143808521ba03e43e981a302e2327c19e8e931fda0b3c63a86730cee2f042da800714810216001800b050e176435087b713362e4404288ff258e269c199853501920502042c03100160a1c000c6150f6e266c5c88c49133a32bc00b800b0d7a06ac86e80d10d12021464680bb000211ea035cb2b0d0a2c72018c0310016192421280168063002c03586490ee2005c3db8e1d133a266c8ce8c5d195e1f5c16780d90b8e0c840228031248d036633a8b2a80d70df4005806b0e9e000c2ec86a1258e043438589a7060a1322035c6a10dce0cbc656857d1d11005e3db899d195e21e40c480c3002e002c0b680f100d502160428aee81af000c06c90b480d71edc4ce8c5d01ae06ac0b4867b00d503c6005816d0186005c3db899b189203c40c7873920f238d427640f18006002c05c816d0312030c00b87b7133631244ce8caf046a0dac39c84ed0fa603c40d541898006005c00586a10a8206440c48003012208da0c8c0030a82002c00b86a1033606420d1caef1c6a2baa0cdc0030016150400b86a10336068c8d941af8006150435091b28347030c1da84ab0a2d066e001854101861a8405c82350a6a0ed406c86030c4d0626676801b2365005e3dd899d195e21e40c4800b03361d3c35087090e1605b400b419b80161ee44ce8caf10f23eda0c7c0030d4202e4385836b0b5a42d493480fd1282023a037c0030e9e1a84048806e83130df4001800b0a821d3c350836b236505b600183e1068e01040b6826c817f000c2a0874f0d421b9c54082a91a1220948d790b51c16161c05f4177800615043a786a102ee3d144d384c9104a1574373830517bd06161178177821a000a0afc3051e0905763db899d195e058c3e987150831047e00183e1068e077c1c7411593da0d141aa40c780060a4c11280c681e31c5491040ad9f422d72055c6750355010600183e1068e05b471084bd272a4c5c1df809b04b60054149811f0081028e117806c8127028c001406b8f72266c5c88c49133a32bc59c8b2f15ce3a2c1478681221e3a4c23b914f07fa337c2f3400b81e2002c08a806b010603ac06d80e10f7a26944a789a3179e39ec4ce8cef023a030c0538695012602b42ea85d3018a064c1c184091a2a3d6c0ec884b0e3235dc8d040938006036c24980ab04623ccc451406b81e2002c3db899d195e43740a380f90f6e2674677800513362e44657800b01863a4c3e987d7059e01ac049893b0ce60ff45a38aeb103e3da4171406b81e21edc4ce800b018633bc002899b1722268c5e787f116922d4457786950b120cf42ea867703ae2e640354147801a030c33881f9035d04560a3800b018604540a9c0e70b8e05fc648414b8d2219dc47e4149940601145924147801a))) (q (q (ReplayFast.packedGroup 6 0x2c07181ab00020f1c1a38fe508e21fd439c8013013a46f436d4013800600240d58001078e0d1c7f284710fea19d409e8541045a1f12003c00b0002001c7bc803f0025016602d92cb07b60e02003c059031a000c004800b00020f1c02c87b5133631244ce8caf19de06ac07180fb00da01d42258e930d02058c003905b082a015a03ac003068e16bc92d406d80b2002402fc0a503550166001800b208a47846c2858322e6459c08d8bd10441009e0c18b1a8017002c004818d004e06aa025c00301f6028400dc003017213141f7857701ad002e02580090002002c02692271d1e069a005c0090096002c0d58265026e01643da81691346266c65e8c49003604d407380c502fe03840c9868119be416c51185508037000c004800b00b21ed44ce8caf009602ac00d805f0e263a84021405f8a961a844cd8c49133a32bc384873904f9006e28b801b035d016600185d90c661304042404b8006002c00481ab068e46c48e684710f6a266c62487f50e72012c8de8f0e80970634013c1631d1e4882005c0090002002c013803382b60f4c0cb4027801600240d582650f6a00cc0018051020212ec0d5867505260d1c1a88021004e06040368d44802f065406d400b801206ac00580170f6a266c1058c4922ba11dc95140178c2a002c0048137035606d40ad84770f6a19d44ce899b0cfe1a040938cef195e31245c8814f000a04f43fa80590f89002e00b80090356002c0c64017801202ac02f40098012005c000804b005f15bc10583d121a50026004804b005e0632025c0030002005c0258f7900120f1c04e856f0cea15043a780bd010d019604f83d10225013608983d301d5012e00483f90cea02fa017c32f0dce020473440178012000400b802f0096035400987b5133a31746578fd30006372424e404b802e063400487b5133a19d401dccaf10f205b2017c003068e1b9c12a91c9065e051436f80931dda13e200bc00900020f1c01d804b0eb214dc6d08e6f002e004c092802e8097000c1a3804c802f00240008017078e012c0c0867500ca46f403a406580060d1c1df9395192a01b412d812a8097000c1a38ee70fb6049412d8e6f234900ee373832f0095005e00183c70bb2005c01d405b813e0f6c075403f8cea028a00bc0030122005a004c009018a000401f80eb07b6027c05383d3022603543da867f133a268c6778c5d179e1a0402d807b01d2063202dc0030012000401f80eb07a6044c1ed809f01aa0d1c2628675017100fe004808301b6000401f811307a2027c053813701aa04743da867f0cea26744cd8c491722063433d8681024e0164073403f8012000c06d80d5031a1ed405389a3179e19d42a4401f957a0f6c5514013958e0f6c55640098012004c01f80010ade3de43da899b1892487c4d18bcf133a33bc225801f000a0f440ab8aea807f004c0048265007e1ed44ce89a319de32bc5e7801f163600145ab8b0915ea2ce45a785231d260cf434a86c71faa03947d7823f0f3d007e00f87b4807f000404b8a9907a62b8200fc00d1336312490f867f134a253c4ce88e9195e33bc0008137000a4a8c74988f30d02150c36888df05d20f74382833d08ee0b0a009c01300121092009c009003e004c5848b57158e1ed44ce8caf1d26266c62e8cef169e028c34a8fb51e2a2cac90a81151fa9004e00f800900021ed44ce89a3133633bc6578bcf1892001401f92a301760f6c55f8013157900fe00f80a300020f1c01f854b00061cac03b83471dce3d7c22f82090132016a01fc03f0aba158402dc0031c42048425e88ad26d500fe00183471dce3d7c01f87ab060500fe02d842c803f0e640048001078e007c5ab8b4f16122ce434a87b5133a266c6778c5d195e3a4c072803f001e2ab478a8b2b242a27b42518da4807f00345078265026e0f7458d88e11f5e0ff200fc00900020f1c005800f003e01dc395854b00060d1c1a8803f0ea6082200fc0c700fa007a01fc24d007e019203ec55d0ac20196001834706a209343fc84bc803f007c02dc0b1034a10aa00fc00300ca016c04d8c94801f000c1a3839b098a161430f80cc801700341328399000204dc1ee88df11c223943da888d133a266c4d28cef195e31244a7800525461a0474981dd0cfe0ba42a183fd11e60a3c5a3400980020024007856f0cea003c00480011ef21ed44ce8cef000a0f1c65780531336312409b800b1d2602cc03087390a82018c03e801f0a7618bc0918879257d01f62a0807f00fa021a029c0030a82014c319914b23c23df40b285851b0a459c03c8f5f1355003e004800b0002025c09b800f0f6a26746578e93019219d405940c98006185400083c70766021431980fb23c21eb40b08d850fa63d7c4d58713095d025e3da8179133a268c4cd8bcf189232bc749868101760f4c57689e3012e2baa05dc681195e3a4c55289d71546025e33f810e801f002c004800f026e1ed44ce8caf1d26025c059c00d19de00146578c5d16ae2d3c57a88eb16561a5407290990bf24de4179409780121ed44ce8cef000a266c6248caf001e002c33f809701661ce483c824b0fe902ce00186a9003e150403180870a76152c313862f22e605549db40978006150403f842b085a04ec0d287d7108e10ec77b87ad0d4e03bc92b407f8a821574536807e810f10ac21681a5196d01f635386ad00fd) (ReplayFast.packedGroup 6 0x1a843a7806f005a3de41be825901a20bac23080c500b60252002c005001600360008009006a00c404c848d2682033c79580c48017002c0008005006a00c42468f2b019e062c11580d2800b0034055800d00be00340058011029e1ed44ce8cef000a26944a7899b1892268c5e78caf18ba43f400487d326e2016416780010062065c08c81b90d02056c01c8e351d76050c02b8b47003243d2008c001001600d4018801f005a00ac01180370e2615dc03c80cf055e11840088ed4801b00540068007003a01aa01fc01d01b100ce01a822f01ea02a45d380910b5a034a00ac009001600040168f79003e00c401a8f3100663d7c00a8e1d0e260bac0c5808f01a601d406285ad019e1c342cd84b0806700c4052848b093100360058009000200b47bc87b7133a33bc00281b7193e00247bc87b70002102c70e92470e3e00340cc89a5129e33a44d18bcf0cea1a447198aad16361514450402d806201cc2d680ae8017021c0058001050a0074061400b8002021c0058285003a00b402f401d8f6a2674657801d0fa500b60008009002e00c4063819e8017002c734402b800200240db80331c39007e24482b50179002e0008087050a002c00ec5c70002102c3da90fd19222674167802b0ae600fa005c0010016021c14282650012102c0db9371032e056c01987b7133a266c4d28cef18ba32bc6248ce9129e001400e86810cfe38d464f871b1d76153400f800d1082013c450401d8d0200e464f400b802e00c401a800b005a0204033848700f641248e58e6f19f6139c00e8583006d021e0438000816300d447f8031002e0332043c0c1016202d404380c481bf08bc000803501ea022206ec0350d421d84175909c81af00d411787b080231aa40a640038022000a069c395000503460a88002819b061c00140c987ca000a04ec09d000502d605a8002818b097c00140c182b2000a05ec311000502ee3668002816708d400140b1827e000a057cbd50005029618480028143360c001409f897a000a04dca45000502666478002812f2dac001408f811e000a049d0b5000502467aa8002811702440014089898a000a043c36f000502160608002810742f40014081a64a000a03fd173000501f68f08002801b00343ef407b88b2000a03bcf45000501d64e6800280e320bc001406d9992000a032c3e100050186231800280b703f4001404d81ee000a023cb89000501161c2800280870d1c001403d872e000a01ac349000500c62278002804f0e1c001401787ea000a009c3f70005002e00182250111002600180010012005c009800b01aa4c9c07380e1014e027c08e8035023226744cd802719de317462481130cfe03143408ebb0116179a009c00307ee113c0618c8f091a0c442d681bd072e132c07b81e10bc5002e0018009002e000499381370232009c3da899d134a33bc657894f02e2004c00f803d0015007e0068001081627ec5a487d30b6a43f479280710d21002e0018001001621e4008400b800a0ac4005801e8027004c58a8e351621009e00183f7089e121c26681bd00e5005e0018001264e0a1401380a7018a005c03a80c2802f009c00480d5000203140708265036612e40188016804f000c0009327050a002409b8027007a030a01fcc5d195e011a01ec1490b8e000420587b51d1e32444ce89fb1622140462e8caf008e1c743e940278012000401380ab0061009e0018001264e00243da899d195e26944a7899b1892268c73d8c5d03560a14132802700be1f4c340915721fa056c01c8715071233945a34039801a19fc000840b16a2041c0b585428063000c22780430021007e64f8e1d059e0004205871f0a0a00c2004c003000200e40048105003e05d4032401f800600040829327026e007a004c00300024c9c004803f014e03143da899d18ba00f201fc003000204dc9938009003f007c3da40398006000499381050072029c3de899d18ba031401ec07b007700040db818c8073000c0008105264e04dc3dd801f933a31743b88007003e30444f7401f808a0362004c003065e113c647848d101e4ba2003c0030002113c05481ba8003000401c803b003e001c02d932b1d1e002201dc0030072001c061800100760194664812500b900ee01e81370076018201ec0070002030c1e3932b01e600fa01cc001007a00e49138007009a3a3c99581a6807b00f400380c300da054a03ac5c722b501b601d8137007a018600380c302d21ed40a48e691d1e26744d2871b0e3a27ec5888caf129e16d4749814a807b00e4000803b007a069c913800100723a3c026403d8076001c061803d007f04443da403d8006028431991e1010a42d42728e3a80774cac0034039800e00e400188e7007500e6003803900771ed44ce8caf028d00e6001834704a23b9c00a8493101e1d743fd402f956e0f6c54e4013956a0f44571400b95de0f445604009954e0f6c56040078012002c00081ab000e016c7bc80590f6a2674055803a800f001c0c680030002001c004800b005e0d1c1e3805f04da027405585610ec645a48aa843b023d001e0018007001205a408c81ab001600041e380e30f6a26744d1899b18ba32bc5e78c490026019433a810b00c21ce401f813d013a1b74182803d0e1645cc05782dd007204bc0b9403f8356055c3e24013800600243da899b1892268c5e7899d195e)) (q (ReplayFast.packedGroup 5 0x46000812901fe099400680030016000434a8715018624ec4d989b51bc239ec2c680550359003e000800d092601b4046812d022d003600380010271002e003800103fd001e000932b06b219d4000808d0002000c002800b000e0604099817b035a030c007821506b203fc2a0801104d20f3c0db839d052a11dc024907512aa24ac4d6863920ce00342e485cb042217b2003c00101860d640b78013000e1504008809d0e9e005437180bb0db90056003874f0026027400783050e221c2c2a588470e5a01fc02691850079004605f8006801f000400180ff001605ec00383ed001e010438987d313660e8c4978db4801f01940218007019247240b6884703be0134030803c80174cac00083590cea05bc0bb8007a656001a004c0010119001e00083590cea00041ac8007000206dc0b74007800204a41ac839d000e08540048001000600140bd847701fe1a540d680690cfe0b240f581f30e421114005400d8002000c07f910f0002000c00280ff1d260a3c1f840098002001c14a8215073a0d64094800904d20034099808d0026014a006c0010006001407f81f3047611dc1e78a271ace23543a28cef195e3ed48878e9300171a044964009800202340938051002e08bc004809300ee15740128f5f004610ac03f8f0b039e01c2004c0b90111001e000808d0016001c0328043001202840108e21013e22b4042400b8002001c046804306a20084004c75300c5001e051806500860224011800e800b000412e400382060006003800d000a001c00480010016035433a80270006059c00a400b8012001405380db0d2a035400380e7023a000420580e1034206543da8c45038a26744d1899b0b2a2f3c62489cf13ea14742404009800a035433a803a800f0004004848d017a00140038031006a002c2d686710766034a005c00101620172004c0050366001e00280070012030c06a8001006a485c33d80b68013036c06180010062002408c819508e202f40238d4909a2133c00b81bc800f0014005932b03650016002800d000d00160008007000a004406180350d4203743b0909d0362332c04d84a10b4500469958007803e001c00480110032007401780291641006600080050f6a26746578018804f00c414982b7124e3cac2b589eb08c1007e00280110f6a26746578001050a0074000801990f2000a008c0050012000401a92170022006400f8cf1000200d490b86a10012427415b825b06e210dc14680270985007e0039371015a1c54848401980020014350803501824272008c0010022001200ac001003e032a008c6a101ad002e00080df0065001e005803f000d002e00080050012) (q (ReplayFast.packedGroup 3 0x140068097242d0036001800b000203fc00980c3001a05ec2e38014801b001400380010006002c00680130ec21a840ce81ad01fe030c3f8800f011a24ec2da935300fa26d44db81331cf6253c3488d990ce607641bf401596f606b2009c00103a6004c000800b000600460d6801101fd004e002822f002e012c045801b00a202e402d8089016601e4022836b0652020c369829c80230ac40bd400f8016000c000871501fd003635e8005800204a40078011001a03fc00280010b01001600080030016001434a8715042a09a40618131127607b41d28217136a26dc0bd84f5260a253c03e8133035a16d42818f5b01d9) (ReplayFast.packedGroup 0 0x2c000800300220024003800d01c6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468484 : (runProg 6 (evenMask 217) (s2468484,get4 s2468484 0) p2468484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h47 h48 h52 h58 h59 h61 h64 h96 h100 h114 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2468484 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3262 u111 111) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1418 96),Z2152⟩,⟨⟨(R u7 Z293 7),Z3454,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z978,Z4004,Z978,Z978⟩,(R Z1555 u32 32),(R u48 (R u47 Z2392 47) 48)⟩,⟨⟨Z469,Z3635,Z469,Z469⟩,⟨(R u71 Z1144 71),Z4084,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1704,(R u117 Z2738 117)⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,Z1298,(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z3946,Z870,Z870⟩,Z1457,Z2200⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3501,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1009,Z4023,Z1009,Z1009⟩,Z1576,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z506,Z3689,Z506,Z506⟩,⟨(R u96 Z1191 96),(R Z4116 u114 114),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1752,Z2771⟩,⟨⟨(R u70 Z664 70),Z3861,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1333,(R u71 Z1997 71),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3353,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,(R Z3966 u114 114),Z916,Z916⟩,Z1488,Z2276⟩,⟨⟨(R u65 Z396 65),Z3546,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4044,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u96 Z1628 96),Z2613⟩,⟨⟨Z538,Z3724,Z538,Z538⟩,⟨(R u57 Z1232 57),Z4137,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1800,Z2814⟩,⟨⟨(R u7 Z703 7),Z3883,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1372 u123 123),(R (R Z2063 u100 100) u112 112),Z3096⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3413,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3984,Z947,Z947⟩,(R u96 Z1518 96),Z2365⟩,⟨⟨Z433,Z3582,Z433,Z433⟩,⟨(R u70 Z1102 70),Z4063,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1656 1),(R Z2644 u123 123)⟩,⟨⟨Z576,Z3784,Z576,Z576⟩,⟨Z1272,Z4166,Z1272,Z1272⟩,(R u117 Z1886 117),(R u117 Z2843 117)⟩,⟨⟨(R u96 Z771 96),Z3908,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1402 96),(R u121 Z2102 121),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z3294 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3934,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1425,Z2161⟩,⟨⟨(R u71 Z301 71),Z3471,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z4010,Z986,Z986⟩,(R u96 Z1562 96),(R u47 Z2398 47)⟩,⟨⟨Z474,Z3644,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4089,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1715,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3830,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1309,Z1952,Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3324,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3950,Z882,Z882⟩,Z1465,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3509,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1034 117),Z4029,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1614 96),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z513,Z3706,Z513,Z513⟩,⟨(R u96 Z1200 96),Z4121,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1763,(R u117 Z2781 117)⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1344 u59 59),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨Z924,Z3972,Z924,Z924⟩,Z1500,Z2309⟩,⟨⟨(R u65 Z405 65),Z3564,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4048,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u96 Z1633 96),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3759,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1249 121),(R Z4149 u114 114),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R Z1820 u44 44) u52 52),(R Z2829 u53 53)⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1377,(R u57 Z2072 57),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z953,Z3988,Z953,Z953⟩,(R u96 Z1523 96),(R Z2377 u112 112)⟩,⟨⟨Z442,Z3591,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4068,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1676 65),Z2682⟩,⟨⟨Z580,Z3791,Z580,Z580⟩,Z1280,(R u117 Z1895 117),(R u117 Z2847 117)⟩,⟨⟨(R u1 Z795 1),Z3912,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1406 96),(R u121 Z2109 121),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3938,Z849,Z849⟩,Z1434,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z309 71),Z3479,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z4014,Z995,Z995⟩,(R u96 Z1566 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z490,Z3652,Z490,Z490⟩,⟨Z1158,(R (R Z4106 u100 100) u114 114),Z1158,Z1158⟩,(R (R Z1742 u100 100) u114 114),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3837,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1318 u122 122),(R u7 Z1968 7),Z2898⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,(R Z3956 u100 100),Z898,Z898⟩,(R Z1476 u125 125),Z2252⟩,⟨⟨(R u1 Z370 1),Z3515,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z4033,Z1041,Z1041⟩,(R u96 Z1618 96),Z2560⟩,⟨⟨Z522,Z3712,Z522,Z522⟩,⟨Z1212,Z4126,Z1212,Z1212⟩,Z1783,(R u117 Z2788 117)⟩,⟨⟨(R u70 Z679 70),Z3875,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1348 u59 59),Z2023,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3382,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z929,Z3976,Z929,Z929⟩,(R u96 Z1509 96),(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u65 Z412 65),Z3570,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u96 Z1637 96),Z2626⟩,⟨⟨Z555,Z3763,Z555,Z555⟩,⟨(R u121 Z1257 121),Z4154,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R Z1825 u44 44) u52 52),(R u117 Z2834 117)⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1384,(R u57 Z2080 57),Z3158⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3434,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z3994,Z963,Z963⟩,Z1534,(R u48 (R u47 Z2383 47) 48)⟩,⟨⟨Z451,Z3602,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4074,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1685 65),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z599,Z3813,Z599,Z599⟩,Z1290,(R u6 Z1921 6),Z2859⟩,⟨⟨(R u1 Z806 1),Z3918,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1410,(R (R Z2139 u44 44) u46 46),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3311 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3942,Z860,Z860⟩,(R Z1451 u61 61),Z2185⟩,⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z4018,Z1001,Z1001⟩,Z1571,(R u57 Z2497 57)⟩,⟨⟨Z500,Z3658,Z500,Z500⟩,⟨(R Z1184 u32 32),(R Z4111 u100 100),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1746,Z2766⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1322,(R u47 (R u7 Z1978 7) 47),Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3960,Z905,Z905⟩,(R Z1480 u125 125),(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u1 Z379 1),Z3522,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4038,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1623 96),(R Z2566 u58 58)⟩,⟨⟨Z528,Z3718,Z528,Z528⟩,⟨(R u57 Z1225 57),Z4131,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1794 u100 100),Z2806⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1365,Z2040,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3980,Z937,Z937⟩,Z1513,Z2360⟩,⟨⟨Z425,Z3577,Z425,Z425⟩,⟨(R u70 Z1095 70),Z4059,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1644 1),Z2639⟩,⟨⟨Z563,Z3778,Z563,Z563⟩,⟨Z1263,Z4162,Z1263,Z1263⟩,Z1880,Z2838⟩,⟨⟨(R u48 Z746 48),Z3904,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1391,(R u121 Z2093 121),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z974 u52 52),Z3998,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1549,(R u48 (R u47 Z2387 47) 48)⟩,⟨⟨Z460,Z3613,Z460,Z460⟩,⟨(R u7 Z1130 7),Z4079,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1696,(R u117 Z2730 117)⟩,⟨⟨Z610,Z3820,Z610,Z610⟩,(R Z1294 u58 58),(R u70 Z1940 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1414 96),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3263 u111 111) u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z3931,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1419 96),Z2154⟩,⟨⟨(R u7 Z296 7),Z3456,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z4007,Z981,Z981⟩,(R Z1558 u32 32),(R u47 Z2393 47)⟩,⟨⟨Z471,Z3639,Z471,Z471⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1705,(R u117 Z2739 117)⟩,⟨⟨Z619,Z3827,Z619,Z619⟩,Z1301,(R u70 Z1949 70),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z872,Z3947,Z872,Z872⟩,Z1459,Z2205⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3503,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4025 u114 114),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1578,(R u121 Z2528 121)⟩,⟨⟨Z507,Z3697,Z507,Z507⟩,⟨(R u96 Z1194 96),Z4117,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1754,(R Z2776 u53 53)⟩,⟨⟨(R u70 Z667 70),Z3862,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1334,(R u71 Z2000 71),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3357,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3967,Z919,Z919⟩,Z1490,(R u47 Z2289 47)⟩,⟨⟨(R u65 Z399 65),Z3550,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z4045,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u96 Z1629 96),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z544,Z3733,Z544,Z544⟩,⟨(R u57 Z1234 57),Z4138,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1803,Z2815⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3884,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,(R Z1373 u123 123),Z2064,Z3097⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3415,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z3985,Z950,Z950⟩,(R u96 Z1519 96),Z2372⟩,⟨⟨Z434,Z3585,Z434,Z434⟩,⟨(R u70 Z1103 70),(R Z4065 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1661,(R Z2646 u123 123)⟩,⟨⟨Z577,Z3786,Z577,Z577⟩,⟨Z1274,Z4167,Z1274,Z1274⟩,Z1889,(R u117 Z2844 117)⟩,⟨⟨(R u96 Z777 96),Z3909,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1403,(R u121 Z2104 121),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3295,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3935,Z840,Z840⟩,Z1428,(R Z2164 u122 122)⟩,⟨⟨(R u71 Z302 71),Z3472,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,Z4011,Z989,Z989⟩,(R u96 Z1563 96),(R u47 Z2399 47)⟩,⟨⟨Z477,Z3645,Z477,Z477⟩,⟨(R u71 Z1153 71),(R Z4102 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1716,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3831,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1312,Z1958,Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3325,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u114 114),Z3951,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1466,(R Z2220 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3510,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z4030,Z1035,Z1035⟩,(R u96 Z1615 96),Z2547⟩,⟨⟨Z516,Z3707,Z516,Z516⟩,⟨Z1202,Z4122,Z1202,Z1202⟩,Z1768,(R u117 Z2782 117)⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1345 u59 59),(R u48 Z2016 48),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z162,Z3376,Z162,Z162⟩,⟨Z925,Z3973,Z925,Z925⟩,(R Z1502 u32 32),Z2311⟩,⟨⟨(R u65 Z408 65),Z3566,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u96 Z1634 96),Z2621⟩,⟨⟨(R Z552 u44 44),Z3760,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1251 121),(R Z4150 u114 114),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1821 u44 44),(R Z2830 u53 53)⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1378,(R u57 Z2074 57),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z956,(R Z3991 u100 100),Z956,Z956⟩,Z1525,(R Z2378 u112 112)⟩,⟨⟨Z443,Z3593,Z443,Z443⟩,⟨(R u7 Z1118 7),(R Z4070 u114 114),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),Z2691⟩,⟨⟨Z586,Z3792,Z586,Z586⟩,Z1281,(R Z1900 u69 69),Z2849⟩,⟨⟨(R u1 Z798 1),(R Z3915 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1407 96),Z2117,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z3303 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3939,Z854,Z854⟩,Z1440,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3481,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z4015,Z998,Z998⟩,(R u96 Z1567 96),Z2488⟩,⟨⟨Z493,Z3653,Z493,Z493⟩,⟨Z1163,(R Z4107 u100 100),Z1163,Z1163⟩,(R (R Z1743 u100 100) u114 114),Z2753⟩,⟨⟨(R u6 Z638 6),Z3839,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1319 u122 122),(R u47 (R u7 Z1973 7) 47),Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3957,Z900,Z900⟩,(R Z1477 u125 125),Z2253⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1043 117),Z4034,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u96 Z1620 96),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z525,Z3713,Z525,Z525⟩,⟨Z1216,Z4128,Z1216,Z1216⟩,Z1784,Z2793⟩,⟨⟨Z682,Z3876,Z682,Z682⟩,Z1356,(R u48 Z2025 48),Z3052⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3384,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z931,Z3977,Z931,Z931⟩,(R u96 Z1510 96),(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z417,Z3572,Z417,Z417⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u96 Z1638 96),Z2627⟩,⟨⟨Z556,Z3767,Z556,Z556⟩,⟨(R u121 Z1258 121),Z4155,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1852,(R u117 Z2835 117)⟩,⟨⟨(R Z735 u111 111),Z3901,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1385,(R u57 Z2081 57),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3436,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z965,Z3995,Z965,Z965⟩,Z1545,(R u48 (R u47 Z2384 47) 48)⟩,⟨⟨Z453,Z3603,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4075,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1687,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R Z601 u5 5),Z3816,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1291 u58 58),(R u6 Z1924 6),Z2862⟩,⟨⟨(R u1 Z808 1),Z3919,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1411,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3943,Z863,Z863⟩,(R Z1452 u61 61),(R u47 Z2188 47)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3489,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,(R Z4020 u100 100),Z1002,Z1002⟩,Z1572,(R u57 Z2502 57)⟩,⟨⟨Z501,Z3660,Z501,Z501⟩,⟨(R Z1187 u32 32),(R Z4112 u100 100),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1748,Z2767⟩,⟨⟨(R u6 Z650 6),Z3858,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1327,(R u71 Z1988 71),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3961,Z907,Z907⟩,Z1481,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨(R u1 Z383 1),Z3524,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,(R u96 Z1624 96),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z532,Z3719,Z532,Z532⟩,⟨(R u57 Z1226 57),(R Z4133 u114 114),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1795 u100 100),Z2811⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3880,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1369,(R (R Z2059 u100 100) u112 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z939,Z3981,Z939,Z939⟩,Z1514,Z2361⟩,⟨⟨Z427,Z3578,Z427,Z427⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1649 1),(R Z2641 u123 123)⟩,⟨⟨Z564,Z3780,Z564,Z564⟩,⟨Z1269,Z4163,Z1269,Z1269⟩,(R u117 Z1881 117),Z2839⟩,⟨⟨(R u48 Z752 48),Z3905,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1395,(R u121 Z2096 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3443,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z975 u52 52),(R Z4001 u114 114),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1550,(R u48 (R u47 Z2388 47) 48)⟩,⟨⟨Z463,Z3620,Z463,Z463⟩,⟨Z1132,Z4080,Z1132,Z1132⟩,Z1698,(R u117 Z2732 117)⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,(R Z1295 u58 58),(R u70 Z1941 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z824 65),(R Z3925 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1415,Z2144,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3291,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z834 65),Z3932,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1420 96),Z2156⟩,⟨⟨(R u7 Z297 7),Z3458,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z982,Z4008,Z982,Z982⟩,(R Z1559 u32 32),(R u47 Z2394 47)⟩,⟨⟨Z472,Z3641,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1707,(R u117 Z2742 117)⟩,⟨⟨Z622,Z3828,Z622,Z622⟩,Z1303,(R u70 Z1950 70),Z2886⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3322,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3948,Z873,Z873⟩,Z1460,Z2211⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4026,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1579,(R u121 Z2529 121)⟩,⟨⟨Z510,Z3699,Z510,Z510⟩,⟨Z1196,Z4119,Z1196,Z1196⟩,Z1758,(R Z2777 u53 53)⟩,⟨⟨(R u70 Z668 70),Z3863,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1336,(R u71 Z2003 71),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3968,Z921,Z921⟩,Z1491,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u65 Z402 65),Z3551,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4046,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u96 Z1631 96),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z549 u44 44),Z3735,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1235 57),Z4139,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1806,Z2823⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z3885,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,(R Z1374 u123 123),(R u57 Z2067 57),Z3098⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3986,Z951,Z951⟩,(R u96 Z1520 96),Z2374⟩,⟨⟨Z437,Z3586,Z437,Z437⟩,⟨Z1105,Z4066,Z1105,Z1105⟩,(R u65 Z1670 65),Z2678⟩,⟨⟨Z578,Z3787,Z578,Z578⟩,Z1275,(R u117 Z1890 117),(R u117 Z2845 117)⟩,⟨⟨(R Z787 u112 112),Z3910,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1404,(R u121 Z2106 121),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z3297 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3936,Z845,Z845⟩,Z1430,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z303 71),Z3473,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z4012,Z990,Z990⟩,(R u96 Z1564 96),(R u47 Z2401 47)⟩,⟨⟨Z480,Z3647,Z480,Z480⟩,⟨(R u71 Z1155 71),(R Z4103 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1718,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z632 u69 69),Z3833,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1316,(R u7 Z1965 7),Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u114 114),Z3952,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1468,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3512,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1037 117),Z4031,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u96 Z1616 96),Z2548⟩,⟨⟨Z519,Z3708,Z519,Z519⟩,⟨(R u96 Z1204 96),Z4123,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1769,(R u117 Z2783 117)⟩,⟨⟨(R u70 Z676 70),Z3873,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1346 u59 59),(R u48 Z2019 48),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,⟨Z926,Z3974,Z926,Z926⟩,(R Z1505 u32 32),Z2320⟩,⟨⟨(R u65 Z409 65),Z3568,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),(R Z4051 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u96 Z1635 96),Z2623⟩,⟨⟨(R Z553 u44 44),Z3761,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1252 121),(R Z4151 u114 114),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R Z1823 u44 44) u52 52),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z723 71),Z3898,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1379,(R u57 Z2076 57),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3432,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z959,(R Z3992 u100 100),Z959,Z959⟩,Z1526,(R Z2379 u112 112)⟩,⟨⟨Z448,Z3596,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4071,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1681 65),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨Z590,Z3810,Z590,Z590⟩,Z1283,Z1905,Z2850⟩,⟨⟨(R u1 Z800 1),(R Z3916 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1408 96),Z2126,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3305 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3940,Z856,Z856⟩,Z1442,Z2170⟩,⟨⟨(R u71 Z311 71),Z3483,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z4016,Z999,Z999⟩,(R u96 Z1569 96),(R u57 Z2490 57)⟩,⟨⟨Z495,Z3654,Z495,Z495⟩,⟨Z1170,(R Z4109 u100 100),Z1170,Z1170⟩,(R Z1744 u114 114),Z2764⟩,⟨⟨(R u6 Z641 6),Z3840,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1320 u122 122),(R u47 (R u7 Z1976 7) 47),Z2903⟩⟩,⟨⟨⟨Z88,Z3335,Z88,Z88⟩,⟨Z902,Z3958,Z902,Z902⟩,(R Z1478 u125 125),Z2259⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u117 Z1045 117),(R Z4036 u100 100),(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u96 Z1621 96),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z526,Z3715,Z526,Z526⟩,⟨(R u57 Z1220 57),Z4129,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1786,Z2794⟩,⟨⟨Z686,Z3877,Z686,Z686⟩,Z1360,(R u48 Z2028 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z3978,Z933,Z933⟩,(R u96 Z1511 96),(R Z2327 u125 125)⟩,⟨⟨Z421,Z3574,Z421,Z421⟩,⟨(R u70 Z1091 70),(R Z4056 u114 114),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u96 Z1639 96),Z2630⟩,⟨⟨Z557,Z3775,Z557,Z557⟩,⟨(R u121 Z1260 121),Z4156,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1875 u5 5) u53 53),(R u117 Z2836 117)⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,Z1389,(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3996,Z972,Z972⟩,Z1546,(R u48 (R u47 Z2385 47) 48)⟩,⟨⟨Z457,Z3610,Z457,Z457⟩,⟨(R u7 Z1127 7),Z4076,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1693,(R u117 Z2727 117)⟩,⟨⟨(R Z602 u5 5),Z3817,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1292 u58 58),(R u70 Z1935 70),Z2863⟩,⟨⟨(R u1 Z811 1),Z3920,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1412 96),(R (R Z2141 u44 44) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3944,Z866,Z866⟩,(R Z1453 u61 61),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z315,Z3491,Z315,Z315⟩,⟨Z1003,Z4021,Z1003,Z1003⟩,Z1573,(R u57 Z2503 57)⟩,⟨⟨Z503,Z3665,Z503,Z503⟩,⟨(R Z1189 u32 32),Z4113,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1749,Z2768⟩,⟨⟨(R Z656 u46 46),Z3859,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1328,(R u71 Z1991 71),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3962,Z911,Z911⟩,Z1486,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u1 Z386 1),Z3536,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),(R Z4041 u114 114),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u96 Z1625 96),Z2594⟩,⟨⟨Z533,Z3721,Z533,Z533⟩,⟨(R u57 Z1229 57),Z4134,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1796 u100 100),Z2812⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1370 u123 123),(R Z2060 u100 100),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3401,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z942,Z3982,Z942,Z942⟩,Z1516,Z2362⟩,⟨⟨Z428,Z3579,Z428,Z428⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1650 1),(R Z2642 u123 123)⟩,⟨⟨Z568,Z3782,Z568,Z568⟩,⟨Z1270,Z4164,Z1270,Z1270⟩,Z1883,Z2840⟩,⟨⟨(R Z760 u32 32),Z3906,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1396 u32 32),(R u121 Z2098 121),Z3198⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3445,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z976 u52 52),(R Z4002 u114 114),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1552,(R u48 (R u47 Z2389 47) 48)⟩,⟨⟨Z466,Z3629,Z466,Z466⟩,⟨(R u71 Z1139 71),Z4081,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1699,(R u117 Z2733 117)⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,Z1296,(R u70 Z1944 70),(R Z2882 u52 52)⟩,⟨⟨(R u65 Z826 65),(R Z3926 u114 114),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1416,Z2147,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3933,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1421,Z2158⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3469,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z4009,Z984,Z984⟩,(R u96 Z1561 96),(R u47 Z2396 47)⟩,⟨⟨Z473,Z3642,Z473,Z473⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1710,(R u117 Z2745 117)⟩,⟨⟨Z625,Z3829,Z625,Z625⟩,Z1306,(R u70 Z1951 70),Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3323,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3949,Z876,Z876⟩,Z1462,(R (R Z2217 u111 111) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3508,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z4028,Z1032,Z1032⟩,Z1586,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z512,Z3703,Z512,Z512⟩,⟨(R u96 Z1198 96),Z4120,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1760,(R Z2778 u53 53)⟩,⟨⟨(R u70 Z670 70),Z3864,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1339,(R Z2005 u111 111),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z141,Z3373,Z141,Z141⟩,⟨Z922,Z3971,Z922,Z922⟩,Z1499,Z2307⟩,⟨⟨(R u65 Z403 65),Z3563,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),Z4047,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u96 Z1632 96),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3756,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1246 121),(R Z4147 u114 114),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1812,Z2824⟩,⟨⟨(R u71 Z714 71),Z3895,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1375,(R u57 Z2070 57),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3987,Z952,Z952⟩,(R u96 Z1522 96),(R Z2376 u112 112)⟩,⟨⟨Z440,Z3589,Z440,Z440⟩,⟨Z1110,Z4067,Z1110,Z1110⟩,(R u65 Z1673 65),Z2680⟩,⟨⟨Z579,Z3789,Z579,Z579⟩,Z1277,(R u117 Z1892 117),(R u117 Z2846 117)⟩,⟨⟨Z792,Z3911,Z792,Z792⟩,Z1405,(R u121 Z2107 121),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3299 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3937,Z847,Z847⟩,Z1431,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z308 71),Z3477,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z992,Z4013,Z992,Z992⟩,(R u96 Z1565 96),(R u48 (R u47 Z2444 47) 48)⟩,⟨⟨Z484,Z3651,Z484,Z484⟩,⟨(R u71 Z1156 71),(R Z4104 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z633,Z3835,Z633,Z633⟩,(R Z1317 u122 122),(R u47 (R u7 Z1967 7) 47),Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u114 114),(R Z3955 u100 100),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1471,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨Z368,Z3514,Z368,Z368⟩,⟨(R u117 Z1039 117),Z4032,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u96 Z1617 96),Z2551⟩,⟨⟨Z521,Z3710,Z521,Z521⟩,⟨(R u96 Z1207 96),(R Z4125 u114 114),(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1772,(R u117 Z2787 117)⟩,⟨⟨(R u70 Z677 70),Z3874,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1347 u59 59),(R u48 Z2022 48),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z164,Z3380,Z164,Z164⟩,⟨Z928,Z3975,Z928,Z928⟩,(R u96 Z1508 96),(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R u65 Z411 65),Z3569,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u96 Z1636 96),Z2624⟩,⟨⟨Z554,Z3762,Z554,Z554⟩,⟨(R u121 Z1255 121),(R Z4152 u114 114),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R Z1824 u44 44) u52 52),(R u117 Z2833 117)⟩,⟨⟨(R u71 Z726 71),Z3899,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1383,(R u57 Z2078 57),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3433,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z962,Z3993,Z962,Z962⟩,Z1532,(R Z2381 u112 112)⟩,⟨⟨Z450,Z3598,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4073,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1682 65),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z596,Z3811,Z596,Z596⟩,Z1286,(R u6 Z1918 6),Z2857⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1409,(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3308 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3941,Z858,Z858⟩,(R Z1450 u61 61),(R u47 Z2181 47)⟩,⟨⟨(R u71 Z312 71),Z3486,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z4017,Z1000,Z1000⟩,(R u96 Z1570 96),(R u57 Z2496 57)⟩,⟨⟨Z496,Z3656,Z496,Z496⟩,⟨Z1176,(R Z4110 u100 100),Z1176,Z1176⟩,(R (R Z1745 u100 100) u114 114),Z2765⟩,⟨⟨(R u6 Z644 6),Z3841,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1321 u122 122),(R u7 Z1977 7),Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3959,Z903,Z903⟩,(R Z1479 u125 125),Z2265⟩,⟨⟨(R u1 Z377 1),Z3521,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1048 117),Z4037,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u96 Z1622 96),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z527,Z3716,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4130,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1789,(R Z2805 u114 114)⟩,⟨⟨(R u7 Z691 7),Z3878,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1362,Z2034,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z3979,Z935,Z935⟩,Z1512,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z424,Z3575,Z424,Z424⟩,⟨(R u70 Z1093 70),Z4057,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1640,Z2632⟩,⟨⟨Z560,Z3776,Z560,Z560⟩,⟨(R u121 Z1261 121),Z4157,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z1876 u5 5) u53 53),Z2837⟩,⟨⟨(R u48 Z743 48),Z3903,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1390,Z2086,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u52 52),Z3997,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1547,(R u48 (R u47 Z2386 47) 48)⟩,⟨⟨Z459,Z3611,Z459,Z459⟩,⟨(R u7 Z1129 7),(R Z4078 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1695,(R u117 Z2729 117)⟩,⟨⟨Z609,Z3818,Z609,Z609⟩,(R Z1293 u58 58),(R u70 Z1938 70),Z2875⟩,⟨⟨Z814,Z3921,Z814,Z814⟩,(R u96 Z1413 96),(R (R Z2142 u46 46) u58 58),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3945,Z868,Z868⟩,(R Z1454 u61 61),Z2198⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3500,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z4022,Z1004,Z1004⟩,Z1575,(R Z2511 u53 53)⟩,⟨⟨Z504,Z3670,Z504,Z504⟩,⟨Z1190,Z4114,Z1190,Z1190⟩,Z1751,Z2770⟩,⟨⟨(R u70 Z661 70),Z3860,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1330,(R u71 Z1994 71),Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,(R Z3965 u114 114),Z913,Z913⟩,Z1487,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨Z391,Z3545,Z391,Z391⟩,⟨(R u6 Z1063 6),Z4042,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1626 96),Z2610⟩,⟨⟨Z535,Z3722,Z535,Z535⟩,⟨(R u57 Z1231 57),Z4136,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1797 u100 100),Z2813⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3882,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,(R Z1371 u123 123),(R (R Z2062 u100 100) u112 112),Z3095⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3410,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z3983,Z945,Z945⟩,Z1517,Z2363⟩,⟨⟨Z431,Z3581,Z431,Z431⟩,⟨(R u70 Z1100 70),Z4062,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1655 1),Z2643⟩,⟨⟨Z574,Z3783,Z574,Z574⟩,⟨Z1271,Z4165,Z1271,Z1271⟩,(R u117 Z1884 117),Z2841⟩,⟨⟨(R u96 Z768 96),Z3907,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1400 u32 32),(R u121 Z2100 121),Z3199⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z977 u52 52),Z4003,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1553,(R u48 (R u47 Z2390 47) 48)⟩,⟨⟨Z468,Z3632,Z468,Z468⟩,⟨(R u71 Z1142 71),(R Z4083 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,(R u117 Z2736 117)⟩,⟨⟨Z616,Z3825,Z616,Z616⟩,Z1297,(R u70 Z1946 70),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z828 65),Z3927,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1417,Z2150,(R (R Z3261 u111 111) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468484 ok2468484)
