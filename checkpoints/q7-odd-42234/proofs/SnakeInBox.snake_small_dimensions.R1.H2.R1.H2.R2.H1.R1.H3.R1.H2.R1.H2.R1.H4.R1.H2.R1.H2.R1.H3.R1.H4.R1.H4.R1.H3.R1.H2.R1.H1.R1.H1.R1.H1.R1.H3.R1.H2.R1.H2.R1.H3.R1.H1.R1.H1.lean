import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2458267 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 1105937) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866543) (lf 8523603999)) (node (node (lf 1433735) (lf 3227943) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 14630469656) (lf 4094009381) (lf 4094009381)) (lf 963883583378350214) (lf 1044961022799544484)) (node (node (lf 84023517546408279781031942) (lf 3244369) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661834773) (lf 125358956118106) (lf 33538661834773) (lf 33538661834773)) (lf 14832738501) (lf 13355929156955920744490)) (node (node (lf 6375596059) (lf 3424627) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 52232641372183) (lf 131407411994799))) (node (node (node (lf 303109) (lf 3227913) (lf 303109) (lf 303109)) (node (lf 11208532105) (lf 14630469639) (lf 11208532105) (lf 11208532105)) (lf 1441185969646010416) (lf 1144036915530088654)) (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 136351522422836) (lf 3288719399) (lf 3288719399)) (lf 114912455614661) (lf 128108608643271)) (node (node (lf 10330428900450345598984) (lf 3473751) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 846777897163456660) (lf 138554169589866) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 59930565189709)) (node (node (lf 2214830105) (lf 3441021) (lf 2214830105) (lf 2214830105)) (lf 4094124077) (lf 136903762043093) (lf 1071986469257216176))) (node (node (node (lf 9739988966106397196292) (lf 3178773) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 12080021521) (lf 32438747504683) (lf 32438747504683)) (lf 46734412128323) (lf 6913024067)) (node (node (lf 1220629) (lf 3309887) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 117660227125306) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769480) (lf 1621361843598311496)) (node (node (lf 102815008776339) (lf 3375461) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552530086) (lf 14027448521) (lf 139104127639757)) (node (node (lf 11208532131) (lf 1089553) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 1558295504352788506) (lf 136904835801273))) (node (node (node (lf 1417373) (lf 3195163) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 15435874321) (lf 129204361715875) (lf 129204361715875)) (lf 1026937276964839556) (lf 57731139018789)) (node (node (lf 810733704834072708) (lf 3227975) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405331) (lf 139651399532616) (lf 3691405331) (lf 3691405331)) (lf 128656686547147) (lf 16712016101)) (node (node (lf 10537361557) (lf 3441003) (lf 10537361557) (lf 10537361557)) (lf 12416639157) (lf 186922681647124) (lf 69826438291535)) (node (node (lf 10773348923200854310916) (lf 14630469637) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 4228309039) (lf 139103053717709) (lf 210015244632126)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 12080021511) (lf 12282290339) (lf 12282290339)) (lf 860289795624386718) (lf 69825364451407)) (node (node (lf 1695919) (lf 3195179) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 16643981336) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 61029942616163)) (node (node (lf 118209782210711) (lf 3227987) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608782356) (lf 138553095848026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 130307900334251)) (node (node (lf 86441664369572614550798358) (lf 3375481) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399583387) (lf 1540282755446259734) (lf 140203773452463))) (node (node (node (lf 1351813) (lf 3195149) (lf 1351813) (lf 1351813)) (node (lf 15637880999) (lf 15435874311) (lf 15637880999) (lf 15637880999)) (lf 1441184869865881632) (lf 1144036915261587614)) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 109963377180726) (lf 4228243499) (lf 4228243499)) (lf 119311039013063) (lf 131407143297191)) (node (node (lf 50031738724379) (lf 3440987) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 139654889193596) (lf 30239992635415) (lf 30239992635415)) (lf 14966972619) (lf 68726792429645)) (node (node (lf 10805821584) (lf 3359103) (lf 10805821584) (lf 10805821584)) (lf 68723570860085) (lf 119311374647496) (lf 203416228479026))) (node (node (node (lf 368657) (lf 3326229) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 12482723857) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 15504023779)) (node (node (lf 46732801122323) (lf 3440961) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (lf 58829040083011) (lf 128108608659657)) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (lf 855784546461073558) (lf 6107603027) (lf 15906676909)) (node (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 121510733373595) (lf 208915598770236))) (node (node (node (lf 253969) (lf 3490077) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 13134550210374361710628)) (node (node (lf 1237015) (lf 3424585) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 126458065109076) (lf 12282405043) (lf 12282405043)) (lf 7315497035) (lf 1908937)) (node (node (lf 14832378013) (lf 3195245) (lf 14832378013) (lf 14832378013)) (lf 136351858475188) (lf 121510599237829) (lf 13503584176538181550126)) (node (node (lf 15369281699) (lf 15435874309) (lf 15369281699) (lf 15369281699)) (lf 8523341855) (lf 1135028616763703452) (lf 1720444884026638398)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 12482723847) (lf 15503646887) (lf 15503646887)) (lf 1144019320927797406) (lf 105785658223678075989245982)) (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (lf 44535120453641) (lf 61029808365607)) (node (node (lf 963870386419851398) (lf 3391829) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103915996995733) (lf 136354743648356) (lf 103915996995733) (lf 103915996995733)) (lf 7449747535) (lf 129207851638955)) (node (node (lf 14966579355) (lf 3473785) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 119311441649815) (lf 1958121))) (node (node (node (lf 188423) (lf 3326221) (lf 188423) (lf 188423)) (node (lf 15637880997) (lf 16643981319) (lf 15637880997) (lf 15637880997)) (lf 5033746499) (lf 193520355377184)) (node (node (lf 82814444134824463330082835) (lf 3522871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (lf 119311039013061) (lf 1044962122311188646)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835849238) (lf 16040845519) (lf 13429788191944442740780)) (node (node (lf 2885984291) (lf 3473791) (lf 2885984291) (lf 2885984291)) (lf 4094074909) (lf 136354006204616) (lf 25233924200))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 10994736881380318609451) (lf 14227767313) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 97926681079912863791333380) (lf 15504007331)) (node (node (lf 46732801187861) (lf 3457347) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450157) (lf 116561655005256) (lf 1450157) (lf 1450157)) (lf 12175256455500821782594) (lf 1908967)) (node (node (lf 1286173) (lf 3506535) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 5839151171) (lf 139104127590573)) (node (node (lf 15235113123) (lf 12482723845) (lf 15235113123) (lf 15235113123)) (lf 1135011022429913244) (lf 999920078253801626) (lf 208915598770236))) (node (node (node (lf 647175) (lf 3424547) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 17046683665) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 130307497681093)) (node (node (lf 47830836387863) (lf 3195211) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550856883) (lf 139652204838996) (lf 12550856883) (lf 12550856883)) (lf 12249124497688531386436) (lf 61030211084363)) (node (node (lf 8117414157133615939732) (lf 3211631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115755) (lf 120960776315076) (lf 16040943791)) (node (node (lf 12148121765) (lf 16643981317) (lf 12148121765) (lf 12148121765)) (lf 69823216705583) (lf 6376087639) (lf 140203773386943)))) (node (node (node (node (lf 89070240841860) (lf 3547567) (lf 89070240841860) (lf 89070240841860)) (node (lf 127005875364007) (lf 14227767303) (lf 127005875364007) (lf 127005875364007)) (lf 4228259873) (lf 140202699612367)) (node (node (lf 1319057) (lf 3227955) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 119858847760436) (lf 15906349229) (lf 15906349229)) (lf 12101532530700077023300) (lf 13208364209916567371814)) (node (node (lf 18143619751945) (lf 3539285) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163571364) (lf 136354877866086) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989319) (lf 1062978719843958954)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 118761685827734) (lf 1941713))) (node (node (node (lf 1237127) (lf 3260687) (lf 1237127) (lf 1237127)) (node (lf 1044936279761125512) (lf 17046683655) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 97322144410151951708749891) (lf 7181475939)) (node (node (lf 10403111059) (lf 3473723) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 138550679928886) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769540) (lf 66527500755045)) (node (node (lf 120407194837147) (lf 3440993) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091735) (lf 5436465225) (lf 15906726061)) (node (node (lf 6644097059) (lf 1105925) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 50033349713947) (lf 206716307046456))) (node (node (node (lf 1679505) (lf 3473689) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 14630469649) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 59930162520133)) (node (node (lf 99516339626131) (lf 3227973) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 126457259802696) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 16712016101)) (node (node (lf 2214830101) (lf 3309929) (lf 2214830101) (lf 2214830101)) (lf 3825639449) (lf 102157552558725185994768402) (lf 61030076833871)) (node (node (lf 55528357404707) (lf 14227767301) (lf 55528357404707) (lf 55528357404707)) (lf 4228341815) (lf 139103053766869) (lf 139104060407996))) (node (node (node (lf 1302673) (lf 3195173) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 12482723864) (lf 7315234859) (lf 7315234859)) (lf 118211393167559) (lf 128108474179749)) (node (node (lf 47832447049751) (lf 3490125) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 128657222615126) (lf 12550824083) (lf 12550824083)) (lf 15906480331) (lf 61030076801099)) (node (node (lf 4228128799) (lf 3342703) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 1761367) (lf 17114718415)) (node (node (lf 8412526040113556504708) (lf 17046683653) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96114251522628260181950494) (lf 6376054863) (lf 2089209))))) (node (node (node (node (node (lf 286727) (lf 3195139) (lf 286727) (lf 286727)) (node (lf 10846928735012479320070) (lf 1187975) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 140200551866527) (lf 52232909938767)) (node (node (lf 1695879) (lf 3309863) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 15301640216) (lf 7315234853) (lf 7315234853)) (lf 1035941177416278150) (lf 1062975421309026468)) (node (node (lf 100615985488019) (lf 3260753) (lf 100615985488019) (lf 100615985488019)) (node (lf 29140480991253) (lf 126458467762266) (lf 29140480991253) (lf 29140480991253)) (lf 15906480325) (lf 13355938164155175485482)) (node (node (lf 4228112407) (lf 3506547) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 1540282755446358086) (lf 140203773485263))) (node (node (node (lf 565253) (lf 3293449) (lf 565253) (lf 565253)) (node (lf 15637733541) (lf 14630838362) (lf 15637733541) (lf 15637733541)) (lf 1441185969646010400) (lf 1004422578034032798)) (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 138550545711156) (lf 4228259887) (lf 4228259887)) (lf 119310502125765) (lf 128108608643239)) (node (node (lf 10330428900450345582600) (lf 3490135) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1499191) (lf 139653681234026) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 59930565189677)) (node (node (lf 2214830105) (lf 3473789) (lf 2214830105) (lf 2214830105)) (lf 4094124061) (lf 136903762043081) (lf 811091))) (node (node (node (lf 9740205138888510980100) (lf 3195157) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827026571307) (lf 12080783412) (lf 58827026571307) (lf 58827026571307)) (lf 55530505150531) (lf 6913024035)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443753096) (lf 1621361843598295112)) (node (node (lf 120407194820755) (lf 3391845) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530070) (lf 14027432137) (lf 139104127639725)) (node (node (lf 11476967587) (lf 1187973) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 12765570287405265141786) (lf 136904768684216))) (node (node (node (lf 1679517) (lf 3244315) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 15436226662) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 59930162274341)) (node (node (lf 954848892909928580) (lf 3342663) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959840803) (lf 117661971955796) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 15638241481)) (node (node (lf 12684861595) (lf 3457387) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 1531270608053633044) (lf 69826438291503)) (node (node (lf 10773348927599370608644) (lf 14630821978) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 4228309023) (lf 139103053717661) (lf 210015244501054)))) (node (node (node (node (lf 548899) (lf 3260675) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 12080701492) (lf 15503515811) (lf 15503515811)) (lf 1144019321196298414) (lf 69825364451359)) (node (node (lf 927837191354318982) (lf 3244331) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 16912449560) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 57731273482311)) (node (node (lf 819742003734659206) (lf 3277139) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363446580124630417428) (lf 139652607492186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465227) (lf 130307900137643)) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 12617996332616565440534) (lf 9372022478413690945710))) (node (node (node (lf 1613957) (lf 3244301) (lf 1613957) (lf 1613957)) (node (lf 12416589989) (lf 15436144742) (lf 12416589989) (lf 12416589989)) (lf 4765294659) (lf 23623090256)) (node (node (lf 3422740499) (lf 3408183) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (lf 114912455614601) (lf 1071984270166999238)) (node (node (lf 50031738740763) (lf 3490139) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835947558) (lf 16040714443) (lf 68726792429613)) (node (node (lf 10805805200) (lf 3383707) (lf 10805805200) (lf 10805805200)) (lf 68723570860077) (lf 136354006221012) (lf 1859763))) (node (node (node (lf 630801) (lf 3162391) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 12483436602) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 15772459235)) (node (node (lf 29139004497941) (lf 3506497) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369121227842879504) (lf 136351925076026) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 58829979623499) (lf 15638257893)) (node (node (lf 981871590655615122) (lf 3408231) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 5704933443) (lf 16980484301)) (node (node (lf 12013854883) (lf 12080685108) (lf 12013854883) (lf 12013854883)) (lf 139100905971869) (lf 122610245001371) (lf 25502392380))) (node (node (node (lf 385041) (lf 3522845) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630151028807) (lf 13134568224772871192612)) (node (node (lf 30238247673875) (lf 3457353) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550840499) (lf 128657088397396) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 16712016073)) (node (node (lf 12684861589) (lf 3309933) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 121510599237781) (lf 16040943847)) (node (node (lf 99517413499043) (lf 15436128358) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 1135028616763637916) (lf 17114718431)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 12483354682) (lf 100617059360931) (lf 100617059360931)) (lf 4228358201) (lf 122610245099727)) (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 109963242962996) (lf 15906250925) (lf 15906250925)) (lf 57729796874309) (lf 56631493189671)) (node (node (lf 18143619768341) (lf 3424597) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 138553766936676) (lf 103916265447573) (lf 103916265447573)) (lf 5302214727) (lf 1071986469458690250)) (node (node (lf 12819095703) (lf 3506553) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 122609976533143) (lf 1958097))) (node (node (node (lf 319495) (lf 3162383) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 16644104312) (lf 828759099600830600) (lf 828759099600830600)) (lf 5570617411) (lf 23622975520)) (node (node (lf 10134659219) (lf 3359035) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (lf 114912455598217) (lf 1071984270166769830)) (node (node (lf 10404369013426501156891) (lf 3342687) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437260579116744491030) (lf 8781650092566125297862) (lf 15906726117)) (node (node (lf 3422855203) (lf 3506559) (lf 3422855203) (lf 3422855203)) (lf 8389107765) (lf 1794139) (lf 206716307046456))) (node (node (node (lf 9887797121271134814212) (lf 3375385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 14228267092) (lf 96218878664867) (lf 96218878664867)) (lf 117111747322053) (lf 15772442787)) (node (node (lf 83417800140907063963435012) (lf 3490115) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 117661166649416) (lf 1466419) (lf 1466419)) (lf 12175328513094859710530) (lf 136904835915977)) (node (node (lf 2214830107) (lf 3178857) (lf 2214830107) (lf 2214830107)) (lf 3825655833) (lf 5839151123) (lf 9298226494919463764140)) (node (node (lf 8338730055520019054755) (lf 12483338298) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429847708) (lf 120960977551514) (lf 16980484317))) (node (node (node (lf 385055) (lf 3457315) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 17046839422) (lf 3288703019) (lf 3288703019)) (lf 98530627489893313900199942) (lf 130307497681061)) (node (node (lf 47832447000599) (lf 3244363) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (lf 14027432139) (lf 61030211084331)) (node (node (lf 1302559) (lf 3244399) (lf 1302559) (lf 1302559)) (lf 34638576115739) (lf 120960776315028) (lf 17114718439)) (node (node (lf 15369347237) (lf 16644087928) (lf 15369347237) (lf 15369347237)) (lf 69823216705567) (lf 6376087631) (lf 140203706269886)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 14228185172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4094107681) (lf 140202699612319)) (node (node (lf 1450129) (lf 3277107) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101532526851584983048) (lf 13208337187768711561254)) (node (node (lf 10330320810210796666888) (lf 3359063) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 846777897163571348) (lf 138553901154406) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731143) (lf 1071985919098699946)) (node (node (lf 2214846489) (lf 3375485) (lf 2214846489) (lf 2214846489)) (lf 855786745484361882) (lf 999917878962077846) (lf 1941681))) (node (node (node (lf 1368199) (lf 3293455) (lf 1368199) (lf 1368199)) (node (lf 1044936280432230536) (lf 17046757502) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1613893) (lf 6778806339)) (node (node (lf 12013723795) (lf 3506491) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 139650191573046) (lf 11745452199) (lf 11745452199)) (lf 7969930299079227113608) (lf 57731273498697)) (node (node (lf 102814874558611) (lf 3473761) (lf 102814874558611) (lf 102814874558611)) (lf 105015642841255) (lf 5436448841) (lf 139104127639781)) (node (node (lf 3422904355) (lf 1089543) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 1558297154224275530) (lf 16712016089))) (node (node (node (lf 1286277) (lf 3490073) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 14630920282) (lf 129204227498147) (lf 129204227498147)) (lf 954875284611965060) (lf 55531981545509)) (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 128656283091016) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 15638241481)) (node (node (lf 4093911069) (lf 3342697) (lf 4093911069) (lf 4093911069)) (lf 8120639541) (lf 1744981) (lf 61030076833839)) (node (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 121510733455517) (lf 2089087))) (node (node (node (lf 1433745) (lf 3227941) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 13422362648) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 130307497435301)) (node (node (lf 84022336846697872777953286) (lf 3408207) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 61030076801067)) (node (node (lf 6375612447) (lf 3482023) (lf 6375612447) (lf 6375612447)) (lf 11584834534455803985946) (lf 52232641470535) (lf 17114718383)) (node (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 8523604055) (lf 2072825))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 196615) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200551833775) (lf 69825364451415)) (node (node (lf 1433759) (lf 3326247) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 15435874328) (lf 7315365933) (lf 7315365933)) (lf 1035945575462789254) (lf 1062977070777794724)) (node (node (lf 118208171532435) (lf 3342673) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661720085) (lf 128657491050586) (lf 33538661720085) (lf 33538661720085)) (lf 15906611405) (lf 131407546245323)) (node (node (lf 6375596055) (lf 3539315) (lf 6375596055) (lf 6375596055)) (lf 103916399648939) (lf 1540282755446358038) (lf 140203773485231))) (node (node (node (lf 1122437) (lf 3326217) (lf 1122437) (lf 1122437)) (node (lf 12416589991) (lf 15301640199) (lf 12416589991) (lf 12416589991)) (lf 1441185969645944864) (lf 1144036915530088606)) (node (node (lf 3422724115) (lf 3506485) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 139650057355316) (lf 7449485359) (lf 7449485359)) (lf 128106595147973) (lf 131407143526599)) (node (node (lf 1269787) (lf 3359067) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 138555109113976) (lf 31339772698647) (lf 31339772698647)) (lf 14966989007) (lf 68726792478797)) (node (node (lf 270365) (lf 3506557) (lf 270365) (lf 270365)) (lf 8389107771) (lf 136903762026697) (lf 811059))) (node (node (node (lf 900799099506311300) (lf 3227925) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831877675) (lf 12214255633) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 7181459523)) (node (node (lf 46730922074131) (lf 3375425) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 15638257893)) (node (node (lf 120409073901723) (lf 3424613) (lf 120409073901723) (lf 120409073901723)) (lf 828762948696850582) (lf 941365585509941392) (lf 16980484325)) (node (node (lf 12013838499) (lf 196613) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 122610379350219) (lf 2072701))) (node (node (node (lf 1679533) (lf 3277083) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 15704342545) (lf 129205167022243) (lf 129205167022243)) (lf 47833655337027) (lf 13134568226422340206660)) (node (node (lf 7822230220957683957892) (lf 3375433) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840787) (lf 119860995244116) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 16712016073)) (node (node (lf 14832345243) (lf 3539307) (lf 14832345243) (lf 14832345243)) (lf 16711622839) (lf 1531270608053633044) (lf 13503516619794991923246)) (node (node (lf 11611185315) (lf 15301640197) (lf 11611185315) (lf 11611185315)) (lf 8523341879) (lf 1135028616763703500) (lf 1720444884026638398)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12282355879) (lf 12214255623) (lf 12282355879) (lf 12282355879)) (lf 1144019321196298398) (lf 69825364418639)) (node (node (lf 1187857) (lf 3260715) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 17046683672) (lf 15906218155) (lf 15906218155)) (lf 57729259987013) (lf 61029942616135)) (node (node (lf 963857191810515078) (lf 3342675) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11363464594523139899412) (lf 126459138850916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436465223) (lf 131407411962059)) (node (node (lf 10671579287) (lf 3424633) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 122610110881991) (lf 1958125))) (node (node (node (lf 1105927) (lf 3260685) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 15704342535) (lf 11879620745) (lf 11879620745)) (lf 5033730115) (lf 23623090208)) (node (node (lf 5570224147) (lf 3424567) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 117659958689846) (lf 4228243495) (lf 4228243495)) (lf 128107668906183) (lf 1071984270166999206)) (node (node (lf 50031738707987) (lf 3539291) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947542) (lf 14966972615) (lf 13429720636300764741676)) (node (node (lf 1335331) (lf 3408255) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 1117012018962530504) (lf 1851570))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 13422362641) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 46731190542357) (lf 3522881) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 138550948364346) (lf 11879702701) (lf 11879702701)) (lf 58829979639883) (lf 16712016103)) (node (node (lf 981886983952629915) (lf 3424615) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825655861) (lf 5704933395) (lf 16980484269)) (node (node (lf 15235080355) (lf 12214255621) (lf 15235080355) (lf 15235080355)) (lf 851282596235411612) (lf 122060556427466) (lf 208915598770236))) (node (node (node (lf 647185) (lf 3359007) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 16912449553) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687899719) (lf 13134568226422339960868)) (node (node (lf 47830433718291) (lf 3490121) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 136353669906516) (lf 12148170915) (lf 12148170915)) (lf 7315529805) (lf 1925227)) (node (node (lf 14832345237) (lf 3342701) (lf 14832345237) (lf 14832345237)) (lf 33539064487979) (lf 119311307415701) (lf 17114718443)) (node (node (lf 125905692565667) (lf 15704342533) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 1135028616360984732) (lf 17114718399)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 13422362631) (lf 127005338427555) (lf 127005338427555)) (lf 4228358177) (lf 140202699612375)) (node (node (lf 663569) (lf 3244337) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 116560312827956) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 61029808136231)) (node (node (lf 13745439023113) (lf 3473749) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 139653278580836) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 1071986469458690218)) (node (node (lf 14966579351) (lf 3539321) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 122060287959238) (lf 1958065))) (node (node (node (lf 581639) (lf 3211535) (lf 581639) (lf 581639)) (node (lf 1044936280432230564) (lf 16912449543) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 6644359235) (lf 1859683)) (node (node (lf 10403094675) (lf 3391803) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (lf 128107668906181) (lf 1071983720075411622)) (node (node (lf 10404369013426501148690) (lf 3375457) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015777091763) (lf 1712209) (lf 16980484331)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 52232909905995) (lf 25233924152))) (node (node (node (lf 1286289) (lf 3408153) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 14362001425) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 1053968771944571042)) (node (node (lf 83418980732527781374738436) (lf 3178821) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 119860189937736) (lf 3691421747) (lf 3691421747)) (lf 12175328519692063703115) (lf 16712016103)) (node (node (lf 1946378261) (lf 3211625) (lf 1946378261) (lf 1946378261)) (lf 8120639543) (lf 6107586627) (lf 1957999)) (node (node (lf 1351717) (lf 13422362629) (lf 1351717) (lf 1351717)) (lf 1135011022027194524) (lf 122060489179290) (lf 16980484285))) (node (node (node (lf 647199) (lf 3522851) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 12080021528) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 125909316706469)) (node (node (lf 47830836371475) (lf 3260747) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (lf 13758980293) (lf 59930565173323)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (lf 94902964506261946789871642) (lf 118761551593620) (lf 16040911055)) (node (node (lf 15369412773) (lf 16912449541) (lf 15369412773) (lf 15369412773)) (lf 69823216672815) (lf 8523604059) (lf 17114833145)))) (node (node (node (node (lf 73733) (lf 3178761) (lf 73733) (lf 73733)) (node (lf 11879637157) (lf 14362001415) (lf 11879637157) (lf 11879637157)) (lf 4094042145) (lf 140202699579599)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (lf 12101532530700077023240) (lf 13208364209916567142438)) (node (node (lf 10330428900450345598996) (lf 3408215) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 828761849185206420) (lf 139653412798566) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449862223) (lf 1941613)) (node (node (lf 2214846489) (lf 3391869) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 122060220711062) (lf 1908945))) (node (node (node (lf 1630343) (lf 3326223) (lf 1630343) (lf 1630343)) (node (lf 1044936280432214152) (lf 196625) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 46734143692867) (lf 6778806307)) (node (node (lf 12013756563) (lf 3522875) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 66527500755017)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841239) (lf 12396576851988690042896) (lf 130307900350669)) (node (node (lf 6644129827) (lf 1106053) (lf 6644129827) (lf 6644129827)) (lf 95509714816837451367415836) (lf 1558297154224275482) (lf 16712016057))) (node (node (node (lf 1417349) (lf 3522841) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 15301640209) (lf 129205167038635) (lf 129205167038635)) (lf 1026932878649892996) (lf 59930430971973)) (node (node (lf 117110136283283) (lf 3162439) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 136352864600136) (lf 3959873587) (lf 3959873587)) (lf 129207314800843) (lf 1908965)) (node (node (lf 4093878293) (lf 3359083) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 46734814781461) (lf 69826438324303)) (node (node (lf 55528894341157) (lf 14362001413) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 139103053766861) (lf 69826438225983))) (node (node (node (lf 1695889) (lf 3162407) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 14227767320) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 1062977070778040516)) (node (node (lf 84023517438318590189256710) (lf 3178833) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579237) (lf 138552827412566) (lf 31339638579237) (lf 31339638579237)) (lf 14832771277) (lf 13355938164705535475786)) (node (node (lf 2080595991) (lf 3359091) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 52232641470487) (lf 140203773485287)) (node (node (lf 56628003266595) (lf 139271) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 6376054815) (lf 17047716088))))) (node (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 1105944) (lf 11745419427) (lf 11745419427)) (lf 140200551833759) (lf 52232909938719)) (node (node (lf 1695903) (lf 3162411) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 15704342552) (lf 11879686315) (lf 11879686315)) (lf 1035945575865442438) (lf 1892455)) (node (node (lf 118209782145171) (lf 3195219) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608782372) (lf 136354072559706) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 130307900334283)) (node (node (lf 6375858207) (lf 3252619) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 1540278906820018198) (lf 140203773452495))) (node (node (node (lf 1220741) (lf 3178765) (lf 1220741) (lf 1220741)) (node (lf 12416508041) (lf 15301927012) (lf 12416508041) (lf 12416508041)) (lf 1441185969377509408) (lf 1144036915530023070)) (node (node (lf 5570207763) (lf 3522869) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (lf 110514274869385) (lf 131407143526567)) (node (node (lf 32437673631771) (lf 3391835) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307680279) (lf 139654620758136) (lf 34638307680279) (lf 34638307680279)) (lf 13893198023) (lf 68726792478765)) (node (node (lf 270361) (lf 3539325) (lf 270361) (lf 270361)) (lf 33539064504349) (lf 1117012018962530504) (lf 679987))) (node (node (node (lf 237585) (lf 3277077) (lf 237585) (lf 237585)) (node (lf 58827026554915) (lf 12215001142) (lf 58827026554915) (lf 58827026554915)) (lf 46734412161093) (lf 7181459491)) (node (node (lf 46731190509587) (lf 3408193) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 50033081294923) (lf 136904835916005)) (node (node (lf 120409073868947) (lf 3457381) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 5839167571) (lf 15906676941)) (node (node (lf 15235063971) (lf 1089560) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 122610379350171) (lf 25502392428))) (node (node (node (lf 918828892453732484) (lf 3391773) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 15704662122) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 13134568226422340206628)) (node (node (lf 954862087519248516) (lf 3408201) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 92484965266054652776169490) (lf 125358553464916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5167996997) (lf 2040041)) (node (node (lf 10805813397) (lf 3178861) (lf 10805813397) (lf 10805813397)) (lf 16711622837) (lf 186922681532436) (lf 13503584176538449985582)) (node (node (lf 12148056227) (lf 15301910628) (lf 12148056227) (lf 12148056227)) (lf 8523341871) (lf 995415378645057692) (lf 1720444884026638398)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 12214919222) (lf 15503581351) (lf 15503581351)) (lf 1144019321196232862) (lf 69825364418591)) (node (node (lf 139273) (lf 3309867) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 100067638165556) (lf 11879686309) (lf 11879686309)) (lf 57729796874311) (lf 61029808365639)) (node (node (lf 963870385950048390) (lf 3375445) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11363464596172608667668) (lf 128658162139236) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6376005711) (lf 131407411962027)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 122610110881943) (lf 16040960209))) (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 15704580202) (lf 12416491657) (lf 12416491657)) (lf 5570601027) (lf 193520355377184)) (node (node (lf 3422773267) (lf 3506487) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 119858981978166) (lf 7449468967) (lf 7449468967)) (lf 119310502125705) (lf 8781695141208057757862)) (node (node (lf 10404224882845128286226) (lf 3277151) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437233557518980268054) (lf 16040714439) (lf 13429788191944845393964)) (node (node (lf 2617548835) (lf 3441023) (lf 2617548835) (lf 2617548835)) (lf 4094074925) (lf 136354006221000) (lf 2039929))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 13422960712) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926090784102505085681668) (lf 15772475619)) (node (node (lf 46732801155093) (lf 3547567) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450159) (lf 139650460008506) (lf 1450159) (lf 1450159)) (lf 58829979607107) (lf 15638257865)) (node (node (lf 981886983818403986) (lf 3457383) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772813337) (lf 6107619411) (lf 139104127590605)) (node (node (lf 12013887651) (lf 12214902838) (lf 12013887651) (lf 12013887651)) (lf 1135011022429913260) (lf 122060556427418) (lf 208915598770236))) (node (node (node (lf 385031) (lf 3359011) (lf 385031) (lf 385031)) (node (lf 1053944579064422562) (lf 16912621692) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 128108474425541)) (node (node (lf 30238650343447) (lf 3162443) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 138552693194836) (lf 12148170899) (lf 12148170899)) (lf 7315497029) (lf 61030211084387)) (node (node (lf 14832607389) (lf 3162479) (lf 14832607389) (lf 14832607389)) (lf 33539064487963) (lf 121510330671253) (lf 16040943823)) (node (node (lf 125906229436579) (lf 15704563818) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 1826911) (lf 17114587327)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 13422878792) (lf 127005875298467) (lf 127005875298467)) (lf 4228325409) (lf 122610245099679)) (node (node (lf 1187977) (lf 3309873) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 117659824472116) (lf 15906218149) (lf 15906218149)) (lf 57729796874249) (lf 13208364209916567371846)) (node (node (lf 31338296188951) (lf 3490133) (lf 31338296188951) (lf 31338296188951)) (node (lf 6936804533563976614036) (lf 128658296356966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 122060287959190) (lf 1941737))) (node (node (node (lf 1122439) (lf 3244303) (lf 1122439) (lf 1122439)) (node (lf 1044931881714614408) (lf 16912539772) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 6644392003) (lf 6913040483)) (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (lf 119310502109321) (lf 1908841)) (node (node (lf 87421711769747) (lf 3408225) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091751) (lf 5436465229) (lf 15906726093)) (node (node (lf 3422871587) (lf 57349) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 52232909905947) (lf 206716307046456))) (node (node (node (lf 1417361) (lf 3424537) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 14362484822) (lf 129204361732267) (lf 129204361732267)) (lf 125908377215173) (lf 1876069)) (node (node (lf 83418980840616371454885892) (lf 3195205) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959857203) (lf 125357748158536) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 15638257865)) (node (node (lf 4093878299) (lf 3228009) (lf 4093878299) (lf 4093878299)) (lf 66524279136281) (lf 6107586579) (lf 69826438324327)) (node (node (lf 29140078338083) (lf 13422862408) (lf 29140078338083) (lf 29140078338083)) (lf 1564735) (lf 121510733455565) (lf 16980353213))) (node (node (node (lf 9961593105864873607174) (lf 3178789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 12214255640) (lf 4094009387) (lf 4094009387)) (lf 98531217821735768226848774) (lf 130307766132933)) (node (node (lf 47832446984211) (lf 3342667) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (lf 14832738507) (lf 59930564976683)) (node (node (lf 2214846487) (lf 3309935) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051498) (lf 120960574849172) (lf 16040911023)) (node (node (lf 125906229502117) (lf 16912523388) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 6376087583) (lf 2089213)))) (node (node (node (node (lf 172037) (lf 3211529) (lf 172037) (lf 172037)) (node (lf 12416508069) (lf 14362402902) (lf 12416508069) (lf 12416508069)) (lf 11806195463340117327904) (lf 140202699579551)) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 128654940913716) (lf 3288719403) (lf 3288719403)) (lf 12101532530700077006856) (lf 13208364209366475784230)) (node (node (lf 10330428896601853558792) (lf 3424599) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 846776247694688404) (lf 136355146301546) (lf 846776247694688404) (lf 846776247694688404)) (lf 100949364644900102929465414) (lf 68726792478821)) (node (node (lf 270367) (lf 3416479) (lf 270367) (lf 270367)) (lf 4094124085) (lf 119311441764553) (lf 1908913))) (node (node (node (lf 1122313) (lf 3522835) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1187864) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 7181492323)) (node (node (lf 801725406134829203) (lf 3277117) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16040452267) (lf 116560715481146) (lf 16040452267) (lf 16040452267)) (lf 8560262138234951729288) (lf 66527500738633)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 14027448525) (lf 130307900350637)) (node (node (lf 87650737709102135901454371) (lf 1187845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 1558297154224209946) (lf 16711884985))) (node (node (node (lf 1679493) (lf 3162395) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 15302008932) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276696404100) (lf 59930430971941)) (node (node (lf 117110136348821) (lf 3211591) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 138551887888456) (lf 3691405347) (lf 3691405347)) (lf 119860593524939) (lf 136904835899593)) (node (node (lf 10478020867438799962132) (lf 3391851) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8120639513) (lf 186922681647172) (lf 69826438324271)) (node (node (lf 10773132750418740527108) (lf 14362386518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8523341883) (lf 139103053766813) (lf 210015244632158))) (node (node (node (lf 1302663) (lf 3211559) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 14362001432) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 1062977070778040484)) (node (node (lf 84023517546408279848181766) (lf 3211601) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33538661834789) (lf 139652339056726) (lf 33538661834789) (lf 33538661834789)) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 4228112411) (lf 3391859) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 47834326425623) (lf 131407411994831)) (node (node (lf 56628540137507) (lf 1187847) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866551) (lf 8523604047) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p2458267 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d436e89178c961ccc33f4117822e31644f848e58a1e318a41ec023003e159a407c077101e20f208bccaf01e627340748c71022e2392476c3a906f1239665c88ed185a2f140fd834b042227a464283d705d21eec4df89b9003632744e883a5122e27642d2804513aa11b4472881b135231fc64548e58046007446288e5084a126c16486bb047a07d44f24c9d87ae008c00e83ff13f231fc4d489af1036204c472890f129a30c44ec85a513aa11b43d6849b0c6a1aec6298c9d13c923b64768cb986b22722476c34b0f862f1435b8023003a312436a89d511da27a2638ccaf01e603a46384cb38a9e17c42de4c71939a32cc3df81a7003a007c091885710262324429881b135232e4616834313920bc4638839f13a132e61eb842318fe27e43fa83ff13ea0e944e84cb3834e32ca65bc7ab0e2932ce00e801f0246215c40988c910a6206c4d489cd1966272463883b3073e27d44e887f505e227e42fd87e307ae32aa659cc2d178a0ba41b183d70f86108c1ce8223063132c60a385d4995f27740748caf022e0d4c1ac8cb1139a27241eb8c2c996332c42d089d90ff227e43dd834b06a60d644e689c9178a0ba46594c6b98d6159a65ac911133e24da659c023003e1fec4fa8567121e2444489881b1022204c4d4893713421f8431987cb0f8e1d5429a839d0e3a1e8410e8318996326fc4dc835306b227344e48c2d178a08342cc85970a5a065c0454caf93ba03a4011801f003a069c091885510ae20444098911127232b45dc856713b132b62f7862c99570d941a14ca98ec21f7a653c8111222159a652c3630f85328e0d381229943051c1cd4c9f8e8e019a64ec64b13d9326e3f18c9997d6250264bcc930f952ff65fe8bbc97bf008c0108bde992b115c33e4c5b8e96316a649cb3f11413246178839499171fe44fc48ed991611b44768950922f245c6184c8f967e244a646c6370d2d322e35b81fb04221bac37089e913aa2794644c46d190f18dc34d4c858ff627d2641c2110d59320617883ff072931fe2fd87e298fb11e45e34c59834e316263dc47d0d5531661af801f003a316263cc211180131de3168c758fbe31ce5f5893498e3008400f801d02460c3c637cc5f10a931b6160808a98d7244c3198c69902624e248bc9170f96205c4d24b7596ea26a2633cc5f118d31962ff863118c714443ef4c6190b6205c4c987b498bf267c44f4c5d933e250a62dc74d00cd31663da812318af264c62ac93f10b5314e3ab869e98a322a44d588c4989f204c4c64c4d9122217e4cb885e989726344c788c898931bac5fa4c47832e1042622c7e30a3a1f82621c2eb0729310603b8131106a21864cc8860987f1ed461ecbed0fc530ee2c1851b0fbd30e640d8c3793521f8a61ac3c3072930ce1b282f1068530c6011801f185f151c2b14c2d85d20d8c1a14c2b874a1f2a614c613184f13742ea4c258ea2019a611c7cb1843262c60fc99f13393076408899d0f95306e2d087c29793008c00f8bc8983317bc3f14c178bea1f8a60ac5ef0b2d304e30b859c981f303c4544c1198061f82607c81b181b26243da48a79032229a603cc071221302e1858c09913e301e4088c0593161ed2601cbed0f693006174836106892ffe40b891697fb158c5fdc94712f624525fcc917127e22925fbc99f12212fd61b387c297e714142f54bf183ea08d25f7c7e117db26245f5c9ab13512f9631b8be497d31a5c5f3cbbf13112f9601180210cd22e5c3db4be38c2a16725f0c46b0d2d2f7e31b866897bb0bd4179801897b7261c44048b3903622ca5ecc6cf0ee61aca5ebc2d70042007c1854bd588fa2f1a5e9c457098523b624d881711d92f4623885830a3a1a5a5e7c91f131e26ba470c98711c1180e2a78603179b11c42c14bcb88c61a5a5e4c5490ac52f1e2cf8598972b2e5444f4bc585d20d8c1a24bc388fa168c2cc488d90ca25d44464bc185ae0ea41834bbf935625225dec44b0cd12eee31b8666977316842cb4bb785aa26a44d7881b1026227446288ad0612108c089832c976b0a7c1264bb3885a139c268845111de265c46a4bb18d0219fc281874900cd2ebe340867f0a06116a5d1c52f17452eb6132871a97571dac38d4ba98c721c7c37e4ba78c721c7c5a586fd174b266c4aec9ab12b92e8e162808a9743194400c4b9f8c721c0a5cec3870b9d2e6e12a8396973319343d64b9792862e564cf898a972703e407b8b46972325ec4a74b8f818215825c6c4030c3e1fca5c5c0c106152e260b78394970f0e545c2c1970b9d2e0e0a385ce970320544a34b7f81e60cb25bec44b0abd2dee5ba891a96f3193c3d64b77900600325bac81b121d2d8600681dd16c12dce2ee806696e30bdc17c801896df1c5438d829909f2019a5b6c8351053014c402882896d7083c1634b698ffe00325b3c65300312d960688b63801a2d8602987ff132e209a5afc32b16bb26245adc9ab11512d565aa883296b3246c40d89890f612d5e4778b55932e23f25a9c7430e82019a5a8c4dd169f18642e64b4d87de1f825a5c3b30f912d2623e8594968f07fc1008b45801a01dc401899910692d0e41a807696831f1c59fc81313412cf610586b0967711f459cc2110d612cde1aa87b4966b115c0fa868096672cb40fa8b2e96630d4c5234b2f86960c64596c35506b62a3a595c027016a05840a4807900cd) (ReplayFast.packedGroup 6 0x16846c2881514a537762fd8c769bb726a440d89350c59376653386390cc229bc6ebc66716832d044a24dd59916298a6e9ca6f14ce18e46e686b70d72298c6a18dd19a921ed26e7c811133a1f1a6a1c09b012e0d2c1ab8d429b9b33fc33348178fee205a6e5c2170d69370635f8a4e902f29cc0608a671b82296c2fa87fb14d60d7c0d387b51312264c40d88171352216c3f187df199204741eb83df0eae291c0748a4b14c60bc46a94dc19b8237263fd8a6a9b8337044a188111316370e1af87b49b831ebc3e7866114ce18e403e807900b2199c33586b90d7e10ec5318a4f1afe16ac314856b09c217323e7c7cf14ce01f402c805513861c7438f8a6f0ff629ac1af81a70f6a263440989390fb215ac2f3862d01c617bc05a894789c2175244fc3df182d1f3e533839d0f9e29ac6e1871f14de227c18a83130786251c5258dc1131a204c4648da706be371e1ef8d3f834e108a44fc7cf14d60e7406086610cae015c02a89c3148603841ae8017061e07e444f8811131634fc3dc4dc38f9e29ac1ce80c10cc2370c521835d1b8b30241874dc394ce18e418a8313128e199c4a18811131637061af87b6928f026c04b86b704791f3e060866114ce18e43e78a570b4236145298dc1102b19ac4a38815122a159a6e0cd8d14cd36fe32a87ac9b7b26d4466c423103320644664dbb89c2174a3e7c39d0ff61f3a6dcc7570d2d1f3e060866114ce18e432b809d0136016402b8a6f0ea61c7c3e78a530b4a293c6cc899b1342206c40989a9128a199c35b86bb14c61e8444087551b6f29cc6d9c5fb0fbd1f3e2a387cf0ac119860ea866114d636dc6d947cf991e1f3a6dbc6610f7e29aa6dac2dd065936ce04d80970dce08f259fcb3f128936c61b182e9063136a604d809706ca08f2330c6611022262c6d44daf8d721ec26d6c46d0d3534fe04d80971a7d36ae3ab86989b53075404d80970f6234fe35b8d3e9b4f1fdc5394da5889219926d1c55116d136860d3811c9b3f03cc6cec3d90659366e1748a469b331c7c3e44d978a9615345b14d9596ba0cb26c9c2ed05de00626c8c6390e4211343324d8f915226ac4294d8d8e3e36226c5c7fb0ea536263fd8a6e9b070b743d4466183aa026c04b866114c6360c53586d51b0f1efc11e4d858b461684527844b14a5360e3308a6303aa026c04b807b00ae1b4411b81fb04160844134823d0cae1b444408a730696291c04e809b00f601e402c80570f6a262440d88a9135210441f2832b0fc20b4c16e875514961e843a987d5072536061eb834890ff003443f88039332200a6bfc09d012e1b5c23e84bc96ef069c2144805900a11145bb4d7d834a2db65b680769af70a046bbc27b084135c623185869adb03cc2c34881813a026c02c80570ee61fdc3a987a0906b0a0413d842890130b541964661933a24440ea8a670c7219846b687bf14d61ec44c4881b129226a46b88a4303b607746bb8a730eae25fc4af89ff137e026c04b808d0d321a5c0fd82370dd2293c233846b0fbe1f84156818700ee20d441b88051012200c44488f11102003410182db07de1ea412685571af31c0c37f84e909a135de3fb8a6f1aeb1c7c5a54d7194ce35b43df8a6b0f62262440d89a906c2291c6b98a730fee35c45374d738eae33826b8c99d1ad535be0cf83e3084d35b64ce86390136025c119823d03f61eec53587b11312206c4a486990eae29cc3fb8a6f1ad71c7c3e34d6986ce08f26b3c0cb061119860ea809b012e1adc35c86bb0cc208f45358a4f06ce16942d18a4314a6295c51f8c2f819e30ba6b2c1a70c61358e1cf84229ac303a42ce4d5f834e04826aec2370eaa07ec34c4d5b86b6356616b839f060d355e37484bc9aab1b5c3554d5384220d226a8c82700a534c62f785f51a61353e1d9835b1a9b1f2c6a5cc210f6935265a0898c9a8f262c6a2c811133a332a6a1c23b1a8308445234d3f847a34f61a587b49a77151c69cc0cf0ac134de35f844b0cc934d64c587b09a670d743da4d318b9a296a697c3d7072534b6231843b09792da64008b689a5711b42c14d2993262ffc2b04d27819e0c22692c44b0cca2fec2af4d2380ee1d9441d893112ed3486122824b0b7a16ec094812d099e132c5b148ef932e23ba1e8c4f508c10f3e1e88061079d347e31b863916321dac58f4d1d8f96266c40d89a91699346e05d810a9a33084411d44ff89fe13ec33e4d178eee345610a86ac99ef11fc67b4d138a02116a688c50108c1343e3b98a629a1b19243404d0b95fe16845784d098b2e12a42ce4b738bbe2dca683c47b0d55341636786ac9a0717bc6644d0186b61ed267fcb970f6133f64d78cfb989e1ec2475c97b11d533e65f787b099ef1dd43554cf58e3a19f2679c5f10c5933c623186b499df1dcc3564ced84220d12675c3ef18fd33a64f6871f13c9339e152842699cb1ed4653898a99c72fdc4c54ce187ca1f8266fc63503f61ab266ec64f0d55336e0fd834499b3206c48d858299af1f1c66acbeb1335334e65c869a99a3206c4d48c7e999f17ec6644ccd93562502665c3b30f9533261f287e2998f11b42fd8cc598fe330e5e785829983263c48f4cbf96f6160a65ec9ab123532ee37387c299732efc4a04caf93d22f7c4f24c9d83ea1b7433f4c8b88da1a5a642c6f306f531c632587ac98c7051c05f4c0b8042007c16a8c0a98b3)) (q (ReplayFast.packedGroup 6 0x26c35b8ed114c61dcc3d08ecf0c9e1aac399847d1b82297a767c8810c923b3a768c6b90d7a297c527859f1d2d3b3e44087ad100201ec03c87730d8a1fcc356881106761022766c71107353b2e03c80551d9302f40a44ec78f5a2f764e18a0317b93b163248ec385d21eb2760c7550e293afe4e18a031742006417987ac9d7b3ae45214ebb8896159a75cc9c31406364c3d64eb79022292a75ac7b1131a263c4d78ce09d670f945234eb180f2280c0858d1b01720e52757c7ad063e071c00c4ead834e18ca755c46d0b061a5c754cb9112413a9e04e8097140601f424384c09d4b2fb43ef4ea394c61d5c5334ea18daa1f0a74cc7c71d32268274fc09d01361c7438f87a10ed6299a74ec20b0d593a6e6158c210f653a5e35b86bd1d2d3a664c7891f0b052f4e36f8bd29d2f2f4c527481387ae0f941ef88129d2b153c6954e9397da1eca5e9c09d012e2f4a748c2eb0f593a3e3d88e8d99c6157a745c4570dc619f2744c2ef0f5926a64d489ab126a387a743c64903ea1b2c3404e8587be1f82741c99f047e22d41bb4e8181e60d4c6f683e51c120cb273fc39f05ae0c2273ec6390ccd38f61968b93065520de41b80769bab1d543b98e3d1ba939ee6a487b09cf311b42c34e7798421ec273ac6c50cf931a652d805500b217ac6e48c691b4d39ae6ff87b898d328fc2fa8e1d127a24fc4d985f518d2263c4c687df0eaa39547174c69927238725b3c1a70c5a31a43dc481b927e24f2408c05900aa17ac537881b07fe291c1eb8b670f5a0bac52183b3069a1f2c4ce8811118e108c0d38a3e96cf206c1ff8a470ff229ac1aa87b514de1eac50189c3131620444ce8b6714ce1f1c3e5871f073a297c735864d0732051c00c4b67931620444ce87ab14de200450189c316ce051c2ea87111cae0e62739c147128d39c625d8a4e90371fe440d4e6d8f761a0240dc81b100229ac3fb8a6f1cda39be3b687f29cdb39ac1c982f105d6291c52183551cc939ae03d805704d20744734c1cf0f592e965d286fe9ccf07d418f4e659a96332a69ecc210fa1206e02b80550fae206c17583d490371f5c02b805507aa1fe440d8a470fae29bc1ce8a6b12930d546a6481b8fae29bc1ce88010fe61eb43aa87f914d61e443b987cb1336267440d88111292262c69e8a630c6a026c04b834103f61a6435c823d03ea297a731c6eb0f8539860748588992f325c1834e5f834e37b472ece530c59396e38e867e9cb30ea43e548018bde20043fc8df914d5395e1ce87ca9cab1adc3d84e53997a24d271ec7730eda298c31f8a669003200403e80790c5135064d388a7060d20064008d411c7a17bc03e80790c4e171c5378e51948e29cc03d8079082233244d4881b13361f2c1ce83b3074a290c6218a4a9c9f1ebc3fe4e4d99aa1f2a725ccd50fbd20066a08e3d10021ff26a3cd470f6537c604e80970d6e1afc6f84e499a921eca723ccfd0fbd200640085a1197635045398e3d14de17bc03e807900ae01541b183d514860ecc3e5899b103626a43f183d707be292c17886270b8e0e52722c3b31c8718b4720c7cb1c7f307c49b4e3d900201f403c85d90c4d38ee31f8696975b194c5d64df385aa0c1a6f2c4631bc9366e06e831e9a83015402c86150fee17aa666c4150c59324670387ac92873334454480180b201546f988010c2a179a400ce0d14a617bc02c805514e6179c2e285c71286200261bc70f0735250e48886b70e6a01ec02b87d70f221fec38b871314d607443d587b104ce26241ca881b07ae30da488c09b012e38bc3aa876b14c61fec53587df1352206c4c487b51b5e0d2c1ad8a5f1486209e0fa823c9027292c6488a469003299c53986ed13fe26fc0468d9b0fbe1f8c3aa82b10eba1d5c53187fb14d635044c5898d1022204c4888943127218b40bc8077106620044138e2f0d6e1b143678a5f149e18e46c8844b177a34dc2b3828302b2014a717c09d01361f4c3d04d9b8dda26a440d89891b92350604d80970f621ed435b834b1b36297c35c8a63047638bc6a04d9b813a026c03e807b0e8a1e843c5864906b60d543d68d9b148538e63aa87de9c6f253440989af0fbd38d63758e3386ca1f0a718c71d0cc938be3da8e2d86ae28fa715c9351c53206c4d48cc89c4f027404b8e2588fa1b4c2d184c09c471bac710c5a30f85387e51f8e1d834e18b270dc0cf061538664d788ad931e22b270bc9af1c2b263c4a64e1393662ffc2af4e118c9e1c4a707c0551386041c0714e0d80b201542f64e0b873e0de2704c923127e22ba703c0170ca9381648e899f12fd380e2a3846d0896160c5bd855e9c03027404b807d140601644e1848708c212f25d0ca0313862e826ffc35f147d37f635c8a5e9be737cc6fdca6b0bde37e651f8df786be069c3da8df58c5a31a6634898c9be701f403c805900aa18a43fa85ec997f32fc6c24df18986293a6f7ccbd131137b607985849bd70f5c6168a469bbf027404d805900ae377a6f4c7550f41379e2a3855e9bcb1d5434b4de38136025c1b28d189bc31fd45374d2d9a5a160a6efc7df0eaa362e6c587a09bbb17642e64dd987ae1f8a6e9c36506891f3e3e78a3e902f1afc67f8bbc902b0e743ec47cf8182198432b805900ae1f3c40b87531ba629ac6ec8a670c72198440a8a570d6e027404d87a10ff21d5453981a71bb936162a38560902b) (ReplayFast.packedGroup 6 0x3dee11084bc9ef3352c6cc470b8e16174a450c98f1141257e4cf895e9eef263c4c687b49eeb1154342473d8e7a1c4c27a867c9a7b34f43da4f7383220e527b8c7370e72019a7b7c25d072520ce41980769edb0a341344e3b88da38ea7b5c3bb0f953da615882af06553d9e1fb8f658c021f8a7b1c0cb07760c22417c053126220ba7b0c6051ebf153c2c14f5d8f4619927adc2d501e60d3c1978e090b113d6660f891c9eaf18dc57348039006003265bccb7072523664c388d89eab0a8c150832a9ea7098c1c94f51873a03041844f4f8f4e37b246bc8ff1332235a072c0b502c203927a6c1c303f13d2e0e581c907253d263d5864b0c9a3d1e13483929e8b118c3554f4381e629f27a0ccd50f913cfe14483929e7b17ec7234f3b872e0bdc1344f3983fe190c34c4f378bea3cd63ab87de9e6714f45aacb5500ed3cc62fa8e469e5f09941c94d938592364a796c5ef0b293cae30a87f29e530b240fd82329e4f08fc1cd4f258a9e2b92791c4550cf93c861cd839302c62dba64fc749193d3c7e03b8833112123764cb88dc9e3b08441a04f1b85ba0fbc1bc4f19842e0d22206c193032e2ee2205c40d010a102a78bc6bd08da1ec46f785889e2b268449c8dfd0f953c4e24085230a5e1e82788c3fd17453c3e15f82689e1b2e541834f0b8bc61784033422f846208bc2614f098bf218c428685829e0f018c03283cc9e0b065c2074f038d723c063d98be70d353bfe18e831902d6038a77ec3a515912ebe5d7802b0d01349631b8d249df70b7477cc3d906553bde16987ac92ff25fc3d44ef583d219fa636c03b18d93bce013802b0ae92df62a48b7c9de31b643424eef85220f32776c2d705aa2a9a770c5a10ae53b56519808a9c0b18dc31c8b169b07360c7028dec9067265c4194ecf8d2e32e43324e2f8f5238142c14d2d804e00ac2bb496f9a5a25bc53984bb14de20447678a6a9a5b298c4b78a730976200403d80790d6e1dcc44087f30c9e1ab41088ed492df12ec4088912923f265c4b749138fb61ff225dc81114d6297c42d8c69013a025c2ec8a530a8e12ec77086b70d7e293c3fb8e2f14e61d542fd87df135e263c489891f1a5a157a775c6d709853b8642d8c690bb2294c2a3881114d61ec474789890876112c4d5891b1dc217ec6d34ee1949e298c04e80970b06118c36b84bc8977216c63485d90af2204453585ab0975383603b80fb107225d44284deb87ae1fca5fdc2d7060d26762af8bfb0cd112ee52f8a530d721a1c2a38579013a025c501807d1d1e10ec2258a4f090e12ea4a6c3ff069124f61c6814890231fec706885b1022298c4a685a5147e293c2368a6f0ff229cc2fd81a70c5a24e449b893d131e267c49f891f133a26cc2c48ccb18fe33240748deb1485394616a8b7e929b3b9c42d8811129a1b645318a6f013a026c2fd8e510f421d544d4c9a91b65394638e873314ce1d5c66b8db2929b29bc2bc8a5f1ca2298c31b8ee9149e11b4770894d0d2d3ba63728ea6929b25344c789af1b663b9e3fc8a729dcb35ac5334ee38e3a1f1a728ca630d6e1aec7284ee18eaa1fe453985fb013a026c37387a10e3a1f1c4ce899f126e387a76fc1fb0d3539c65a086649ca33a9c5274ddf813a025c231846d1ce1364e0fd823a92230bc41a4481190221fd46ef881110b61b3453985fb12212dc64e18a031b2520463668ddf0c9e216c02a89c31406016453785ed0f5a2dc45ee8ecb1dbe16943e1881114e617ec7284edf8c9e15e4501807d09023b763b586aa9023377c32787ad100201ec03c877d0fe6204419a840897a716945e94edb991e157a76cc98f12250e461c887ac9bbf1b5442d87f914e617ec4d487f914e617ec63f8ccf1bbe0f7c52386491daf292c6e0c2f10f591a9e3df86a7047525164c7894490af263c42b485b90b629ac3fd8dc09da73b4c4d84dc19b82216c5358a5700aa01642d085ec9da30f644a74ebf87ca253a6e0cc691002295c2cb8dc100f601e4501807d00b228fc0858d1b01723afc53987ad1da2175438687f31dab20442044ebf8b2e02e4523807d00b23b541eb83ef1d7e292a76ac597017203a45378a470fb601ec03c807d00b210440d383531d7e292c1d282dd084631441964ebf9ce60e6c3d68eb38e2217524a7c2d519960d344a74eb18766033c1ac8ccb1342263c48988a106123abe3d385609b83295c42d8a6b1002015402c85ed0b422ee42ca81070b42280c03e8ebf06ca1f0c372848291d3263c474485b94ae216c6e04e0f8b3e2d226fec15b0c5937066e08e4e929f2684456832c90b7295c42d8dc114e6291c400894f0b3a03a4759807b00f21f5c20883550f6a26244d588a9065a0b747588a4a9163233c458494f9b82253c5398dfd0eaa0f94608c355182137f67178a0300fa1ba4241494f98d2200403d80571386280c03e80591bfa1eb45b88ecb0baa138439a876b0e2a073c133485b94ae200442d859d0b2e253c5ee87ad1bfb1a843528e2e929f298c2318dc118d217643d7807b00fa28fc2d88dc3095a26445ee8e2f12f61eb43aa878b129e18d43258dfd0d2d216e63485d914a6295c4e18a0301d2041c7078a3f0fae370c1af81a7132624fc42d811d019e290c1748eae9da72e4434b4dc18fee3702768c0b9128d3706537805500b217b46e08ecf8f62262c4cf899d1d6f30ac75b4dc1813a))) (q (q (ReplayFast.packedGroup 6 0x3f863d58342931b0f7c4c64fdf81aa3f7640588469fb704b45b14fd9908a20aa7ebc095012218c27eacaf50be22c0252dca5b002600544864fd39036160c46e862a9fa3114400688da91bb10d428685610abe032424584eb11b93f3e16b88f89a43233c4ae8d210dfd3f3640388628a2718dc31e851291bb114446a88dd16d2190c23a4fcb909e20da7e4ca1b1f8f23e44d64fc58c7a18ec31b80350abe361422580c91f89144e01a85131f8b11d400688e29f8711342af4fc18be22b027dfca990be22a5a7decae50be22b8a7ddc54f0b093ee67dc85f50bf62bca7dccaff0be22c2a7dbc2dd06553ed612b87169e4309947904fb3896212d43d04fb192ea24944be8957166e30846cc4faf81e616227d6cab50e3e2ac27d5c07d00f2189a7d4cc9f00ce11643414fa7857e0b0c0e94fa5842a1ad27d1c2651ee21c527d0cf710e253e7e38d898704cd3e7601e80390b313e6e0ca81109f3314b42434dab8c7e36aa513ca271f2f0f7c3f14a3b9476378e591871f16292f960c8814894772c8c50f8b14946f1f3c52f4a339c0a28be38f866494570e946cc4a2799922a9a511c957124a287e31c866494370fbc3f14a17958e2acc16e83ef06ed284e0428628941f00a4013831c8c4b194c17687ac8c43189404386209417020c03f8628940f1e443cb8712940706540864a018f5a071c18c49f793c617ac2b849e38aea05b42b849999002175c4cc49c3820e0d0a4decc930f9126e60318148935700a40138320933f00f401d86b48aff15fc19749998b8a176c4c38066932f169436987c2931f169436f87c2930f1c4c146871a930b192c22c84df0e25260e35c8be48033277c00c497f93b625fa4bec9cf12f925ee4fb897a92eb27cc4ba496993f625a24abc9ef12ad24fe4eb893e9263272c498492b938e24aa493c9eb124d24964f389249247274c491490d93c62432045c9c30115242e4e1890a921327044844037804a00da016c9bb0059230e00d88c2930300a46f14045804a0112020c08f0081010e0478042808300bc0204043805e010a045c9bd0115005600a808a8027004c0454019943e00624bfca1b003125f6507801892f728dc00c4975946600624b4ca3b0031255e5178018927f285c00c493194160062495ca070031249e5158018924b289c00c492394260062486ca230031242e50180189213280400c40818102006203fc07f003100f601e8018807700ec00c4037806e0062016c02d0031230e4dc80188107020c00c403980720062029c8c300a50036461800c910b230c442482591862092424c8c3109101de4988076904724c4411482d92ea20b2406c9751019202e4ba880a920725d448148f592ea23d2436c98710d921a64c38868900f261c4034907930e255a43dc98710f5213e4c3884e908b261c4224821930e2082438c99910e123ee4cc896891e3266447848899332222243cc99910f1210e4cc8842910f265c443487d932e21f2425c997109521d64c7887490cf263c43348f9933e25fa0afc99f02bd234e4cf8926916b267c45a4873935621ca41dc9ab107506264d58188919f26ac492483f919e20fa41cc8cf107102c646780b0917b233c45e485d919e2172278c93f09e121ae49f886a906324fc41848d1927e24aa44dc93f124510e64bd8438837f25ec0df47a9930a1ea244cc9830f5121d64c087a890e725f43d4455992161562438c9070ab121be486855890db24242ac451f91f6147a278c8f909e110e6468843890d7234c21c42e791360b9a434c89905cd06fe43981be90cf21c40df483f90ea06fa41dc86f037d0626436818882bf219c0af483990d6057a418c86902bd02c641f80b080ef20ec03b482d907201da029c83100a520ae4158052901b20b4029400d901a0032405c80b0019201e403800c91530d5c4544bb7869e2eda767c6371d9d349635d8d24972700c45c94b4780662d1a789c03d1e25324605e8c908fff00843ff4f038c6e3c0a39ec64b0e793ba62d28ee898a718fc6294f11807a3c4278cc2f31e3130d61758c349a2f194468b4c0b86a2302a07ec03101f92eae3278baa8597024c16540d5803e035206bc01f01ad077e01081de83c700840f141e180420782080c031020103ee01880fa81ff00c407f420580660812101c033040511ce01a847288ef00d423b4475806a11d2228c02308a12ece0118bb2889f008c2274041803a010229ec0950a79010e00e804281a7007c0694f4d8dbe38826f1c2891e99344e0158d129a371b546f14d11805634422a2c0391a35121e01e8486890300f42404485807a1212241c03d0905117e015845e835302742a240e1804e0382071c02701c5026604c81a8835702640d54045806e01125dac27317692e8e01e8ba2821700e4085410d80720432088c0390221043e01c810e88b700ac22d40e7804e039a10dc03b04351186015846088bb00ac22e41f9805207e2072c02701c935c627a84e087a300ac1e8491b8dc21f0a454c0f30f6a26244d588a912360cc419681fb0f4e35c435947ff8c6e1904321800d03c21ffc4cb88769f2b0bc478e4f93834e0d642114f9182de17b47c7c06507a93e3626e85cc931b26344c78f8b935e31fa7c4c47f0d693e1e1958e190fc13e1626e864f0efe1c4a7c1c9af1f03263c4c68dae9eff13742994f7d98e618c24b1c97b12c5) (ReplayFast.packedGroup 6 0x47163fa89fb13be34b44ed91c5139e151c2fd82d31d02271a8e2c7f513f634b44ed8011001e470e17482f11262274c1ef90cd138d470629485d2a37f063c20451bd93960bac49151bb8b423bca8dcc5fb144d46de39591b5876a1f4273ec1dd1cf946ce07b8806a363018c0308752a35f161c754cea90d3546b637284c2a35711bc2388b44a3530f241e58066a34f17e47d751a581e62a328d1c39505160e6a153c2a7036a09328d0cc4307320af47b6519f83ea19fa8cec9451142466e33387a5060d46661b18bc5068202cc1fe810ca32f0ffc1c951958c7a464e16c887496c3076c5b051918af21a6c0fd8341068a101c0864edd8c9e3b721dcc3b90e561f228c7c63d05b223e28c6c3630681462e01a882922fd46265ad8873065a0cac32080eb01de2d1a8c3c3a9230b0c245fc8560a307063408551818ca2255a8bfc51922fb061c5a1517b865a0ab419744658aa211942c3517984220d9411c517781860b6c184517587660d644508945061e0c1c06580c30f4a0b6433386690e521cac21f8b629f3f1eac7cf517388a644328b8c015007118263048ca8a2df1dac356516d8aa2200a8b5c59922d314b42415167887615c28b2c4591ce9458e04a808f093e29328b0c6090fbd457e3028af4a2bb15242de515b816603828acc55111f1455e8a88376a2ab033c6999153972a0c228a8c1b104ea093a8a7c5470b0a37bc3da4e5b83aa396a8a6c9af198240e28a5c85f216145264cd88cf0b75451e45e89a6a28b04b409480d4a287158c8a0cbff1131349e1ac8d26a27f11b45684c258e9e309289ec0350062161a89dc63f11f144e60298904a10b0b5c1d39084a26f11b489ac6970f46160a899c3ad0f9544c649c8f1520063542089ccc11db240e40898d84a25f38fc3e3512d887e200a895c1a7084d44a616e832d1f96449e2a680a11a51449627a845ca247173c890d0d50aed447e8518e58a23b1694880511b834e035288cc3db16d9445e2a4855ea22b119487f5113834a18b2888c4572219443e0608576a21b167c2b8510b814203f25c5c1d5171544262ec85729cc339841a15107983e22aa882cc931cb1440e4d3881921713b4e3b0846b1da632a2880c4570ae943fe2a88582a1fb307c60a50fb9cb238fc31550cd86b2433287cc5470b052d262d18b48a1ef233c49a50f58bde173a86cd0d90b9943ce3e287fca1e31ccc33e50ef81a23612876c2f50f5943ae36286490e8a19fa874cb1f0c722c42873c9b5103243961ef90e3873e3e4a870c2f321bf194c3d650dd85e62e6286dc1290b7933c60fd8cf0a1b306442e950d784321ad266ecaf919ba2bda86ac161016a0382869c8b5118d310616b830906f20ddc06481811881434639d87d8a19f0b5c1d38d66a19b0b5c83050cb90ae24e2864c23f0e29431e1d587c904f20dda862c3f307e22d0a7f7c2dd1fdd430e1ef90b8a183036c0b850bf89da2db285ec37706f60b9409850bb89e606a285cc3a51a7d42de5218013002a24c285acc1f1cb142ce2fa8e5919aa1f8a4fec4d311ee014c4fe800ca16305f40548130a15f352c72c50ad830e17e45a14c0998120c22855c0a301a942a600a8974a14f302c4e650a58f6a28c2851c9a52143206c316509f8b12160c05680faa13b02842a98584a1371d5c58c50998a7218c284bc5a114fd425600f801d022e047a849c4570d09424622b8570a11f154c0548584a11b2194098508b82f218b2844c85f1aa1421e37d824ea10b034418650838a9a03242b04c3b8c1a30ea840c51b0b0541fe3068cc3195141262ff9048a0fb0b945b4507b8c722a7a83cc1a714e941de4198b4320d234a42af844d088a35440638802a0eb1b3c63d5073a0d23a3a838c833168641c48348d28a0e303340628d510882200a837c63d0c76200a836c5fb207141ae69c90698a96153440150678c9619fa832c833106e201c2208d50a0c707241334c15915626b419687e301d23052830c39f207d417e2a38afea0bb0f6455d505b82620de282cc2f305ea25a282bc21708fe40b282ac1250b9d414e2af87a3177941363da898b17ee4132828c39d024a0de2827c8331aa211342b3504d906620dc6a88441100e15340648d288883152c220855ea097313c45b4fcb865a3da47e580fca093239431550478262223412750458c722be2821c1fb1b5541062a5864510e940fe0678f93207b319c184503b8ca6096c38a50398a8e161281bc39f206b067c21150338a8e21d2818c2d7074e40be0688308a05b004c01d502b8dfe13a438150278c921ccc813473f8c961cfc34150298c92409e362867e9fcb18e43af8fe4a04b0554620c2ab1881408e2948d709a5334a43da50218ebe1f8280fc8bd1369407627586328abb0c2c3d1855d0cd1406e28584d2a033152c2a68b68a02f17bc80ac0e91771404e2ab8806a0231cbc029896ca01f29845148b6ca01b122c315500b8c8a40262aa88f8a00f0e7c18450058eae3a9675287b2a00714ec315500183aa1a1227fc4ff03513ffe2ab855502562d127e9c547135e26cc76c8cc11fa621d266cccd913113ff640d862a9ff72f3c3ef4ff998fe3e4c7fbc81913693fd629c8b6c9fe71b6433f4ff1908a218a7f7c3ef06593fb631f875711f226b43ef4feb8a5e12027f4c6490cf93f9e29181a89fcb199c5a1872110513f8e1f983f116d9)) (q (ReplayFast.packedGroup 6 0xfdc3a28ef093df069c067811c87ef49d44fd800f002225ec90d89f324b224c402f805d00b600ac0148ef10db20f5438e87330d0234345a589ef0c6a249c4d1899b0eae258c5f58e850dfe1f841fb8922a4eb486c3fc89f2a4df307c463521b8022003c937893106b6486a937c7d100be009c01483610639486e007801100be009c014926f073a0c7c49883b312f61d1490d526fa4de1c7490d5271855a49c2939c1b7035e0c1a938c2a1084149be008800f24361d1469e897aa4db0b842a688f8a4cb20a492ec8930595496e0d7832a939f18cc287853c8fa30044007925b12ea1f444e7925d166e265440c9265073a108c0d389c68fa3003c00889cf07b2248c3e889cb24c6496c4ba897b166e262c60f805f004e00a4935ce57063d49a60799038a4cf0f5c21152658fa2272c02f802700520c7a931c05f004e00a4930c3c3063d497e222855ea4bb1f444e5805f0696283a92dc7d11396496602f802700520d9c18e52578a92158292ac9af199d494e5f58cce9aef0ebc6bb8306a4a3083c35940b1819202c2927d0ad168614e4315524d859610a2925c3b1034a48ca3e8c7d1138d492636886aca48f332c4bd524584c60e6a921cccb24831fdc4bd523f90f6078291ec5190d2d48ee1628410a473098c200839aa46f0ecc210523585aa0d341f180f9065940be1d8902ea4671ed4625cc4b0845358e1a683d91ac548c631b8926a45f111440351cd98422cda794cc0319911f46008800f239a25d44e782fb06d20b541a680250052069c6998989132a2d6c40c87d106563ca421347d1801e00443e8897b139e0f94914c7f713f542fe2f88dec8fa3004400791cd12ea273c69989951032264c40d898b18be307c0d382d5069a0ecc7b183071f2620d41f083e3034e27044dd801b1bee1f44319850f217d47364e7922907ca4732916c3b3019e489a915c5f9213148a600780110ff625ec1d981a7139e0b541a6903f084625fc46491bb115a2dfc4ef522786122284912c9a11995488e8348b42a4431d7441943f7847e34ba0c2c3f7065a06143f1521f8f6a37be6f78586a43b1c746e8521b805600a436e8684a3eb00ac01391f4a43317d43f185bd07ae485e0928394917f203445f52158c6e38ba909c7290f8d48461a890aea41f10b426851878a92461a845c5fd2115483607c8584a41716742cf8482a413186c2e65187819e461a903c7b3240b21cc4c45203873a34f2900c3d7206f17bc3f94f6587ba40da1f9c3f31ec947fe213815b084147f62758de6a3ef47c421181591b0947c60ae8d84a3bf076c83451c38eaa1f9a8dec3a50f91449e1d48d3c9a5b39dc3e4405f8022003c02f897505a646f44fd8d2d0f6a26245ad91df13b6470c4e783e5065a47c48fe912723ed47f68de89fb001e00448e189cf07ca34b402f89750f6a26245ad82d3065607ec3d58025005207fc4f586d1046e1e5435651f1a3e2279c8ef89db0022003c02f89751a5a1ed44c482d30a9618ec43951f7a37a27ec00780112386273c1f2805f12ea34b43da898916b62fac16989c11376006c4018f670fc231147b48b42a387477c4ed800f002246f48e189faa3e3003c00891f712f61eac015802923e1479e0ee83af060d477e008800f00be25d48fb897b1a5a1ed44c48beb237a27ec8f391df13960bac1748a26a3f725f41ef82f1124534b6008800f00be25d41ad83551a5947de3e291bd00be1ff28f5c3f51ed21f828ded1eb1316307c8de51eb8022003c02f897523ee273c1aa91eaa3f3098c38a51bd801e00443fb897b199646f28fbc00f00221fdc4bd805f12ea0ba46a78930a3eb17642bb51f387ca0caa8f8c7450d0547b660f91ed0f8d47be3b59074a3db2fdc47c86590abd47ae008800f00be47a63da8974a3cf0044007805f12ea0d6c8f387b51246262c4c482f1183e2fac4e78ccb12f6477c66451e78022003c02f897506b60e7c1ef87b51316262460f8beb0f961f8c8ef897aa3cb065c0c88396a3bf00ac0138011001e15dc2ec85f5121926ae0d384231192313c6e1405f80be272c17591df1356017402d87fb07a5478e80c91e190ee077a8efc05f06ce272a8eec63b0c7a2da202fc011001e4714008800f00be472e1ac892a80bf017c8dd89db23b60b4c1d98309114226848e551db819e271a4dec9bd0611476639a8712a2f31b548bc405f801e004402f91c58ff625ea736c1a71a7638fe65a862c9a5b25f417489ca80bf277c02f85fb239924f61d986331c7e1f4202fc9df1a5a016c02f87c50bd617b477985a5001e004449587bb13ae39b44f3893d124e11b435d91c523af26948e7c81b1c39471631b80250022003c01491c5139e3ebc4908b910d3607ec11c836723914716008800f05d2472249ec9e713be0044007893d13f647143aa8db3135a307c3e3871f0ed6255a8e2c9df0f56016c008800f0d5a1aac0fd84630902021c29685270baa052417582f112623d6c4e7493d8f56016c00787730d56120404386190a4e1fcc49e85d49cdb1eac01580291cd934b64ef8011001e34b44ed8547238a25ec8e782f113a6004400782e91262276c61589a11db234e44e351d597f2157a8e9c0d123a311342228b62a37b30ac8de51cf801e00448e2897b13be273c8e5899b17d6333c8e6c7f913f5472e008800f1856248c17591c9999624c28e3c8731335) (q (ReplayFast.packedGroup 6 0x140c22e52938f2e45f27a8c00f22fa3d442b88503251e117421d89250e3a00f401b929109821adc9498b8113221ec43758974a5271adc33286370dae249a948c79922f94a3e3a2917ca51b18143ef5283a40a1ec2918c00f0f5600ec01e843b096a19943589230a4f713d426f5277931634028fdc2c9046d45f67a887d90fee1fec1ce896912ea45f449589ab86be26aa7bbcf77119147a60b18148a2fb0f948fd4f51801e242c03f8039007a0204041802d1212230c78585d904e224343fb917d0ff625a4313892512ea17d42ce8f51003224c42a78d01131626244c988d317d6206c2de85bb0fc64124315862d02fe13941f3815316d945f6007917d1262176448682d30f5601fc01d8039007a020c3fb87fb12d2189c4ba85f50b3a0d6c00c87b50a9e262c4c488f917d618dc3ef892723971d5435a517d8bb2243417582e90fee25f44b485f50ff6289c4ba9105935e0d547bb4f51801e0bac3d587451ea23c2c2ec85e10bc60f240fb84df17621e7c503826f05353d4600787d923520c4422c85769e1b0a241334d2f86a20b5478687b299c7143c8be4ca78c9e1df435a4b6186ce0c6a4fdc5471d0127ae2fd862a93cf11342228b60939717643ec8f510aed1abe007803b007a1adc35c89270c9e1dac35749c78b0e14642c249c1801e00ec01c82d305aa0b5c4be894d12451f460ed82d906150176079811c804f338c2b1402582120d0a00dd1051781003e00789c68023193c3c091f8801f009c3e8800f06c2272a007c00f0022006c4f591cb13820174012405f87ae3e4a02ec05f00362de44f54029831a0432012c00f0022279c1ce839f124623240d387d1003627ac10891cb00be0174012801100521b4411b82c9059e109c1348d2e93cf23243e8801b13d6472c012802904221b4411b82c916ed276e4d08b4a9383313c93d91e887ef1dac327805b8da2320a00dc00f00221f44013836112620d944ba892b13f6276c1fb89e7239636bc4c58bf71326315462f80cf2486016c8178ca707ee279c4e0801b089a112c414881f1947010c651405b819e0fdc4f389c100361e9c2b1844d0896111402d881d1aa2010c0d08122a4870ebc0ee830ea3eb11b48edc54f0be2160a4fdc00f0022476c48680270fa224ac1fb89e706ca25d46d7898b183e0d844988df70bea490c4fd51db87ee279c008800f0fa2009c1b289751b5e262c60f8361126247d49234ef389061672507c98917d6305a4f7c0cf24ad277e1ef89ba93af04241a443bb8776032c187460d8c1a32a24e9c54f251d26ee3ab87e0862f14d416487a0811710fc31d866880b726ec00d82db05b22da2013c02713a600440078a0f12620e7c16b8ef312ea277c4ed91cb00b64a0c4c58c5f23b60c2202dc9d30022003c5078931073e49dc77989752396009401483d70f6a265440c823d00570b242104027a4ee017c0158027004a0044007802900b60c5c49889d700324a3449f89ef0116150423c84bc93df00440078ef312ea277c4ed91cb0fa2017c9418343132631544f7408b8fa20ff41fd808aa51b00440078ef312ea277c4ed91cb07ee279c35f844b0f72262c8ed8ca693af0044007802924ee3bcc4ba89df13b6472c3e880250a8e1ed44c48cbd2522275c11c8211124e11b4946529193be276c008800f1de625d48e587b5131232f42a392770fa2017c94884630b0e4a3407489eb06860d1410c847b07fa022a948c579005600942d584bea51b472c1fb89e70fa2017c2c38f0319b703a466d526383f608e202dc39d00b600440079263251a24c2947c6050b094a364ef89db239600440078ef312ea1ed44ca8819132631544f787d100be0d0c1eb8f93138d27be008800f01d227bc4955289983e395a02dc05f004e00a402e805b063a0f5293bc05f004e00a493b91cb0022003c77989750d6e1ee44c888eb13162fdc62e83f713ce277c4ed89bb00361ba436889d7124e112c31b8665177a0a0c0ed8ca70192033c068928909da110424f8b69103a0102944c9c11376006c4148d51103e46ee5b4804108ce126a779c00f00224714008800f141e24c44ef89db2396332c4d08ed91256391691687a71a71277e008800f141e24c477991bb13be24ac94489fb034e17ec3fd8e4512f54a2e07483d706854a263fc8ef2a5030fa45b652298c0a1f8a779c00f002225d44958a0f126248a477989df250225ec8fa890d0be237da943c39d250b1e5c3ec5281a3963992779c011001e283c49883f713ce1f4402f8343068a0f5c779897b07663e4c4648c4f1b5e08444f55229801e00444958a0f1262472c3e8802500524a0400c922907ae0cfc779897b07663e4c4648c4f0f721adc11c4ef387ae472c1fb89e70fa2004400791f51de624342cf89d70d7e1ee45b389950bea20644fd90e307fe248a914c00f0022283c49581a72506264c40d928512f647d4486862d0bea48a2942c98b183e004400791c8a5070fdc4f387d100be36bc78e89eaa50303a4008800f1262472c02f805d00b615e43da810d131626240c9818d183e32f493f890d23ea25ec1ea83951cb2274a93fc54f0be2161293ec6b719f9472e008800f0696283c8e58930941f017c507527b8fa200940149178a4f3151c2c35277863a272a93ac7830c321fca92cc17902f61f8a90dc7910fe527ce6a58b4a87ef00ac014921b13e6) (ReplayFast.packedGroup 6 0x42dc6c587c098ef32f48ed46a79b16195c4098a530d4e293c2d186e51c011a9e8d686a68e1b151c75546a78d4e18d404e809b147e363438687a10e3a1cd47388a6e8e1b20443aa876d0e1a29cc69881a718ed3636353863514ce36347388d889b171a9c32b8813102218d403e80590c9e1b3453386611102362c2708d8d14e61d54333894117d634c43ef46a790264c342d28a4f0d761a9c531530d8d6e195c40986a714c61aec52785a31c011a9e35b86571026026c04b864f0d4e362e04e809b00ae01646c551ad8f76204a796c70d0b993ba62fd8e368f83194c02b82fb0cae07e4409807b0f82086c3dd8da89743169422e8576902720447968a530ae2027404d807b00fa1fe44098a5f0c92192c33786712615204e3fc8a730ff629bc4088f2d14a615c42b980590cae117437287c306963ba45d08e9f10253ba602c88111e5a294c2b8865708ba1b943e1834b0ff229cc3fd8a6f0ae6027404d807b00ae01f477491ad1026242c329875326171e2c3d0481394de01ec03c805700aa01f405a80dd147e42dc1ea81a707662d2c4099307a4de108a8d6c09d013601e403e871d0e3e1e84533870d0ca6242c05a80b30ba6189c2cb4f2d902218d404e809700fa01642ad8f2d14be11843fd87f9235a29bc5398a4f260a4c1c53186bb1c0639c452b871f14ce194c48584830b32041c5238a3f261333240d38ddaa60f29bc52f809d0136015c02c864f0d9a299c3a98d8d0f421f1c3aa8e4aa60b01ec03c807d00b217bc2fd8a570b2e17d46988a5b09c2173c32980b912153cb63258a670c92298c04e809b012e01ec03e87fb0ff21b645378a730f161e843ab871d0ce246b43e3848313362fac6d987df1e5a295a981c1470ba54c0610d82369ce3112c73852ff8a9e3f1c91452fd81761eb2972c0c11a513a9e3fb8a6e8c1b183453186d11d4d0b9e40582e69d4f4b94527860d14c6027404d80591d4e1ed44c5898918ba2fac97e86350c92297c4b7845d0bf615c43ef8a530eaa46a469b52fda5ca18345318ea70f6a26245f5857900fa17ec3ef875509021aaa97dcb43076a20a27a2cf450b054be62fd8de90fbd4bde21d867ca5eb033c51f4cf5887633d43e352e58c1a298c36b860d0bf6298c04e80970982118c75387b513122fac65e858901d21f8c1eb8a3f1f5e291c5ee8d529d4f350c51f460d8af2459c2fd92e51312183497a8ea7149d4bd604e809b08da44d43aa875714ce1ccc979c6dd0f41183652f860d09764ba45374ea78d0e15e436d8ea6a5cb15e43d891678d0e027404b807d0d6e1af49728a4e8c1b17ec3068a3e9bbf1ba47534b2b830620da306ca5f1b5e262465e898b17ee1f6c2bc807900fa18a46ef857322ce36bc4c9881b13122fac4c58c5d189e1ae431b89ff011a01ec03c89bf00fa1994334871d05064bbc52d8b2b14de36cc78a87290c1a31fc3b18053105224145a1818324b23c5c978c53d0c612cae02b80590fb2173c59583c321a94bbe6d78989197a2fac4c586b90c6e27fc04689bf0a9e48a44e98f3111f2160c15880f101da06cc8d54ddf94a6151c2c18ddf25db10ec2af52eb8b9a296a974c5fb13fe02344df8daf131626244c98c4f183e2fac40d8f150f8e36cc3068c7f0e561ca43b1908b16d94b9e1058236a5cb121c26052e380ee220c10152e185d60ba496fc3a5154d4b761e182eb072515fe3d3857ea5b7434c1bb52d984ca1c62967c31d063205ac96752d785d60c6496ac3bf0782019a969c2ed0c9a4b4618e83190cfe1a040b58503259f0a6403352cd8d6e245a965c80f12f14b262fd87df0b06146c23a52c785ee0be44be52c588021e143f952c38daa2fd289acbbf197a44d2960d15d257f23444d952bd8c9a1a0a95dc5a10ae14ae6282816f00cd404e2aa9012a56f234c2dd915d0fc6145c0bf80a302aa0ac4416883716862194403906f025e0b8c47c52b58bea1ec44c5898913263cc474788d317d6206c226844b22ba1f8c824862b02fe0ac479952b38da24ac610786ac9b4b1ca46d2415ba00618ac316853902b62db2957ca47002a004c4be52ad8c9a25f2955c6390e460914380837b117a2592954c7e1188a49641528b42a54f2b3477c8ab8a54b0bbc32782ed133d4a8e36886aaa54349b416f8806a53f014c4b6872ca53b037406f814aa38347042e7529b81a2444c65a8d8491eb134c47a8864a53328fc00a80131255485616a9214a52f0b54949c34d06554a460c9810c8f83026c04b82370f8208ca87fc42b21fd46a638e87a0801f003c8d45171801e45c2612c00f1849415e0079056a05b003c8164fa9801e3ea27d1c00f1f453c860078f208103003c0404a0b801e282a7d0c00f1f412666007899880ff003c03f4039801e00e2041c00f010500ee007803a9f3b003c7ce403d801e00f24cfc00f133d3c2e0078f0a993f003c64f4f71801e3dc277fc00f1dfd316e0078c5a96e7003c5b94bb1801e2ec2033c00f00cd2dbe0078b6e96a7003c5a9528f85aa21ca835c0cf034e1f44091906b103e010a918c3b3069a34f28bec16f02ca0e5a7a8c00f251e249401d803d0f564a4c35889271ea24a5c2d289750d7245f438e80371b5e262c62e9231252212f294bd2970ff625d294bc00f22fa4a3c01d803d0f564a4c3588927124a24fc35d871d006e36bc4c58c5d177607543cd8236a52b))))) (q (q (q (ReplayFast.packedGroup 6 0x19a438e89cb14e618a42fd92ef14b63cb43d049cb81ca3a9a4b7c1fb046d1f3e03c807b00fa25bc52d80e514de16b425d857714be15c43e786531216037485b8a3f0ce629ac1ae80c10c9e298c6d7898b18be1f444c48cbd0166027c4ff89bf139646b452b85af0a9e17c4244858308de2da440e85ad14be19cc5358a631b5e264c62a8ca2939725bc0728a6f0fee3eaa4b7c0e514de16b425d857714be15c43e78653121628fc3398a6b00fa01ec03c80dd216e0d743278a631b5e265440c898b18be02d43d585d30e0e1c444e587d905ae0e74525805f07351a962ec8c688b5b039453786490c9616b435289af0ce629ac3248a630c96299c0728a6f0c6a1adc3d8899117221b6c527896f10b611b4698cdb91b4d25be02c807d0c9613840728a6f0fee29cc6988d8d0fbd20060cd84228d4b19cc5358c4f1caa192432580e514de16b604e809b00f601f43fb87452615039607286a50b5a016402a87c50bd91a96343864912dd16b60728c690ce629ac400807d00b2298c2d68a5f0c9619344858e7314961a9452786bd1b0f1ec469ac98b1027307c61546a581ca216c2bc807d14c616b452f8487013a025c22b86db097916b63398a6b01ca216c9748daf14e6262c60f85ac8cbb051c1cc45ad81ca1f1475b40e58b5a204c3398a6b0f8a01640728a530ae234d452f845d0cba1ae45318d870d4919763398a6b19fe01642d680e514a615c44098d3508ba297c21d865d0c6a199438f8a670c9e194c48580b30b2e377a69ac5710ce629ac03e86492122298c2418e970b2a1ec452b89911722362a072c65d018216b4409867314d601ec03c807d00b20394324864b0c9a298c48584e1016617342cb8a5b22ce33ee67d925681cb16b42ad865d018219cc535805914be11846f880e50ac233ee5fb8d3481cb19cc535865d102616b402c855b08c2297c6f88cfb134201ec03c807d0a921f1c52d871f0b9e299c6f280e48cbb16b43398a6b0f5618d402c8573147e19741a5835d14860c6c18e839d03aa07d452f84611be21f2c6f289a114ce251451bc71f0ccd197651f88130b5a15cc529867314d601ec03c807d00b2197452b85470f6a34a44c580cf17ee307c521855f146e37ec3258db709c24baa6fdc5ad14a610ec3398a6b013a025c52f8df1089637945278eeb0ca919763398a6b180a204c2d68597147e15cc529807b00f201f45fb8c1f146e242c05c85cf14b615246db87c70abe34e452f871f0cba290c6f28a66946f19343298ee514bd16b651f8dfb146e1934485867314d61eac04d80971d460d2c1ae8a4303ea08f418e86e301ba16b2751c07900f601f44098059146e192c27085cd14b637ec52b854f0ce629ac3248a630c9a242c02b826914ce1f143d580550f6a36dc4c5899114a644ec5c88d8b0aee02d406e90b705ae292c1ea83989b1719cc535864914c618d422b8a4f0d7a11b434b87551b1537ee03c807b00fa204c02c8a370c9613842e68a5b0ce629ac324864d1216015c13487ab147e37ec3da8db71316294c60f859f090616743e580b301720e742bb83990cea292c18f8e59216d37ee326890b0c9219cc535809b012e01f41a5835706ba291c521810703ea167411e86e3090536de2a4867314d61eac3da8d29131603040678c1f148635763e5839d1ccd28de409867314d61f1403d807900fa297c51b8dfb0c9e194c531890b1b5e262c5fb8c5f1d460d2c6db90b71aba294c51f80cf24ae296c5c18a4b05ae44e61d483089abb01f403d80791b6e42dc02b8dfb0ca607e46ae867314d6297c3278a631b5e262c60f87c5146e3a8c1a583b9131232f44c88b9118be242c04f88130c6a15dc06080b501661f442e78a5b235a295c2a788f905ae292c9099138a35b193c9055139983e1eac31a854f11f20b5452391390d36160c0fd860506920ffc539513993fe02344df846f16d23dac6a84d5d94be19cc5358dfb0c9e298c6d789911722262c62e87c5146e18d404e809b012e016421d845d0cca12d438e8d5d0f4136de52f867314d637ec3278a631b5e26245f5898b17ee3174329890b0f8a28dc31a809d0136016489c8de50aee10ec22e8665096a167c38e8a570f421d543b68db69bcb194c4858a5f0c9e298c02c8a5308c219cc5358daf13162fdc89c8c1f0f5637940ea926a9bcb19cc5358daf13222e444c58c5d0c6a027404d80971b9a2ef438e8de49d47297c3398a6b0c9e298c6d789911722262c5fb8c5d0ca6242c3d58635013a026c04b8ea322720c740ea8dcd0cd21c7421d857714a62ef46f2ca4f0dd212f46f287a0a273204c03d807900fa030405a80dd0b9e294c92b8a5a9d47297c3398a6b0c9e298c6d789911722194c409805703f2298c48586350136025c03d807d047a08cc37481fb0436293c241869b08da295c700c1070b3937ee3e28a3714be19cc535863514ce198438f8dcc946f297c3398a6b0d6e1ae45318a370ff93636324864b1d45362e04e809b00b2117433786710f411a963398a6b013a026c04b86b70d721e8426086a514c5361e02b80590c9e19243a94ba18b5e15c251bc64f0c922202409c6731bf51f0689c853c8d4f23fc29e46738d4e297c324864b0db21f0433988130136025c6c347c1813a026c03d807d0f421fe43c546a780fa01ec03c86a700b220444098657174228dc329890b01ba) (ReplayFast.packedGroup 6 0x4c4635b809b012e4c4453586b914c60d8468c53118d6e0d8c3e185a3149e1aec68d8a62a61f18dc34c4cf999f24be61ef92f914954c361ac8e44a61717d43ef52f9a61a05ea67cccf914d64be4531863702f628fc3f089af136a385440c869903f64c2c986c0e51b814c2e3ed807b00f2292c20790e514864c16174918ca5f305ec68d8cf914d54bbe3668e9e9d731c7c31c8d990cce2ce61ce81d5063120460728eb882f7291c32b80e5013a026c04b807b00ae01640bd8755167229ac37387a10ff61c743a98a6f1022290c1b3823b202a086c95287ac93b7335c70f481187ca20444ed50158136025c11e81c10475340e11e823b038207e259cca4706aa1ed44c48beb199e291c0bd875506aa1ed44c48beb16b6262c62e87af0fb627fc04689bf10b62ce453186370d721d843b1875714ce2e2c3748a4f1a0629bc6d28f67106635341da83b71aa1340e03c807b00fa291c70f8a5b01ca1cd438a80551a06173a02ac07900aa405400b82650291405603d80571216051c1334e1f8bea33225c5c09d01361e8439a87fc9673039436886ad03f63bdc8f9417b948e2ce45358355180605ea59cca4707ca1f8452389af1366206c59c8e1e902322b445088110136025c1a682d5252e4bbc97c81fb14a6295c11b8b8b1dc12ce645686e707ca01ec03c807d0bde17ec2fa8a5714b62ce485b834d05aa4bbc196901514a52ce64088b38a5f30d3416a8b7f147d4bbe45688a10136025c1a682d5252e07ec11b81d51c3628fa92accc124a94bae05b87aca5d3300c7cb4ec781ca3b1a935cc030fbd46b61d9916785aa0c22840c54f0c0a34aa838c0e50f593eae00b81489e5b1f8c775c1830b093b962a38e8e9d970edc3e54eb786aa0cc2753c4c50e3a1c4a751c0e918593a5e0e4839a9cd72f142084dfb81e2183c2c24df98a3a420261dccbd17d630ea6f8c1ef063d37961f38ddf8ec61f826dbc9af135a3b6460f8cf50abd36360678d7f9996323c92b4d5780a624ca59cc0e50b9e1eb41758eca904b02f476587cf85ee242a339c2eb063d16b61f28b7e89771b2c59c417b99c2291a072c7cf14a616b452f8825149e112c25d867314d601642308d571be205ec531864f14ce0394537863513fe02344df8d7f0f72262c4c4899318ba2fac40d8d910cca1c8c3fb8a7322261f8c3ef8d5107ce0fa49104d7f8ce637fc53548259aae209225dc4bb1aaf05ec53180590b5a1f3c23086730b5635fc2d8417b8ce629ac0bd8df898d30c740598efe904b1f3c2d6805908c2027404b88249397067431648258dd2130a0bdc5ef13961a1c03e817b090616543e786730b6105ee2d68a5f0ce629ac35c87cf14a61ec44c88b911316317402c84610c6a027404b882518d2199422284bb02f606bc34d84631aad12ee2d680e514de12ec6c6417b93222e442448db70a3a265440c85ef139615e42d68a5f0ce629ac35c80e514de12ec31a89ff011a01ec03c89bf00fa198451f86531216027c401880711be11cc34d82af106e17dc0bd8a5b0e0e17326dbc5ef139615e42d68a5f0ce629ac35c863513fe26fc34b869908c6146423981af0b2a237c33088030ca6027c4854c69904a16b452f867314d61ae43e78a530f62265440c89911722262c5fb85ef139618d44ff808d137e1c741418c690d2e1a642318519035e16742ca8661147e194c0bd890b020e291c1ab820120e1362e37487a098d316b452f867314d61ae43d889951032362a412c5ad14be19cc53586b90f62265440c8991172218d46e688251b161a62412c5ad0c6a19cc5358a5f0d72373438e87cf14a6328c222848918d21ec44ca8819132631544c88b91139615e44ff808d137e362c34b851908e6238c4708825147e05ec41b81fd001a010c06281a7023505ee0728a6f0b5a12ec3ec839d0ce629ac0c3817b06be108a6c6d3051b4d362e0728a6f0b5a12ec38e87d9073a19cc5358a3f0fee29cc3ee835f1a7d31a62d68a5f0ce629ac35c87b113222e442f789cb0d0e18d404e809b00fa03a42cb859d08c6120c25686970d361d5463491a91b9931a60fd809b012e075411b49cb8b5a297c3398a6b0d721f3c5298a570f62262c5fb89cb149e112c6f349cb80fa1a1c24385ad0f9e0164230809d012e355a4b7c27f08411f3e3398a6b0b5a297c0728a6f09761eac31a809d012e01ec03c807d00b21f3c21d845d18d215cc06089cb0c9e194c531890b0d7202cc06e8a3f216e0d743d9898b18ba317c332871d0fb20e7418482d705aa292c523896f09822f1c52b860d14e60ffc698c34904520d0a4b7c5ad14be01f403d807901ca29bc25d8c690ae61f3c4e586531216037485b867314d6193c5318a3f06ba015c0fc805908ba026c04b8463094a25bc78149cb94ce272c52b8d8b0b5a297c3398a6b00b21f3c22e8c69013a025c260847d14c61ae42318d31172226447354d318b5a297c3398a6b0d72039453786351a61362e2d680590f9e350e374845c939719cc5358c690c1a272c5394c6980b216b43e7845d087619cc5358a5f01ca29bc31a84b50b3e295c51f8c690cc2328c35c8a631a861ed44c5898918ba2fac335871d1b4e027404d92f899471ec45cb866898d319cc53580590b5a1f3c22e859f14ae28fc25a843b14be039453784bb0c6a027404d807b00f201f43278a631b5e1ae44c58c5d0cca)) (q (ReplayFast.packedGroup 6 0x27ce00b80e0904f015c52f871d0e8a0c3453747cf9b82291a186d07100f601e403e830d14d61f3c85b882714960bc49188a46904f01f403d8079061a29ac3e790b7224e01f403d807906b642da3e7c05714be026c04b87c71342313c3da87b106961adc413430d80fa01ec03c8cef216e015c52f86e105a61f3c52983b316962684450830d069648b451f430d85a6026c04b823d03aa4bd418647cf80ae297c4f98a6b0f9e28fc03e807b00f233bc85b86e101ca026c04b87ad1d8e291c1a78e2d1216086c17c8237149607545e08c93169538b602b8a5f0136025c0f481cb046d38a66a2891c9ad30f945db8cc899df015c52f86e10136025c6b449f380fa01ec03c881113e52f762ff8ca897a716bc2ba4b7181c215da3e7c7cf17a6015c52f86cb01ca01f45b884810ee61aaa5b8cb71121603942bc885b19de2f745354cefa5d63b825eec7cf17ba08445238e2d0f6a262c60f80e516963af25eec05714be1b2c0728cee96e3015c52f86cb0136025c0f492e6967b120459e47cf94e601ec03c807d20e22dc43e790b6904b38a44cd47cf97ba20945238e7114960be43e74e7180f601e403e8e2707de266c8598beb14b631fc3f1885b21e935a60fa8d689c4f0ea43e44de1874a34f25e9c05714be01ec03c807d17a6115c5358e8713e727cc51f4dd787ca4a5a6d4c1cb0f59346e2bf8dec94cf18dc7384a6381d249fa45fc3c30fb10ef645f83bc93ff030419049bf98461ee2440c2650e29015e02b8a3e8cc32fdc62e866082f708241a0408d87b236d202ccc5d18be466a02bc05914c618dc0bd8a7301ca01ec02b888114de02343fc8a6b0d721ec46e6898b0e3a1c7c60f8a670eda1c544df8a4313fe189413349ff82f629cc440805914c61fe453586b90f62262c60f80e5137e3a4452149bf999629ba336c471234d02360bd8a73110229bc33681a70eda039403d807900fa02343d689bf216e0d641d98b4b134a269c40d881908460f5c81b862c937f069c17582e91496291c1d2835307b24c1c3e4408d811a2044521408d82f629cc4408a6f0ff229ac32f87b1132a20644c58c1f06be1ca439581a7011a26fc1d98f6b13fd2cc6211842905460b2a4ffc423085220a4151925c93e742dc4a1c35d13e519b6533888114de1c7c02c8a6302f629cc3fc866d14d522060bd8da68cdb35246d740598cda293c36b80588cc33d742af40598cc227fc3368a4f02f629cc32b877300b1198644086611a362cc2440c2d320e119860bd8a731bae1df453386391bc219b45278e2714ae1b4c4408a432642027404b8d1b189236a45238661097a03cc21d832f128619aa6ebc66d149e1b4c07286ab1b5305ec5398de113fe294c3368a4f1c4e295c2a38d1b148e03cc3fa8dd714de373c48e488193fe294c3368a4f264205ec53980e511021df46d48a6b1c4e1b4c52b86ab0a8e346c523835301e60b541978e091bad36a60bd8a7311021df44ff866d149e195c3d786d700b3039404e809700b231ec2d58461098522063368a4f02f629cc32b86d7110127fe3368a4f13fe084476f49ff93fe29ac3368a4f2642039452383531b5246d44c48b5b1dee0cba8dac3530f693b9e16a832e9d3f234c2dd49ff82f63b9a336d325264205ec539865701ca026c04b87730ff229ac3fb8a6f06be1ee44c5898918ba307c5ad86d11102320c74f8a47236a19b40ea823d06d24a945bc466d93fe02344df866d0cce022c3e484490f4a18f41db832f1aa203ac5b4532582f629cc35f87f914d54c860fd80e526424922977c63d035e199a6f0c17b14e64bbc6f053238daa1ab2990c17b0ee629ca43fc87f04054c7e060931d873a0c6a76fc0e502f634145394dd788c611f42c38a569a0b1dcc6824da981d203cc5ea8a5699a71d8c5c5c7e1055a4c3a595c5fb197a2fac4ff808d137e1e9c16d82d918fe1f7c61d8585100e0ac45954b3b9c2a3b7a4d4ce4d0fc105ee04e809b02f626a43aa8b8b19a6295c59d8d1b14c618dc3fd8a6f0dce1e846d4871d03aa375a669d31d149e2e2c4d4875502f6027404d80971a360d9453186370d7611b43738da90f4208ec0ea871d03f6334c333531d947e069c2fd89a917161d5404e809b0dd61fec53787a10e3a44be897862c9d3317ec2a38e98a62f20cc97cc3e918fd40762268e8e971729ac5c58a630d721ec44c9881b1316317431b8a3f034e4c5c332901d14d62e2c53186b90f62265440c8a3f06be069c4c58c5d262e2eec41a89a90ec61d844ff808d25f218043ee8077084e225c16552f994d62e2c53186b90f62265440c8a3f06be069c4c58c5d262e2eec41a898917d626a43b1876113fe02344df931d25f2354298ecb8b14c629ac35c87b113264c6e40d9112a63326245f59310a62f29ac5c58a630d721ec44c9881b147e069c1af8995103226245f589a90ec61d843ab87db13fe023467c87fd0f8a37fc397896725f34c444194dff84fe0a142144cf989da18ca5c5c9a90eaa1f6c67c875f14ce1b445c54cf994d637fc0bd89a90eaa33e43d88995103226245f589ff011a4be43f18c450c0201dc44b8a3f262b069c989c427084609f416550998bfe4262988c601202b0fa43f14cf981ca1adc64149a982f633e459d8a570bf626a259dc6b70cae015c9888b3b14d60d946d4901503f12cee35b80e50d721afc5318b3b149d) (ReplayFast.packedGroup 6 0x4ea62a5854d168d4e9e183830b0cd20574277882aa74b1ae40ee8bbb050a0c1a9d1c6cf0eea4e8623d86b2a73f2c249148b28a73b015403c8013002a00f4359539b8c6e1ae433253998e6a1c5a9cbc0550bb6175c03341279056049c41b4a378c7228da9cac29503f14e4e1ac9176a72319344ba538f852e0c7a854c05521513b5602a86190c363b529c6c71f14cd4e2e28185050aed4b4602a81f525a14e263d2832ea70f0f9419652d580aa4b529c2c16f07a54e0e14c829706414e0631591130f814dfe02a8b530e294df6085859c9cfb01541a286b11cfa1ab29bdc52b26f317545f185cd26ef05948b253758b2e4dce059810aa6e310041c982bf0fe53dce0cb8f72a6df343c415536d8fce4dae70b930ea6d3175c2e9536787ca1f9a9b2c7190e260afc133536380aa00540098922a6bb1c4c9ae8716a6c30f649afc3551c794d76329935b857a099a9acc16d06354d5e02a8457212219f434089e30a0a0a5c03353558a4e137a9a9c10706913e9e0f48fa6a6a30be417b8930a69f0224240534d8f121fca95ac6b90a924ad28b2c18d22c94d2e31b8d36a693065c9a253478d8a1ab29a2c18f0b9d4d0e09f8398a6830f5c63f533f859244aa99ec4790b294cee3ab8a9ea6730d7c53a4cc58a8e331299bcaa106aa2a3a7eecfdd01a521f643e8876a66b101c20290b6a66707fc0ef5331887a343a997c2c904754cb6082807ea657064c05f53298bf6380c2a389af135a26cc76c8cc1183e206c6f38d850b061f1c3e589eb089a0574238872b0f814c9e29090ba904b20943e35325815e04ba990c23f0dfd4bde7428cd523794bd61058238a5cf2fac74252d984321ab2959c7551c954a9647c89ad0fd1392e7258d6a9d9f11b43ab8ecea54346f492eccd51f2d48c65f588cf0fc61f7c2dd82b10a2e348a916cf97152128be31c8a2ea36b11b435d8ecea3570b748c3519b95220b74547519989ee13826cec34d1b39465e2a39187a38e1f1a8c1c5d50b9a05940a4518180c217b28bfc1a706a604828b2c0b9029145565478a751522443e1a983d9217143d66658a9aa0e301540099170a0c72a749868a8496cb152c0ed8b64a05b0f442ea85cd02ca14042f64e3f834e38fc69c500f965636827e2c20d0681368606783591b413e960b583d48f53151c71787a908e211bc4588e3c9e1b015400a801312f53b5e25f84c109f61182755d0cd151539f60c98ba29ca30b0c03c4e4f8212165a722cc0714fd01e602a80789be7015430f801500264abc01d803906913756092839a91bb1e8c46e4dc98a8e3f12533c6bb14cd36e61ae91548b5b0d4c2d64a338dda28ca6d3c34f1ca136263918e7c93870bd44e145e980aa058403345e58bca018c2f44d0f8f4a4a824f3c02113cd341e01a91aa99df1af47554ce385ae461a649c2f1233131b64f4900e96cf0d7c5b34c0786b248b25fcc74722c9144e21b851294df18fc6dc4a6b8eee4aca52fc09519c5295e01a917e94a719447d24a4f8ca64b62523c2f1232d28fe15d90629023149c24146718ce24a523e7c1c31e190c3605c918281cb193c8c0409b80aa00540098926812f341c03e4029817200a203ec055002600544cf407b80aa31b203cc0152059015e5778b2920da2bf202ac055149e015c52f86e3061a29bc6e4809b012e01f403d8079102242dc0728d011316317c6ad8ed68137039402b8a5f03aa1f3a04bc09b012e294a352c43b1bcd026e03e807b00f2204485b8a47069a295c53587b51316317c16a830d14de0154527805714be039422b86a50d020754887830a812f204452b8369147e01f403d8079216e291c1a68a6b0f6a262c62f82d50136025c70d81d504792cae42e891894af3624186c30d0e3a295c52980e500ae297c33f81d5147e01f403d8079102242dc1d98359019e0c3c5fc8e4494e710ec3424a5780aa293c02b8a5f01ca3252525cc5f17f5290e2fc85829217115c2bb485b980e157a413c3ef1f6d205697b8de68f9f209c33f45a7876602761a68df280ab027402a89ac813b169c53588270ff229cc04d809d00ae297c36c87a10eaa039474287ce80ab169c535805514de307c6658cef1485169e413805714be027404d92f30b4e295c40a80e509121eb4413805714be01f43b984830f221fac33f859d038a02ec485481580aa393a2d3c0550f5e1ff42d387b113222e4402b8a5f0136209c04e8dd525e5183647d8b428b4f209c04e809b0d6e1af468787a080ab369c3fd8a6b104e324c24480e500f601e403e90f50f6226245f585a70c1a1f641e18a4b1f2e3a142f785f50eaa296c2e685cf1ae2015438a460d94d6216c352857920e1169e02b8a5f00f601e403e90b70dba015c52f87fb14d643d43d8898b18be209c072867f03aa356c525919b0ff629ac1ad90f50f62262465e898b18be209c64984890af217ec30691151656169c2b48815060d466e072885b1b821f64523839d1a5d43d602b8a5f0ff629ac41380e5013a026c03d807900fa1adc33f87a103aa1d548cf90b706b61ed44c5898918be2fac6ad87cf8fc2292c1f287cea1670bdc3d650718b4e18326bec19f1af93f8e8998fe2a06f1f2c316828524b2056a7aecbf71bcd3bde061830a9dbf1c945b64c939926015c52f80e5104e19f2763c2f107fe0d0275ec5fb1ce31624716cbcf18fd324e02b86dd14bd))) (q (q (ReplayFast.packedGroup 6 0x15cca4d9458a987021400b845d00c60524a2c54af8ca652e2a4fca2f295e52443268679298200540a281970ba235c426d949ea9830bdc16094bf84be074aa5ec40108060052a5dd3d50f6552ce3ec83830ba552bea5986e3295d52e616282bd0e2952be23083d12962018ca574c9999322c9aa5bc94117022fac4c887e30f662c9aa5ac7ef0ba152ce22d806309ea52bca58c197031e1742a57c0170292174aa56c407080a0052a4ec0870112103aa4dc161029128be0438a2f0112526c2074dad95fe2c746d68ae0a937526c5178089010e005c30c85cd2382135c0a48161293a52ae25a8572a9530b5c476549d88ba1934a4e87ac9b5336a435a549d85e61022a4dd49d2936135ca4f4027804e1ec2a53c63f0d3152965638a9d21c62a12a51caeb0c7e2ba2a4dca2f0112021ca4d840ea9432b042a38abea93752745178087002e526c0a48063293f1b8c22d549d945e0224043801708c20f440318149081e526e30c85d0945f0bdc5cc86e7145d52564d787e2a9272c3c57a8b0d15ae11b45374a2fa3820e0c3ec94930a52293c35b843b292a52642f783d70fc626bc4a28c4f0fb21adc21d8a4f0f622c7c5888a2f1649524ea4985cc99332c7c5888b19164a26ec64c8a32a9332c9c59487b1172e28eaa47ce05291e525c651909ba1362c7aa4bcb0f0eae2c32a4acb4f2927135c6a154918dd2117aa47c7e1135e251462786690f622c42a46c3671401522e1b38318a9132ca42fd8afca90f17ec57a54858bf62bdaa41c6eb08bd38167028b0f0c7e2c32a40cb29164238dc58d547f8bf62beaa3eccfd0fc551ee32887aca8f3038c18f54778c72328aa3ac3c700cd51ce27d845aa8e334d43da546f9ada034aa36cb47065551ae4bf8db9253151a603384db1f41519e17587150e6e3dc49a1d2d5268551960c9818d0735518e1608410a8c3176c77043ed8d724c3c5f387b287d70fac1f68b42a8bf0d7435e87b6a2d319242cc91690b2d51763ad8698a82f0054a0b545b889631745fb8d9116cb2ef4841856716ca157a930c2eb24c1346e48e88ab1a3551668e08d710ba5515e9f2831e981315dc0608c08a8ab1dbc3b89070a8a7379c2af854915e54bd60f392f4a8a30b94439544f8efa1fcaa26c7ad05da0bbc01e544b8f560c72a24c6490d961aaa460c1e9175d0fe646083f8a68f19249a34fdb82523f6a9fac47d27e9511e0b1814ca88b00f435554439c1e2f5430f861d20e15106328897ca77f19249df4f8983220bc41cd8f73051609a26f9cf890c3e18743f787eb287e37cc3d5807ca87f187c30e9425043250fc3d582f3007a1ad2a1fc219069250842c98a52a84b0bd4009821926a53e267c480171c02509420284072815509670082f50fe61aa49a94f899f121fcca128f19007a16727c4c405080e1fb47c4808322e2501aa1ec3a91c4e50ee8a38378a8730bcc03f5437828a026aa1ac85f025d50ce1cd82bb06914cf62cf933ca863225c598542f841a0d22a16c57513c60382a15c20d068d50a636b93a0a847380430f9422a84f0bcc10489d6a7431e1c9d052498ee64922a12c10927dd508e700861d002550861a493530071275e20389d6a8330ecc2115415a82a506225dc6490975507e5ea941d820e4fdaa0dc4c50b7550660cb8531058a505e0098968a82b14c40cb82c50029504e5b4843d01ad50463ba877720e1503e43d882aa81b0ba41b08f1ca81711fc009803c9f13085c32880150f0e3e22a04c013002a0062a03d39d00fa1a842ce54058432415c2ce5403874a42e4a00cc1d118d4ffe3bd877922e14ff63c187f2a7f70ba41b08fc4a7f311642b853f78ca200e29fac6d70d654fce2918480a7e308642028340a7df1e1c3c49070a7db0ffc3f953eb8ee24fa616787a0a7cf31d431741cb8396071411b53e585de0bb44b453e18d720d443db52218e2e1c4c0e882669bdf1d7c9104cef8eae18fc6774ccd8a8e37bc3d844138bf64f843e584130f6a26244c98beb1036333463f44138bf6104c20d93e39bb631fa9f0c5fb1342266c4d28c4f17d6206c3da8c7f082e18b29efc79f0f2e0a6a9eec5491a514f6e77092bb02d6140c033487d8b9e173409f84db00cd08161d99271060e35dc102887d03c1319e2108c67060d4f662d085949edf0f147b753d78dd6169471952cf86c20ba496753d586be0d5453b53d386be2a1a9e8c20900754f3e6a289aca79b0a2c13543ab86fe0dec17182e5075a0eac5b153cb83d21a0271bc7571c6e36aa7f5c6ad1fd61ac2973d2e7133509861308014a7931ab436b8480a78f33f460b53c59316317c6ad53c38d6a1ab43648480a7830e640c7814aa77f1b2404b53bd8fb24eee1e383c500cd4ee62658b6ca76f085c20853b587fe1fcc5018348974b18e46cc871f1749348e3f08c451a4525be142896ea76726b445a8f1aa763052c033818f078a09641c953af871e4d6a95cc76f0ee2004a02ac05525714b3e02a92cea5af015496b52d380aa4b4a007c055001d45c602a9170984b0154612505780aa415a7d4c0551f513e8e02a8fa29e4301547904fa180aa3e8200ac0550029004e02a80129e1701547854c9f80aa327a788c0551e213dc602a8f7098b7015462d4b7380aa2dca5d8c0551761011602a8044974701545d1406780aa019a5b7c05516dd2d4e02a8b52a75b151c9d5d2050f69) (ReplayFast.packedGroup 6 0x1854a5b955b8b5e15caaaacd2b158d53c657e8b1b1a562b7a8cdc3d9157144260ff8eed96d244c2351ceed2335118657c954318fd0f4635195412956555425a910908c20f442e9806329e22f92aaccff71b8d4426a2c91092aaf0644a5b55558d465504a55912508ba174c0318be50da23242aa9c3612a22088c1a3457f8afe1a6aaa8c219069145c6009917100f20d22aa7c355296a2a3aaa6cab1156a3eb450f54ab8b9a52ac1e8554b87be2b12aa4c3df158d551e892845d0a021732aa2c3df1599550e1ef8ac88d471a8c3fe55418bb23442351c6e90d45540e30c861b2a0554fe0098148a9571734a5580871ae154065888ae71dca2bd2351c0bd0d46449422e845f00c614049b492092a0154f65898adf16362c9457e846d27aa3c0a351c6cf0ee6449422e845f0fe6018c03293690f3e186c30c81491d92005c009826d058e1a8c3d6553baa0e1f2c6b58efcaa732b3455190e3151554de15e82b7053554d612e87189a871b746a155338bf62be2a98c41129e7065ca79552f8f5a54b617c82f71f3941168228af4aa5726eca4255098f56194ca845455a0e2515426e8716817b1b7405e552995fa2a8c55c8da7151502f605e85011a853dfe30c87831efd549e3b68714aa4b03cc4a755238c2a1652a7cc2eb29f15486772897eaa3f36cc560551d95963964550551b98461ec2a8cc7ad0c4a0bbc03f551795de151c57e551595d62bc44dd8ae8aa2705b40b7831eaa230d8499d550f958203cc53c550d8326063c03f82f5017d451e1d48e59228e0ddaa85c39f1355542605f807eaa0f30ac5625505810e103aa81cf0d1daa33fe00a801312ae249438f8cff143d54066488148a9ff0bcc17a8082a9fb1ec44c58c1f0f9626ac54554f3810e063c6b885d4a9e31b3c6484a2f85ba4eb24dccaef15fa3b9459240bd87ae1adc51780bd137253cc33794b9269253fca7e94ef010653c2a7fd4fd0fe21c541c5c38b0f5953f62e7838d18e153c636c94f0a9f34b5418f54f3aa0253cc9a489b929fe53f4a7780bd145e0f5c35b95030dca25a404185ef29f1540e9a494ef0bde0f5c89294f70ba61d542989415071e1c6449f94f10c6a193c04d87e9135e385464594d7281154063f794fea9fb26e405e82c529fa53daa7fc5cd29fb1ba489254fb86aa1ecaa79c9b9017a28bc1eb83d126061734a7b87f10bde1adc22f86e529e553de38b838f0ba526e64dc9349017a19bca5c94f7081d53c600994f0a9ef4d2405e89b90cde28bc3f794b90b9e3e340a4806126b61c543f6840e9f1b3e3400949b9a9ee4d244dc840ea9f351f485449b9817a26e49a487ef295717342e79125296e52aaa7bca2f017a26e49a480890ba2449404084b5094a15cca5b80b30b9e2f1c3f78628a9832ac41ab8a8293730f44a5885d113721734298846100ca4d724dcc3d11372174a2e8c2c51f6a4d7205ec5d1017a19bca609458a9e325a42f794f0a9eb385c4dd54f392ea51f44b454f18fc633f44ba54ef802614a498154ed9706534c2e64d9b85de366aa72c30d0b39536627a845a817b53642e8866f017a102c20780891ae253943ec85d302c643b40a454eb95962a8416b8378a9d3037406d83cf0536019aa72c5d10db25392a73ceab1545539605e87fca9c70ba46348344a9c32c9c58f8add15f62c644dd846d1c2e29baa6fd095138902f63f780bca9bb0d6c85754dba9422b046f68a78a9b3021c6b894b09c170b5c70554d595e22b3c5918aff163a2a9459382d706b618fc9d64a2397ae2742505c089081102f62e8866f145e1eb42e785cd017a534a2e8ca230ba228bca2c814729a617341c187d9071a4d2421d86b7141653540408410a9ab173435b8401169e3c344ab89250c721c7c3328b8113221eb432a87b10daa3b52505c3ff29aa282ca6bc5a11f3953562f783d7087652baa69c0831ae1174651193490ba21f64a2c94b702c644248b284b5224a11742e68f070fde103c20582c1180152ce2b9937301ba00f42cc533b85d20c72767d33b153928ee57d8b190e3e3b3a2e8ca23269228ec20785d1011218a43fe8ee1296e51622e8c0891ae252cc2e854d181720432a59ca23010a52dc2b98a3b2965533e5908757163552ce3dd87fc94771fbc5119459031e52dc2e684f529561172511ca3b07a252cc51154cb9f3a282a511ca2f2996520c51154c1871a1eb2511ca2307ae10ec35b94c107a21732a66c7b1172e28ca511c3d1296210ec35b8b4f00263c3422f8957124a1c7c5118b8113221ec437590a8a99728ec1e88a2f2993174c0a38080a96b0d6c1a68ab694770f44a588a3b081e0f44a588b4f296a26e600989b908c153062f794afa9321f8c4d789ad189e307c3d88b11163e35ac5924a3b810a0f442e994af0b9a1fbc22f84b5011228ec314859922ca058c3ec54af87a252bc2e654b7816a526aa57c45f0dca1fbc3fe549f962a2bc45708b29163a378c5334c9980c601941e94a3b894a117a517ca2f26920054a4f8c99295e28ea64cc64d0cf2530251dc6e7147530f61d98a9a9477527ca2c83830fb228bc6b885cd0bde4d2400a83fb08020f5c21d86b72992326451d8c3d165128ee9ea94bb296e262461c8a3aa993527ca62c2f728f530f661e94baa93f28bc9a480150dba527aa61c58d0901527ea57949f010a530c25a80172989531e4d191bca98b)) (q (ReplayFast.packedGroup 6 0x28ee0e887ac87a31d6c5b6439187221c6205ec6e707a228ec05e8d4309ea174c1c487910e2d12d63d585cb1d9902f636e90050bde28ec36883d1096a02f421d86b71e5e350c374806300ca13d498190d912ea24c401d8039118624240408927127e249404194bf0f6626444c488eb17d632f471c87ab069225f466489690c2a50242368f17222a3c0c24c8539172538e6af094691c72505a797c2f71e5d19be17b866ea117186c17c8147247253ba802c5cd09ea350a51dc6d12a0640140d686dd1c0a0f4425a80bd08761adcaf585ef2046174c86c8a3b0f8a1ba46a184e30fb20e741c487910f3e526400a85090c26422ca498a3114d22c7c58c94e107ce0fa41f292e31c6d524e70287b1131626444c4899518ba23ac5c88beb187220648b194931946199414187df0c1b3b3c15895c50eae28b439783e90c195716514835b07d220cc6368891295f0694598508b964e56ac8455499840e0b1a845c7b3132a20644c48cbd13222e445708b1d147227e453885ef0c522bfc6d685091e2e44546958b9324e202b443f4a3b87a257ac81190d90bde1b44a81900505ee06b436e80bd08761adc37495e70726097c00a8613293252bcae28a3b0f62422caf64a3b963e2b7451d8b10a11738143d8898b132226244c98c5d11d62e445f5881b22c6524c3ef8665194628cc158872b004228b457c908b15b5579e6a18065096a0f44af590232bce174aaf6c98b132226246278c1f11d62e4465e87c922c6524c38f872b145a2c5c4f68af915b63c5c88a8d2b226202b45b455ebaa060f4480282f7017a533412c8393078a1ff2ad1c5471fd9540e1e890050dba12d405e86b72bd61fdcad1813f05ee10eca81877b04be0e4c1ea82cd058e07343d655eb817a55caaf4cb1f164a578c58850058da20f4425a80bd0d6e53b42f79023260625d4498892712ae52fc80283d10dba53b48119303010210ec35b87f72a05579e09f83d4a99b17342e784f5027e019aa65c3e5156940168028968a97f00e401d834b06a20d1c4be54b385f21eb28b6cb430aa645b2a48c2f70ca252fa111c223058d3cfe1f28ab28cf3069c542466f84ca0e6a25ac3d1017a0baca4884b50a0215bc9cb92d51e7e53e225ac6e707a222fca48866f096a15b433c95470b5e18543fe46798cf21fae22c94f88cdf52442b980df017a0f4445f94cb0cde1adc06e94cd2a8e449486c843b281a579c4ba803d010225ec04194b30c521fac67f55e785d651eaa66c2eb0876114c96a80670726310c12c825d04aa05144ba897b010633faa65d4910ae6037406f83d1117e0bac05e843b0d6e1b74a6684f508a643642e685ef2bce25d4492897b1256249c6d7898b18ba28cc4ab94cb2b9b249c0418081127e00ecae6876d28123c5c07993b512f9579e1e894910d6e10ec05e88bf0ae6037c06e86dd299a13d4229804521b2579c5a787fca99b0bac96a80670726096412e8975299a2492a5fc20b297d579e17581e7002a097c10382cf07260c4c11955c5964a2ca458d8afd16422b7c3d8863f2b89578e5198b3f1b315246af19490a99b255ca66897aabcb0f9455b54bfa97e0052af1c3d10cdf0bac33755e18eda51a2aefd06d15ed284e0448a12abbb55942b955db852a0c6aa41d56528b235c43ddc087296d19be33787ac87a30f44a4195db2bba449422e85012aca1eec2b955dd8dd60f42a41c3d12906576e37083d0abb32b745938afb2b6231fcaebcbcf1a55497692e8c2aabab262cae9cc1f2b9d422e845815aaba32b2c973d2e71855573e3e583a519962a42ae6d5231e56572e2978482ab930e941d98a90ab8f2bc47728afeab672d34ad987deab8b1d5c5f38c8aab870f7c55e55c195f2379c57555bf8fc656eeadd9542ab7b01e48388346ab771d5caa455b981820c7aadbc0b90071417682e8aceab6b2b2c1ef94e0ab6717ec55655b1a8fe2c9a82fd05f15e1547e742951eab5f0f7cad6c5fb158156ae1ad8aa4ab534d8c7cb9416ab4f0ba41b08318ab4b058c76455a38b9e174c30c8d70ab430df41bb817f0261567e02283690465567657b8ded1509566e1be83790552093aaccc013027a565ea688066ab2b2aa46958ab287a31b741e8559395d22b8c6958ad0ab23018409e808104cd503ea0781deab1f0f64555558d85ba2adaac5c2dd11f1294e03e8a53133d454e8a987b2ab131eb469886532b05561e2a3958585ba3a02a6dd4db154d560e0598038ab031c4c15f8718aaff1c5c0448266aafb1e147da557b95fa2bbc5518c2f151555e60f281d2a9a31e1412b8714a873050c03f4f8585ea50e23f5d44f0c9e3e1430d87eb194e1c5415d807ca2e345c410694d1069155de3c4820f0d6955ce3f992090b99554e0f88318aa830c6c118831ea41314ac6b84be585160c7a1e8c0bd0d6e0f4490495410fee350c374806309ea551c2e9956521b21f642f7812517ca02e41ce8f072572554c38b823f2ae655d45658a79154e1ec49ea81a707ca312aabac3df1f2e407c1bd5573959e2c9c55d87b105ba0f644c588b506e955c61f28aa6aadf407c1bb556d87520df2ab5c59901663e72ab4c65304c21c52aafc1390286557c0335209a4121ff2ab3c5990f5a041c3298038aacb1734aab85d2aac728fc1a45209a41255862808d42aabf40ec03f555da96e0c7a904c6e9224a117caa385d32412) (q (ReplayFast.packedGroup 6 0x25b483b8a9305ae21cc2bd9069190e06bc977866909de1cba83bc7630fba09c452682fb001e07c4ad38aa906aa41dab1cc7352cea0f14168825d2da25b0c32e897ea1535964b1c876f0ee24d2485456398aee596406f95651ee2136c26e949b12ea194cb1c417b85e605eab7ac3d7068d5b6e26d96da893b44c41f48832811f02540478a5508da1272b79c46d1f5d5bc61ad8a92addf3e5c56556ed841a01e2b75c3030ac55ba63d8898917d655243f156e799fa2b12b72cf97157d33f667e8f96adc7362459f83b88757112c31b8b4114ce1cacb718fe31342266c4a28ed91c2a22cc1d556e3889618dc4d789ad128a3b6470a88b507572ef41d5855e9a3b4594b124b8b8eaa34721d5d1e30a9606bc0d8930f0fba14741d5818121192d9622586370bfe18045a08a6717161cac4d089451db22d925c5c63707723dac6a888330ec65b844a589ad17155b862258c5d17ee2d926cbc5670abe03446cb56c185aa3052b10c7392d813f8e2ff860122663f8c6a896210fc15b7e12e865d2da225d2b53d6a70ba909d64c58991131231744af8b9117d636ac53789bb055a146452b8467030e20dc44488f117b635e40da820307de0a9c39182750ccd5b761df81f105d60c62b6dc79d0a0d5b665c1806105d60efcb6bc1f128f15b5604184e0a11b1e9c2a691e3035e06c498787dd0ec60dfc1bb882d02ae4232b69c6532c465b4c00a423182da544c118831a93ff07544ff56d38ee255a2b68c1e504b60a6ab67ce772b9d5b36020849ead9730ac56356c998562af2b63cc2b12454d2e5898b1b15be4d2c57756c589b6293ab16c16d00cd491e9238930a6570be4b16932b00254d0e175934300cd5b0e14d865d03aa079440b893ead830efc168825d03e20a6ab5fd1132d7b18ac414850d2d5723fcb5556bb9c3a2a22b5cc14523465912b5bcf2112e95ad60a382f92c5a30a41cd861704c6004a790c65305ee3c82b59c2f92c5959c61f39670ad633fdc7cb56af8a7a18aab56c3fd07f658a2b55cb430a7a5aa60cf862ead4f293cb52c14712e92d063948b412cdd5a8e9cb887cad430bac96a9626ad3f1cdc26d854308a6175c283569d84e2019ab4dc0910126109aa4dc5cf2cb215dcaaf949aad334eecb4bc7350fb15a56286862aad27150c2835475ac4e3dbca3a5691801e1f62b47c8fd0a79589e1ca8393027e5a02a1bc7352cea09741e2865d124e194c17b96232c4e50dc1cc568987ae5524b448f3ea0ef18042ff8b431086265440c898917d6262c5fb968d20ee013c003968701a6413ab46c7e10ec62d0c419882911220b2c8ff568b87ae0f7c1f28abf15565a261788f6f2ce95a1e4c9881b131631740d38cf90c6613ac9cd56858a7a18cab41c5ff0c022d0c7658828ad030974033567f8e3a199ab3ec98b183e3b2ab3dcc1f242559e601a80330d3559de39a967504ba0f1432e89250ca60bdc797962323f20e640c78014aceb2dcc43e567389b6141a718c6b7087638c405e503590520ef481a8b42ace33b2c940566f889a1ca433250778c0241dab0cc3d71e7e552417483c325ba30d40a3813f18b622fc5b985d905125862b36c515241d3ae662e8c1f1d7115ee28c857b086611cab35c3b1084559a61538702accf307c6b54d75953a35d458656658f9635ac61e56638f2e02f2b30c0e90241597e083803ca59f4b3c64c95a6acbb2b1c3ab8ac8acb716c42ca565981ba15dab2bd65703ee2dcc8685657852a1cec32581ef001e136c9b256559d0a2afab29ce85152157e674295f8aca3258c4d8564f8c821a5a437c00d10dd12b62ce84ad0b2d5936b2293972241592e744897cac67037cb194ec1916e26bc1bb87e1047e3b02b24c3a905ae0dda33bc6770179591e9cb91c0abcb57945935645a72e173ab21c4e1260553bea778b82ac832aac547930d14ed58fe56f846d15f958f61fe83fb002954ce5f58c39290a26eca99465d85f21972b1dc8bf03ee2dcab1cd4b9032e58a2b1bcc4f1ca958d666b87e0ac674e5c2bb561585d6051cb0a8b82ac63560c2ba562f83e64e5ab16c1471706468c1ca85d5272e05bcb15c4f70bd93d662a387cb1eb234aab14c013215139e62a38e78a58f0bc496351f98ee247e2b13d4b91ea55896408859c9de741c4779562389ba1dbc38950378fc61f7c1588fd7145a27b45908adb206e1f1ab10c7631065587e1758017028e2e0c06e96150bae07dca7c56179c02585ab0ed1a3272d46060329180ac3719340408f48ac33544ca3c5617ac121672b0ac5d509ee4b54b09cc4307320af41345611900e222ab07d2251641583614a83d4ac1717540a3825900795826326803897db2fb44dd560799962a92b02cb1914de2c7ab01d5f7164158061d98aa0abff17ec57155fd82ca1752afdc3df20b957e65648acf158e35cc5535521a1520054a909408abef332c54f54bfa9f20bac14494beabeb18dc645519ba3362b32af9c63f0d35558601e80390b352e6e1e28b9a817b558405e55f185ee09641cd55ef85e245c2821cb91208557b61b0831a9dfb2c845438a9f1dfa550c7c9555da3d25572af5c3d91589579e67e95bfab7e1f7a802d00515b5540e54f8aeb1b422a1aa70c0f31dcd52fe96a8392a92733245585469841a0b1a723d4971c8d4b8e56d8b59200b2bac58b8af91d9b151c6954e3999922ae26a1ccc91569) (ReplayFast.packedGroup 6 0x2bac801844b102e5b842b381d520e62a7a83bcbf718ba298451489e915b22c5c5748d910896205cb70856703aa2a74839c0c129f1293e4c88b9113122facb3c8559149e416e5758a51103d293e4c88b912cf2262c62e8bdf11d62fdc225881722c6159c74781d501821e9c9308661103f1d5c13a466197ee112c2b38a9f2dc2033c8ef857b8a76207cb664559949a2b6c56889bb14de36ac2fd85ff0c020ab440788e308e615ec2228e8e870b1ff437486dd0d6e15641c28b1115ba293c82d8acb0cc241cc4da881920ee2a848728a88a0ef1cd405e96db2d2141ce82d96ee8cc317643308aeca0b71cd405e905b2db61cd482d93bc949f1ba41c28add0dba2c442ac87fd0e6a1adc8398aed149e2b2c33096ef135a22d42e785cd024a136cb488aa107be382a330c44b14d227c437687c516e609c47cb89af135a26cc76c86611036159c801862d02b24042527d0772ce90e162ac87fd0dba1adcb1c83852dce1cd482d969909b64c0c5278924a0b72dcc2e285c72ced0e1637486b72502416cb7486b70709416e35b86e925021cd405e905b0fb215dc3ce879102d61ec44c48beb2ce6019c1e2828b0e2a1eac3f18a2707ae562282dc6e92d121adc3d8898917d6416cb7256898d6e4a041c2c7b113122fac1c25475a60625fa1c2c735017a1f7c3f1875507ae0e14b6d9474870b1eac38a83850fb14a0639a8b730b8a171c3d8898b132226244c98c5d17222fac40d96770fbe1f8c3aa89872a9218d45ef9679250159de1e2825d2a6a1eac1cc56398ab21ff436e86b72c721ec44c48beb2cee3e5c56256398d6e58e43d8898917d65a22b1cc6b70dd241cc3d8898917d61f8cb1c968b20b71ec44c48beb0fc61f7c3b18ca91326206c31b8991172259e44c58c5d17be3e5c55e8d37102e0a0c82d56398c6e58e2b44d6890fc54a065b982710fbe1f8c65487632b86416e7eb900322264a022acc55928fe1b742ac8b1116321ff42f787350dd2416c2e785cd09b620443c8955f2da625d405c859ca0b71ba456e85ef20e62bb42258a69146227c435b85b316e609c42ff860120ee2b2cb6883df0c6e1f844d789ad128a3b6470a88b50cd2159c2af930f014e1e9c2a5908d035e202c18280d110ca416ab68c5ef16e641cc57686e915ba18042ff82710bba18dc2258a69146227c439a86ed0f8a1adc3aa87dd0ec640ec416880f00ee2d0c432884712da223c44b82cb2da222dc45d89451db2206c33486650ace157c39780a720d2013c67c81db2dbf069c06956d1a0ee2b2c13886e915ba41cc576844b146227c437686b70b665b4455082d7073e477c1bb88c7049e001c1cf8e0b084a069409851df98ba23e48ef8668ada341dc56585b3001e07c4ad393df156e08fc12b82dd06fe0ddc09283a3185204c4b14809f00fd41de1688735078a5b7a2acc6dd0ffa17bc83986b70ab22b9ca4387b1131622d458690770bde59dc56287350b9a136cb488a9b2a965b4283bc5ef2cee2b142bc87b1132a20644c48beb20ee4626aa587e0a0ef2dcc13886010bfe289452e87350eaa1f743b1903b00ee249444b82cb20ee2a6c894c39f06b6108283bcb730bba2d6c5128a5d13ca003c0f882ef2b4e0c64558834b05ba47cc9d49189225115662f7855920e71cd405e85d90b9e17343ec857709b61e442f4955f078a52da2acc6b70dd21cd405e9073290a1adc374855920ed50de56082d7152d488e2fd8ad2a0ef1ec431b898917d626445c888eb0bde1cd437687c50b9a5bdc83b84db0fc21a5c987808f2bea5a44b4582ad152e205c52b81dd0233210c47d81188ab31ba435b85fb0ab141ce2f7873520e617642e785cd0aee136cb4890d4a0e7488c56c8ae9089641cc3d18e8ea0e718042ff844b0bde50dc56389e9145229843d8898917d6262c45a8bf70e6a205cb7c87e12c32431454e81db20e55be65148a610bde1bb43aa87dd1a460a7415596f90b9e173426d84dd2abe026ab7cc1d516e63a3c2b3903b0f4e03041bf8377024a0e741828c29153a026c03f82ef063d488e2f786370f6226445c89679131631745ef898917d623ac2bc90770ab2488cb7bc5ef0b9a136c39a96910f6241dc31b963913222e44b3c898b18ba23ac45a86ed0f8a1f7428e87630c025bdc22588171a6e458c141882d101e2d0c423896d02315bde2e78125157e382c54a45598f6241dc2f786372c7226445c89679131631745ef898917d623ac2ac92238fc21a5c9878187055a1464b45844b102e458c74781af244515665b987b11326206c39a86ed0eaa1f7428e8763207618042ac968d812a0244319455996e609c431b87b113222e44b3c898b18ba2f7c47589890f8a16cc416880f1686211c4b68119157e25fc04f968d152a0b5c4398559087e119c33284990a761cbab46cb7304e217744ca881913122fac00781f105de0c641a5968d2d0e29f208cc6370f6226445c89679131631745ef8993103623ac5fb844b102e34dc74785670e5e1534834804f0a7633e40ed849f0232034a83bc5ef0c6e58e44c88b912cf2262c45a89890e6a1bb45268ad1157a17fc30090770b9a136cb488a9305ae21ccb6887dd07e21a5c40788e30af55b462e796c3824a382a83bcabd13122fac2ee8b7320ee570c3f0507784e218042ff8a4d0c6e26445c89679131631745ef89890f8a1d8c4078b4311c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x416e17581472dad415612c81eb27bd391e2b3844b1c6f1ba45704b9b8e6a391c5b98791173519ce08c8e37134239ec3394f2f83f60fb273dce57165119ce3398119165238dc4d08c2b159d32c600382e303625682339c6dd02322c5458e86371c6e26843398e470dba04646584e47970625a413282f71e5e0e640c7813f1ee25b4a339cb29162a2c9c35b8cb1185619cc5674e37823258dc5934cb196522c9c35b8de31cf519ce5948cb10e3a3dc40b687b1131635146e68aa503aa19ca658ce372da62fb44b484dd196138de0a28e372c8a097432e839905ee25a271bc14516521ec44c58d45154a0bac6218399032609944b480bf190b17540b6962a97db5b4ca0b896904c619725efc2f707312e6e12e903b0cba25a2527c2bd0729157616b88728ab309541c943858a8e2aaa192cf710ee23ed213acc5d18be157447c411b802e038a08cc6dd0d6e1ba43fe83851c0a046458c8add163e1d5c13a85d90ab217bc79a8e37135e26cc4da88571c2a206c40c960519162bec40f8acb2cc607ec2f785710aee163c0608a89034e43943188aa109223004091811b064a2ada40fc5d90f2e02f43ec88bf0aee0f1c07086619c0e52ca2acc7fd04ea17641c281190dd21b7435b85cf0b9a449440887970aee05842ac95b50c1b45942ce45598bb2173c2bb88bf21a909d61c28119163e2c643748add0dba2c445348a3113e238143fe86b715da112c13a85590bde3cd471b89af135a251476c8e151b222ef450f9605035e1c7439184670c1a207c565460d94d228c44f8860c8ab31adc36e86e9070a046456e8b1115da112c58f8b1914d228c44f88e050ab22b2c33089af135a251470a8d91177a287cb028dab035e1c8c233881fadc2077c8f1887720fa23e2330c9df1595156635b86dd0dd21ff41c2811904ea2b745888aed08962c7c58c8a69146227c470285591e6a38dc4d789451db236445de8a1f035e1c74391860d917e365c550455984ea56c42e688112cb509d65768b1f15ba2c4458c8a69146227c45b982710ab20f5c30683df159609d42e386130c2e2e6cb14460da8fe380c57d4559889638144dd948f135e26b44a28ed91c2a36442af8dab2dc206bc8f142758bba4eec5b983d72bca0bc48d183930b621724b05859482331b741c287fd0d6e04642f78e470d6e09d42f795e684eb17bc70287c50dd21adc13a85d90f2e02f445f87d90aee0e749dd80c109c61ec44c589891326265462e8beb103620642ac8fd70c1a2c5c54e8d890fc61f7c1f3875d2b8918363d8899310363f5c4ca881913122fac4c88b911316317c62e8f3517be59e454f835b18121f4492182db0fc61f7c65483e907ce18345a1912d273509d670282750f6217bc4c5898918ba2fac2ac866114c228a44f48b17211a2ba2330c5ef13122fac2ac8993103626445c8898b18ba3cd45ef967914ca2bac82d88168ab32b6479a8ada84eb16cc2ee8b7304e241ca08cc3850ffa1ba436e86b7023209d4a4b8559158a49f474245598d6e0dac3d88b0f15ae525c5868a5d1c0a16cc4c589911312257c5c88beb1b5629bc79a89bb055a14642338a57111223c42e68d79098a0a9c13c86fc84eb1adc36e86e90ffa0e1408c855904ea19842e794ab0b9a15dc72a881102c226248b28beb2b7e1674a424661958e2c5c56c89e9145229847028ae90f62262c4c48c5d116a2fac6c88d370e465b8454e90550e3a58643ec87e1073a321213ac3850ab21adc36e86e90ffa046470285b3103e19843ab8a4f0b9e52ac2bb8e550f2e0584a5b8991131226543ec916526922e445f58819073a59e46d58f352bf207ec13a83470122024c1a58428949f16cc3d88757132226244758b9117d659e45278f348cc3207c1c285590d6e1b7437487fd023219842e794ab0b9a15dc72a881102c252dc4c4916517d6304c23046619c0a2bac40b87b11316262462e8beb1a6e0a0cadf85b30cc1207e374838515b61564ae18bed1ca9156635b86dd0dd21ff41c281191c0a156440f8b16a11b364469b87e30e465864846481f95b22e0c35b881f13d228a45308ae90f62262c62e8d911a6e1c7439188bf211b5b8454e45598ffa1adc36e86e9070a04645c185590b9e17340a287970f221e7c3ec93bb07120e0c3d884d713122fac79a89572932005282dcd370e3a0a0c45f8a9f20065b822acc7fd0d6e1b74374838502322e0c7028559103f173c2e6813f224a1e5c2bb88bf01c1156637486b70b6615643d8899111d62e44b3c881f0eae293e13a8a510896458a40fc98b18ba2bac40b8d370506293a2acca150f6226444c48b9117d6156208cce050b6617745b985d904e21ec44c48beb20e60464a4b91888233264c40d898916b62fac4c88b9113161f142d9881f2cf219847eb8f350fc632a456d8aeb15920464862481f97ee31745308a2913d22b6458b8ae91b22112c40b96e10ace3a3c0ea8a9d23c603043d3800f064254440d7834b23e62aca330c98917d626445c896790ab2416c4c88b912cf223ac4c5844b102e458c747881f0f4e59e462e8bdf116a2b2433085ff0c020bec84650738f6226245f589911722262c4af8e0506d641cc52e8b0d292e2b5c58787e1294e1a5c79a85ff055a119c52b888911e241de1538d78a0e7264c40d898917d626445c8898b17ee317483b8bdf2cf2293c7eb8f3515b6) (ReplayFast.packedGroup 6 0x36d635b823102324d143fb879d017a1db43f78e692ce636d4ac896d29b6b04643f786b704621ba49a287f71cd20f5c3d8898b183e26245ad8db52b12022420284830b9e553c351813d22ca2f8ca4d953ca9b72f048aa549b903e2dfca4d4e6987ae1ec44c48b5b1316307c3b691811cd256249ae935b09b6172438a80670f5605b405f80e903265154202954f0d460cb4a4dcab9291f30ac553534582321fdc11881190eda1adc3d8898b268a548c790949b29b604fc89f82632436186430d908b291e3c32a4dc76d1e423e4465b82632436186430d80132935548e20084030fde5b4ca9194ef2935548e7c8949b05f253de75987aca937523c4bd4eb3828e3acc32e548f9a8a24c29a2c76d04ba1c5438b84dd0516100420190b71a8a3c32734c6531cd21c5289fc7150f560e6a6dad21b2b124d147c6428b896a486a118c79704621adc05e87b105162dbe030963285171ba405e8119051601942eb94da85171db4033962105162e8430a949a851707c4b10876d207626245ad898b183e1fdc89f839d05162dbc38b95890f5617142e480dd017e39bca8880e907ae4f546118ab91b6a2b3289fc1f1207644fc18f82ef2b1144fe06e958884631e5c11881190fee1db435b94f7291e018ca9187150dd21ec44c58989183e32f489f96d30c365646aaf85cea27f562406c95912b120bbc2e780bf0bde1854074953d2072162489f8ae8aa7b2bf46158ac0aa4753dca47823102321fdc35b87ab0ca62d443d8898b183e562406c813d0b9e02fc30d861500261fbc9fd8110a91f08c405e948f0d6e04643fb87b11316307ca7b82310eda40ec5a895890dd207c416884830b62548cada921b0c36004c12b82c727f60a6c0fd839d0f9654f2adac7b11316307cac483d72b6a004ca9b839d29f956d630d9344ab135b1c4bd55219fae4e02a7bc23102321fdc3b686b705d65624031815100c20f0409f96a1268648e464083d7080653dc13294ef09ba25ec4bf8927005a230c4848925007200f44be87b10c6e2f8c1aa898b1322262400c9521183e2e445ad8cbd0a8e113422291b717a220ac6878e3cab1308c4b1094db817a523eb6d8066846304643fb81190d6e08c457786e90f62262c60f8c2b157e0baca6d85b1291d536e175806302ca05bcac496272472588ca55c403297a004c4bf4231a30204643b686e90b6252aca6d816f2b121c54ada82ed04615716b648adeab6b05bc133808105de08c2ac4c16f0f5608c2a6dd1810d6e1ec44c48cbd1316307c5fb876d2bc217b43d5865309b64d7438b921b1e56099c2f785c727f60204a6d8f9b017e03046c28c2b15f952ae175948f02de08c2a47d1810eda57842f6865309b61c5c13193af2bc2194c93a921b0bde186c94c80132b994ebe3f793af0ba951feaaf838f0811514606489e69b7b36f44dd53e58f4e40ba943c6371776279c33252818ae615c486a9458a4fb097432e51df828e020a8ddc295052208ca8c4c4db2775458e31b8dcc99c33a146708aa6a25b2d4c3ec50c586b62a72760c3df073e0b5c760470b827e1c2c9a1507d83e2019a82dd21f08de2d1c1974e47930e5a8a71bcded1575207e53c874d98562a2a2bdcc5d177a0774b70411982321ff436e8b270e9a1764942839d0f2e1e7405e857b154a56ac60482d7159e4eecb39881e8af71ff43a685d9250a1e5c05e85770f3e1ba42bd8119062a59645d083130c26185c0228233282e081c01d474d82321ba4570857b0bde1b7458a8b1d0c6e2c9c51c89f914e21adc578844b102e1ec44c5899113263174475881b1a6e444c80182831aa220ac410874d154a076c80c80270192033c8dd474d8dba046458a8b1d0c6e1ba45708b2715e21adc2bd87fd0f62262c62e8d370bde264c40d9003102e0a0c4fc8a71222620ac43d8d5110be22d42d982fb0e9a077c5678e37250e32c271bc7fd0dba046458a8b1d0c6e41f482d474d8ffa15ec1e18e4716e617142e38e370e9a59da846c54d01a541ce3ac8b9297db184c30b8bec97373544339d01928a22da2306c7372d8915ee08c86dd162a2c7431b8673173641cc83e8acf073a2c9c35b860d154a56ac16b87b322a6262c0608c5d18be38c49d285770af5183608c86dd162a2c7431b8673173641cc83e839d164e1adc00783cb0e9602f49f2860d0b9e15dc8b294b706262a349a487b106be069c4ca881908460d0c82e460d973619cc00781190dba2c5458e863720e641f43a580bd0f3a141c1e58b270d6e2bc43748ae11022112cae3860d0b9d41f659385d90bba2dcc00782710af541ce3398b9b078a04645b98b8312d24eec2e785cd07120e0c0a284d70f221e7ca4c9416973719cc5cd928520b7046436e8b15163a18dc59385d916e609c482d857a9b2f3544414883311fe067cb42457b8d6e2bc43d8899111d6262c62f8bf7159e28e44fc8a71154a56ac1cf82d72106356c81886e91b72279c0ed8ae123be15ec6cb505b8d6e2c9c57887b113122d6c1388acf162a2c7431b8a3913f20bec3748ae103e2112c40b95a71d1e2aec82e91e306aa06bc7db4b9b8ce604645cd8e372509391e3cb88be9c6f046459186dd162a2c7431b8b27147227e453886b70bb217745b985df15e209c43d8898b1c8e2a94a2d8e369c8f1adc08c8af10dba2c5459387b113162fdc175905b07320a24a7c80c11c8d)) (q (ReplayFast.packedGroup 6 0x1d6c41949b99ad62bbc56f844b1371496e5ad8c1f17ee317479593ed07ae496c4f28a5d144a2c3456b8b1315ce2ac43e58ecb06aa49b43e382850e4a3544415884526961e9c80c941383fe0caa9a5c8731a52157c16f9412a4b735ac4fa8a3515de2b7c9a58ab9177a112c39183551d1e1e9c92d91e2ab132c3c5908a65145a27b45758adb236e59bc765844b1aa23a3c80c81ad2c2a255aa2dce052b12516c59095919a8a2a7aac4cb131a8a2a6aa2dcc1f18ba35ac4fa8a3514da2bbc56f934b15461c8ca2d54a58f3e1e4408c87f70af6088c9cb85d704e2529472a898b1326307c62a843903e24b54b6e94f92b4e0d2c060949b2a4635acabecaf5156251fc541552395722bf4a3f8a8aa937526c57c443993122d6c4c8898b183e10e2925c98916b626445c8898b183e35ac4fa8a6d16362b7c55c8aa315fa57d423682d5246a1d6434d90f591f215442a98b4688731e443fb8e0527da486caa783d70802100cb018439099343d458944399ad627d451a8a6d16362b7c7868ab915462bf4236924b0a120b5491a9297040238f4419843f0aa210e42648d50a94b175c9cb8119171a3cac9f683d7080252940f89375a9f215ac9ba54a59de6142413886b72a9e1ecc4c58989132a317460f8b5b10325294b328ab915460b54196929701d207ec256859d0baa051cacf81e5007952967028b0f162e2c8454f8a65145a27b456d8ab52832369494b82011af945b65868ae71d9a2bd28accac715822af4a508d2a928f54fc4a3513f98be0b5c1ad839f1eca23e4939916c981718540c9818f095a17522bdc22302321adc3fb857b0c2a302c3d8898b183e54ec8ac4c0b823215ec3f786150c3618642f782230fee1e5c05e8e051caa262c4c889891326307c5c88b5b103652945908f0d18161ba45668ba127f64e5c55c83d9227d302e57e8acd162629b451a89f518be317435b8aa305ae356c6c488f903b615442a991130dd2201c605872110555296111953a9ddb1ba45d0457b844604643fb86b70af639544c58c1f2a763bb48acd53d0dd22bbc2a38b1315be3d562258e8e9ddb088c08c87f722b215ee776857b02321e5c05e8b6f0b9e59647aa8148a9372a1c55a947f834e0172776c22302321fdc35b8eed1caa262c60f953b16262bbca4d89b9089651faa4dc22302321fdc77691599caa262c60f953b164231744c88b9117ee15ec70286e915de2c4c58d8a3513ea0bec35b95c52696112c5de87230abe478c0d7869b08c6596a776c22302321fdc2bd8e551316307ca9d8b21159a2c4c58d898916b626445c8939704e2175c70287db0b66486c1eb8eed0dd244fc043818f128d44fe57e8acd163629b451a89f5183e1adcae281f108da322c34d875903f644fc55c835505ba456471e513f98025444059810c9ddb29b44fa89951032264c40d8579151637dc0d3968706be108c21386330746143c4068829125e224c3088073059515ee08c87f70f2e02f43cf82231c0a1adc72a898b18ba307c776913f2a7627d451a8a6d16262a8c5908aef1b2215eca3fc6e915bd4d161cf835b05ae302289fc5cf0aee52dc7aac18f243512b625696249ddb22d462f8c1f18ba0f3c35b953b13ea28d45368b13159a2a8c590839f1ab60b5c6c481d50dd25714a2d8aef272e0a6c11f837707ae486a111c797044536d62008f210101302e3d8898b1312264c62e8c5f197a206c7eb888513ea28d458d8b13159a2b7c55194f115fa18dc6e6939b06b60b5c9d285510aa6076c2248b62910b262c60f91bd1316307c118cb4b1521088e6da80bd046204643b686b70fee1e7460583cf0dd222142f786190c3618543f796d30f62262c4c48993189e307c62f8cbd10363f5c776967304463d5478642238102088c0338f7f81b615da111c79f227e095c1114f5580264d8c85b809b281224fc016892511860d6c5e091151a560ee489881db0aa62da2776c61b0c324e5c2e2957d25892216605879d1b6a02f408c876d110a35662e796731dd9221635b8c0b0dd208c408c87b11316317c60f87f7079e1e746da876d0b664e5c2eb8271207635644428f7f159a2a8c1cf835b05ae356c0ea958927be027c11f921b02e6265440c898916b6262c45a83d7080e1084211837515723d540d28c4d826231341654f7f8d6e08c460596ce910b1ec44ca881913222e444c58c1f1312156c3b686ed0fb616cc96285091efe1374b118463007a1c5c2ea8635090a027c93a857907ae51fca5283230d2e1a6c157876712f225cc4428203001606dc4368872a58b004cac44d599b6a4e5c35b8c0b046204643d8898b18be1fdc1e7913f03aa39bc202954f2ba62b346ac8aa2a27f095c9ef4eedaabe39a6a5b8576981704643fb8db504621db435b86e9181617bc30d86150fde5b4c3d8898b132226244c98c4f183e317c5c88cbd10363f5c734908b127e24c4493802d124a230c00c897b08da34ac1ad83b313820ee431b91150d36154c18381af1dd939a69cb85c704ba44fa605c7f70eda5a8c96282712076097438a87171cde18d426e83d707fe100c786954f0f624abc85b809b1de65024009924b131626444c4899518160ecc49f8909124a31745c88b5b1032322c6d2929708420abc9324db5a68a1ba411881190d6e1fdc3d8898b1312307c65e95c51b6a486c2f786152a7a573c58d8ecd15dd) (ReplayFast.packedGroup 6 0x2a92b31cadb0eae2b82b1cd497162958de575875715e14dde2e693770ba958ce42a8da0ac570f64866545181a25142b13cab728770b741d291bd07b250ea819d03315f558764459150ac331d440f68682ac232afc5488da114f1582e29584e0ac0b0f5c69844ad9d9253fc256560395f22dfc54355fd834e2a1aafcc1f52a21579e1e4945a9b2b0f646ca55e186aa2ad2a3fcaa7158251fc53c55cd83fe478a505c0871415571e20287f2ab6b43442e7829502c6019aaccd0b71ab64d8a844d0892161411e2108423053e05d4823488d911a04c2ac4caab151e34e453b5501953618dc54e54e987b24abaa52cb730fae516e0f895a6a6f714bc9bd53dfaad2566404053cd89ba261a9b0c2dd26c14dd62158696a5c72b345778afd1572151c16e8872a43714142e6517195de2bf469d8aa2a193100cb59807ea1531d2464f813f2c89422e3259622a0ab07dc9cb8ba09cf3058c1e94e6989ee1752605d0b707524d8a5cdc76d0e660a2a111c6dd04451e762e78577031e52da1e8ce690b9d0a2e32594b90e2a1f3c341422382321fdc11181190f3a0f4476a828b053a18542f78b191622302c73c8afb15da380c5cd4c0b964a2c4458f871f16321adc5509601169657a44d0894519823854605428b8f2e098c3bd840123f20a2c38b4e479daa1dec20096b7211638f617c8e5487a304641e8921a9ab313746ac95fd16a1111e26e8e4687a30464111879d0802100cb148b2516322c443cb83d115da42a458f871f14ce2e6a1e8c797017a0464111879d0802100cb14877907ae0f4455b8b2516222c648548b1f088e2bec71e82d305aa2a845b787ad0caa41549cb806709ae173282ac3bf20a938f620084032c521e5c8548b1f0a120f5c1e886b71c7a2e0c2e785cd010604fc1c1838f09ae019c0f293de9c7b1c7c55b863714d228c44f885d71ad6461c4d089a70aa2251445088ad103238f48648a370696075496b44478a122adc58c81190d6e4cf456e84470bae35ac4d089a7128a22844568819146e28cc0ea843f26ea2a8416a90c9956e29a44f88aa12c0252d44a7929708460c240508177168d111e5c184470b9942a626e96a68f3b04643fb879c9ddb154c2fe8b469ab33dc4b11479d84462c6458881190f3a1adc5928aed0c6e2b2c1d287cb13422514b3789a5103638546608ed9133628c44f887911ab23cac57d8de70a8e3614225844510e62f4405282e3100623fc29e921b0bde18aa6acc6b7164a2bb456583a514d228c44f883d70f3e2e6e3748adc8f3f18dc3e589a1128a59bc4cd88b31db2112c5de8a670abe159c39587a70a960de41bb815503622e6a3cec79d0d6e088c5928b1115960e946cc89a1128a385466095e30e3e2c6408c87910f3e3cac90d85ef1daa0a74605cafb14d228c44f886b70dd22b742368e3b087e34ac64385890eb2154c977887f972621fa3cfc79d0d6e088c5928b1115960e946cc89a1128a28dc0ea89a71032307c376811907ae1e7c3cb8b25159645c45508a8921720d2c1a98ab7080a569c99d86e919324f34a74804527a208ca4dcc3a5183e22d48de83770e3a43223cec11904462c7c3b68b1916223bb44a5879d0c2a1fbc76a8afb0f3e1adc3748add08da321c0fd82c704ae4e5c4dc479d8232088c58f8e6f04462c9458f879702322c447768c0b129602f43ce876d1632356458f9397207625d457d80bd0c6e1adc3748add08da57d464382af2152492e06e8bd2a1532b2c55082d707ae2c7c51889f1272e54748a38271207625d44d081b5013e21d412785512c21302e46380bd02321db41118acb1e560f5c60596d322e22a848549397151225d485c8e8901ba0d2c0f8944aa2e3231c8718a889ddb2b2c4098b2493731e5c05e8eec811f29840478a4c8af735ac57e44c9802a24921e8c3ff2435088e2bd822302321fdc1e885ef0c2a132473c86e90d6e1ec44c48cbd1316307c97189b922db45b456b4e7985d604643f786150f2e02f47768e558b8e5872264c1190fee088c35b84c90dd21ec4a2d898a899304641e887ef0c2a186c30c85ef0fee15ec1118e550dd2264c40d8989197a26445c8898b183e381435b8fd7099239e48b88d752496279456b8af51562322c23691151e2e1d645c9869aa4971adc9255171931232f45ad8991172227d458d8adf15462bf455c94f1226e11b491a91150aa61d64884cb470d3539e64c9881b1fae262465e89911722262c60f8c4f1c0a2c3c58b8b21153e28b44f68adb156a2be423683b9222a34ac34d855322111326178917123460e549cb83d50ba612b603184e087a31ba41e8443997064604b0a43d1823215ec3c893ed0fee1e5c05e82231c0a1adc1e88439095a3954b6c898b1322262462e8c1f17221324ac489b9197a2c3456b8ae715ea2ac423685471cf2496e34d832910e513265c68f2b0b9e1734200838f1de6135c9a144ad82322e845c193ed171a173408584ac887304643fb86b70af61e449f6954f0f66262c60f83d11706088c70285cf0b9a051422384390992492c3d944398fee1adc5878b21153e1ec44c58c1f077210e2223c4ad27da042a1e8c1190fee1e442bd82231c0a1adca528e552302262c4c8898918ba307c5c88cbd28b60becac4925b1372279452e8a25161a2b5c5898ae72a022bd48b687cb1d96111c64585fd0bf21f1c14283d0a697))) (q (q (ReplayFast.packedGroup 6 0x2b8c55f83df18fe26cc40d85fb2e23387453e57058ff25c14b84cabf15822b3c54885fb1cda29e2b82c7f904425a9c722568b9342266c5f5951f20be2c8c31f88749c8b3fdcb458e450c961ccc3d1867d08763b6ab45d5cf1c8a266c31f8beb08c22c8aae6ca7f2e162a327fbcae315e22a5453e83df21ca3fdc63f55058c963b0a76dcedb2b9d539e50587f2831705c40c58098a6b30f6453b526398a2367e16e83531b3d440e70a9175190e42e60ea9262a0c7269c40c910e96cb0ba48318e7911db17548c084f7270a4d642f6488dab1e42e4555486faa0a2b1a217c42f10dd08863fc8220907b0b5c8cb422196ca22345b28221159a2bbc594954506ce539a110d10316ca0884ae688ed2b9e268476c883d154a58969868a8c907b573c4d38819069620f42cb80e92e2e2a448618a7491db23b457855cd86c653942e785a3061a165a881cb65220627fa8dcc8752449440e1b291b896cb440c5b28ac7163654165748a9d05ae301c542543dae362a925b2d1032dca440c5b28acf2e422bc27f1c2d72e352d96a82910304425a9c47687c3107b573c4d08ed90b4620f4b808b65141229045488a9307be1e7a476cabf13b2294450c8ae7152a0b5c1ef85cf024a23b4a1e88b5117a1ca439589ad134e3f8c7cb5505aa0a27faabfc5471f2e3f3c4d65505a2065c34b8086371c8a5a2c54851038442440c58d8b1d2a925b2c4cd8beb18fe541457b51038442440ca82d6a70f86168c83194e4a20708848dc906385d2173c73cc7ad0756512c18d81f11cf10eae05a816101c5088611096a716365b2c4d08ed913fe2ba483183ab0f8622361a59102875746049c287bf0b46440c542950506a62aca110c2212d4e0eac2cb87c301d222341b397171521223611096a707561f0c1a5859701d216ccabf97192e2e0d945529501111955feb538bf5075708848c093850f7e168c1d58abf159a2b1455e938d14ce2b2438e957f16ca2a42abfc62512460bbc18d87ad2b065894abf43ab8442168c2d995cd2e022d94b828a93154a2a8c4e48a0914821aec1d5925cab9b08842d187bf23024e14b8495052b9a2ca44fc8a3914e22c5482e8ae10f3f0e943cf55cda3024e1411087bf0b4654141ef95cd1626541c5588a832e22269aae6d181270a08843df85a32a0a5c2417d86372e4a27d451a8a6d15be2a2c55c844b0d760b741a996fd2e4e25144568665177a47cc14195ccae4f069c1ef88c9127226bc6e38427209218cc1f98e8507420e8c152853b16d95c968c0938504421efc2d183df2e120e9461592e71342266c3ab8ed9116620f4b918379024a5c9431285d510221674ac1803905de2d82b92d663145a29943cfc6bb0f3d5c8e16987a7171e0c6aa82c2e9063605b40718e01020e270c2418bc505825412b84c2210b462bbc5288a1915ce2bc453e8ad1074a30ac92e83df25ce069c35d89a1134e14743008763128a2064419842511220b2c13f827b17755a2eb8689d114922b045678acd29422b142fd93292b9e1f7c63f89a10ec60fa476c8cc1232a420c683858284430884b538e3323735c34b8491b92e190886b8696a70f7e16a4b4589d114922b045678acd158a29e42fd93291cda289c110922cad1716a4b86968b04425c0431b8e459c8a2ca4b90ca8d154a0b5c6034e45ae3e0b5c7229712ae3f2a5cb858aa2844346049c282e906360c640b680e30bda02cc28084fd178a30b411082c1097a103c0438486ae37301c54657178b665c64b8d9716ae3b4c3453c571bae320d2c1b297010c6e22345948abb20ba253ab8cd705157d5c36b868abe96cb2d9455f9717959a29e4b8ad5cf191e4c325b2d70516ca3aae59495451d552d9616b95cf13423b6441e8c07140a29ec51e86bb151a2d9492e571395fa52247368a8a9c8b573c4d088750a8e3912a6dce0315bd440e5638b1b163a552454291032d9522361ef94e707be1a8cae783a51342266c4d388a110ea2fac45988190a9a26ec1f987e106ee0de48aa94db0ec64544818888cae0b2bbc5788a7d152a573c93790e4ad175c344ff91b9a3722ca458a8abb20be5c128dcd1b915722bf4a449587ab0e2a2a8dcd68b07be46e492e8c2b0bf6269c53f9711903242e61a990b8a37327345228aad265246e2b87c63708965bf2b86caef15e22b8cb85c5fb24b95c264e88a492e122b024ffcac7163627fc58e5709959e2b345628aa72e0f4ca46675705985618dc16e91c6ae07582c2ea5701958a2a6c58a8ae715060f7c86656ff96ea3aeab7ed1410abd5bee225899cadf32bac8368af89d470f5c751486f83b621bab7bc1db208d5bbe0098924a9cb173c2e6881129c95ba62ce8e0100715b9e160821aadcb2b345778b292dc32a2c55196dbaa8a4332abfc65326ee1674241852f2afd45c68b88a8aadb31b8411156d783ee512c9c18682ada301fc0418081128d5b3601c8bc4ad93112c57056c5851e0a4418f51af985a03a48d744c980261322b5bc1d501824ceab53c6e7044527fea42925c9283112c5fe82d310e625044878bbd13fe158a5fec44b06360c6406081d517f95a660e0803aad17521c92e5685ad0a165aa8fc4610eae547a774cee9191546361749667129626b46d589bb03f60f5c8c656899ad62cfc50f51afa35e161c0fd891d06820b4c47c56858b2a20449bb567795fe1d5c57c56739d9e) (ReplayFast.packedGroup 6 0x16cc07a91272bf61f6c3e28916ac2703442b055f584422bec576854715963b0411082fb2bea2c92afdcb252b3a2c42afac5b304422b2c3fb9126a65700d499552b78a924adaa90c01f2a41053e00b814ea87f1014a1f4f89832e3e22256cf85095956d635d95f4a8db15242e040b185b602c29edc05527b54d4e17a9352a7630cb407c80f728d944fe019913ea0d70d648355035ad3640d2995cfd72d7d4ade00f92b698831474620415b9fae056a7f2c75d1fc92fb630a8bec8e171c2c03352a9828e4caa049c093255140fe1ac903e91bb00d446e514785ae451a0a7d3b1029d4b360fa92cca0ff11c483f51e38042478aad2c2eb2c2550fe3c4943e9b5319446d45407a0e2501a7c4c0851f1155b635c8cd2a3430bac8d044ad85e212b26acc6191ab152fe03294bea90715bca4153798c2a4de26cec2d51b3902c62a680b0864b01841924db58f0a36d2aa7c2d72ad95236176948ca7b70a649ed4dcb8ca2372a7d3c64d1f4d415e10c90569f47194c7d154c386d657eaa0ac64d2c314d46273966ca66b14b4a61520f89ce483a5fcc64917f148ce1c395a48fe31fc4a0a506785d64d4202ac29900a93b0616b91c71cb126361ee819f2465244e0488093085121ae39d9066902b17f426ac19f0c590db644d886b0b0617e426a40f584425a9c489836d0fee1cd44c689d114922b1c5658abf158252845488acf1a0217ec1ad898b1312264c62e8bf718be2fac65e881b20da160c889847117ae03d416c82db18fe0fa468340f5942229244e886ed0f8a03d4562864b102903d6b9893a5000e03d48264bd787ce1d8c3f3498d8442244c1b687f70e6a5a9c2d99127131a2f5c54e8a97154a17ec7cb89af189e36bc54d864b20ce19f40f9845516e656d25ebc6ed0f8a16cc16b839f06b61ed44c58989132a313c62e8bf718be22d45f588191ab62f5c184903103aa032476090672a9e4cd458e554f86b640c41cf82d707be3e5c74293ad188a5a6c50e8c40a66b28e4538905f2e622c52760c6351d822c7431b867f162926365718a9515e22634680512793e228c458c8aed15f62a8459395b10a8e0b5c1cf83df1f2e26bc4d689b3198221d445a881b20da190432194eb222642c48478fcc86db244c110836d158e2b2c5608ac9152234044c48beb13be1fdc56750af8eb60804a5349df8bf63cd21b6c913215e08842d989df224e2a744e48a09153e2a5c31f8547266a0c8c3fb8aa52ce60f7c2fd8e851fda26bc4d689b505c60b946608c4f12be206483685831b8611c42378803001a213444988f701f635e4039819f048a0db4a6ac2cb08494cd635196e0a24f277c1ad87b513122fac89383df1f2e54ac230512784421fdca6a49df84422c6457d8aa1163e151c16b863f11f226b43fb89df164d42be489822115da2a54680898917d61fdc57883df2a29244e1109729215e244c48b50af8442449cb9449178442245cb95508b8e66422a48bc917153a2a845518aa50eda573c4d08c4f1b5e1ed454d954f0e66422c99a87f2922f1bb4b5382d7073e5cbc1ad87b5215e262c58d89f5146a29b457e8c5d17ee317c2a38d5b061240bc0ea80c92e62245c58957318d723f0c9d29011250d5cbe16b96a716322bec59285471cb23b6c4d0843b206618d431b90f116215cae5768aef1a9e2a52b94cacb159a353c54854dda38e573a893d12729ba5c745508aa32baa370a893caed15de27645288a9514fa2bac1ad8d33224e0e944d581a713162654392872707b6307c40c913324ca10a2b8ec2d72e3953765448a8b29ba29d2b8ecc07073e36e459256e195422a5caa793acacbf0e7c04e56538c961cecb2b867eab3b192c39d9728a03f0f7c742901f1c1545663ea8f75001d430eace8ab2a0c3168c2cb965f0b2908863fd82209fc7438c6288da69e9b2aac547906114ed3d0e42f813096cb3d0c571422196ca0d9c1104ed1985649bc861422196ca456411087bf2d0921be0d38dbc844345642d182212d4e1fe40e2886f2dc907162cb864b0e661eb433f80bb038a5582437cb6522b2165c074836510de2afc54a8ed115553bf67f18af096cb5a9c11091591e9a3bf45b280452e093bf68ac82212d4e3d34b9787f92e563f8c43796e1159921be4378fe32b9e26844cd89a71db22fac40c8efd0eae594c973971c9fc72a945948fe3159d5cbe8ac82212d4e3d345778abf15d22a5453e83a5034e0d643fc8af12e560f7c6de8aeaae4307d4ad34da38aa6368a969c1ef25a55c5e280867cae0b07d41b3968ba5a6561e11e8239059e086a9b2c34d06a629d28acd159159a2bbc57e87f9165252249b2951fab0e2ae29b2d72126c93a067408a8aa6cb45645778afd146a27d456682210cae2a8c16b87f9165252247e98f96a2b345644ffc7f913fd4566b8287f92e2e0884b5393652d162b0456785fb2a3e2f3c8ac572d8b521f0a9b2c64b0e6619f433f94d903ee07bc9b2572b8c961cccb94c67d0cfe53640f981e926c95c9e17492d0ae4b07d476c86a50d015606ac087cf0e315c5e24487f92e0a5c5cb458acf2e424e0656085fb294229244e88a27135e26b44d98ed91982307c40d8de70b061f2c4f584eb08e20ed49c0568bae0a5a2cb90c36316c923b647685cead175a9c11087f92e0a5a2cb8dc64b2e331ccc8cf568b9856266cb458beb05ba547c55d571795e2)) (q (ReplayFast.packedGroup 6 0x29044e48a9d152e2a5454d8aa3154a4ca46678c7f1b662a3c1eb8ecf05e213746689303028e3e441ca48058ff2562cabf87f927021ea44ff8805290e39b454148058a122012668c4dd0ede2eb404148058a8e332c4d0899b1db246545f5880493ff1fe49c087a90f5e03d45748ae721e227fc26e876f05e22eb40419303028e3e44665839513360f5c66847a98ff21ebc07a94a10c5206540cb8c330f522a3c52089c9153a2a5c54a8a9b15465c1c55247a98f5e03d43fc94a10c5206540cb8c330bde55a45948b1b162618dc3d4561985f23dcc8d18fa5017d55a69c095692aff57645715569ac32151cab4957eac3330cc4ff54a18ff21ebc07a94a11482272454e8a97152a2a6c5518aa5265231fc6d983d70eaa3b3cb598f21126152863fc94a12b175c4c57754a1a942562caeccccb13423b649868a7eab9b0b541f2834d294a3d9c19687e1188a02b47e5558ba9421fe49c085472ad2521cabfce3f150555a62a38ccb1342266c76c919517d630ec402cde7210631fc22583e71009547e3f187df07ae1d5479054a585aa46e2a50c7f927021ebc07a8ae315d22b9c87893cf18fe36cc1eb87552d663c844bf5451a8a20c1a9c0caf119964d064d08ed92c4943c6b1b8aeb076636cc66a8d98900b17ec2a38ccb1342269476c8cc110363f0c6f38c31227a3f5c40296aa9f933c34009809b2bea01e4838801528120d2449288c312124ca49a047a995fa2c6c5778ab913ea28d4536948907ca0d3416a87a89b1f3c34009809b2bea0054a0492af124a230c484970699eb02140a285cf0baa13dc7c885ed073205b495484e104ca01fa4ffcae315de2aac57893cf199d27ee3708bf491db471c3e4437b85ba3f2208ccbf7183e33d46f340f593fe03d45508acb16322bec57688ed023256c41bd86370c7e46bc5888b1f2ca62c921bdcaa115f62c9c08c95b116322bb42a383df2bb23e5c4d689af1982160c4fd906d1366206c88989b510323b642d990ff164a0dec3a294a503ea45643ec437b88de22d45768547146229a44f88b111f8623e417282e316d2201c6a88863074242c41bd8273048210940cf8d0693f72bb455b82dd13f62a22693c1f52d1523b64ff80f515422c6457d88ed0c6a18dc31f8b11163e349c39d96572ca619dc3414d27963218dc588863515962bb45928c2b13425a9cb9248ed93fe23b46934d83834e0d4c6cf8d8f00b923b607a89ff15da2b2c57d8547154228c44f887c521fe30ac2f785f913423b648198de71b0a0b9417182dd0876030455b8d8316220d844764fcd8c9643c2476c2d32e465b5c1e9816311d9360e61589a51036268476c899b1f86112c2228673108223f429e8633034e069406949ff9b0627fa722c50d2a41360e6c1863501ea3f345488ec31c893f366c180f51f9946be32186410c6e1e8c1d287cb1342269476c8cc11036379c6188d851d9a44f481c862b014247f47e84fcd844217bc3fc8fcd0ff618dc8d786d90c7e18d48cf871d0e662c849508b22a35f2c4c92e8b149f9b1fec7e64d83844217bc07a8d8315d22bdc5638a9d0a8e46bc5098b1d1e0a3e5c4d789ad198241b40748c2d2b162aca8d7cae9158e08842f78af721fe5b824ffc7fb13fd360e11080f51b062a44722836315822afca5087fb159a1fe45098acf1e0a30b407491af20d939165538ac1157e52843fd8acd0ff22b3c1f28cc72701360e07a8d831c8938266f68e091b3d46be48e912797ee307c47c8e572e4543fe2a38c2b1342269476c8cc110ea206c6188de71b0a44f487f82e505c6444c3168b69034e210406950fba21e29fa716d1d71855360e11087f90ff6284c78285ef1f9a360c61680e9032a41c4292853121f62bf459495451c5a015a87dcc2d01d24c1417483632c32151c87d8585123a307cae2846d235e1adcb9650fb8a8e03a4372858518d2247460f91bd043a46a26c1c5ef1b062bf4a8f8b289b075734b0c85471b06497455d4fcdae3e2a92722c7f90ff65c326e4c1f518d123761b38cba837b10149fd40f5837a2c646e4863f163e18dc588863515960b5c5768afb0a8e28c453489f101ea17bc17d85b3224e0e7c30c861b1daa1e1414e88dd0e7655a44ba809f21da2adca5a83d91c8a231444e8d770ffe027246ecacb11ba2c92722cb5b197a48d494b858303fe341a6e4c1bd15da2bec2a38acb1d8216cc17d91271a4f1fdc59244359a4e2a320dec0f50bde16ccabf87a30f4a39145148ae913d22bdc5638dc9073e1fd458e95491f2e4a6c4d789ad198222d4836858306f20ddc21a908f216206f47e64dc99c8a2bdc57485ef16362b1c4f487a31996268487d88dd1db233042c1850d1b9139163fc82fb1c8a5c22b94c73b10d63fde3e787149c8b1fe431b87fb05f63b6c3738e449d5739645904e4585f65c047228eaa9db73fdc55f48dd8f460becae78edb21f626840118ed9198223742c156e18fea2c6a71bce37151957d600995f4ad7f004c00a893eacdb0d6453b55f5802a25fa7efc34d013a0c240ed8fdeaaff03d4afa957f0ff62b32afdc64b0e6652e2abfc0f52bf657d42f787f90ff62bf4abf8b28abf757d43fd8aeeabeb0becafa87f92e1157d62f787f92bf657d4b0cd25d15fd57ee2f7925d15e157d62a38ec08d273b9c3498586922f0f7470540f584422c64afa863f163e18dc56596a705f6) (q (ReplayFast.packedGroup 6 0x160c88980ab08de20ac6a8886911de06ec6bc50958a8e381458a8b132c7254c46d94f9987fe05ea6fdd2670fe5363e17088069a230c541cc49eb8f5e03d43d4860d0ff227aa306c2eb0ca609949c094670ede00540a283990c1a4b5261cc1471d664b442ea49ebac461ea43fd87bd0f5e03d4b108fc91b1e051c4f58a1304c6175426d934293d71ebc07a87a905d61ef43fd96231f92363c0a383670dce30e495c8411002653bcb5096b3072a344402a84e30a7e17bc7cc839d0f4254dc2a390952b0e512c02280c1091236144f5890f197a38dc81c8dfb01f229da84ac635062a08b405f84bd01d2151c81c891d224e2c6ca6d8b1298731ebc07a87a905d61ef43fd96231f92363c0a383670dce1f0cb10808702e64b2c95485a92916561c96b80c109120e7401f84e309b617542f789eb15e22aac5b28a7d07ca0d4c61c8853023d27ae2a39095197e361401a851b121e2fdc65e89371c6e3f5c8618763106623f429e89ea9f931fec3d780f505d63f24a2a83fb27f55156b1692b906ce0bac00994ef09ba5154a45944b00aa560c38b838118595156b168013028e13742ea852525721b9c1b382eb28aa197418d87092b061e8410e8bc4a8ab58b4009814709ba175429294ef25721b9c175831500aa02fca2a87a107020874982562d87fa040c6164fc999a225a4040807f1f91588e3d487af1d2203d265fc547197d54de5788aab15de393466750959b0a243c76c8beb13424252a58c1470822004ca77839500aa588a965c2eb010e4aa418a865d1ee64b2a954c147017e3e6c95453818ee2098ca3350958f96425293ec1a71519425684a8ab89b1f33444b4808100fe363a735cdb5002a52f49c0470b85d60f0c385927d1ede00ec040807f007239aaa3ac3c329194b4626d92d4a597051c175887d2d6617541c084db2c5a0c6a385cb73117e1d0438550eda1da00ecb664a738e3a29ca791c7471e451ef63de87af01ea1ea496892cb29621b84a3a54b183ea1ea2a3ac64d0f5e03d43d49475028e0baca458367077e585430c861b0fde004c1cd82b3057608d2a3ac64d006e00ec1b38238a5971ea43d792cb01e94b46175864b1d011ef63d780f50f521ef41758b850db24ebc96894750c9a594c0a394b123461d240fb9181077e4d24a9b94eeaca719349568969125617ec4bf964f8a8e397aa58c2eb2c2a051c7cd95a5062602faa3ac2eb2bb251d40f78bb100c6544c1e0813f2686310c12f8411010e1384a585475abb251d4a4055d980c207dc5d85481a5aa019c09f95a4a5a31ea436c87af25a203d2a3ac7470cfa5764a3a8747290151d627a850128e958ee0fa8684abb313d4280930312d154c689389aca903151c33e84f50a024c0c4be897b1b6e333a9d7c6d90f5e03d41b192d18f8616a40fa92d0a683150c25e52d1a5ae1d1c22a8ef0a5970bac7404b85970a1ea2740c6e106ce4b425c2c64b0db25c623dec2eb07861fd466a8e81170a1f4c2ee85df16e658eca3c92d7028e19743de8c3504aa54c43424b85878622fc612874f0ea204fc9a18c352342097c5c284109d0333541e182eb06c61b8496983192c76309409f91a099ab192c39d963b017b1a0c05e867e8f531ea45718a970ff6576457e4c63849a40aa5bdc5c9072d1ea6b2987a9153a1fe42a38b1d16f61fec58d8ccb13362fac61d8c7f0562318a5bdcb1d0ff6335458d47a98ff21ea24a6c07920e24abc963894c90474b2c3b347a9aca61ebc07a87a910461fec5bd8e81154a4d0442e4e818ec21d8c6318ecf20ce31c2631c5fb0a8e332c73689a11336269476c8cc117d6206c841913d20da332440a8fd71c192dee3d780f50f52208c3fd96530a8e2a8c5949489299e192c6e08ab905aa3a024acd3af0e35229e8d1826890bb332c59448238ff2208c63189af1b662a92411cc63134224e4b2988a710461fe43fd85472c9e34ac5bd8de7092618aa411c7f9114e318c4d796530f521ebc07a9481034e0d6406786570f5e34ec48c885d0246010c41189590d85229eb298c63135e268445387f91b665a2c55d87fb19964252b70c7fb16515a2e3d780f51b8218d438687fb2c9f332ca4448a78f5e03d43d4965318c626bc453536785e20d0284acb2929124d9a453c5470ff252040678359034e593c4878919177e32f442e88a722e244f484a8da1024603b4021881d16d2190c16c8699035e386ab27cd3b29032a342fd89df0fce2a1c1f2864b1b8229da8b8c46f2c9d318e6608ed92ca6151c3d487af01ea520435b87f922e22a943fd906d154603a46d98d851b6e03043d5864d18c624c28b8c7f92ca65a2c3fd8ed922e15a2e76c968aadaf1b647e654818ff2520455285fb1b6626ccb55c81b2af7387453a5481aca61fe43d487af01ea1fec76c968b0dc2330476c805729122a2cabd80e901e610ec55c8fcd1ba607eca40568ba61a335454656538f521ebc07a8ae9152a1fec57792250ff21fec57783b30db22284b2996370c961ccc33f81d5013a370455556538ff62bbc3fc8cd515e158963258dc08347068c3164dd385e2374aac5c2d507ca0d349d8557f9c0e43b2ab4ced910ae22848354cd5999633546d954ab88064e02a50d0f1270213246dacdb505f2051c91c5381828a19bc4ff50f1880252f420196ee93ff186c8644805880252aa3d4c7fb0f5e03d43fc87a9100a) (ReplayFast.packedGroup 6 0x2b6458d8b1708961c7c6b58b3f0cd532168c68cb90f96307c4d68c84a31b2b9c5758ad115de1aec8c64c858fbe18043f08cb9190a1f2c4d089a51c2a206c34c869f006a0f9c0d38633012a123c799500f920a14f265ccb1315be2c8435d8bbd197236aa42cc0731b821b9c1b287c31d320e44703932b2686167407487fb10b22ba45428a9d1636403c986485980e6370437383650f863a641c88e0726564d0c2ce80e90ff621644d789ad10ae307ca81936f15ce599c577536fa0862a2c6d08aa2a6870d947e2934290b301cc6e086e706ca1f0c74c83911c0e4cac3fd859d01d221645738aeb14fa2b445778a950d761c7cb3381a706b20ecc49e885502421254af1485990b232144ea904313423b6442b930d2a064e3454d50438f8e332cafb871f1535275650a89d515262b5cab49224990b29ec543938d15052166a678a8b15462c4c56f8b210fc2368435d83d710b2410c9b343918dce01cc3fd8c8507222bc45948abb212a2fd4b8285a3008942569b78aa4872301cc3fd8c850722168c6249095270217bca6a961ba06e54de79f87e2aa6b033c09154d59366206ca6a89acaa5b29f45778a9529b70ecc5db53818b2a165c23c9380a12b168ca968c70872301cc37387fb190a0114b8283911e772ba45598a85153a54c458d439180e61b9c3fd8c85008a5c1484a8391135a26cc40d8f3b0bde535660f95349e771efc876439187223cea876c5950b2e204487643918c965b5c39994d90722344c2e950958ff601cc64290950dce0114b828f3b135a26cc4da8c1f10362064a6a94e50bde54d2a6ad4db0eae5352a6dcf91008a522ca6d936507ca109c164823b047a07ec0e08f8704360b4c15d82c1072554d631694db834e29d46658a8a9e771fec79d8ed929b60f94a8a87e1137659cca678a872a630b5460354dbac822ae281bcf351a853cee3fd89a1206e17bc3fd807329ca46047c894db07ae5accb0d8f3b0f5a167417b803ca9b71f844dd94d5abee533aa45cab923f3332c5475037934224e479a9036a12b1b9c022864b2dae1ccc63894d923f20bdc389821b0f2a08ea642c2f106ca37047e2864d17fa051c08389c3017e0ff484a94ef0c263212a3aca7d06a62aaaa33c6e12e0951564048a94a87b163cb768345068e0bcc17a8081081d3cee186960902161eb404281931e754ebe134839681cf05b40735381861a46662ea91990b9d4dbe16a943ca6db0f5c4dd5351acc216729a1c6130c2e163c03c8dd2a657168c2c884831ba6082404152d1839a0d227e2c2f107f63f12965c7d90a0e4eea404c34d10114ae60f98684a55318c46398f3498df31bc6d0486f87ca21ba933ca8f1b4229da917c5df16e630948a6c1f30cfd43b618685d4a12b0be408383fb07fa01e41a24fc985320f52751c7d72776136c9814e9985e237041b2865317fa270c0a3810707fa30a403d834497fb00e401d834496f72deca9a4b858c6e1aec5fe486987ae4db23d4d14d1e6901ce3fc807285cf39ac4ff940880e70b9c57b87af01ea1ea41758aff00e62be4b3b863f0ff62bf44348af51ad61c7c72589a3133617bc4b18beb0dfe1f8411f83d707ca5acc1cd8aad028a0434616486985ce1fec57e8aff00e62be457b87af01ea1ea417593af155a0f944dd89ad183e1f2c1ce870b83ea522a039c2e715fe1ea43d780f50e162bf45c2886900e523361f28f6719922d0cb418829134e06941db88cc80e72ab41f28af715ea18dc57186ed143a29544ee82eb06d60d9c03987c7104a26844cd86010bfe22b45f587e10ec620dc427886707ca1e9c2a693a9066647cc1a980fc90cf3b6443a855f05c20b7c91740738c6e1ca439589eb135e26b476c8c1f24da1f2c765839d105635445b08319110e03040ea80730aca21d42228d0e80e7213c45683e50f4e152c40381ff066647cc433835304a201cc07e49eb87ca1f846228f6719921d8cb418b4300ee269c4148897103206941db94d490d31ebc07a860d1f9243b2385d4750e151ef658a8ab1290e593c54142e78f7a1fec4f587f905ce2ba45738af12c6e2bac57785fb1c950b9e17387bd0ff627ac4348b0d163a2c5c5598b1b290a2f3638f882490d31ea43fd89eb05ce0d9c3de87af01ea0bac1b585b30a8e381484a88691d46465c89387c7123a24dc4d689a1134644f44a28ed912c630c47e18de71b0a111406080a5063a07543338e9914e22c8c55d881505be201c4798bcd17521d643ad8836979b13449a88bcc9d47151c4fa8b29291228d45908ab9199e533c83f8fed135e26b476c8cc112be3f0c2c186fd08de134468788f290d342542a38e0510d23a8c6f1871f0bf654c46a14ea38a8e27d4594948914da28d45908ccf1fda1c8c39089af135a26cc660881b0b06444c237936e85cf151c3d483670ff61ef44f58e050ff20b9c58e8b1b224e24744d6906d1d4631fa173c5b30f5e03d41b587a90f7a27ac3fd836706461fe44348e0505f60b9c3e389a11db23614060933b03ce19546e04e999d321a346d942e78a8e27d45949489146a2c84a678fed13be26bc4d68cc112be41b42c186ff015611bc0dd82e690d342542a38e0505f621a46f1871f0e521cac2fd89ed14ca449c7019329123a24dc5eb932b0b0521a62a389f5165252245368b21299e41fc3ef8fed0e461c844d789ad136633044af881b20da))))) (q (q (q (ReplayFast.packedGroup 6 0x2f344bd5739915a2022b9bcb731f215cd620888a6ae670aec6505731810a01fc17c88a6ae5f345c00a4e4d9c9a1f7ab0cccf500e61b343fd97252c320bdc68b8015028a065c7b9866f1d223e447c78dbaae5b0f9455c570d955a0e142c1561980e61b3474887fb19ea5c340a296192cd95cae6eb8aa2ae1b1b34b9296cd2cda004cb868ca0ae4b14b429886aaac3306540cb9618914f229c1cd570d85760afc35657099536369e57a8ab11b4e2a0ab45caff154a2aec6d38a8ca76f0f941f48a0d00ed4ace12e87390e2933d603986cd0ff633d4328864f2566051c5c18e690baa460404484d72e114aceb3092b29cd3051c7348b8299eb01cc366968b2e1a345c67a8087276e58b267ac0730d9a5c3417b87fb2d1633d4b66571f9e46173c0f785ed02da53e2b8ccf910b9d3e3e0318f8eae1b01cc366970d2c6e5c4e8ef85d4ae1b1fecb4580730d9a5b3467a82f900fd5c262f6826902de1972b83c2110d655bfe26e877f17595bbe29585271b9539ce12c83989cd339a473956ed895e08da67ace9119e95b36b20807b17461ab2b28c6fd2ca21f82b45c0730ff65accb669661298a5a2ab66c7fb2d6601cc36692b32d9a58b41058082a567194432480e512d200ec00c803d12f624942fd92b30d655b363fd96b300e61b34b4582f71a2e00540a291a3072a0e6c0e496cd02de173ab66c3d5260a5b2e08781ab03315a2e3fd96b300e61b34b36c03b007a1ac2b31c0151e7559863288f3a8f7b1ef4573565395360b545584b7b8bba4eec5b985df16a609745bd4b9d8f5a59d45ce87430fb159063588e510d5558de29585270d5558b6356852f0d61588e9b2966ca42b11b490a54579f8a515aae6d66315b1515e83894569f8b0d947e255618a4e12e2a98cfc9072554b6146865caa0718fc37f54f790de197417b80809f8f0b547e354e58c9a0202a6ac64d0105328617c8ca09e833d043f154b187ca3eb2a4fc29703f1515e17883651ba601ec1a1543da6de19f427c8066870b0e14556536f8d020a5c33e534385aa0d34913532b828a5acc337807ea31b07dc18f40738ff201ca8bad63715d1437e4f68a2d14ca2db281fc9e5144a29745b64f3b807a00e42ce4cb9869e386a446c40f2b791e7e167820d04750886b658b1a81c7387440f4073997240fc3fd82fb00e6038c11086170c2617bc3738bf506ce168c0228d270f3e289c44689af135a38144a28e15183e54ecae28aef16362b3451a94cf15722c4c4ea90b306f61aec1d08f3923c51e7e567905d163a2bc44fc8a3914e22b84594879f1629223651389b510323cec53e8aef111a2afa79dc0451a4e289c4d68c1f2b8a26bc4a286252b0e07548598f3b144d42ce58d8b130c6e437a81fc0e3044217bc65c87fb1dfa5b9474cca272ba626b265cc07301c6088430b86130dce0d94a1e87c2967f1eac1a44a4f8c9a42ca437ca4f073121661ce9456872319344bf40e380e6038c1c88af10dce168c5fa8e350ff62164594439190de0e4403986e701c6168c5fa8e350ff64e042f78e99167e2ba4555903707ca54b259fcb3f1a2232e44128eb38e3e2a7a74ccb1b29aa40da61cc10920e121be1c880730dce038c2d18bf509123a644f587fb187221bc2f786130c2e3e74b5a82f9028e004c1eb82bd07321f8c1ce8e4c9a232a3c7588a7690df55845c18f9110dd30e657789f515162a8c5898ab9146a0b541f29569207e24e41ce886f17db17bc70e486f8b2e558408296b505f23acca5882bd0cb9038e1c886e700e61fec0718b1d15e22ca4a4f8b1515c2299c38e886f05d62fd41b386251d3230e42c7804512d22fb4ac38147062a02fa437c7fb01c62ca45788391293e01cc74c8859a12a2aea071c6e70ff60e4403980e310b20bac5fa83670f5a21bc3308eff03ce195264dcbeb2c35275658d8a8b15722c840d3835313a921be02282eb0f5a1894ac381d510de30e42f786130c2e163c8ba8c9b12fe3444afa517585d6249c688809a993745d464d4d11828e02fc1318d10a2eb332479dc9ad1366307c40d8f3aa1bf1aec5de4f3b8f8e18ac316871d0a6a069c9f5929898730bac31287ad18723344040807f1de5326e31a8ab1155225f435d96b518722ef41eb85ef193521be4bd96b5028e30e4614861700f63c34167823a90b3038c1c887fb10b221ba65cc2d507660f941a688cd983a3052437cf3b119a2bac53e8aab15de2a54a3a83b310dd27561f28dbc919b01cc2bc88cd13aa26b4642cc1f208523365458aa316262ae456f94cf019e0f94b7f87e090b31fec79d87fb10b227645288a1915ce29f45558ad115de2a54a3a863707ca1aeca969225188a1f848ba89450ec607746d288cc90b301cc3fd857910b217bc64294d513a9321655c94d51991216637680730af253947c8885913aa26b460f8ccb13d6419ca7b893093d70bdc86f49d5967e18dc64289d50d76299c5a0872b1d62290450489c913d62a3a642ca75147a281453b8ccb220e573259fcab1150654c454d485993ea2a2c5518b1315722b7c53680cf05aa18dc22581a707ca1aec75d8c6b207e245429d83af07622e04808866481c70e443fd8073008a0d947e282f10dce370474c87c30c6a381c99593430b3a0424779850910b231a40ea81f103ce520403184e309ae14fc071853306361d543ca839d047607ec6428ae9161a) (ReplayFast.packedGroup 6 0x4e5c2ed87f70ff2071430a861b04463fd4b148add15f62c7c5928b190ef60b349a5846d0c7e1e8456583a50fde1c7464f828d0f9a2c4416389a10d762cea7fac1c50ff2088c30c833b0bae06a49cb82710bb61fdc30a85ef280e0a743bd82cd26961e843f78c9f051a0b1c7fa820d2f39501e30d86190c2a17bc04d940900265afc00a8f0d0d7a11b44ab88c3005a24243d889891326313c89a881b22621d643ad881510654d2e30c877b0802590a19dc33b0ff218548dacba12906556a89fcdaf20e72e5c9cd4ec9965a2e4eaea87b4924f1d6489f433b8fee186c30c86150bde07143fc833b2c520a7420089270c361fe430c833b2c5218545278ba120465322493cb25163e2bec56e8b112ef221fc56e8b190d762bec236863f14d227c41758ba12cce10ec48e894b236a44542c4869b0eb203a40fd8b9306922ada43fcb1916221aecbbc846d163e18fc5928a69146227c45509601169657a44d0899b087e25146608e15226a28dc69585890d361d640d7855310fd0cee3fb86150c3618642f781c51d92408ca2c9303027e0cec22c8a4f1212019c0408957003224fc461802d124e25ec138894d0d7a11b478b8b3701f22624627913522621d649a5433b838a1fe4111907305d61eb419d845d0ce21dec27d93e8a0e7185430d861920e60ffcaf75073838a1fdc30a861b0c3217bc59687b5131626444c4899318ba2e4465e881b1fae41cca03845c9aeb35d458b540788763e3c350892512ae24fc35f8a32a0e7381458d89f515fa2b7c5908b13157211b435e8f17191644548398c869d9318546acc7f917412e6e168823d052e1e82350c2f7002a097ca5e8392888f2a741d48b1a8677186c30c80150ca9071619d86150d42513c2238d591d921b145cd85690389356619d86a10c9e356430a84470efa551ca0385db272e175c7b881a90e2a0a1cbbec6d10f415ae64c58995183e206440f95cf2cc32b348718aa2a80f1e74a274ec9a89e193c5a885cf0f3a063c33b96cc888f1df43278615284a111c5c694068d430cec30a86a10c921dcc3628f2b19ee5e6cb6646a1867618543b9979b06761854b5c87731e565df42eb93970ff25bbca03807b03523b243508405056e59843d082970532366cacf56ef8c2a11fca738e012ddd1a862eb8ec90d4213849bc4ec98bb618548cc8ec90f595df6b5c833b0ee63cac30a85cd224a1e72b5cc33b0ee61854a1296b9171a501c23f859d061a042cb2280170da254b2951c14323310cee19d877d0c9e356424092a297a71df43278481194e0aec3cb871486775df4bc886d117a619243d687730fe65e6c356833b2f155e769ea87b497a75e44aa3877317a55e2e3f9840929ce0b04bc54bd3af221b44bcd977d2f322f4abcdc0872ed55e663f99799080a08449ce85270d652f4ebc887f32efa1fe42ea818f296e2f4abccc40929ce5e3abcbc7730fe52cf6bcb8b3d00fd5e5e328807eaf2b2bf46cf8ab8af271e743f957918ee6186c30c86d12f1e4e727fac98b1326307c40d95c52a763f5c4fa8a3515fa18b43158815034a14ec7fa578f8f125e36107978b89021acabc4ce0b15995e1e30c861b00f95df6368977c9c7b100471e8080af0b0bdc7a857839b4644c2baecf152eb95df6bbe9781224a551c30c861b2e5e1dcc9ce845d0102051c9b457818c92293cbc087acaefb5df4a1287730fe6100c9ce97830b9a2e0cbbf5783a73a4e5ca62952d8106051c2ea852105a21e8414c952cad73509419193ed07fe0bc43c396b912995e0617c966caeff58dc3288082aefb1fe430c861b0ee64e743f7964317415dee0d487a0aef32c7c588871f1649590e9cb85d70b8e095416681a92c860e5abbbc20f268d3ec678690b707663ec29acd35914f15dd60d3911eaee74ddc270919900c64592bb8c1a508455dbe17594f9077e0a241cc576d834e2a0abb5c7f3031e4662a73c78729cd432617c8147219204445c1856b017d5da620181452d955d9e1d989bcaaa31014aa8576585e651eab77d1832dde5b52bb1c4232ec3069c53c491b86ca246a149d64d03e608f41498684ab7b186430d87ef2b7a08341a3834105ea280abafc3b326855d766d18d50ae2703cc23280f3234e2d1c7734c278c321374b8949ff802600da498cdb513fe24c485b8147184d5d6e0ed8da2aeb33ae44a557578c964d5abaad4e926c5346e4d08c1f1982346c7d75107a20e367aba9c04528cd5d462d28c48a4c7498c887574fa46e45527f1cacd15722a2c5518fe315f95d2e892974b0e2d5d36b2c8080846346f4118574ba24a19c438d574986ce5b72628c32d18a25062ba3ca8315622b146c18af4ae8b2a1457b8ac71b062aca613c619184d5d0e3669618a5635c94b1b85d48f031e04958574184220d94b9fce7d1e395cf63c0871aa75f0514201861b010a229c17585cf2e3246049d7573b8ff20392b0cc77327395096200934c99eb1944105962c81cb01cc67a96190ca2193c0728145032e5cc2072c0e50ff601cc366961919ea5cec309973d00260feca12573d8ca24fdc01d897f010225ec4958bc51d6242dab9dc6290a5a14c4b83564380aa1e82072c7fb00e61b34b0c864f0ca21eac67a85ef01ca051cb9a80890eee284c4378bcd2c861acc03d9732ac87164c2c680bf06261f0a5e6cf8f1f22590a072c6490ca20394a208969124a)) (q (ReplayFast.packedGroup 6 0x173c40881250b3a0c340c680b9296e4ffc8f48f2b07ae0ce419e831b095b2a84a7590d31f2510be13785790ff20a4c3fb8b25038a2c6458f8add0676156c2d98223095a4e5c2eb93a726022c44bbc86bb085e35ac4d08945146e0754876856b29f110be55b8b25163218fc51889f11542580466589a1296a251445082d526860c1c8c38a33014e10ba256c1c50b9a173c5c18811028a167418693ff27d909be0e287f905261fdc1118afb164a0cec2568acb04de355c2ed939704e221b464f81f70d0a520c8c888c9236a544455b51b5a21e2a228c8cacb115a544455b8dfb9b3e2a22436c2fb164a2b2c1d28add16322bec2368b1f0c7e29a45188b112ef254ec35d886d298e269caf48ab71722206421d924b05d256d454491910eaa069c1a58dfa9aaf1fe48da426f8ff20a4c2568acb038a1fdc1118afb163e2c9458c863f15ba29a451889f106762a841e782d7246a176c9cb951d29ba355c4d089a50aa2154c09289451c2a206c2ea8815248e2c4464f81ed05a207cc342829b1ae2022413752478d7628dcada81db0eb61d645a252358ff20a4c25687f7164a071457d8b1f163218fc56e833b0b9e04946ab505585a21e826abcacb15420b5c1d28a69146227c4a8e94dd133626942a885531166206caa794eb102a09241258803249d12b614987f9038a1fdc1118afb164a2c6458f8add14d228c419d94bd0bb64e5c2eb8271274e2adc25682fb10da2c44aec961f272121b623686bb1ad626844d289451c2a206c51b95b5190e20543ad8759266621e45a144ad963e2c9431f8a6913e22a84b008ccb05aa4d0c4d08875014e22844568e150aa2027491a81d5095a2c448548bb1248e4e42256c46d0d7656d46438759168d0a4e82a81c5067621b4b4284ad0ad65a9c149939704e217646ab94fd1342313c3da979d06960ba4aed933a9aaf2c6c4fa8a6d15be2c845668a8b0c7e1af41af87b9034e26444c989951722315440d88190c6614ec64286970eaa1d6c79583d70846109c1d19264990b118c248935090db415414984ad0bae4e5c19d81c5274e43b42b591c8852712b42ec90550af24e5c138833b038a1f6c2d9886d2d0a5a9c2b48045190a573c4d08c4f0f621ed41a590c50526501a642cb1b13ea29b456f8aa3159a2a2c35e839f05ae0d6ca2f81a71bee454c4c989950196206c40c86331eca143c29d8d570c2121b63fc84ad20aa175c9cb833b038a088c9d3886d190a4c068548a4f248e3cea436c33b095a4e5c0e285d920aa4e9c58d8adf16422a8c35e835b0f6e26444c48b9116b64c0443681f316254e9e1ff964290db2a8c1ad8adf038a2c6c35e87b713122d6c4c88b911316317c62e863f14da27d42bc82710ab616cc55c82d526020754185808b1b9a4e9c47c80a710d94c0655c81c516362b7c35e8aa30ff25e2c1eb929705a24c02bc5c1c516361fe479587550f2a529c980c1fb2b3d43d63c68f2aa0ab43d40e2833b20aa5a9c2569397260253f44d08c4f0f6a0d2cbc4c0452e070b440f8823cade32cdc55954fd8bae4e5c2ed953b0f9657640fb864d073a366cb685301838a12b49cb85d920aa0cec1388b1b15be4c045904de98a6a37a2980c63f0d7a2bf45668a3514da27d43d8898b1322264c60f8b911036322c40a87550eb61d6441987f3103e0f5c0d394fd0c660e8c29d8d50a1eb12b42ec9055038a249e49395cf1342313c3d887b5218a1af4b784927963627d45368afd15be2c845518acd0c7e1af4680846d131626444ca8b91103238ec34d875b124d415625685d7272e41542b790f5239307c4a7c50f5895a1fe42ec85d7272e0cec0e2822321ea0f5c1ff8b2d1fea1ed4854898b131207b460f8b5b2a524724923c1471cd25c0c2ea85210f420a1c148865ca1eb07143fc822306765accb218b2d1fea1ed4854898b183e07b492350558ff212b42ec85d7272e0cec0e2822321ea100420183ff26025e2485490550d095e26bce8271131626444c98c1f1722206cbc59791280e5e6c57c8adb161e57842369788af371f2c6b587c7076e2bd456b84c90e4a205471d85090eb640fabc8cb171ad62c32bc5cb1b15fa2b7c55c8b1308da0d54bc4cf0303f60b440f89665808a08da980c1c50ff2088c19d8ff521524ae27facb2d1fea1ed287ac1c50ff2088c19d96b32c8643d417592d507260954144828704b20114980564386460bc49f691a30ef61de40a2894ca1eb2cb4b2187b49feb3fd487a8c85965a1ed4642898aa1eb38144c48b5b13162cb458d89f514da2bf456f8b2115722a8c5898759246a11b416a90f51e05590e4c58c1f0fe61d547fa8a4f248d3fd64c88b911316307c6ac8d752cca2be456d95b5161d356658d8afd15be2c84a038e3a895b0cec0e285cd0b9e20447fa84ad0b3a02e40c69071061a4ffc04193ed07a2437489244ad8ff252f46ac833b0b9a44946b8852109ea48240e282230b9e55cc50584ad21ba1eb40418671027a1e841688066abdf5e245514e5ba37a396c5e055d595722a8c56683d920975e248258d00a993262c60f953aa97b07143fc82230676173c2e6813f1ab24494a7694cd193e07b632681ed0cfd501e35c86bd15ad3ec600a8fb096bf1ed41ec8b5ea697309403387d9052a19fa7fac33b0b9a02246b8808507a22cee3bd84010fe51f36166977a8677186419d85d70352) (ReplayFast.packedGroup 6 0x1b24324936ea497149c8cc524780c601fc0a4523583de4af22acc4010ab1432608a859f002e43228a3c403028a468a02ec1a706a6017288cd409253225341ab81a7166e315c02e51098c921eb285dcd83156d3e7e4af95029f034b543504ef385d6395272dc5c7272e57c471e4da79bee2a2a68ac26f1a29355e31c975b0ab92f96b48800f271d2986275862a91cf2b342ae8aa2910b2c8431c8b128f9b2ac4af58da68e7f018c2298b7084df194404041c58dae08d208ac26f0eda071439f96a71cb6045224dc8e70cfd045613781150eda0714b5387cd010e3fdc2ed93970bae3dc424d47cd8ff2221413787f7164a1db439f8acb038a5a9c53085db272e175c7b887cd09ba2f9438b8aa1047e49d41eb91468f9b1f34b144a61822a1cfc5304c89a95658a2613d2b32d4524fe56f8afd19122c4a442c11504de07143fc876d04461cfc4428c27127e192c399908b2bb21cf433f87152c8a4f7c3e74c27810e3fdc2ed93970bae3dc481d81a90f420a441478d9b00fd24fe442873f04de1db408a8a610bb64e5c7b8893f17cb40ec04484dd01061c5c7cf80dd0f9e2f9249fc73f0ff207141118d57184e26842648f810135221639f81c50ff2088c137876d1cb622147958ef3090624fc0c98be29de71db45a884dd0bb64e5c9bc8f710a46434a49fc26f022a1db479581c5127e3bca7fbc5cd0b9e136c09c8f712abd2216137876d038a1fe4111873f110a396e3258733211613fc33f871511cf1e8416787ce910b221439f88e7280e5b3a6abc73f038a1fe4111826f022a1fdc3b68a610bb64e5c7b8903b258a309e137876d022a24fc3f94a61aa8e0f4249fc2b72a8e1e742ed85d71ee25dea473c8850e7e071456c8a9d158e2c3435f87b1216a262a442c7f715fa239c442493b8e663fdc33f48e7838a1fe4111893b010e09bc08a876d11cd24ee13781150eda063c3f948e78baa591485d873920a922163fc826f0fee071458d8adf0d7a1ec44c9881b13222e444c58c5f0e7e2b3411188851626192c399908b09fe4fac78648858fee2b7c23686bd146a29b437687db2b6a321c0fd82af110a3c34284876712ee205403b48859546356c0ea82cf2cc91cfe0e287f9044609bc08a876d2d4610bc0328739093706a482a449983ee1cfa217c78309ba2eb4613433b8f4e0de208ac7f904de18643b681c50446045476a8b190932391c56587f7164a442430a861b0bde10bc5d0843b06765b4c4ba849b0c963a2224dd12508ba1c5c27d8d56885f088c58c849915ba2bec236842f1741126656e86bb16220b3c325873309fe1e82217c43b15962a8416b8b1915ba088c19d842f114624ec4d1849b093218c447388850c96396c20b89b8910b117427d93ea885f23ac530433b8e3a1ccca638b11170218dc3324115838a09bc3fc86150c32088c88c843b022a186c2f79247110a1ec44c8842f11d6004cb5f8079002a41c4a04808f11860cec95782e90fde0d22442d71b280d10be91a898b183e09bc2f786150c32186c3fc81c50fee446421d8115248e492c3b68223221210bc55e91bd0e3a5b4c442893ea46b1fe430a85ef1326206c7eb898b183e317413786190c3607143fb911908760454923924b0eda088c884842f246a46f49cd89d115822b1419d864b1d862a9a925c9f514da2b7c57e8f0d0d7a11b478b833b0f6203a455c89912a0a0ba42028b9116260d240fd8c86a48f045413781c515b2491c3d886bf259a2c32923c7f7038a2c6c13787f90c2a18643b682232212446421d842f158e186c04d81151316307c8de92358e3a5b4c040888581ba556a223cb1b158e50ec559442f8c36186430a85ef1b6a39aca7796bf0136502448488c30676253208ad119087609bc30c81c50ff2088c3fb86150c3617bc2178447022a221400a8cb1a16e34044c58c1f258922164428a931a02262c60f95c4910b1af43d8899111d6023c4ca88191326206c4c58c5f183e221414e90031962277450e8ac1152e44cc6ad835b05063d944148b430a7211ac24c4cb18e3a1af43d8899111d611b4530c499093714d49f5411593ea29b451a8adf15fa3c345668aa306761af42368f17053a34041ad839f05ae454c4c8898d014223ac24c849b0a72045470644478b6627a45148a6115b22bdc54e8b1b158e111c04d92351a021c744c589891326313c78a96d318be22d465e881b0102356c88a9003013e0a0c6a8885f19622da291aca9d16362214680442f8c36186430a85ef085d446613786190eda07143fc8223221218545d051098bb64e5c2eb85c51ee206a4869c717050e1e826abc2b30f4121b654e9345158d10be6da8e6b00265afc04d9409216e3c344e08909118600b435e846d1a020d6c1d9898b132226246278c5f172232f41838d2b0f4634f434d8283035e5e0a19dc6bd0f62262465e8991172223ac2368f17222a34ac24c9135015a03e43d1851122110a4e1f18b4684df09bc3fc82930fee2c9456e833b038a10bcb4296a715960e940228a8910da4e5c2b4856b04e2355c8699119232307dc3a48684a2332c7c5928b1916221f2c35d89a1128a28dc0ea9510a1a72adc16e83d906a6443c46488ad065607ec0f882d1046d355e0d38acb074a29a451889f11542547416b8359134a269c913881b1032032c31990e31eca14e429d911890db1fe40e28a890b9a))) (q (q (ReplayFast.packedGroup 6 0x4541c98299052209ba00dc03b042602dc3fc811504a6081c2ed93970bae006c64f81ed0d0a0a3cb688e4f0ef215043d04e4fa546251a00dc207272e09c42eb85db0076084c05b87f7022a12243fc894f27421fcc3b98779128e006c6abc59f1c9d006e9e589f114622c7c5508acb16222c9457d960115125474b338359034e266c463801b1662355c44853cba18a262c4c99123183e317c40d881f2a7627d45368a3516262b3457e8aa3163637dc1ae83db2d0e17e48678d96a18b43143da53a18076081c4a785d70bb6084c3fc87f7016e045412983d7080e251c891924b0f6a396c862d0c51f373e6c6d78a9aa4972a845658b251512547493790e2a247262c4ca8c1f1032207ca9d96609cb708449d0494f8fee1fe405b85b30d4638f472d8a2b2796366c0518155030204c45188a69163e2a845658b11164a2bec55b88610c7217e41f594dd0afa253a864d24b0ba912b6b0084ad15113e6e6d78d33150500ee05b803b0ff2045412990a9224658bc342403b842602dc3fc811504a61fdc10385db272e4e9c71e829700761de4bb48fb080771fe408a8253016e081c9cb93a7052e084c3fb8ef300750a5e3fb811521923e6a01dc369272e176c1298fb1285a15041688b9b0f4212bc7e48297051a14cc11a85c917be00ea9f4c269148d46465928afb1512549455b4f9b9cd2051c35085d49de7100c3f946a18a825582109c7f90fee02dc08a825301121dec10385db272e084cae39199024a38f43508e5b9b36396a71ec1150b3e4e026cdd79d1316262460f8b5b103e54eca2f4213816e2cea103d123016f1fe408a8253040e186430d8013016e1dec81182131b363e6c77991909b37114ca2c93032bba04f403382cd1b363eca109c7f9022a094c10386190c36004c05b82131f36005c71e919188ae18542f787f727953e6e9cb82cd022a115c3bd84052afe086435982c709420a343d042538d9e088a109c6190c36081c0098115016e114ca2c813d00ce0b34109845720461decaee8fb3051a1fbc163820f192102de1038115016e1b6c12982ef2cb203749cb938f298d094e08a8207016e1b6c30c861b0026094c2ed93970d43327c95c4253822a1b6c3bd82130aee036cab28c9f09c2150c9f440b78c32186c10380130ef6185408a80b705de596406e93970b8e15d405f938f059a3e6cabf86cf0432094c5ec40b78c32186c1038013016e4e5c16680171c7a1dec30a85ef0fee04543fc93cb2afe0bd420293010d9e08645ec9583058e15d44c096ec816f1864103861b0026084c05b425389521e8205bc7f90c2a081c30c861b00261fdc2bb80c1016602dc51595512afd084e3fb814726060be420083951f1e1382103c61b0c321fdc08a87f90d4210ec22b82071daa01e4786801519fe132401e86b917b2026a103c1150d42114c22b82070c36186430a85ef0fee1fe43bd80811f0246449cb82cd04a6084c9e551918c32186c08a845301023e04176945903ce5572350c2070c36186408a87f916de1a8403c8015007a27fc4ab8bd9044612f42a18067232252f2a63c1f70d0952f630c861b01361fdc78687f91daa1324a3fcdaf1407599c4c546a1840e2dbc08a86a129ca327c74546a1840e185450187f90bde1fdc3508ef327960ba498053cba796441e5658b2515f62adc54491072a754f2ebce898b183e37dc40f4ef388023bca350c2070aee030430a8a030ff21fdc3508a2b1b760202515d7471b065e749ea898b1326307c62a949b2a4628aca3f46a18182100417586a106860d2418982bb07251a863508943963e2c445928afb156e2a2402e966710a91a86bce93d5042b262c4c98c552afa526cb339522840f186c30c87f7022a1fe410a843b08ae081c76a8f0d19fe132435b86b92c32026a103c1150ff21dec04086a1272e0b34129821306d20b34374820703ca08d2109c40504260b1a350c21528b2049408a808108ae1fe43fb861514061a846dd89431cb72b2c59297792c4d36ee202821305e60d224a1d5d529925e72350d45921aa1dec08a861b0c321fdc350813f1f920f54166826f9f6615ca10ac61b0c3217bc3fb81150ff2085476a8f0d002a42dc4ab803d13fe09bc26486db097a14d494c873f9a663ff44c9426fa16e1c7c4a19298842b045410a86db29ca3c8c9b78619272e15dc86a8dba842b045439f82150ff2088c30a93970fee17bc72d826f15422b2c5929775151109be166877b04de10149668253010109be1b4979d2796262c0fd8c1f16e254ec1eb8fe2842b09bc10a4e5b8e7e100472d53cbaf3a262c4c48b5b183e54ec9e54b71846a260416342159a0a0854040473f8c3204545b8873f0aee05846dd5469880a4b36167946890db21b496686b92e8d366e14c82971b3541ce312808096ef2ddc53c4d1586d208e23e6c7cd1535294e30d86190ca600543c28998933f41cc3d844a58c361864327877d14a65e1c4cf84a51a29517ebca8acca71f01549c753ff9626323458d53df885e52ac00953cb95fa2a2c5518ab906ba53829a8c08709ba460a9a1c369046944663fc8145223258a299bd4b5266d4cce37193caa6031014a1752bd98be315489cc6a3165a4af4a3f91392a454b369668d8395962adc57d8d8315114b363d8899318aa2cb4a3f9345257b29d4547805d152d4996ab994f30811412e8258aa2a49f) (ReplayFast.packedGroup 6 0xc1c0ea803700f2045412996a3274e345205bc03b0ff20454129801b2d3e1db43fb80851b6a571c05b85db272e3dc41038325059a5b4c3d585c90f4202043f983d704c2096406e8111017d09862cf85950b2e1284b184259a4960444bce80bf1316264c06092bc816f00ec00d876d1b6a021408a969f0b9e52dc05b83d10ae6096409e9072816f006c6da80850076173ca5b811504c202dc2cf857284c300ec2e7812500361db4ae38db50fee1fe45658b25156e0f6425640b7822a02dc3fc87f70076173c00d876d2b8e094c10a8db508ae10ec04294b7024a5a7c2b9979d04b2262c4c4813d18ba2d6c04087cd2da61c749cd8446842b0214044944f0c9e5b3205bc01b1b6a02141e8803b8c3618642f787f900763b546fb92988077006c10a803b022a1fe400d82532d3e1db431280b70102037474485730962096409e85d30e0e4faa12ccf7100ce0b347d940b78c4a5d3201dc01b007602dc10ad3970b8a0c9201dc1150076115c21d87f90fee186c30c86150bde094c00d876d1daa42dc9ce80131e1a0054a04809b0992270435788c3005a24246808637133e328c4c58c4f0e521cac0ed975d11f1081e7b8959683d71e6c1598714816f1fbc3fb80b7079e045401d861b0c32185400d876d0ff2096404c821515962bec130820703d625d2130c1150ff22a24b4f876d1ee2019cb698fb329a202042b987ab018202cc98090ba842b186c08a801b007602643fb80b7079e09643f784570c2a1fe4129876d04c2081c25280810ca6438410a42618c2a045400d861b00761fdc05b83cf08ae10ecb4f876d1ee2019cb698fb304ae53440408573053618d43d5864f018202cc0ea93012e8e5d1435c8ca284b35a7c3cd82cd2da6019c0408099040d02de08a803b08ae10ec30d86190c2a17bc3fc825300361db437687f70b66391c6da8e6b27be5284498894d273a3c34a04809b118600b448493e10d5e18dc4e08355076626244c9899f22a634bc65e881b0e521cac889909d03b635444778b691b4611bc1b6403b8c3618643fc811504a6006c3b6803b016e176c9cb8a530b8a3dc4192871700f227fc3e781ed850e08da05bc03b0ff2186c30c80b71daa42dc9a29362816f1fbc01d8615022a006cb4f876d0ff202dc7b8806704ae5344327864b0aee4b34060886d1b0502de30d801b022a5a7c05b87ef03d908561b483cf218a262c4c98c5f18aa44e406081710b961c6c15d8b70840f04f486041ed8036186c30c876d0aee036c04081eb84c2526205bc79b059a5b4c0338f7f010100ee30d86190bde1fe408a825300361fdc7238db51cd64f7c4a689ff007a0d543da84bd132614d440d8d652531006e00d80b70ff20454129803b0bb64e5c2eb81eb08ae15bc8e481ed05d23b0c9c796c5040e1dcc90487790caa4ddca5692d0840f0454ae387f30f4253cc2a0894683db02dc00d803b272e175c08a81eb0ade47243fc87f708ae081a0f5c03b272e176c00d87f9022a094c0f58c9f298d07ae0f68115003600ec2eb93970bb602dc3fc8253042a07ac3b9877b0ef2251c3c982591aae121a12cc4b90ad607c4a8841eb8bae176c08a95c70fe6101c4a381eb1cb655fa0f5c5db0bae4e5c8c196d10d4207ac2b59510842b1fe43fb81ed016e081e71e8d9b220d07b608a801b0076175c9cb80b70ff2094c3fb82eb25aa4e9c8a38559052e38f410a81ed0ef2081a10ad0a9298d081e17592d50ab207b42a0820729f24e3c14787a0840f0304aa982d106961e8438e82072f3a250a103c98b1326307c62a87c72a4507b67c0894d2c523c34264895714062cda01dc01b016e04542e685cf0076115c6b88087011207b4a4182072ae6324420494d323d20ba476181c7063d081e2e781150b9a35c499e8029011231e493241ed8ff2006c08a80b70b9a00ec6b8933d0fee115c904845305d653b4a6693ed25aa07ac18f8319018207b201dc01b022a02dc2e785cd0ff2094c3fb965916de15dc88680c1005200ec3b9877b0ef244643ce8207287a193492396d4840f28ac1748ec30692073432a403b816e5e4c00d8115221a2dbcb2c80b70b9e17343fc825305d6051401d943d29aa442432694e5090e27fc9a096d4807702dc9f6801b05d615dc0608115221a2dbc2e687f904a61fdc01d84d700ce4b54aa981ed8696250c10a87b480774fb42e781450aee030408a910d0ff21fcc200939d25321324b149409255e026c6d78c5700b9006e08a801b08a6115c05b803b03da48243bd87790b9a17549bb85db2a7e393ca7996d1129e3e14104834883db00ec08a801b08a6115c3fc87f7016e094c24481ed0bb64e5c138894f2b8e1fcc1eb94f32496251c99e8e5b279507b600d803b0fee045422b87f9016e094c2e685cf1ae204940f6957307ae081c2568e5b0427448c8624207a0962c920f6c0b7003617346b8803b141655ca01dc1150036115c05b87f70ff200ec904877b0ef217342ea8e69272e05149d38fb08077045400d845708761fe43fb80b704a64fb401d93971de638f43f983d7080207b408a8097273a1944a96403b816e4fb408a801b08ae10ec3fc87f704a617342e78b831ae25dfc99e90d500760f5c0f6c1ed23222a820f6ce05165a5e744c589891326317460f8b5b18aa5c24a948d750d7255345198ca3153e526c181960280775334a76825905ee)) (q (ReplayFast.packedGroup 6 0x17bc08a8547096209664c58989183e088412c8ac91d562a7a12cc63f2b9e239a082c1050912185401d822300360a742f787f704b228c45348b1f15f62c645768b250c7e151c1308aa1097e2c446b589a1134a3b64660881b1f8643e4315881508e23cca130cb1915f629a44f88ccb13422694660903310360a5c87c42598fee041401d82230c2a096457b8af915fa353c54b84bf28fe2bd212cc01b0fee041424486150076088c3bd85ef090e111c25f826104b25e72130c2eb0ab2151c702829d131626244c98c5d17ee307c65e881b186243e481c913d1fae0984bc884710b962c3c88986b92cde46dcb5e45cb983e2fdcb338ecb1bce1f2c40a8a61076a40fa130c0e91c0a0a745908b1b1626444c35c8d9104c24c0455c42618d7211c407b80f91686341c414872304c115665758ae915de51fc57344bf888e186c30c94e51e4657647c09480890f185424384b18f6a0d2cade8b2c890f006c2f7803b0fee04542a3810509120a744c5898913262fdc65e881b21f240e489e8fd71bce18ac3168a610a1a14f40bb8b54852f0b6c16c88151a0d04564ec8a5114322baca518ae9152a2bbc1d9835b1a0234f44c58989132a313c393872518be32f440c8f15101a20bc6a88847112e0454439858305b60b640adc46f16d104563d38553061203540d38b30820b00ec00d86150fee045407a810515ee2b4ca9e86bd1ced04162d9801b0bde185401d81050fee045407a815b05f6151c14b87b50f62121c35e8adb157a2b7c31f90fe890f0bec58d8ac721fe0d5431a8ec315650a5e4c58989183e32f4ae28d2b0441056e4ec8a5115c62bac5748abf15a22bbc1d286bd1e2e11b43d8898b1312313c60f88b5197a44d478a87c92b261bcc39387a706fa452c89841158fee00ec30a829d0bde045414b89f114622bec58c8add164a3b3448e8cc1183e24e43e58815076a056a14bc7f70076185414e85ef052e2bdc4ee8a1d15a62bf435e87b11316264c60f881b0f9618b41da819f02b50a5e08a81050802006c3fb86150076088c2f78547052e121c3da834b25a612c4650808089630aec1598bf0890f151c4c5898913262fdc60f8cbd1036401487c94f11bce1f1c3158d8514c240343938e44852f0a5c3d8842fa80e2b64166c6bf16190a5e4c58989183e32f480294f11ad645b208ac40100361fdc30a803b0bde2bb44ec8a5115c62baca518ae915a22bbc35e8f1708da1ec4074898b13222624b338b9116b632f489a8ae70d36564c88a875904de045455541058c2a00ec00d810501ea1fdc4934105807618542f7801b080204143fb829715f62c6456e8b252c023d6214bc7f70c2a186421782cd052d10be54b848724ed0a5e30a877b052e1ed412c8b2c852f186414b84b100361fdc2f786150076100408282231316262465e842e89630b34a724487952e351457e442f8c2a17bc2a3811929e10a5e3fb861500760a742f7829715f621fc56e42978fee00ec30a877b1fea55fc12cc2f1041a4ed2082caed13b229445718aeb29462ba45688a950d7a3c5c2368d0101d226444c48b9116b632f489a869b1a5644543ac81fb04de041201dc03b0c9229aa01dc01b0c2a17bc01d87f7052e12241298d1701020bbc2238487085e2bd42a38258885f121c17d842f163e2bec5928acb0c7243fa217c77b085d12b64c58989183e32f487c953c885f02dc23181bd095a2be45608aad15fa0d5421744ada1f2247444d8c1f132654ec252c7b506aa2ae2243caed157e2bbc1d2832506960d549f88aaa888f1dec20081471942310c15992d50a861e8402a84f9260510be1d28f78879f2b74592977908965a2458f432595da2bac5738f7915dd00ee30c829704a6345c04082cd1a2e1dec167820f016e0c9411b81c506d212ac20292cd00761e82192c77b13021fbc16342cd8036051c17c87f7179a21ba14bc6150c321b44bc7428d8a8e22b46608875065643e431a8cf084df154c3d3835505264ec2130c1d91b9909663c48ad7158a083c05b86ad08c618d471782dd15621014a06411585e204543d64207905247f43154115a9ca5ccc1a4410592222aaa05bc6d724a100ee146826c8037081c9cb801b0eda176c7b8903b00760454b4f8105016e01fcaaf82ef01ba02fc0c987f2816f0964082811500361db43fc8253040e4e5c2ed8f7104c240ec05b87f72c523c344ff93631856268462787b506965c0a12cc105022a006c3b687f904a6081c9cb85db1ee2098481d80b72d3e1fdca5593df239227fc01e856f0ad612fa082c207272e006c3b685db1ee240ec05b803b0ff2045412987f704b209bc03f82cd052e167c0828596859b1fcc14cc3d724950a5e3f983d7080e3b247f1426f80361fe408a8253007602dc10382590fee1db49cb85db1ee2098481d8cb12c5109862a084dd21a5025e327809684b34e5c3b685db1ee240ec3fb842f184e52ac12e87ab00f227fc38b85c907320b44b068236840f006c01d876d1fee02dc5a89299002a1fe4b1487f706be1ed44c58c1f258a0454103801b00761db47fb80b71f1a2d4400a9071007a2f8c2e7969f2d46446406091c8840f006c5a880b700761db47fb90b70fee3c343fc96290b9e0494680898b116a081c9b18deb2951081e00d8b510ff202dc01d876d1fee58a43fb8f0d216e0d6c1d98f8d002a2704680898b18be) (q (ReplayFast.packedGroup 6 0x27d45908ab916260b741aa86b911f24a9c19680e917c6118c34b8a8b0eb203bc9d44b55959a2a9c8e6953a967727645288aef157e2bac55583a5166e0b741aa898b131259f469e88b516b61c94393837921120cb2569c01b0076081c49387f714860224bb98be314a7165c23e85b094871decae386a0929307c418f44bf859644aa103c03b003615e410384bf167603d23a6c1ef290118665928b1f0c7e151c5348a3113e22c44bbc8d6b232e268417082df1982219c2a888371a0e290a25fc20700361fdc01d85b3124e5a9c30c89490ef6571c47384bf0e9a21b669a979c8e9b1decae388e70af20a744e88a1114922a9c4368b370bf217f44c5883717ee379c21d874d1f9a2b223a6cb3713162fdc6f385470c7e21fc998913a897f151c2bc829d14da27d451a8acd15720b741aa83d90f6a262c4c4899517ee22d45ad8cbd1032367c77c832d0aa247dc0ff80f71a0e1d342fc8833105a12fc4328d51129f42c41ba468b83ea08c230cc2070076249c2bc801b0fee0a743ed85b3129e1decae3861b0dda1a2c47386191047208c35c8a2b958a250c55848238f62262c60f95070f62262c5fb8de7088a11342258d850a8e262465e913d0bfa17e4618899310362d6c4c88b91183e30ac8db8a49154e365c407883706aa031c47b836d9a1e0db482d461994da27d451a8acd16262ae42fc85fd0d72208c30c4a0392ee1d9a30dc61b0e7e27fe6d7899fa9821ed24a7c03b124e006c3fb894995de2afc3bd95c7128f2aac4a1c3a5129124c6a5b85ce924f00ec59d487f966e264c40d898b183e2fdc1aa815b275a17e42fe82e105be2d0c40187cb1d9611041da8d968e7f21fc39f49119b22362487788288f3b1ec44c58bf7186247c46a882850502373239fd791163515fe3bd87f286532ec40f9806684df2aac59b8989197a2d6c4c88b9113160d5452889d904de23e416f82e10aa2341c90f83290d3515462fe920c84df2aac1aa8a5113b215442bf826f08e2469c53e420780361fdc2bc808900764d34a128789080a0b04103873f0c365e745768acb163e2c445928ab72ef2151c31c91aa8e7f4d3416080890c9e08546828bd28c37262c4c48c1f2a762214971432595de2afc55583a506aa2cdc16e83251316193c4dc436d8bfa18dc2a3858101ee1a6c5a3844506d918661aa87b9132226245c88b5b22e24d8230ac1c703f10dd61d0842104e60dd225fc82d108e1ed44c58c5f17ee0144694906501a606bc6ad44ad874220a2103c649278500ee00d86190c3600ec103974300e50a5e36386492c81081e30d8619007600540098909118600b430a9409003657d42f78ed5052e026c3fb8f0d095a25349b191af040e43fa256c01b095a57d2258c2df14c23f42256c09b002a004c01e8037166e262c4c4899317ee32f440d8de71d9a18ac21d96bf0a6a088c25e420785ae4a6c680835b073e262c4c48993132a26346dc8bf718be32f440d8819061240e487c80c908e2383407d83db109a35dc1034487980242da14bc03b1daa006c30c861b2bea0054009803d00f2329c3fb8f0d17b21dccb5f9787273a1adc32484c9089633fa0adc54706aa37dc6a78b371a52262c4c48993189e2fdc60f8cbd10363c546f387cb213a18ac06984eb076a3f6208ac0311c1900ee01d8115003601cc32786d50f01045600d8615022a1fdc2f7803b1b6a03d42d9868b080a056c57e8d4f097d056e00d8615022a1fdc2f7803b1b6a03d4111873f0b661a2c2028323053a1e740ad82970f6a0d6c6e18a8b235e121a14bc01b0bde185414e803b1b6a045407a87f7044616cc34583230e7e10143ce815b131626244c98995095a307c65e881b103200d4238903901d236ec7eb8405052e30ac9fd80e906460a7455184b12e3a3d94706415b82b636bc6808ac52e362a420adcdf7149228444c58989132612b45fb8cbd103611c46c29039102a056a3cecb1b1a9e4fec54e473f8b66006c2f78615007636d407a868b080a2ba43ce86b915ce1ccc9fd93eb14fa2a5429a873e8f3b006c01d8db5157e361c577468b8dda1e7434586a1aa7a4734556468b853a21b4473874d006a11c423786a10f621ed4345835b090d1a864c5898913262fdc60f8b5b103630c47eb86a08e9b12b487c8dc3123a307c3a648e7844221fe8e68ab290db28445248ac7154e2cdc4c58993095a2fdc40d847108da379c40a862b101e2984807479d95c62bbc55f8aab074a563c1aa8b3705ba59f44c58989132a307c45a8b5b197a2064863837706f23edc0da908f208d1a869b085cb98562ae225fd3fb152d12c61a5942a852f027c040415ba13a383208ac03b0c9e29aa082c3551f6d00ee3fc86150bde006c01d810501ea04546fb8a7e822b00ec30a801b020a03d42f785b30fee045417d815b052e111c6e18487151618fc8d78ac8890f370c54590ff14f1111e6e18a84852f0bec4c58989132612b460f8cbd1036088481c8fd7052e2b2459091af21fd0a5e2388bf7186200d460f8547053a18fc47c82971bce1f2c5309113102a4bea14bc0ab053a2b341718d0701e22a2a0adc9d914a2286457594a315d22afc577815b04c31ed41af8a7c82b70e944c58989189e307c45a8cbd1e2a46f439387251aa2098447c858305ca0b8c0ad426190be1e9c2a98da30496568208ac01b0fee00ec30a810501ea) (ReplayFast.packedGroup 6 0x3f41984409833e35bc18b863284df14d43d04119828a100c1ca40c784a61fdc111803b04de031c2048ab91a9e2a3c258811913165e72258c01b255a10e6326843888131fdc129822304de031c2a385b306aa1ed44c5898917ee32f45e984091bce34a421d80c102b6351454f81f50d0a1d1ca7c415b86aa1ed44c9881b2d1a151c6948989197a15444c58bf71bce30c44ca8819183e1f2c7658d4f0f8e0ed4392815b1056014c41485f9108a23dc5a1920f07c21bbc6828635023110261aa87b5131232f45e98657007629b45908b1b08121e7435e8b5507ae18fc1aa87b513162fdc6188993103626245ad89911722151c6948de70ab208043ad869f06620cac237858101ee12c22acc3550f6a262c5fb8995103247dc4c48cbd0a8e15442388b43108615623cec3550f6a262465e8a6d17a6262c5fb803b16aa0f5c6c283550f6a262c5fb8995103247dc4c48cbd08e2151c2a88991172242bc5a188430c7e15663da898b17ee30c44c48cbd0a8e4eb493682df05aa341ca374409840e00ec00d8f0d275e051420182f70c9a0e6c1ca85cf038605bc5d840c78e7e031c55c8ab528fe2ac21c8cc211b5d031e39f8e050b660d543da898b132226245fb8c1f17222d6c65e8c3117a60e4406386bd0d722c3c52e87cb10fe3b2c3e383b50811031e1aa87b513162fdc61889951032264c40d8989197a2d6c4c88b91183e151c5e885511bce34a42ac8a65161e35147e191b708965484063836da3ee343a063c3550f6a262c5fb8de7088a307c8db85471f8629946948989197a15445ad89911722264c1f090ad21be20dc47880c706d9156660f8bf7227642bc6b587cb24da3b2c16f8a5d076a41921c8c3550f6a262465e8bd313162fdc6188995103226445c88c5d0e7e38142a3836b007629b45908b1308e2154435c8d91215e2d0c41989110f3a2a8c1c887790fe60f5c8fb8421206a09ec3918dcc87230bac103803b00363c349d781450806005c1ca83c12d9509be111801b00762ba45778aab166e262c60f855904de1af456883910a821de400d8d4f0f8e2a5438e919f0f42535432682d12c292d563bc87f28723081c01d801b100a57d4b5993af028a0e4417b91a3072a5c7cb9b85ce84df006c57494a304dd22a63e587c7102a0ed476f426f80362bac5558b3713222e44857826e8ab3006c2ac44098e4a20ac10083e10eb62dc2129c2070076094ca7387730fe65dac20442538fee094c57e8aad15f22cdc4c58d4f183e2a5c6b58d1515e9094e01d87730fe60f5c3fb8cf104a61adc45486491a2a2cb43da8d17131522a63b9803b0fe61adc1eb8b5519ea2ad44548a8699eb081c3b9803b0fe6100c35b939d19fe353c5478cf5010654b4b0a4cff840e00ec3f984030d6e4e74284854707ae0d5459b88a92cfa262c4c4899517ee307c5ad8cbd103230c4b4d8d6b0aa21f2c6c28d4f0f8e0ed4392880d207e211c06980f705c245ea5aac6b700761dcc3f983d719fd094e00d87f719e200ec3b987f307ae1ec45aa898b131226545fb8b5b103230c41298a6516422ad4af095c11b0a35148fb8a9f1a1e34545874d0f983e2fdc2a38fc3236e1114406882b108e343c1968b7f01ee034a129c7b1131633c401d87730fe60f5c12986c50c92345e08c8cfe9a2b19247484cff99fe2ae2129c7b113162fdc61889951032264c40d898916b6307c01d87730fe60f5c2d982531bce3b2c6b587cb1b0a20543e38d4f156243c452e83b50e4a0d542848053101a20ac81f88f7108e483c3778d050f4a191432391b322f534164ca88191316257c936870301a60a7c89546ef86aa1bbc15282e12dbe109a129c54716263a3c55c83d70ee6112c56f825319ff22a45454cf180761dcc3f983d700362aac59b898b1312307c5ad8cf10ee6006c324934703f64a5c7488a9499e3006c5758aef1ad62b9a666c1f522b2569a648c28904d1315e31f82dd06aa4eb25b8c69f065611bc687447188e22dc2377c6ef2759309e1ce89aa97e308449a34bd3806a00c493c8a1c979b0844a1449c790662da407b89c696e317e487c4b55806a00c46668a1c902f0934380402788961afc40b802703aa2b4e06092609487112c013492785aa4eb22bfcadd08962c42103c7f9007615fc20282070fee2c9401d857f080212a65658c2b134e20641b4d1b5156d08565748aab15ce1ae4a7d420786d21e1410389270fee00ecae386a11e5657ec10a88e713fe262c60f803b124e1fdc1b487852b8e081c3508f2b042a239c5218c2b13122d6c4c58c5d0f0a3cac10a96a7056e0b041eb95c701122ae458982dd0c6e1ae41aa832d01d22f8c2cb8483095e12a411b93eb03aa59fa521c9931036262c60f803b0f0a3cac10a96a7159a3b8c15b87a10a6a5d84319494795de251c55f42158c9e08543cb94b886d300ec3bd95c72f3a249c01d8ad32d4e1dec00d82070fee290c79582b70b66571c1eb8b3b053a239c5b8898b183e0b045aa898916b630acb53808915720b741aa832d01d22f8c2cb8483095e08ec11b81f506d12dc64c9881b13122d6c4c5895f183e27445088a49159a2b245538ecb0f8e18fc1aa926d0e3a1c9439387a1101a20bc6a8853510a2223c319862b033e069c41980fd0eb21454b34833096ab239c4ff801b16aa38142d98b3b11ce262c4c88989183e2e445ad953b14da))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x172c5e984710aa20b741ec8ef92d3647dc196820103fe2d0c07b8861129e41921b6c9d1142229245668aa726c62b1459b81730d72262c4c489931dca307c65e881b089a46dc2388d4506da0f845a188291046444a192c01b0fee07bc063803b289e1df432783d7064a1a8436886ad03f611d417d836d2f3a04164c58989183e2d6c08285ca86db151c4e88a1114922b345538ac5166e0d544c58989132a34a45fb8b5b10320db46f344758d462cb43da898b1312307c5ad92a70656523a21cca9521c629f2173c1d52cbd0a369e287b480fb513c3be864f080e01f2145c73b051619dcb9442059df207ec9e486b483df031c103803b03de0814644878309ba2eb4b5285d4840b0814b148403051a3bca0f7c0c7040e00ec3fb840903de0b9c3c184dd175a17540a3801888130c8c1ff9275265625320f7c0c7007607bc26e85d5028e33420f7c40908061fdc01d8207018e07bc95784031e1a006c4028b3713162fdc6f3843b06aa0f5c4ca881923ee26245ad85471a52004c00a8909005a230c1118d451a1e3f34a504409807639bc06342058f060812146c1450cde0a3403f870f19410a365bd8b9c840b13745a796750fa6097438b41efa89e1df4327840300fa1374b7f93cd12b1056e1a88926823320ac6a88807138e03dc8bd40c78fee081c01d801b018e07bc58c80f502b62adc9f682f10ef258a414681452e3204620adc01b03de031c576803b0fee2bec0ad891d163211c458f863f01ea252c49b8b2514d228c44f885b3040a2a84204865708ea268476c8de70876088c21c95d90cfa1a043a3874c8873006c21c939088eb18fc3e587c71d9622a41da8725215e08043ad88290d3e255423686c288132c7c31f8b250a8e28c44f88b110c3235ac3ad89a113463b6443389631bce23cc9078ba8851b0bac5928b1f0036081c01d9629275e0514201811907360e741e0823f038607443e589a30fe6258c3c887552a062ec4bbc420599960b5481989a083df00ec103801b0fee031c57d815b11562c9458f8aed2f2e0f5c0f782fb040a2b2c1d28c2b1342266c76c88b31b0a379c14684072c523b145e6857e851b2bec51889f1156e367c16e837906ee41040aa80a304963f72102c1ef00761fdcbcb83d70036031c57d8aed040e056c49b8815118e16cc1ff8403156e58a42848d15040a09661a98a88840b2c9458f854714d228c44f88b112ef235ac31c89a11346219c76c896311e620dc6f391f71f86483c41582430e0107be01d87f72f2e0f5c343801b018e2bec5768b25040e056c49b8815118e22ac58f854714d228c44f88aa1199626844cd8ed9114222ccb09908303de2b2c10284072c9258a4124824b048a1424832420585ae2adca5a855d1df20f6431c8647040907be00d80c715da1fdc5928aa11996268476c908315f6151cb0988a12c0200ec0ad8937102a231c4558a69146227c43b993ed0fe62adca5a83d705aa4a5c1468d7724e649c42fc906482b72c9400d8aed17ee307c6c28de719961f2c3e38c2b018210ec550839d0e3a5de456582eb063e07bc0fb961522124e44111867c818f1fdc0ad80c72a7a26846278dc314fd031e25c815b09625a9c20480c700361fdc103825910da1e7423a8daf1b86021c01d8a830036186c0fa9181270a569a23ac79d0a121ec42a3832313d228a41108ac70b02370c4d0899b123a24dc76c88151b0a379c06095f91c0a2c3443986bf088a0b94171800d1016238c428847501f6161a436c7b506961bbc3ce82e925a621b46e4834290db101c0098bfc8f3b1ed46e1835b14e91bbe2238daf0d4b370c54142598812151c25c815b09621fdc063898b04b2160660f953b17ee36142acc0c12bf112e63fb8559018e16cc3fb840909622bf40ad8acd097214245908b1b0c7e151c4c5899304b22fdc4af88f910360b9417185808c3724c4afc4581946a27d45368d851bce205406085812bf22c4a2c0c445001a200c47b8b43241e09243ad8b9e89731fdc25c85599b862a2a25cc03b040e1fdc00d80c7081212c457e815b1e1a101c3f987930f1a1d542a396a71316264412c8bf7172216ac352963b16422c6c31f8b131ab21ae45e584b88963056c06387f7040e00ec2588afd2a7a15644d08773189e1fcc3da8407069616049ce44b182b6031c25885590ee62fc4103877300761fcc203939d2a76268462787b506961606a7f87f3080e2f34676979926ed156635b87b11316307c362953a896310243fb815b018e081c01d87730da21fcc1eb84071e1a15643da898b116a12c43248ec525620494af744b1840e00ec3b987f3080e3c342ac84b1162515661af8a8a89631ed44c58bf7183e379c2258bcd2b8910263fb815b00362bbc55f8c2b1342094e627826082b7031c191801b0fee081c01d93ed07fe0bc43bc894d275e051408c839b2e3207241b08ec6818f006c3fb85b304a6088c06386a111ce10240ad8ab512862b220adc6a10962186c473840902b621b4553415b966e056c4c58813142112c655f958f167510265778acd1642315c55c40c784a6006c3fb8223040e1f6c2d980c713ba295450e8ae315fa2ab457c8af7166e0d5431f898b1312264c4ca8d4f183e49b45ad881b10322a5c3e58ecb0f8e0bac1ce83b50e3a1c9441580531aa2213c4998119281214243bc8409106618441f082011bee) (ReplayFast.packedGroup 6 0x12a62bf8aec890f0d54794447583ee19fa204d07100f2121a1e7c7852b8d01f6a27840500f90e4616e8d94871b1b2c8cf435183e62ec2192c7250e4e20aa109c013002a255a103c88b11e641da0a4c8f919be0caa082c69717ce53ea063c54706a24f844c5898918ba2fdc62f8cbd274a43bc7e184710aa22db200dc7f9003500ee44d85868037031c01d87f704260524082801b24ea1e0c26e8c2916a24d4409e91810bda486c9ae410584260414103803b2c52186408287f7164a0524254428b9fe2034a109c1050fee2c940a48acb018e081c01d828b26f63cac1eb821317c60c94b5386a118560e94a118339067e269c4ba8a89249620640d384250592079c11a43258516031c0a4821326f2135c04396ee8427031c01d814905164dec7958105163e006c57687f7164a081c23c852708fe2b742ea8b19271a46fc1098b108517041458f80c7040e00ecb14828b1e561d541c68ab702122f8c2cb832516325a9c87a83911622120c25191991f0a1a140a1969913ad0e4600d87f7020a2bb45928149159630ac4d2881b1346258c1d2817314d228c401d938d174a2ea412484c50b9a175454491810272069c033863309c6142c799438d820a1fdc592814915962a240f7d0631855052601d814927da1de401d820702921fdc20481ee8293041410387f702920e348458c88871b05243fb85cb03dd05263fb8105018e081c0a48c890f0613746148bad2d49052601d8207018e041400d8aed0fee07bc0a480870d6a005c9be41499622052423c8b1915ba1aec1e7414988fe03d4b144105818e00ec08287f7071a4dec79586c30292084c5f19617067a1eb2116c7490f41084e01d937b1e560e4439f96a7010e006c23c85270a46460c2e685d526ee53fc689813d193e1e84342822b043a0d120a4c38d0076031c082937b1e561b0c3fb83910e7e5a9c1eb801b010e081c816868117c64de4a11833909ae148423a84bd0292173c8c093850bda1d4c0b687a1045a0c841094149824a52dc8f4814923621e841168321218a262c60f88b52a7657ba340d37b1e560e4439f80870a4e1a0239fc08708fe5bbc26b93788d8700ec06381050d420e36082803b071a1de49f6438d820a0e34845838d0fee04142e5ca4f0d690e3608280c7071a1e0c26e8c29175a477a1c6c0c7071a2f8c08280870d861984085438d8d86006c3fb81050a12031c01d846308f214bc29385231e5617342ea83d7044604fc0a3838d07061ad42f684e30a0a1e8416481ad1c0a1eb40e38b2f28f21ed44c58991132a1cfc62e8c1f18be2e4440c94070b9659e434d84272d3647fc157819f106e2d0c5ed8203208627d45898aa310520b549d246c3818e1fdc082847f0f0e36a435ac2070076006c0418b83230209a4b0a97370cb91a869bd8a0b1e551a06abf91828c370bac18d4581a8aa2aaa082c0c7040e00ec1028581020a18662038e6e820b1604082864b0076081c06382050fee52ac73783d703262f8ca2696b92f3911d600d85b12d0904162c0876d00361fdc063803b040e08142c08e6f031e173c2ea84db0bda0544a55847503262f8c24193d52f3a239c2448463020a2b1430d86b90c310416063803b040e08142c087f71cde064c2cb94ab08ea2f8c24193d500365e740c785cf1316307c40f85d509b617b40b6899510320f5c25791812d4e1a04615810503ce5982082c995103204140d3868b83f647ec2134681831e064ca8483d726b61c54a8c871d237a598230dc99318aa537c4c58c1f103e206c5088a49158a2b3407196871e0646dc28e82af1b2d11d62c0803b040e031c10287f72956513c327807d07ae546423a81fb249118665628ac70c6e12e22c0c0c70076081c102858102122f8c8cc8143284e00f22e5d40709711606063803b040e08141458f2b064a1e4c0f796a70fee006c2c093791826165490480e90b624f54bce84bd1316264c01f8c1f18aa357c40f45818076031c103820505161fdc795832503de1e34b53875508c6160424197732332165c0a184a3007a07a4342458191ce381425c86b914562c4a25ccbe90f610db61918df2864b031c01d8207040a5e5c145c193031e43245f142058026598a0f7c0c7040e00ec734966301eb05148cc40c78036031c0f7832501ea1df41b680c703de00ec00d832501ea513c1eb877d0c9e2b2c57d820700fa2adc16e8205164a26e44558dfa840b193c03e944f2c521df4565801b15da0a2ca8c8aa1156e0b743278afb0a8e52d425c820485170a2c58844b9873e317c1848a69146212c2102c2dd11560812258cbf718be51442af432583de031c01d87f7064a49d41c8c4dd0f06006c9a88b510baa460409e8f7126b90db626e864f17564f345038a3f0d590c9601d8207018e0c943fb81ef1cde52b42038f0d26c6004c1d28cb11a9a0ba41a58bfc864b031c192864b00361fdc0f785b30d42251c1b696a711ce12e41c885b309620d2c596835525a6592a25ccacd15720d5425843918c962a9c59b898b17ee307c6f3843b0cfa1a0438e868a86db031c0f783250c96081c3be86c512750c9601d8207018e0c9403e87f703de39bca5684071e1a004c04d84c907225b1a192c5b30036081c06386ed03de1fdc19286a111ce251c1b684b106aa2ac41c885ca8963151c3da898b131226545fb8c1f116a2d6c65e88191862)) (q (ReplayFast.packedGroup 6 0x19645fb8ed9126e2684316862b0f8e13b40718c291d421fe43fd80190af61d3476c89a10f960a145fb89371fae243c4678beb2e76209466f95fd0a9216ec2668d6b0de228944f296710fc920963278e908cb330a475087f90ff600642bd874d0cb22094175973b1152030418d839d1c823222412d25d158119663668c291d421fe43fd80190af61d342d188250ace196406089ad183e1f2c1ce831b05d60bb4177953b007a3b72412c82505d65cec687844b150624ac5804d0f94f62b54495c1a724ae18b4060893725120c6a412c7bd089629ec8eb95c48f7b2a0c8eb95068cb3157c2a487e307ae1ef432c8a268f7b0f5c175973b1e3a32c23a6cb2915fa168c5458cd1034e18b449c89351db22fac2af8f970a922b34b9d8b088cb30ba478e45ad9eba24722bdcc290ff21fec00c857b0af216b41c28d0f14ed16b661487f90ff63a8400c857b0b5a15e42d482e90cb218b40d38a8d24ba29e4a06821119da3f141fe93a320e119661748c290d9a1fe449b8c1f0cb22c546b58b230c9e5d0232cc93517d60ba463f861b87ae3c722d6c57915162ae40d3862d1272330402b80e918f115ee2bc83230f7a15ec6cb8a8a8af715ec546964f15e115ee1918de30b5a20946678ed914fa26b46f385470cb2449a00cc57b132e011436692f52e063a842d087fb0ff2186c2f78fb9291216cc9cb874d15fe2ab484b83531da20064560474d8bde17ec55d8a8d0e9a365230dc57b1d4216843fd87f91b52304c4958abb151a069c3168939126e215c4568c1f00ba367c3e580c1159e0e7430d4c139b6a2a2a495c6cd0ff23a842d0857b1b52265c02292f52e0630a4609862d1b3626b460f87cb073a30ac0d38a7905d60c6c06e892a9b37289c63f8dc919624e5c1f28d9a9b93387c6e44c1398521b3449b8935183e2fac513949318fe0bac6b587cb29960e746098edc9b532bfc5568e2b191115ee4cb80451d42168436687fb0ff230a4174940d2e82084467683d70c9e08ec07480290f2a1acc231933521923ee46d48df31ce2322457c8937183e15ea6f9ca8d19e237ae0d3912e8f0f2c2c2a7878698e731cc70f4de3927226bc3168ccf1b93069c53b457b8af62bd26dacd97157136a657e939f179e16226d1cced0b9e174c2c785291261364e4d789b5115a20649538d93084d366e17587ad28825964892930280332e0c00c474d8e9a2c2ca6685769b2f2ca4a4485ac9b2b498c5674d878bf616b62d68cce9b072fac70f45ad935e22b466085ac9aeb0bb4a3d45ad9e9e16b26afcaf11342269476c881b0abe18cc25e85351c4935665458ab916522c240d38d578bea35366ed8e1e9a6b1b3476e864f0c4a3a2401e4d1794fa2bc4a3a8ed1157d34565738d6b15d5343e0d3862d126a2fac6878aff1a2733245564d0f834e18b449a8beb126e307c49c8ed90f7a397c50689cd148a2aac55d8ab918763f0c8db967118fd33162fd8cc49a0b417c00d887e99434b7c55c4b6595562b8c5788b6515ca274c5e787e090ff328443f8ae299ff4174a61957099eb3eb455c43319f6e543c1984cf19bc62ca266fcb0116121c7c5824cd195be112c5894cb187ca2aba614cc2905da19247404ca190fe3c92644ce1d14fd315ea618fb698531924366966d05de3a0214bd4490eea0a5a595cb2b024530862b6950c98270d9ca46831b01ba00f25bdc2d516f5301e8d18fa507292f9e66483e52e7226ba5b8ce990bde2ee40748b712b9d2f8e2fa8aae96e326845b889a697a72ca45458ab915462b345ce90e481c316840708573179b15d4280845c81c316845e685ef177202cca1680e100c611725e6c5a10f860d2c3fd8bd317ce22745f58be316522a2c55c8aa3034e0f945e6842297c72f9c45089a1114a206c5f18be99c3a2a325f1cccb17c52f9e3fd85a10f860d2c0608bd317962f8c022857917ce0ecc5458ab9034e0b541f2830b084e0754164823703f647cc45689af17992f9e4898309061e0b54b2982db03ba28345548a77034e3e4c59883e907ce2244425883302024264865811c97c729d49848a8e97a7030446488c511422fac5e58bd319922a3a5e9c8c7183e2f4c16a948a97a7030446488a1179623145f58309179b0ecc71c4bcb954a2aec8d68b28973b23145f588c9115a289c80b938694bb29749b94b71915a20645b84b7b873e40f46b14975a77625d41ca4b718d464e1c5aaca8f14ee43945534b5185ee39ca5a7d55300cd2cee1ac900693af16844eb4a5d810e065424193d8945715d4a1680b313af45ac5dc49c7962a3b645788a8d019e3aea4dcc7451d1525d617c978492d3075418749598ab64694685446b88ce11ac5a24957a3ba19143964955a31e0b64396894f8c8e23e24a3c3b3244d250e32786d52e8124eeb5b8562926758dc2704931832a188a493cafd19e62c22488c6b91b5e2f9c64346238c46006c31448e78c3a1652454c56110ff15242a38af290db079c104823886bb0d7416d8ef690471524585481f903e3a84039481f86ce0d9455d8aa505aa2a345788c072dc115463d382e105be161c2a88d06900b215c08e47878af23ee472f474d9616039406e94c512d11cfe3c687d88d872a94b458a8d115a23247c946b580362b0a350c5ad0d0322b49124619954e389c54745cb8a9e42fa0bcc17902ee0cb22bfcf831e6912f657896c91629) (ReplayFast.packedGroup 6 0x2ebc10981d52dae027421d91d49b532234a5292ae97fb1b3476e488d8ff20d9400a801317fa0bc44464da38ff2189a6cfc01500261ed459b8d9786b6318e204897c97a707cc78546af802a004c35749d580c209749bf45459e765022263c4c71ab201cc07292c32dc9131e46e84c718262a2c0d38ab906a62ca41f28a6d13ea2a8c5e982d506d61b643e18d9716361514456972b101207fc10080e9177217bc6cf8b21299e275481b863f182a0ebc1d889b512be206421382cb1122224c4438c631051367e36c975713ad151658d8aa315162ae41f288c9135e3e4c70f89bb073a2c245908db51b51131e2638b1b1b2e3a82263cb130c6e1a1c55c8aa305aa0d3459483e51516304c0d38bd306d6367c0fd81ff0402131c6e48b2113aa19844dd8c15073a50b44da8c5d0a8a38c440c8da312f6120c21382f7094e0b243d681c7046d131e16a834d16520f945368a3513ea2c243a68e1f182a23e45f38bb711a602b480980ef075e0ec44318837105604bc26385be9b9327ac58986370d0e2ae455182d5069a0f946da8da9073a3e3c9ca84231192251445088ad0612202406080e90aea51842cc89d71c62129c0338291046d36d62068617265536a62a28da313d63c34131865d1f39368e296847921d9367e55c8aa3069a304c5e98a8b16520f94b9588ad119226bc7c98e1f13760e745848b2113d625ec32e96b504c6103420845458b2a166430b8613061a41c42a2886e9b3715d42808ee09b2f1b341a58ab906ce2a8c6ca87f916522f4c6cb978101c1365e5ea8e0f01d217bc5f34bd395722a8c16a8bd29b2b1fe4609cc1315f9364e9538acd05ba2ae26afcc8f199534d62c981952c81345e06685609a2b4adc3ef4d0f8daa0ba463c941d2e810cde1b38e22866b0cdc19a88b518be0f5c6ad839f05ae07541bb8309047e0304a86865103a530e610886cb0c9258b45f893532cda0bcc78c8fa71871255e280831f2a2615bc2f3495595820cc44568f8a8e5b13343ac86fc8603296400d8a708013307c5fb85490f961f1c2af828502ba13bc6a8880d00a6211c46d896d0e5a0024069830112aa255c47c4009801202948f684508e5b2fdc2a4855f09de234c225843d0e5a255406980a5014623e437a946c92ab2fdc2af84ef210625545b445158012028ca36915d0a2a134a635c5fb0be22aec00d8aae92573b842ba84590bd522ee7fe89b28fcb33c400d8cde8cb301842f5461babfa18b22bdc5cb150512b61b3801884f717d492e401998521b3475087f90ff600642bd865904f63ee43a685a3008a343c25685f51502345456144ad96162a345678549034e357c615427b8d9a30a475087f90ff6006432c87e50b4601146878d3504f633c45918b1516522a3457084bd159e46f431c89a1134e251476c88190cd63aec88781d501824cec55d427b8fca34d436687f90ff6006461486591d4215ec2d180451a1e17bc30085ff0c362c4c5458adf19a222145909545159a069c13d8c6b095a24ac5669545146a29b475d855f1d0a22ec3d389ad168622d44aec24906ed24ae487891917d620645a6842512562ae2256ce79159a2b7c51a8a6d073a12b45a18249063603042b3890f12ba2e7c26285d498d71b343fd8659034e2b34aa282d305d22ae45a683531b2512b656683a107462a2c0d389f514da20a429d88bb18d509ee54581a7159a551456f8a3513ea29b42ff86010ebe37bc5a18891117631ac2b3853b122a24645c0881904f6109413fc3a3095909ee165827f04f619aa45dc8611516069c5669545146a27d453685b301820314066813111765bf416982dd1cf20c6c18e8ab9052a4e146d148bb91e21e9c2a5906904960dfc45d881b0c6614ec41484d107424aaa30dcc290ff6006436686590fca34d4a9d899b17d6268476c87f91d4215ec2d180451a1e345c53c8abd158a069c75d80c11b2a33843f082e90c3536563aa87dd1b2a0e7418d87ab05da0bbca224d958f96269c40c842508460b241a98d19154d345e3fd86590d9a30a475087f9003215ec2ff86010fca168c0228d0f0b6630ac1ef83a51342266c4d28ed917d622cc40d968d1a2a28145418a7b0896157c2b38e850f4e15341bc902506ed345661487fb00321b3461589a71032269440d899b17d6268476c8945074a0f7c3fc86591d42168c0228d0f034e443c31984250a6a0b2468c8ab1155208f422581d50abe3a143d18755235219aa687caf115de2afc68b8a7d18560f7c1d281a7134e2064212892b84224cba3f2c7f9003215ec3f295ff15e11f963fd87f90af6522432c892b0bf62b3c6158c1f134222ac76c87e492573a8400c85a90ff61fe42bd94890d9a19642f78aff158229fc7688353155a0ba4ba0821119da193c9d197728fcb1fe43fd80190af619642f785fb1b0a2a3456780c11b3e2aec174933b1cf20c6c14a93850b9d19662bd80190ff61fe47508c2905d65cec7dc85790b46209432c874d0f8e26844a28ed90fca17d468584bd222d1f965728ad516022c1475d844b0c72030433581d506391d3659485f51611196667885f519bd15ee61487fb003215ec5778a7d034e18b449b8c1f185634544128abe8af730a475087f90ff600642bd874d0cb22bfc2d18a8d097a069c3168939126e3b6460f855f18561524567973b161519666148ea10ff21fec00c857b0e9a))) (q (q (ReplayFast.packedGroup 6 0x71610886d10d664e8c00982cf0f3e0714255949f0f41309e82c82110da20d8463c940d00320f5c73e8b2727ee02cc5468c2706352f063288fea902b1b9c1ac855b14e228e44fc87fb27ae0d945948ae1008a1f0c68583b3034e2f0458a8e81163a11b475188c9127226847c98429245620548db82a3106622445984ea38d76440a740c3f71a322c8c1648d9924de10a25e0c1a70ff62ca41d9855b0dce0d943e18d0b0b424f5c0228ae106b22f048bc823d04722c74164879b05a208242148ef10cfe23242b484590c963304033807f23ea2c2c09e94589783069c59483b303e61f2c4d089a51142206c3168fb9272e07545e0830f159e03046e08e798cea15da73bc5a52ead39ce58a8e6b93d631c417cc2f900fd1dc609081230142035a3b7c76f0ee2004a141c0870505110e40184431051396e37493429c9f0bac1cc4e479342266c4568beb0fd25a2a722c2dd05aa2b341e08aa29c831c5429587189c7b1efc2cb4e399f8e3322718c3fb248938ae49c89371db2307c92b931f0f95389e71180449c4b0e641c9818f0821383640a862b025e23d628588f49bf7152471f4df3880610040094de38bb601ca06dc0db00fd32e616a8cb897072e0c03f4bdf84ca2f7a1f8c76307e21f826e4d1490f8d36d6320900883db115c99941e583ca07b4abc4b8b964a574459347058b3234d42ca44f98c9e13e49aa870494a717d4570408394a61672040c54f171501fe03f80830102004a5afcb2715122c1c55b8acb15f618142a7958493ab262c4c48c1f17d61f1c9cf8afc8e0b1c14355403d8da21dac32787fd0e6a1c5466186ab041600f44ea8065296628fa4eac6d10ffa1cd4327876b0e2a1c4c66186ab041629acb1b80131b6a07ec1fb8abb164e0d5403389d5159e0b745af4db5807a018c030813726aa28fc2ef8ea30b9e0be47b94981930208da6d1c7770eea004a6cfc6051611365e23e9577288515f65478a910d4615f44394d8188f63552661c64f22dd32d63278fa08f7b2c4c7ea87bc98c7187430f847d016e004a61ccc031435308e3b990748afb2fac5ad8a1b0afa3fba605c74519392e8e9148bcf13a52e2e3028cc32451296e28089c182de17aa4bdc3612dba3c2c45f494d900641a42158562924b10142038e5b0025248e467899a92132fc461c821109762e8c0c98f850689230e35f87b08fff1e8c60f88d30f8e1bd42dd46af8c3e18740094693806200cc7738a0c8a8b1f7c15887e289930d9455a4409880e004a141c0890821084e65a8560840b0d8c18d409b950a2c7457b8ae912fe2aca03cc5710ae6140c2f4403785d60f0c9e092dc805b2fac4679218802b29842af401381360a5cb14802d0f6a265440c8015002608142a294172532069ca0c9240805b00b426482972c52367c36e8995103200b426490b703ea026c00a8013040a00dc03c823705920a0a0efc6cb1715026e14b9629002a004c1aa8d96805b0a5cb148015002610247868d4f005a0d54631402d88123c3414b96291b3e262c60f87c7040a0a5cb1484091e1a367c2a294170036296cb3e8013002a353c4ca881913122d6c4c88b91131600f448488c3005a01e4394896f0e3e20ac6a888290426224c65386af013618dc34983a5124625340ef82df2825077e31b891f10f6234c0ef9013194623e41708b69085610b434d86970b76080428e87668d2710841659271054a1a62141c427034e4a62102c2972c520a0ca0482052532190e2f78df6881315143fb941685070f5c2a2941700360054009828312f6190c34984092ea91a4e85b8013184630d439a814b02ca22fa321c545282e005400987ff124625341f083e30a8a505c00a801313820a5cb14835b0036296c2a78643013624949d546438a8a505c4a680150026270414b962906b6006c52d854f1212230c01687b51316262447c8b5b197a190432186031686200c07b86928fff1514a0b80150026270414b9629050625ec1eb907100f253a41cf83491ea251aa141c545282e006c52d854f07ae0a5cb148015002600b483880791b3e262c60f8c5f1816248cbaa83a5237a0d1c6008409069656644e09299050623e48bb89250ffe026a605c2972c52367c4c58c1f0a8a505c00d83d7129a0f841f18c0b1996308e00a8013216e419c453814b00c20f047a34c0b852e58a42a294171b3e262465e898b11a6307c00d8a5b0a9e0054009803d1212230c0168079194e026c3018833199642dc605839d076a0edc6218d51024a170427487c698170a5cb148c231b3d25f62a786050b76160c21884d28a8b0a5cb148d9f13122fac3ed85452b520054009907100f233243f1897d258e36022a2c015002617bc2fd8544978718fc90249258c6a0054009803d00f2329c35882130d9618e44924b8b8c921ac2446c9d30c0a3fea2cdc5ef14350a5e00a8013111a535c14b96bf002a004c01e90711786168c0398da30b3525fe079925520d90a5e0098015052e535c446d40925321fe4a0b888d1b0e4aba350c2d50d4124362f88e5e852f1b9c00a801312fe0a5c492844b111a4abc01e80790ff61fe478694171b52243403980e50d6612b44918c0b171536a62a48e131c3d0a5e00a80130912223401e8037052e1b646d49705216d36a600a8013238a0054009897f007a0a5c0398a5b0a922234957809b0db20ecc6d486350c7e) (ReplayFast.packedGroup 6 0x2b6c7748af88c33168446e4531895a039405c85a5008a168430c87bf0a611ac66d186b28a631b54298465d8daa0d947a74619817203940fd82110b421fec00d857d0c320b1c552461980361fec2d08c131e4615f42d087fb0036186445588ad183e26bc1d983310f923324b07871f290d186616a8ee723e625622becab919ea29dc5478143034e428c5a54531847608e45e08eda89830f9455242c794ea361c54b41cb954a2ca41d986c2828731ac55640b98286072c3bb87750171072e0a1875501ca1b54750836506964b0c3fd801b098e368c0e587cd1fd6006c0fd8b3d0bde0b1c1134331954a33c45a542c793362fac3ef8a8d15fe346c55d42278f8e1f2cafb8cf11c9630f20e5c1430daa3a843c981cb044e1aa426041cb8daa03940a185310f2a368c96186b1058e1eb47a3807f285a129c0e542c782861fec00d8ea11b460d942638755258617bc0cb8191058e5314b9842c799fe391cae7414381ca3a841b2834b25861b542be8143058e02e441e86ad0d5607ec105822500fe006c3fd84c7169212843d0871d23623f247b6865d19fe0cc48de861912aa2b3a198ccff1342269c456881906625a2a5a4c07f25d615d24c0c40b03310b1e23d86b3044e150426040b99ca6004c7a680b8828715f407286d51d420d941a592c30ff6006c044820f016e4fd499187ab1ca6131c50982cf1cd2102c0a182c7094e26022bec6d501ca1f342be80892f191f36750836525861b5400d80e08afb039436a8ea106ca0d2c3fd92c30036131c2be87ab1ca602e42088143224a11742eb93032bb9050e2ba80c121aa301cae786a31342266c4d388a1115a2fac40c8bcb0f9a11848aa871f2ecd02e672986510f561fec00d8ea106ca131c96181431e8e17bc0cb88a71d322b3c05c8afe8afb0d2c35686ab041608942be8087090115f600d801328c65c9403f8f132d661c7494a86a30aea0304ae7976713362a94755857d152d2cf60438f47167920f62988c7a81cb01cc41e8b5501ca2d249fa86171b45039600d80e500e63cec41e8f5119fe1fec0228c1505923d641a596e52a76269c40c974e982b01145aa8f3b00e620f47a886d504760d2c00d80e519fe1a8c3fd8efd2dca54ec7628c1f0f7e30525aac01b01ca01cc79d883d1ea233fc35187fb16a93d6600d80e500e63cec41e8f5119fe1a8c36a87fb1eb208e45aac1fb1dfa5b94a9d89a1134e22b440c8b55252645527acc2d100e63cec0fc821d0ca21e549914f518daa0d947119765008a3d3e8bc8d191db70a3c0fc483d8ff63cec7a7801b01ca5c04b72953b1342266c5f584610c721c7c41e8edb1ea23ac454b4f5197d63b6498685fb245920f653e8a7914ea20f453f4f4f8036039477e4f4d8c2e3d1e04392a29a832d2c1d996231a813cee25680729e670d947504e538ca201fa1e6c16b052a0c541e64ded8c62394c6f64f2b873221bc1344f29951a21746478d389e4b3ac454048c18db22302791d3652c462a3a3c2ca8b15722a8c577962b15991e0e3c187850025230632688c09c4f519c1b38e269e1b13349dc4ef990ae0482754c46d1d5234aa77bc5f515c93bce42a81209dbf2ab42a78aae9dab0f7c5614ed1a4522a5a05fc0bf00fd3b163518f4d154d3aae83d8a9a82072b3c16b8aa48073040c01c482390462bc2382d15f16010cc61988b548a63168c369847d169214c43824e818db63c8a73ad30525222f12738c6051f2d22ee45d8f969c132a5c7df85fb00362a92613d2bf0b79255e3248e7485df0bb4177807e9147255c3ec4899807e048a3a8c01b0bcd036606c807e88eb1d4423a47f1894251ca314c5310c45147e2fd80e91ce112be32587331fe50cd62f88e0884d74eec86841d3a9ee21bc0e782f88173530c2568aa5073e15e436140b38a5a0654009403b8da22c541fb8211164618e482c8c27154a07141a5836503a60d24074826b27ee041c08180b915fe5044359846301662b3c16b803b0a9e2c2c864852d0c5102ce10886d120b2074c1a483f7184e07141a5836504d64fdc08194110d66118c593810715fe02e4059865101d2229c8d182cf269e07e411b84af094e15d4682921e84d741641a480e9164e1ac435684631b4604240c6819515fe487c2a78ec4807700ec44c41d3a0b2309c0e28365164e0d2c58a8aa507ee2c8c31c82110da20f5c19c8e810d621ab4b168a6b2d9a1d5478887f1031e2b3c16b839f066a3aac28f8d5b061210d40ea80c115e2543405f81d304d6079402284af094e50b228fc463164618e45388a3913f2228c44e896311660de41bb824b048a092428f8ec5a1922c2a28fcfff0aaa16dc2dc851f1fb613b437e4eab873e0b5c1eb887510e622dc44e83771ab60c2411f81d50182074ca86433586960cd2740c3d720b2309c0e28365164e2a341a58b15154a0fdc59186390422194474093a31d56004c1fd950b159d3aaea8683fd031e065c0608acf23320b5c1cf8b0b061222742ae854f0a922bfc7078af09d03416461381c506ca2c9c1a58b15154a2b8435f87b713163a041fe8335159d3a0658a8c2720b207145468365164e2b841a586bf0f6e265440c80450ca20f5c10886d11b461acc740933f046d3a0636881f9293e08ac0328f130f4211fc0d441c584221b4478e8ced032639f4a0893f70ca21acc08381c527e601145cd81f90471)) (q (ReplayFast.packedGroup 6 0x3aae73b8a79154e361c567801b121a2b0a73bce7712360d949eb87f901ba16845608acf0bf62b1c55e846d1cee336c6388ac899b73cd44d78cc11c2a162466d8c529d5357e4969807e9cef1fe473b4e5d8be239748fa4e779d5239dc5678aa71582361c53c4ea99cee2b043fd8acd158e2b3c0718ac50c6e27445248a111cea169453c8abd008a17ec35d846d1dd23b4c3b18ea9198238542c48c8701d207ec5e28a910dce0d947514ea9934246dc2fd89af262e44c273bc0e31cee3a262d08e749cef1fec5668acf01c62dc62d088dd1e462dc273ac6e71c65038e55f8073158615243fc8acf14f217d40d38e3f0c5a2a4449c8ed901c539a63fc8cfe84eb076c13a918e9cc70844481c0dd0691236e2ff85f30d6b1ad456748d78a3a0a94419451585de0c7a071c5490abe10ec2568ac701c62af42258ac52dae2b2453c81a70c5a24d45f58f351cc5038e2a487fb159a12244e88a49095a2b1c071890f17ee3b64467893713423c542dd862b0f961f1c274850b050a1f02071c7fb0a92157c37284890a2a038c4cd89a5119e206c2dd862b14c210b4285845188a2235c29e40e3958a2b342a4855f0876495c24489d1149228443e587c7050a057438e84ef00a619f446d864d08a2027c00580e321ee198228ac7fb159a15242af92570ab612244e88a491f8611144818d6b1d9646dc6a8885f11de14544698937135a54843fc8609159d14562a485bd0b761454097807509a5240e55f85491342266c4d28ed9119e206c92b855f0896113473485bd0b76028c0aa84d50c5604bc285853d12062192734c5f51cc71fe45674b978d7e230c5cb8a1e9cc3030405f4e53acf655b45b64e4b8bde164c8e587de9c8f18044e54e3182ba159a004cbf70012495a708c01b0ff9381e16d80c9061509d63d187a704e9110e83786670cca076c2214e018ca2560a4aec59f26ad0fae16e8807100620dc1f5895c996b00e409b80be98d718dc7544b2b96561582330c01f0cc131068188c40973b0c8c5ce4b3b85ae2cea628c2d518a1315e2bc8c6a96f70374ab347879b0e1e1a1a6c34d16f5207e1918c568e5b18fc39642b98036207a04bc77d012d07ae15c81ea93870504b9842f58ed632d211ac2f11c61052e3be8e1081bb0bcc0a5407f81ba01fa09dc13b00fd04de09b807e8283050403f4107820e01fa0a3c14700fd02ee05d807e816b02d403f414b85ea01fa04fc09f00fd005e00b814a8217005c085410d802e043203dc2e9046a187c30e807b138508d617482351c02270e1a189c32c123b0a700c40700f508d6174823508f238040fa8efe846b08d408394d51d8508d62cb87f90b6107a60f48233046a1b8c02243cf8112021431183ce9b5b2c242f88afc921b153c4864d418dc239da68dd72d165133662608a8e98f7069c545410fa5fa043a635d0c32b2a161469580f314f5305650593fc97833a2403f4b7f938605ec03f413d827a01fa5b1c54719b21ed25aac54718752d262b7918d272d2cf62a3885a85f30bdc17c49698fb21a141ce8968806f05b478585d901ba0a2401b49598a9e48523e6c89516611a0634092968cc316f42dd8155085a2d8a2a8c3b305aa325a264d3970ae215cca2c84530bd1123ebac95b48663006c5708b23163a18fc039855b0ff62ca40229467162a1aec46e8d0b0662322cb33894a86630114a33801b03962c72149c5a51cc5072e343801b2c72381403987fb091e16842d296772b9a1aec0c18b2316522a340e5836705262aec1748eb912961f346d6429380362c8c3fd8b290b660c0434396391c0a01cc1498d6a83971a1c039801b0ff6123c2d285a12cee58e4ae686bb03062a3459489f90b660c042369673066220541ac83b313422aec0e588a1115a33041f191772e25123e3fd801b0d0e58e42d98cbb06960d9c1b284c72ce6123c1808b23147233c41988a8d15761d6c3ac89a7034e0b541d988191a823e4c21481dd093b0f8c78f82ca891f1a1cb39834b0eae57f4a6594192b22231a149c35301e62c8c3ac875b13f21a1c4d088ad19825d442a895cd10ea2dfc19784650aa60a4a246c01b0a6258e43fd94cf0e3e1d5c37380e5091a2bdc2d086190f863b3c1a5836516962acc79f8c1f2d81123629887fb299e006cb1c875701ca2564ae684c90a6217ec38f92a1158e15e47028a851b0e069c559866106ca0bc4246849d153a4f4473a448d8e3e123c2468631127224dc4a28c1f0cd636645a581d5073a0c6454e4959a7ae2acc6c38a84899314c43ab801b0ff617eca6796390e3e4a84563875f0eba13244ac8ecf2dc60ecc5a58f412bc626941f484490916206c63681a50c6125662fd836705d62a1475c8955834e24dc31644c98bf61c7c9508ac7093a2a741b382eb150a3ae46c3891d135a2acc2c4928b18fd12769508ac707662d2c7a089a107ae3cfc660836505e239820c1c01b0a6257343fd9639299e38143ab87610ec6060c767849d150d060e00d85312b9a11b43b187610eae1fecb1c94cf1c0a2a1c2648d87236e2ad40c1869b0f9b07ec73a8e071d11060e2fd8b911c2a26c478a8182893b11b42fd84c91ed60ee40c189af128a33046d2858901e2437a0c1c9ed14ca28b42fd8c7f093a25146608da50b12060c86f44c98bf626844cd8cc11c2a2fac2c48faf0d3631fc0748ab5099207ecb7a4793962e) (q (ReplayFast.packedGroup 6 0x329464d8934919b1f143e08cf10f265de4113855b00e6337c2a48e051ef218146c681a712fe3acc3168cf5126e0d8c89347c18f8a1e4c6b046078a9e181c07885848f273d443e2879319e2006c66f8df70bee1f143c98cf10036337c466818319d2101c1af81a71bee1ed42f98993132a3cb440d881900d618cc6ff87c0919b0edc3e589a1189e3e9a3c9ce331f4e26245f58de51316307c2038bdd26221e4a38fc3b7137d060e38f87c519e2122411381832ef20b343d8898917d64c4471987c503065de438f8cf113122fac6f28489044e0b34702899117223d1c4c58c1f080e1e4e7658f2c8e3f1f1400d8cdf0912089c0c19779059a381467484070f62262c0bb8c1f1ef21f2c1db8f510f8a060cbbc8489044e0b343d88993103631544c88b911c663814203835f034e3ab45b385390bde17dc6428f2d055f1a6c157869683071f140c18f790e3e337c3c98cf51ea20d4c6718eb307660b5471585491eba16844664e2b8f8a33d475982d5044e38148dc4ce38f8a1e4c67a871f19be060c7bc82271c0a23742d08f5d0a920d9c3fc912719e226b470f48cd9f161f1467a94b111991f9698387ca8f273d443f288dd1d661f1438f8cdf034e332c4d2881b0f251f963e2871f19be060c7bc85a11eba3d440d38d8d1d660ba41b18e2b0f2718b42fa8f8a8e3f1c7c0c18f79044e3a24039471f844e01cc00d81831ef21224070c6e70c3203820c1c7c5030633d438f8cdf003633c46c38f508e3f1f140c18cf51c6611b438f91db198226bc6648f8a830738cc3e2818319be39740d38f5083071f1438f81831d660d8c1748e3308da089c702801b19e2336c58786bb03963ba238fc5fb0be21f920c1ce3303061aec587836508da15e43e28ce30ff23e140718cf105e2336a0c1ce3308da15e424482271c0a1f14789871f0ff233c43c985fb030638a466f4f139c66089c70287c50ff233c4b1c8ee882ef17c40bb4dfd8a92449a0bbc98b1312264c60f8cbd10361f2c14288d30a9e16146fe862d2d1a23e42de8177015635441b794349c67089c71944038a9e481a113c7c508065de41138cf51e2633c47c08cdf1c3e26b460f8ccb095a3aca7c0c7c5080614c4bbc4f6b828e02fa7b3cd8313353c4e3e284031ac31fe4bbc4c3f8596109a201c7c5044e33d42038b3713122fac5ad8403187e33c4a588ccf1ece3324b3e87e1188a3de42f78f2d053a0abc0098eb708fe358261fc7c5044e33d459b84031b46265440c899310360d5438e8c3f0bde1fcc1eb8f51034e109c31982c90a6a5df261fcdf71ea1100e7a887c5044e33d42018f7902e62cdc4ca88191326206c4c48beb06aa101c88781a7187e38f467894b118ca59f421387e1054a3cb271ec7731719100e59b898917d6262c4698c1f0f8a333c678801b19be17c42a78d4f2a761f2c2de8eb305d6100c1ce921698ef3dac7594c3f95921c7c56244078e521c945874227987e101c7bc82271f5a122438e86d100b62cfc3d58f1309023ebc7c68365038930fe2038f79044e1f1400d8cdf0ff25de459f8fa508c61ed463b8988880f101c7d080dd187e415c1a486d11f0130fe06e84070212354a203cfa10f8a11fc61f8013080e0ff47d887fc987f3e8406e87c50432101461f86d11f020d1471e87fc987f3e843e2840519e20fec10c83d701ba17bc2c9834506961f1461f97791f633e340718ce31d653e861138b3e9e7b372c0834b3f8da25c1a354c219167e435a113cda3044e3de408486a918f23aca354c7c50d52353cbbc46a99b46089c7bc81091f1a3d447598ce301c60bc41fe83490d52166475885a11eb9089e79e8f8d0f8a1dcc67887550bf636cc4d68c1f044d3cf63e2877319e215e43aa8fad2ef23e8435f8f3c9f5f1f143ba8cf100b61f14bbc8fa50f6a265440c8989197a0b2432887ab0eea1f1410886b30a5a3ebc07495b713a6432466f4faf842231e41a48eb307ae48da7d6cfad1eb138a62a78e290b053eb63e2871d016e0d94bbc83611a9e3aca05bc211274603743678f1d19da064c0098da3056e1e7c05b84ab0f413e867d08fa78f6a3e961af8f509f4326245f594870fbd0b36a0382cc9f3b185c30980129c672c3438f8b1699c71f141b586e70ff233c4b858f7919c6337c07285a11c662dc2671cce306b23d42671c6e70f8a0dac7a88ce31eba16843fc87c319e20d945b84f8d86c600627c5c7f919e13e162fd8fd5003633c27c0c47f1eff0424b978106929f0b7c4a74f2d9e5a2c3c39590de9e5b1c9c38f903e8c1f183c7964f7995f21c7c57a4f5d95d61c7c5734f5995b61c7c56b4eb39d662a6a7a8ca870e3e2a0a7a7ca0f0f6935f6adb818d002d32a6315862d09da35f2053c0a72235127e65487612479010622586bf0f46328c69b81dd03b6406440e8d5109da159c24f80cf00813d360718d4f15953d1e3b08be08c17182c80a4f1f9b0a157c84191d29dff343c7a84e6986ca242235ac5a31c65038e53c87fb159a1ad455f80e3095a5c5454846b58ff6038c53c8eff15222b34ae481a7199626944d3881b10323e4c73485a10c5a2b042fd85f10d6939a67998e689dff0d9c00c80e29db7064c0864ec58c4a01fa73bc6012d511b4e369883c8ab315642b040e39cee038a75cc93713421f8c31684150f953aae08389d69cef39dc7558ac10ff62b343fc8b71159d) (ReplayFast.packedGroup 6 0x69c1d983a915fe101c67f87e4880f0ecc17c83ad07ae1f921d6d3971caa468c1868bb88753078c00d81bf272e0a4c1b387fb16522a941d98a8d034e0d2c16886e71576006458a857901e6498c3618acf07ae0be43d691a3028e194c0e381cd164608dcb33803f1de5078e00d8019162a2c7457086bb03c5086e373978883c7006c0df801901c22bfc9cb87fb16522aec2d9830104360d2c1b38a8d154a498c07981a718a22b3c1eb83a913d60be40f143a996522c544fc8a39164633c4203421b80360b443fd8b290dce2a3402283532e06154411e41bf803600641b286e7007601cc9cb93d7151a011440a9703154900660df821b075a006400d83a90bda15bc55245ed86ca30a475480728adf2a3417d88151df90ea600d83652e763aa454688151549006610d801b164e0eb459481bf003221ec4fd939706a207cc3248685163a15bc22b951115c22a9435e89bf073a0ea42f68ace93f7006c59487b51316307c7088f510f9607d41ce95a68bdb0eb443d93970036086c59481bf00320bc45a485ed154921ee10d801b164e2ca400c921c8bdb351c593421b84360eb636596d88587051c1cc41bf80363efcb6c81bf1652086e5b985df03e627ea0f1c147234506fe7df8fd90c9a06fc6f18073193e4e5c2eb81f305a23bc422b8045046e086c04482c3035208b20dfc01b00322c9c3da89891322262c60f801b1f7e2c747ec864b16461f1431a8abb0cae27e451c85b306021f1c3e587270e4a17b49cb8af11f6e384456782dd075a23e41928d510a9621ec339824b03fe078c0df45ed983e1f1400d8fd90f960e7477187ab00ca01842f69607169307dc5a486849fb3006c7df80191fba2c9c7ec8aa50f6a262c60f8ee319393f761a880729fb3006c17d87c51f7e00641a880731fc62c9a7dfc01b157600643248fdd164e1b147df8fd91fc72a947328b289f7f2dcc7df936e9fbb006c32486e1245e2ca46148351212a2bc21a8d3970bb60d427ecc01b164e192400c8b290f6a262c60f8ee307193f4617c83989f6f006c5948b2724223edc56749fb9f7e3094342401980360064190caa506b22a3200cc34b003207d4a25832100aa02f200cc34b00363f4459389fb0ad600640394fd180363f261af8a8c9f7f140421d801b0bb22bc47df87ab0c9219d40398b2719ca3f245524ce5801e0c6418f834b018233927e4c01b0bb23efc3248073164e2bc421d82fb1f92159c5fb898b2b561ed27e4c01b0bb22bc40678a8c9f7f19dc9174e11ae7638427dbc01b16525cec6a78b268217383c5ea819502153ec686c86230b9913562fb84d49f5f18f47d6c2e310e53e9e3e58b289f4b05ac05f4f519ea22b3a796c6531e593e8614a816b00cd3e2e06e87ac970f051c2e99189170d1c163828a83156249a457a4c9383f6324a7c2c7cf011249ea7c0c64b10d61cecac0867d24f6115404487cf1e593de65468aff0f0e2aea5fec46308da2ff458e4551954a07542a84f5d81c60ea49134d8d8ff62ca45788bf7183e4c346158aa501c65cec58587cb1b1a495a7acc0c104093d4672c8aa49e8f4a3c55d4f2d8e2a1c6429584de9e270e4c1fe83fb00253bfe07880ed168938ae2af843b1c552496492940c8b5b16b487c4ee98b422f347704eb398c6383a751d0e7113d3a86328807e927731745fb893b0cd139e64bf860d07ae30645c14e339b8243845c18147046a174c8e08013269212d2715c6c71fd13636060839d040935863b5871499eb39a477f4ce9888a19a2671c7af0d7200f458e4b87970e21bc2e785d30a52004a5c3c145170d337e30588331bde458263bd0d5180d2e9e177831c92ff5a8430684db0bae254e0a385d2919b0be4884420585d2081240bcf0b0792205a451c64d00fd205e78581f70a2a3c2c2b788168f870bac3e18f0b0bb21f4c0fb88a3063e205ea0a807e8f870bac45f8c250e9e037ca7c8e790f591f062f985370c551e4e17c87ac83cb082c0f2457d9502033c5724443847e0e62113c6d5190502e6113834b017229dc50689cd148a2ad4558818306ce2a3c203c3b30c72069cb718b4b1342268c4d38945114246744b188190cca4e4c0ed8f93166210a444888930546221c5b48443085a433c40b422781722ac455a863914ee28344e68a4503061b9c2038ab30f8616842d28aad15520114113846d151e2d2c75189a0880f1f142038ea0844f2aa45598ab5034e39745578227066102e605c86b70afa16943e1457d81721adc55887c515521aec55987c3080f00642d0857c817329dc0c1834b06ce2a3c05c8aa9034e1f1c49e89a1134a125c42b881b024218b407485ef1772050a05cc7f90b4a2aec0c18367151e2d2c4d3881913362fac24483b314ee2ad47c980b913be3cd455685ef27022f8a05cc3e707d228345228ab515621ebc55986c10172254c5578def106613345d342278eae3ba20c1cf5103063d643e287932ef21f047ae93d70f8a1e4cbbc81831eb21f047ae87f919e2069c46682270bea337c2f785a52701089e0c18f590f8a1e4cbbc85a50ff233c43168e3303063d643e287932ef21b941138407126e24d460f8beb0a8a586c9888bdd1e5a329463b48cd8f8a1e4cbbc87c11eba060c7ac87f919e23de46c393d719e91f060c18f590f8a1e4cbbc88cd0b461f0467882270ab601cc66f86e51b1a17d40d38eb30c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x476c2f88e29123a487c5048c1f06961f2c111c39d0cd9001600087f71471000e5e9909280031a741a78a210a9e088c0198031006a18142c5892111362e444c98c53145a000451886b9144a192c3998464800300d4019834f1442153c01886050b1624845c88c53123a234c60f8071000a000c00089b70ff628d42dd85bd10461f1c3e5872b0e52055c4fe4823869e28842a78031006a18142c5892117221fec51a803318a624744698c1f136e18ba34ec34f1442153c0198031006a17c42c5891d1242234c5c88c870d361a7451286350c7e1d54516873309e118be02387c70f9616ec2de828509d2055c94f44f1a8361c4a232d19f1a0228221a7c01b147217ec1a78cc112723874502434f803628e42fd8031006a1622111c033006200d435b834f144a321c4a8889b0446288400d8a390bf61622111c22314621b9450a803500661adc1a78a25190e254444d91f4869f088c36c8a3084471a1c3d782231442153c35b8b5922790c0616f8d8e812b0ba4108940d06c231e473e8e0106350246469915c811f09940a0406d810a021c7898e2480d71fec58340699b3e2bf2025c8f709a501260a1970c803b011c00e802f16d9011e2328a6910da18bc52c8073060228f41a78a5500d201ac024806d008e012c6368091012a13c47eb92a9104624e453288e91b0e0f7c5228a4927ae0bc4526808f18e21aec81f462f947a2174536834f14aa01a4035804900da011c025886d18da11945348091012a16cc2a784f11bda18bc5228939126e397476c8c1f149a4f5c52887cb13de22a41ce8f5914810d3e2328a69069e1fec536434f88ca29a443e836714820d2c1d99401069d21f62328a6910fa244e3738c1a90fb21b42328a6914a201cc52c968d127224dc3fd8ed9183e29b492b8c2b0f96332c0608a49073a29041758b6090db1194534886d095a2902436c85d14da5a346a2893690bb11943fd8a689047024404a84f11efa31fa40ac59f08ae278a28ac8170aee116400785148d87228c2bb466d83ea0bbc18c45378276019a247c0290691119624784650f6913c62f885fb060112d66308120893b0d843718ea8891f0d7c51e44759bb25032232c99310365a321a7c3b312250d3607480be866321ac19884750e7619f4ac08f8109ea5364785969086633354b2b43059652533c9ff42b98d7a1ec20dfc64f23dd02f64e7862c80bf4e5c7d8405d8f961f1c1db8729105d006600c87fb00ba2bc415c88231e522374552405d8032237400c805d154a017c0df928080bf2a3440a8abb05aa1fec594801907660d640d3805d164627e451c8a7116160c1405e8fa70fca325c06589a5134e0f841f18819085220d42ba82cb1e1a10ec4488893106620a429b872509e101763fd8b2913f228e402e8b0b151a017c05e81a7154a030c1ac88150766332c3f28abb1336269c67f83e105aa206464b8429106a0b2c7398891112a076c8ee90131e8d0c1606080bd8ff62ca4546805f154a2054baf8aba80bf1b9c00c8619194a3de202ec019037e15cc060805d159e577426d8a8d034e02f455280df00be019a05ec815069a2aea02fc3670526086a02eca8d037e38cc00c8573157600641a980c1037e1fec59488dd13d62a9486a8b830766174c5e58c5f0f26231c02f84b4803302f42ad85a51a162a34570805d0daa0c1455287fb102a2ca455d801924c61e1c56781bf0a6253145c18cc317fa17bc0fd8f5a860b12b402e41cb8dc23aa202ec0bd151a072c552881500b9072e3fd80bd0ab6342c2d28ae1151a069c58e8b291cba2c2c0df8367008a1b9c18282e90bda21b40e58e3300fe2d842bb8c9908b9072e05e85a515c22c5435d83670ab6342c59181cb091d0c1637380bd0b4a01141b397030ab6342c5708a8d034e2c7472e8b0b037e168455d833124c62b3c43e897f1426311a05ecaf1017a168c3fd8d05151a3ca455284ad00e63de47dc8e1d1b1a24da05ec0bd060a26843fd885c860b2b844e389fb2dc102f65708305017a16a2182caa515c2011479d8aa506ce2bc458588230ff61b9c2568b1d1a4e2c545be86bb0c6e3b644a089a11cf502f65528af11a1e0ba458e80731616208c3fd80bd073a3e9c4d08ed916fa2e3cafc8b14817b2a941b38b850e162c5202ecb1d151a2aec4fc8a710ab616842d28d0b15c202f449a88c5113a214c02e85a72dc1017655d8a8d069e0bec51c8a71034e017441a922b060a1b0c21483e1093902f623680f3069e2d6c65e8ee71ada1194b79866d1dd900664fd8abb0ab6342c2d0898715c20bec37083b30d860f8c5468abb0f0e00649318acf07660d3c3e282fb13f229c4bc08b1d168a2f2c04e80c103aa15dc05e9459027e051c3268bb0968b11b41a7889d114a2d6c65e8c552e26030c02e49fb93f62aec57882fb212927ee3e28af1130e0d942d4890900e6208c79449998c923e2a4c3c7c50b4a168c5788d051e5126062358c86817b1ccc05e487bab6e167205ec64b01791e0631b8af48adf28c44f88b448aa3192ca93440788da336a1d4c64f1ac1078e00d8a20837f006c0df8abb03c601cc256801b154a1fec594973b02062bc454680cf069e3d720f1c01b0dce06fc00c93970bb6078c298876b0e7240ec3278987279a26640d587810f5a4acc2e48297017626020f1c01b0ff62ca40df81e305260d2c1b38a8d154a) (ReplayFast.packedGroup 6 0x436207ac2f9010e03d40cb8145073628ec4e1466f828a0e548d184db0cde3e940334b6d949e39ac4e14b698c9a0b0a434c345068607ec434460d8c1a4b5412e81471c9d2d660388872969b1c9c392833696932becad885f100362c1a5a3c1a5033e2d167a18336968746dc765833694e7262465e8991172229c692d858694db5b5c590404b80a6012a534c80b10c929960cf80fc94bf0ec4bb84a59952e153c54c4a579eae2ba23c0c78115ed295634f833694a316b419b4301952e2a648408a9280bb2bf4baf8a96800300041804047808e01724c0c001008e26022b7c0470add2936023929e808300040238040949300040238efe948b00040238ca8948300040238cde947b011c0008f1e87d7000402383ea9473011c0008f0c91af011c00088d6946b011c0008e528cc300040238660801300040238008929b00044a6427f808e09fa235c001008e11aa518c001008e3452516c001008e4742514c047281d04660008047023112c602380010961031e0008047018d0c960238324944b011c9db4a21808e4ec208ac047022928760008fde9433011c8084a15808e562a509c0012ad1219e00088668ce700043394a11808e00049434a0d800241aa504c001008e4d7a502c00123c527f600080472ce127ee02380012d05279e02380011a45273e00080471fb5271e00091dc936f00040238dee824f011c00081269363011c994499d808e4ea24c3c001008e48c21dec047077925fe02380012569250600080471a412486000901281270004049491b8002011c4f349118002297a474c04714ad22a6023913090fb011c683486d808e462a42ec00120d120de00090189067011c0008fe4905f0004837482d808e0004620482b8002011c8264829808e000482748238002011c832480f8002011c7e5400d80020032405c0011015200e0008802901b00040238ffe900f0004403469f80022da2349c001008e2d0a346c001008e20da2d6c047000220ca2c5c001008e203a25ac001008e20b203bc001008e01da232c04710191156023882e80a7011c02943b9808e20aa1a7c04710510cde0238d5084ef00047e941e3808e2d1a0e5ce172b690616023800120fe181494687e31e6a1514305880f11ee061465f90f90b5a24742228d14830b011c00086370c0a1a342378b4109a637242dd872b11a22694b38411f868a3b6c1a0407b96122c4c577854919a22672038d58d159501be5658ac116c62afa01ac651265900c60238001116a0b745a68a1b07de3fbc8f581850a3a3f2c03b80ad0152223c47c8f1b06fe09dc843402f86ee0dfc0ab90b0800300045188a0506be01ea000c001197a047c0188a1c8003214c0008a0d005e2812018c031006a162493f85fb03c500be017803122fd00060008a29039601bc50c885300623684502406f80de4f5c50a406f80de1fe451c406f808e047c50e800114521fec51a807100de00c44db80350bf6162448e8cc1183e24e44d790031b660cdc51284ad1e2a28241dc8829076625c46cc8764866f1fec51a8001145230a46a28a0883c7078c51c41cb895a282208fc7fb023e16845028a351432000451484ad1d62282208fca35000228a401887f9095a28e45048f33069d01ee0178031034e12d2019c7471ee900060e58a0900f628c40198035000228d408f8a0d06aa3c0c51283370d6e1af450a8c0b0e8a07d43d590930d0a286421d845519c90cde03d8a31023e28341aa8692823f072c5048337144a2814afc80c100f6162c518802f0062047c62a89931b850cde03d8a31006600d4488400180f628c40198035122201ec5188465144a000450c807b1462072c504869f066e1ecc4c889bf17220e94b3c8a110c6a3a4234fc07b21e51a4e03d8a31006600c43d9899113122e445ad93892cf10cde00d8a210a9201ec51881cb14121adc0fa87b513162fdc60f855f14e61f1a000c07b1462072c5048001143a00cc01880350b163c0c5128337132226245c88b5b0d262834046832f14221e9434d8e910d7a228c50a869d8b3e4402349c07b146200d40198f03144a0cdc4c98c550396282401780312bf2030408f8a048b1728c4232c35f1409072e03d8a31039628e43fb8d4f14690cde03d90a4839701ec518835b0396303c34941cb8fb601ec01a803314620d6c7818a250ffa1d143da898b1322317c5c88c53145a192c36e867f03aa37046ad8a1080f7072c3fc807b144a1fec51a8a39006600d419b8c871a8a252a19bc001143a00c435b86bb142a38841b2834e83971fe451c807b144a000450e8033006a28240e58757145a119464386bb066e2852232c7fb146a28e44a58b91183e26c42328c2b142111960008a1d0d0e27ac2328a210bea387c3f18a0d07ae041c616446580e639e40a3807f0bae5dbc9cb41cb8ff628d431b8687006600d434f894b172226c474287e10fbe038c1eb85f5144201ccb33897f145901ee0008a1d0d0e1fec3708a3500f628e42328a091c4e0d9c0fa97272b4e072c325839d00e628b451085f50eae3932232c001143a01ec51c846514321fec51a8eb1140911963fd8a350062168448d834f9d7e283203dc001143a28143fd8a350d0e00bc01881a700f6282466583591df2268203dce2706ce07d40e5800580f6538a000c00114721fe434e834f144228c435c8a25000a28d42a78031006a)) (q (ReplayFast.packedGroup 6 0x2ca43068aee907b1b643fc8a8b107a249c1b28c1b15de01cc035874d0a92387471f89391546156676c8558924f1fe465f85a100e6356241ec7f9185239a465f85a10f0a5cec6ac46b58dbe01cc324883c8bdb17b436f86b50bda168c65f45ed9b2a0d943fc85ed15162bf44cb8aef291230a43cfce6d15451836b9d96db01c517b658d8afd0ff22ca463d85ed0b4a01cc5778927127224d476c8beb1bce277c21d8a6c8bdb38d46ca440180361004131917d0e2e13dc2f542ed85da37c2295c7472e2d12360b18d7c87a3086c3fc8fb8844f03240688a548437006c00c852b01c6089c0a186e7043612b47048d45115626b46eb95b303f61d546619347091a2e9a10dc227028614ac071821b1c1235144638b5121f5086e03982270a56038c2f783672ea2086c022939728ce17b431296452a8e50e41e845ed803600645d38183091a4bda113c01b003214ac07183df044e01cc1fb860d1f15089e1b287c500361b9c00c852b01c60f7c1d285ef27ae01143cf822721c23e2c3d5864b2a8e17b4704970316de01fc1e98b608bdb1b9c022801b00320bec6a2964d135a1ce416887e1047a1d543e78b9b264e1c5a113c6e727ae011400d8019174e18341139485137626b460f90b51b3217b2113c3650dce089c68c460d974e006c00c860d290a1924298460d8dce006c00c89bb135a42d4b3385ed9c1217b4a43452b8bde5cec02e860d186637045b48c931ba6515c0e6852b028e1752649c0290baa14ac8cc4b69ae7630cc306973b1b820bc45d3805d003600642f786e706ca4f5ca2b8045192600a4676834307ae0e0c1c7953316d2266c6b5948699271754b228521173530ce00d80192e761834619948518931b34bc085309867006c00c814307ca5cec3068ba700ba26ec4d69667290e293c61982eb1d2204444518f6a8c1b01742f796a30ede27ac032873904ba0be438b860d028e137470491a31996004c1eb89a1046a22b40a188092ebe03a47304c3382860f945a88e0929b629fa5d3caf916a317ec2f88019003601aa5a1d0af10f928864c589891b6a2d6c5104b418bc6316a0a7c5e11e1617649dd814f16a129762f08f0b0bb2096c79649fd87be4bfa4f1c455112d0a3e427868c847708e4147823a92ab0ed46ff8d3c9223058c11a487f8b4a2dec870847920c2041c31383fd18651e1e52e8ee0840b5d94693406b840a2a640358ae50ff61b9c3fc8b0900320ecc66589a5134e206c40c8a81034e3e4c658836518363ee431642b58b424aec4f185ea840b01ac572861900d62b94ba88ad5056a2c0457987fb0ff212b458480191f722c0c54081a70f0e1aec236925d0c5a390c55780e312720e7470a82051926321a370c3b7069d01ae54086e100d62c22370c7f90dc22a6443f84ad160521fe3708a9912222b5462485a31f72156c43f8367056a2c0431b912712a924463708a99056a2c044f087f9095a0064581863714ce1aec5a0872b122224e449b89351c2a307c5f5849f168627f498887e10ec616b2488ca670e561aec31b8b41034e112c7238e1d213224442b3855f018a03342a583370d3e16b41f3876303fa251e9b587e09223243c76c8beb134227ec4fe8dde8dc3033c15a8b010f5e1b8456a8ebb1abe2442035c7af00d51b863d786e1122301ac58446e1819e357c69d856115e61e9c711834b128d1a861b2898e856b0ad43fc8018895f0d3c48842b58ff62c243708ddd0d4223045d38a9906ce07d40228239047a0ad425684af2e062c0cac38b052bf20ba4ad38757075603641ce83d313520f5c4534ba78d422b943fd8f2516111a866ee8ad50dc21fec58487db15021a841b2840918362a645798fb907663fe41eb8ed505e231c45828f95080e2c0a350cddd008a1fec58486a115322e9ca3346a195022abc1a98cb105aa1a8457985a121fa332a6eec7fb1612377454c8ded155e5d7c060911d0af937b66ee8a9915021fec58493d71d622b926eeca810dc21fec58487db06ce38843368fb9073a36ce0d38e429b3f022404286229b1f1a345ed820294e31e9c5df8cbd14e134d6469891c8eeb41d47078bd50d9e1dd469a4a398492091451c4a5d94ba275a6c6c8e10d1935b61eb8cc6823f0bcc08f4d079a0e134a691c8ef066d30968f28626902b1b8c69140038dc6444440a8c250005358630e933c8cb3019432c4d5183ce54426a3c07f0ae5349e32e93d7008915ee580857b1561348e3e98002858f0b1c5474d219e1615a495c4d158bc21d2c22996929a1717bc2fa8ddd160d341e47886928b23164405f4bcb88b22f2a678c75517e1337e325871299ab387c70c91f2845f115c28284fd045e424a65fc7f9098d089e3ca822697630184116828f17612e9e0fa92c306ce3a1c2b68ba69953118ca244c618dba10261b08ea8880b10142044c51879a1a0a625ccf71b464b640094c418db6424a607d22d15492ff670e8a8297a7069c1af8c4b0f712e0e1788b83002500ce0fa836100664b5a5e5c7470d092e3e4fc89e90eae27b25c2cf9d21924f625c1c3fd114d2dce6a5866f83061f1a02ec1450cde173c2ec801b00ba1ff207acb27162a0fb458e405d828a19bc2e785d92c8a006c17c91a301ea097403683bf073a0ff40c983d7003210344f580bf018215ac26387cb13362fac3f18143199e0172337c0f505f2065c0ca8e550cde) (ReplayFast.packedGroup 6 0x17d492e82fd0c1607040e386870032039403585f50a922a6c53a8e1d126e24d460f8d6b130d0bf600c85f5135a26cc60f881b199655ea111c0190bea1f7c72689b307665aaa0e3c6cd01360064072806b0bea497407182f10f3d039604d80190ab601ccb9d80e325ce33c407241c18bea15240abcccb0766266c7268beb119e151430585bb0b7a145c3498861098e35fa04dc55b013601acb9d80e300e600642568e992b9e57241ef89a11336269c4d488a111662064791882d22a9026e04d89b3103626bc76c89ad0a92088c2af86d90032307c3e385f50a92234c2dd84e90f960a142de81570e3a195c011843b066e18bc778867d10be1ffc0e38875013e0dbc09789cb0011026e00c85f50a92088c17e809b0abe10ecb6b961a8137026c11182fd003217d42a4855b0d8e19243ef87550d5a2ebc0e083850e3a38aa1c2c0190bea15143ef87e30a921f1c6e489a11336145c46785bd02fe1a4c430838514361584263c0a302aa04ba1c2c687003217d42a489cd1552157c4c3809f087a12b437c880323262a3a17ec0190bea15244878ed9119e26843e387cb050a16f40ab871d0b7613a426287e30fbe15140bf87550de2145c66f90de8447026c2ad838500d65cec17e80e3134e206426382231562443c54144c7ae76038c554910f14f5088e00c809b070a01ac17e89a51036266c45989a11db2156cb9d8cff01c6088c225904919c20fcc2af85670f4e15341d2837906ee055415584678262107e4308692870b088c00c85f529260bfc5be8bf71db23ae217fce1f1551088e4d68c1f05fa088c03542fd8ab61f2c039973b095a5722111c019135a307c33786ed0f961f1c14288d30a9217d42dd85bd09d2055c11189e51499088e00c85f51366206c4d78ed916fa387453d41f9935e26b44d98ed910362f240c2c62d034e002204dc55b030a5cec035809b05fa00620c2c09b03f200642ad80e3216a26b40c282230bea01ac03985310c9e1b4a111ca270031061604d80191cb2268476c855b216a26b417d83d114360e14ac4409b83f2156c00c809b00e614c432786d3095a0b1a04dc06b0032026c2fa8a75151e31cc70e409b803201ac0fc86eb095a2fd41b385a30a92156c04d81851c3e26bc4d68cc1224e18dc38241858a9227345588aad136206120fcc0190ab607e420f806b0bea0bfc53b8a8f034e0d9c1118e42883f1ad40398c29058d0bfe2fa8e1f135a26cc60f881b0f9638741ce8a7506ce19b20fcc0190ab607e435a806b05fb0bec6658f671a2107e617d801919963ac4688899b24a629fa0b3c7fb0055044e0b381aa80572a2c3fc81f9005612b45518aef0c1a01ac3a68dfa805707e4577802b15fa01cc3fc874d00d615242d48b1316520bf4089805718fe03a468d83d70ff22ca41b2834305e25512015c1f900e61fe43a68aef00d615240158e3f151500ae01585a30dca2a8c6528926822726cc40d89af03f22bbc316811315150bf648e8cc117ee26bc6f38561088a28c2179c141072901ee4d688d3135e3b642b081550b7901a630585450d2500ae03481f915de1fe43c2806b0a92147c2d48cd115be2c4c59489f51516011403d8aa3019e158c487891512322efc5c0881905e62c6c26390b30c6e1aec16982d905b607540ee82ff05fa00ac0fd8c870d32119c3b1880308d6224c0cd83e90596107a015c365068208cc1eb802a85e7250c179865c80f7147c7c6851f06c60ba456f81f915de1fe43c2806b0a9216a46688b1316522c6c31b86bb1276247449b894b21022bf403d94e318d207ec64384630b3a17bc386cc7b0c5901ee3c28adf03f22c6c2d48b130d7618dc03d40698a3e01a456682f10b521c3441e947b008a197241ecadf0b522c4c58d86bb0ff22ca4a67870d1546147c1b281f915de1e14035854919a22a2c02280cf0ac6243c48a86e7177e2e0498790b921651c3628f8069159a0d942d48885164207e457787f90f0a01ac2a48cd115be2c4c59489511636533c35d893b129626b498781fb26da4d9a034c5a9110a1e1428f81f915de2b7c58987f9165220f457e8069127e3e3458d94cf0d761c324a8cf8d0a3d24fe0fc8aef0f0a16a4442806b0a92334455182d72df920f641e8aa305ae147c2d481f915de33445458cf5019e131a41ec51f0f0a16a444281f915be2c4c6878b1b0d7620f403dc1d500f520f617495111b6205ac08d8dbe8f0b147c0fc85a901cb01cc1fb80e48a3f1fe46ac81f90a3e5cec25687848a3f2ae43fc81f900e601ac2d48aef19a236a459444c783f22bbc2d48b13163601cc31b806b0a92450a0fcc51f0b421fe40fc84c68a3f07e46ca42399ee209740a38717046a137400941f983f23a2457e41f9907a2c6c2d48b131cea169456f86bb0ff22ca42fd85792c7e011454581a70dce07e40fd893f214225420fcc3650af2047c11d823903f22f1498283d70a3d2d464db8336907b16a42568205107923964728a6d8b5a5a3a41ec7f9197e168460945ed9aea01fa2d4c83d15fa17b43fc8b292912304c5368b1b2c7e16a41788c7116420d9466d45a9907a16a43fc8c1315161b64a448b2901c655147cb89b510321024b304a6d98f61fe441e8c1329122ca43248dc101c6376c7cb479f8c925d022d4c7f9107a304c54586d929122bf42f68aef0b5232943cf49978c920374ba0460d8ff2))) (q (q (ReplayFast.packedGroup 6 0x1ac3da8b06865f01ac5838b371316307c909806b160e2cdc4c48b5b1316307c1db83550502195c4f08337109611ec3d385470a9a20dc0d7832b065e47cc1eb83e3161603f43378df70bde39ba23dc06b160e278414083b707722cdc4c4898b17ee0ecc54c83a515860bac1ce81d508f6158cadc8a9888f7111432d800110e508c66a48b368417158c57241ed963a006c58141df88fa16720b4caef1a9e2bb202fc6c90c923254399805e821f26844cd88ad17d61f8cb45405f8d92192464a8c9f26ae169422b8e870e8a2fe40f6895d249e1c743d68a6b03be0b4c06e898508c611ec499810f01b604dc17c805f121605a410587730c422d7c0cc8b2d0f6a0f5c4ea420ba68e07ec2c483d7266e1ff4118832b041516260cc85ef0c424cdc10585892a1e08c477d4589865e22bc44d881b0b123222118c8ab1162307c4ca8231124d077e36484571a1a192464a944903be1e3c7bd49859b464efa4b4d0d51f420e624a1c5ef2c9a3ee2454c33f1cf907b632681ec8efb15c42b9845301b6019a374c5d905f22e1a341c5150ada228c341420b8416167c37443f980ee0fe2374c0b9156e050c289cdf714ed0a7635e8e3a841702e42d78aa9033a1fdc55c801b155e02e455b8a77156a27341af979d034e37dc6a7898b1322264c4ca85ef0be617dc5478c1f1722315440d881918561f1c3e5866f1d5a25545538725076e4b846428e91069e442431a869315661af415741cf8da23b720cec0b9156e273453b820b1566144c55485af039e1eac3258ab11186262c4c98995189e307c40d88190fee2ae43e387cb0e3a1cac1ce86e90bde1abc316862b11520a740ce85390b591ba63b680b9156e1fcc1eb835f23f2069c7568ec52a820c5c21341cf8dd21df455840bb8f5a1c5438981cf102202ec2ce477d80361db436e8fcd0e662614735861d18291ba605c8ab70d7a230c4c58c1f01722adc3fb8ab92a3647e47488ca08a27082c559801b0912167c5568edf0286144c374877c8a27006c55780b9156e192c3298ab1013e36bc4c48cbd23b61fdc289477d80363b7c5568a77155e1df44c48cbd24fe03b43fb8aad131232f48ed898b183e050c2448ab90a261f1c558871d1d151df605c8ab71a6636bc5478b351561082e53b801b155e02e455b877d0c9e250c6cb86d7155a1aac35684630416476c44d89931a662f0454749438c9e29dc05c85af01722adc36887f719ee29ac1af8ab900261ed471e898b10262a9a30cc637190e0abc6c745139316234c60f89cd15721f1c2dd87290a2605da05cca770c3202e40a187fb095a2ae454783b31b6502e605c87f9157502e63ed86190ff62ae404d8aab0b422dc405c86492a5d02e63fd8ab901362aac30c80e1037e02e249fc43f0cc9186649f87fb1572250c53b81a70c321fec55c893f02862ab43168939126e330460f8c572ea247e230cc7fb157224fc30c83d1128716843fc82c119760d9c54746199286186455649518ff20b0230cc93f14ee069c3fd8ab91c860ecc30c8a8e928729dc0d387fb157224fc55985791dbe390c316801b19420ecc49a8abb151e2fac81b9749272e39e249fcaab01361fec55c4831876220c2493c4a5164923061748b78907b3e2474b83488fff2184263479f88fa2f623c2c34b2e4e4f523a6c7c70f963b2c14284ef14991c1610083e106551be64ca881913122d6c1f18179084515662ac89ae8dd701dc44b46e58aee03044b446b5899616ea340c6b912de35ec8b1466d8fbe0ecc33687571b662a12336c3b32bfa390a32ec1a51c8516a65ee875d162d0d4663b857306a215d2160c01907660bec04d8e750c5e16a432e85ef07a2165c515878701d2140475f845d05822f8a32ed3cf076600646648db314ed18be0398a7d15563bdc6b445a99cea00642d483d11996266c4d28beb103618366648e1d14ed16a63e28e7500320ecc17d8b71058600643e28e750dd62dc417c85a907ae0a0c20684ab09924e042f78f410e3a060c259c1f3212512ae00986270b2e4dcc18685730aea296c43742c385f239d46a089eb0b525b9c141840d00261dbc167826305861bac9ca93db046e1e8425584b32ad615d2161c2c310de3094adb85968b5331dc2b98575075a0d4628085eb02ca2e2211cc05d13d61dbc7198de304724e5a160c6e7008a00645b8878713ae0be47358351272e0c341d6867505a22e1416082368b470f94340457b900e23ca28fc00112010dbeb1b84808143028419642fd909a17cc2fb869301fa45ea0fcc57b15e9071ea1f86ae838311fc79e859c82af0ffc17883651c462304072c1070685026e3fc809b00320394035815706c6070417d85f503f21f8c3ef85450c161d540e389370c5a412420a868d0f9621140c241c78bea152460f88d3224e1f1c33785bb0c6a3a9a0e0c3630a921b640e089ad1b6e18d489341c185f617d492e80e30a8a182c0e0839d0f9626940c2881b108241242d641c185e21c2a0c2c5491342266c4d28ed9119e206c2b085bd1c3a444c05180d282af0064072806b0bea49742a4809b038e07040ab85f524ba038c4e48223135a26cc40d818484470bc43ef8c711d9d07060e3801901ca01ac2fa81c113922a6c54e836f1d96484c8db834f003217d411182fd070b1d84034436fad5626920e0c01901ca01ac2fa925d0381071e00c80e500d6) (ReplayFast.packedGroup 6 0xbb456187db160220cc2f78fb903c21f8465883e52c4a2c1431f8a81034e21dc6d58c530d7a118c56a80432c2e26e42be812290ef080c0da800b1af1078603e8b01106617ec0358b0712162a6441e898917d64c442f18b031bca2f74346884f0b5a224443b899510322d6c4c58c5f05da2b0c1ad87dd0eae2c143258dc1155e0b546eb88091aee07fc16581e1084e0c2c0d3910a9067178c581890b153220f44c48beb05da2b0c03e87e30fbe3cd41eb8cb10eaa2c14178951f0e6a192c38a91d9011e0e5439ed3bb0c871b7439e45e392162a6441e898917d601f43ed89271962190c7dc87df0eaa178c5f88b008bc701f43ed86431f722bcc49383e507ce01ac583890b153220f44c48beb2622262c5fb835b0bc6453c5aa868d1b0a213c06480cf01f5178e03e806b160e242c54c883d13122fac3ed86431f721f7c57982ed1586249c65882f107ce0f5c9888993103632f44c58c5d13c22b946e08b790ca22c142f1809f0eba23f434988332d5e138c4ba95b71cc520ce88a86bf100636240ed91131065190e540806b160e01f44938cb107ae0bb4561864312ab0bc46e08b790ca2270c08394050691249e0358b0700fa242c54c883d13122fac98889951032264c40d8c5506b6278452f8c7f0fc61f8457985ef1502069c7c98427075e235c19b892700d62b94499cda101d2020a493ce0f15aa14ec319490b80d62c1c540835f181a2a040d3806b160e0d7c03e89e117d6242c1f3893316121ed44c58993132a307c40d881912aa249c316493397d6242c1eb82ed158630d41e1807d19620bac1b0831b06860eac0c6929c921701f49888a810fc6242c3f0492793f633e43e3490b834e01ac583835f0f6a265440c842708460a9446b827d0cb5028605280a0883b34a4757854d101d0bb60358b0712160bb2049c3df01261074430834f04e642f2176c06b160e01f43da898917d63e5c742899510324c641ef8a81034e371c21383a105d900c662282dd0062001c40742ed854a071e46b865a80fb2da458489331316307c61581c7153201f45808b6916122c2c49389331316307c0358b0715860ffc5408b350f9637dc1ce85ef148e32049f68e6f075652fc1768f0e966b2b0c540892716160ffc0e38a9900fa2c045b48b091266262c60f82e900d62c1c76188a3297e1f2c6fb839d0bde4dc47a44a319eee443a493ca3116d22c24493806b160e071c54c87b51316307c6158e91158528c65578b691612249c0358b0700fa2c040e38a9913c21eac324864b16062c14499898b13122fdc60f8b5b14622b947658c2b0f961f1c561839d169a2cd406083ab1d5e34a4621883707ae504a59ace67153128c6499898b183e1eac4518d5c8fd7228c33a87ea8d93069c6fb86330bde3212361c81708b21b0a197c2dd07b2262c4c48995116a2d6c40c808d06ee0de4211842104e602a45a3407d96d201f4572806b160e2a046e189951032264c40d898b183e2fdc62e81a706be195c58589e116123b2c4aa8c2b0f9638743e3866f158617bc364876d00a64fb44828aaf017a0cbc22586bf20a5247e2878b348d931ca4364407d96d22c24493855b00d62c1c0e389e100fa2c0c35c86371462262c4c88993183e2e4462a881b1ad61f1c3e591b70e520edc1dc833700a6211448f89051502069c5b387710c6602f42878491055e1d9c646407d96d22c240e38b0b00fa2abc4938a9900d62c1c32b8a810f6a262c4ca8c1f1032443c56188250cdd2ebe177807f063e414405f4ba78d3e47825cdca61089d2e263ec839d18112dbe2bd84d08fa71f4c5b74b878fb22dbe65b825d1e15071e0e38b0916d31fdc5854b5f85b6201a0e3c06b038d05660ac830894df2c1431f8b0b0bfe2c143ab87e120561c0c53794a7055a10c426888f111d12cd630884b5125d2cb63258e8a90f7194c38885290a4e21ec7274a5b8e4a3922526c1870b5928c60358b07124e1eca358c47f0d610e461aa80ef07221ee24eac7ef0d5e098c200917d17e526a652393ed04c61aba2f1cb05136e1f7a0a7c5e3029d11ee3998c9c802f058c00b44678c0226245f58b5b23d6279a0e3cb07124e399203ec07d038e367c23d821108ce2b0c1788349032a02cc9f78ca71b9656dc453446788f6119c4d4447b8fde01f610889d515861dcc3fb934716122c0449383a508f6262c60f8d99237a2c1438e807d194e149c0a549d58ee64fb24e5c19b01de047243cc3d9073e0b544c5898918be22d45ad902f1b3a3bec184927306f203240be813111f2218c2a5880687770ecc02681a107763d8c59882d9112621e40f044b38dc612ca4d8c3c3012926a6a068a98930b0bc4789848d891a0e6a29bc55311f1023e131825d011e004c26c8536926711ec493c06b160e242e1af8a80916318dc24f8a3481ef03dc43e48af87c61a4a425d2ef05be0caa3c7c48d0725119e1cf82d706d601ac583835b0f1e2c2c76a81751d0a3e5c62284670846108492c88d7108220f44c58c5f116a0c244168e0b034a069c855483d80d634045834467873e0b5c46488c7114222d418483771c160aac0c080a302aa119a0bac39f05ae0d6c4d789ad136a228445a881906120ddc70584231aee10840ac829f02ea028c626478f80d62c1c1ad87b5131642d4364c7f71611196e44882ca8b130ffc17887790c5224c40c8883c88f7)) (q (ReplayFast.packedGroup 6 0x88e727871727164b5210dc7832475074e3888e4f25aa13dc27a857680ab055c00d805d0822015415e8e4f25aa136c9b4405580ba006c1eb81570506104491d80550b9e1e4c32789eb0dd2017400d81570c461e1c2d082c280ab006c00c89eb0dd200ac9cb879303a6193c1ce80550f963ed44cd85c517d61f8c1e885a10b2a0b0c408415782ae088c10d83f70471086e11187fb0056006c00c815700ba0bc49eb836528ae0c041eb86e71836011410d823b19da54cc4cd89350a7e4e5c644974905a257dc11e8d6b03e6101c56b453f8602055c9eb836504461b9c60d82f100ba515c022823b0f5a374c0e681472381101e5868407161d08ee19f80290476591a180cfc506ca088c178817b028e229a111c2f104460ffc1b28fc51f320d0c18088a71afa01840b193e8860301ac29f802b04460ffc1788365068603a47cc82932b6e0f44640839d0f96268418089a48a7f1fd41114363839212347a542b590be0cda111c22302cd0a4e4f581068447088c00c867b00d60a4c2fa80190306373c4d689370fbe58e430d80191ad6266c4d28beb10363cd470e8a848527088c33d87c502ae0bc41498dc10ca60d8c7c782b508a6449427d8eab0c42121429f83952b6e32aa29fc3fd07f61a8215ac36302ae0a4c3e282f10cf619b415a857106a228ac27e84f707fa0fec31084850d410ad63e282930cda0d8c7c78157056a370432982f1044619ec2d08621090a01142b5857721aa31dc11a839907fa004c388870f0a7d15ae0ab85a100ca0bc427e84f70ad61b6405f87bf05e20d0c3738d03071e1e5438b46d9805200e411a86a18ede0e0e299801286c7055c14987c51b82194c178801900d60d8c1e883830cda1a8402286d90aee17ac0b2816f017e0e5407483d712161f8a36cc15705e2036c033825d05a21b9c4b4823c8d43055c3df89f68cdb4f5c0ab438382ae088c9eb845c86c7055c33d887f1d550ad611181570f8a1c7439b8f710f8e266c5f5836310fe4a5415a436385e200641e8951f0fc61eb409d83d70e120e6a149c22302ae0d8c1498dc102ae0bc433d86531d8a3ba45b08621090a4b541c1803928ae1dbc26c853f8a7e14ca1c1c2f1185a0e0c05f4223ac4a055c350801900d617d436c867b02ae31841b28c1b0446332c4cd8beb0cd9242e4d789b30603330440d927f1911088e54e8223179e0c0233dc67b1215249e4d089a51982206c4e98c8892173e34102815691030bc45bc48718ff210ca41ec4631c5120ceaef8ae88e171c2409d839882af1fec1b282f102ae1c2c7c681c48e1700ac04d973b02ae2b9c4ec806b0ff22ba400c8ef70e16484c3e591b7076e0d3c3e086a78d4e26ca3e0c60900d11c2e4d286a790365c420abc02b01365cec035836505e21ebc35387cb13423304385843307fe055c1a18a6315c51c2e015809b2e763bdc178802b01361a9c72186c7834e29f2353c09b073a0ecc3858a948cf70bc432486c72e81178e0cf83e9084515f60718aca8a2b228c0f0443380322c9a1f5c4cf099629521c2c6391326206c4c5895f12e60ee43e0872109961da437e40d58f6a265440c8993103626245f5898b116a00840ee81db01aa10cc67f8c17159e00f455d839f1c162c8c7b2812d20160fac3e089ce81ab26245f580d510e618dc58e9549182d03564ca881913122fac4c58c5f0a9224842aa8557112a200c4058847070a2b3c1cf8b310612069c0d280d4870b17d460b87df070a5522219c98917d6262c32b83f704221b4401d85f5182e15143ef83d72a861d5431c875d0d5a23e43d586510a9e24841a4868d020e0fcc56042ed9e161df214dc35b23cd0946168829a841728643978a5f034a25ac1f483e7213201da101c39d277610a427181a5066d07862bb851508b219ecb48407d869e1a9a035c1e100fa1f6c03587fc83c301ac583890b15320d6c1768ac300fa20f44c5898918ba317c5f593110bc62c0c5ee8de50d2622240f086370afa1bb410183ed0eaa1cd4215820b05b2076c41d93a504a110ae3298880841701f40358b0712162a6441e898916b6080c6eb8aaf13c2262c5f593110bc62c0c6f281e10c6e0d6c781853715e6118c35c8bdd0d2626445c88bf718ba10cc43982db100626042158ad5020e19a45e38303041510ce4f08433013e200a29bc87d05b614da101c57d0dda01ac58385e31606078403e890b153220f44c48beb262237945ee89931036262c62f8c5d0f8a27841018cc91b1e1ae431b835b05b2076c97793a52226328c34ac4ef1431080e0358b070bc62c0c0f086b900fa242c54c883d13122fac9888de517ba1a4c4c5835b0bf6080c003800b231e09d4438420380fa17ec0358b070bc62c0c0f086b90c6e242c54c883d13122fac9888de517ba1a345ed86930b5a265440c8b5b13222e444c58c5f18ba0d6c4f0881d1066297c3f083370d2a080cb4382d51012496c056880e9067242c54c883d13122fac03e85e3160637945ee931107ca363a40ec6b90c6e0d6c9d2868103ba0b6c3ee8ca3100610ac646457d80d62c1c2f18b0303c21ae403e890b153220f44c48beb262237945ee8693111226445c8898b12be317417687db160a3cd46c48dab054e29ba0f0c06b160e01f44858a99107a26245f593110bc62c0c6f28bdd0d1a2f6c34988f10b5a20744c98c5513222e444c5895f06b6) (q (ReplayFast.packedGroup 6 0x636042810d27da0bc400d83ff06c63b1c1a581ad01d20b0c3da898b183e1f2c1ce8c810ef2063400942c38032006c03589f1163e2bec5a4854f1f76247466088d31b9e16f42dd87270dea23e478a80af07d504360ca86af02190b0600d806b22ba2bba042c08527da00642f782bd9b4e2c92042c08507fe0bc415e82c10586229c15f839a8587006c6be806102c63c3c52342c187fe0bc41a487791ca10af604283ff05e2006c15e80178726005c1cd42bd810a0afc043c779002502161ff801b010e021415e8195031a26149f68b8301c207443c687910cfd0af617883ff069208244e1429785f20bca141c0190eaa2c941a1834906963cba047c715011e1c4a13ec76704f7162c4bc423d84c60fec966423b80322c94545801b1b5a37da11cc55f0ac20334516422f803227c45658b1f025a04a41f54223877e0954727420584220374324973e8387070cb5c879d039907e61ad9338839b00645448aa1164a0d64a0141c395223d3456641578c6a10cc5468ae1154a069c6998991132626545c8881b1032109c7c98a5f04fa055c656859c82af10cc4fc846308fe2c7435e82af0596224c1a7853b1d59050635e834306920d2c0fd8f0081e3370417880f1017e051c0a0801307f60d2410c86272416165a078c2f1039a58f41a440e38f6a10ca05cc3c30f85026e35d8c6a80e711b42a78e2e806b0f7c7fc402b939e16fa00cc7f900321fec015809b006a038c0e18073152a42d41ef88c7087101ce03986cd038602e44cb82048173006401a87fb00562dc40ab4073806a1fec01581c300e61fe400c80f101721a8c79181570b422e74160915482af070c01a80e307a2055c16340f18032070c01a802b2b92038c73a93d70b420f440fc89c9153a29d45498a97181e0f7c0d38cc708da26b44d98e5d0f4e154c75e8c1f116a206c0789133218e0de48018b4483f300d40ab80e280e71fec015803501c61ebc039806b04f621c20e9c01b00d5070e01a80e3095a070c039806b0ff600ac04d8a7d074a069c3fc8e430bea00620e1c7fb06ce244c01a80e300561fe400c83d10386204c4d641c3806a3e5c07141678dfe28e437e41579f2e42d44d6408188da0202070c1c3192101560c18dce806b1ebc438816703a626b460f8035199607e201ac0e12ea2055c1118055030600d4ba940e18136055c05c83e50fb6015401a91752e7603840ab8b648447335c0e941f982ae038416341d3806a055c070805507a2586a0b7c001077103860e9803501c205bc02a87fb0056060c2d08157017223743fc967300321304b1a41d382de1fec01585a1006a25420b7d73b00d6038402a815701721fec3fc802b0032060c4ed410b911e0a9a070c0e1006a055c3d787fb1c4e00ac04d8a95076618bc43840e1949e038417c85a100aa042cac1857303a601840b78f2a83a7042cac181d30b421fec49541d38216560c34e80450b4215cc2ba80e105f200d402a81570cee0eb45c287ad2dce0adc33a82368217038417c85a1006a01545dc8599017e14b406d8483131e1b7c3fd810b09921d24259410ba12208bc2f540e1806a293c05a95b70d3a275a01ac4ad03a601540ab87fb03f21fe407086d30216017c5ea87ab006a14c470095b704725cd477089c110dd03860e986d502ae5e0407041f980aa312411d87fb00aa055c05c802b03061f1c4d2881b13420f440fc8a59152e397c53a41f985aa330403581f919123304111423b80d6074c0ab80b90daa1fe400c823b03f63c8c16382d519a908ee02f86491fd5088e2a785cb10ea18e454341d383a6026c0b341d382ce12b454a973b00d6055c05c87af1996266c5f58e1f10e1044638e84c51b91043e3278263002213e4b9e40558ff21fec015809b00aa5cec0ab80b900323bdc3538cc880bb1eac385405580ba27ac02a81410edd015602a805d05f230dc3c9405d85f20154790810f04ba31c40e98395044604446a385710efa11747c780551e421eb432781570446043c12e81110efa1e1c24285732b06036c638857108ba13ec0e9871100ba098c3fa8621035614cc0cc829682231fec02a8f2103a6044411e80be8223168401583d100aa3c84087805d00d6055c0748111032a1fcc00c81570172242c664422380aa074c1ca839d1e42043c02e806b04ba05bc7858067005608ec14180bf044603a449883d10fe6006449387ca8507043c02a825d1e16074c11e423b80aa3c84087825d1e16074c1ca816f00ce055c043823b047b3b14603423b847202fa0e9c10f00aa3c843d6864f0e220174131825d027602d40a080670026088c11d850109fa15d42d281d28477015479087ad0c9e02d4087825d0276019c11182630282004c388805d0ae615dc2d284fb03a7121429987f90c410176131825d00ba5a8c9cb80130a52254a087c0551e42043c17c81470735043e02a8f21021e0be405a839a821f074c087821b8a0a13dc38b410f80aa074c8be810e83a715cc2bb85a51cd65d2a087c0672566015403387ab0c963dbc2f585730aee1694ba5405582ae01541c789eb028e02d409d818f04363dc438b810f09be49ec27b8576821f1fe414140558ff61fe40ab828305f2074c02a83d70056043c2d0840d0955043e00c83d1021e332c16342398222088e2d08d9a83a70bac0ab89eb1d223b1405f819303a6086c111838116c1) (ReplayFast.packedGroup 6 0xf6416e94fb1316262462e88b511f22d6c33385491b2602340ea8aef03f603a45d793428223004c384805d01761db4a3480190e3a1f1c4d3881902220da456541118e3a0d42059c9a1189e0bca02ecf710e3a02ec3b6801b022202cc5c682870f2e01741a8810f8c9e043a02ec0b30f2e1db47b88287171a04440a8871d0fee02ec00d8b1315720174193810f16350c9e4fa857906d6006c03581b31d222a8a118c8f91b6a155c5d341b386aa1ae43d9898b18ba4e6c31b8667132a20644c48b5b11a60b540ed81dd11f236d438285571242200c431889507720b2cb4384e71ade0bf409785be80bb0064059879b0eda3dc4143873701761eac329864f0e12017409d839b25aa4e54b738e5b2b3d02ce00c81110e6e3dc438e87f70176006c03580b30f56194c327870900ba04ec1cd92d507ae0ffc6f9933706a214243da89f515fa2ae458d8e45144102ce0888f7102a21c743fb80bb003601ac11880b306a227d45898afd1b5a2ae458d913f0a9e0d5431b86b91b5e29cc8b192831312264c4ca846f03660b8465e881b10321a7c93f8a61064e1a0419b43519a920bce59b8ab11b5e2aca059c1110e3a1fdc05d876d003601ac37682f127da0ffc1e785ef0f2e02cc18087c71342330462787b506960d0c0748fbb05e50c063fb823a85e72bd46d78cdc81670ffc17880b30a5a0d0c009834b1ee6480c11d423182221c743fb876d003601ac3cb86ab08c60bcc6f987f30bde0fdc1808f5f15fa08c45564301923a226c60f89930f8e1292179c76d00361e5c355846302221c743fb80bb00d614b46c093ed058e2bf456f91db1136264c4618b12858f1f1c4d082c3989e5e72088c01906d63dc40a887370e3a1fdc05d876d003601ac3768b2516221f1c4d0899b134a269c4508cc1119e206c40c82c3022218d431b863b16320b1c57d8b4904d216f417986cf15ba423c8018e0c85e700643b68b491e8a2bea163c01901762c443b687f71ee21cdc592801b0e3a1f1c4d088a1134e206416181110c6e2c6431a8b8d0f2e043e0878cf700250b0e00c8151003601ac2a78afb050e0b0c13282eb0c4a01743d6426580322adc2aa85570a921e9c4f8960104c90b0e00c8ab70aaa155c2a487a713e20e7496a826595424cdc2d38a1d03b607740d389210f99044600c87f7164a006c035871d0f8e266c46787371ee21db48c382d302220a1c55b82d515424b5416182650e122f02161c399024a17042628bad00ba1c6a15fc6af0fde3d4a143d3ed13522444357411180321fdc592871d0036461c169806b0f8e269440d899b119e2684660836b1ee2054439b876d0dda2bec5a482690b7a0494057811107fe32041cd879725aa1c241438b190c56160c272846f1c190a1e00c8aa116922bec592801b00d620f4355411180321fdc592871d0036461c0358b490eda04447b88737156e0b5455092d500ba2f0212fc6bf1ea904465d681110855046631d863d0231096600c93d504b22ada0f5c01915f62b745508959162102ee73580ba821b1b747e640bb8c961db43998713021a006c05d86db0cfe3e147e640bb8c961db43998713021a4c9c24d86b70eda192c39987130176097c26287f703d6006c03587b11316307c46985bb0a9e54f20f5c01b00d636b43d8898b183e30ac7e040bb8eda192c08681eb0fe60e2c3b681eb0fe657ec399864b021a1f3c33f90270db602ea0f5c7330eda192c389801b0d5e18740f5927b050e1b6c7e64287a64e4bca141cc2b14f1097e00c864b0eda1ccc3898a8904be069c141828725e50aa61d982998fca4804721428780321db432587f7164a043415986af0fe611ec1eb8aa12c020d643f24283803613cc29084de84bf00644f8864b0eda1ccc38984c50cae006c37687f7164a09a412f892911a23a2c76c89a515da1d34a29425f80322b74262801b00d62bec5a4854f04be2c646958d3504d3006400d806b15f6153c5a485ba84bf5124362836e831b07ac979410d8e661542043c01915421fdc3b68b251512021c0d385ef223d021e00c87f327da0a6200bc08507fe0bc400b8087069236ec10c8dbe810f005c044808507fe006c4c282bb057e3b1c9f6834b0bde021c5b98da6810f00640428017003602241ff8985057e4fb42f78b252ef237ac544401785e2006c1ff8087021a28ec00b410d914e04343c7408785e20ffc042834306c20d24104825f044a34c40438f890d5e16240c6862284bf46c47b69530810f006417883ff06860d841a48211069602141b5832327da1d543bc801302e607240c187c71342313c3da9601010d072658982831635021e00c801b00d61f6c5928b1f16225de458c8a890f922e940d389a30fca258c154872d07f1021604382f107fe0d240428f4b148e0aec7b68269050e0bc41ff8d3116da004c3bc93ed031b14943d0408585e20ffc0438349010a072415d8389114d021617883ff0736021c042801902c6327c092839d05e20ffc1a1834900364c0410883611a62087c34283d50876063412f84b30b5e0d4212fc01b00d61f6c68287cb1342266c76c88cf0abe3ef42de418d8d5e165c9f6859d09461de4241408787fe0bc400d8087091a0e4a043c08707fe0bc400d810d057e4fb40838d9e821b229c13480611af9021e1ff82f10036005c12f8086802f519400b4087821a4fb40c68109010d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201c3b39374839f5db4319414b979a351a09bcb8d0856167c6b08d470802004a045c0190eda026406b836b010e15e404b87f70176006c03586ed266e04dc6028019266e307c8fc808b19962a72045cc1f0f8e1f2c60f8c5d003601ac3ed86ed073a0ecc61e83b7076a2724a8087290d72011c1dc897702960b4c16f8001057e28a43f98669011637cc2228a931ac22a520a5c6b90f6626245ad8991172223e4382892103fe3ce4781851b0ecd04de00c933713ea2c4c58d8ab915461ae431b82d50f66262c4c4899518ba317c46988f91b6a2d6c40c93a50aae1c1405983b103662864b4384e909de19a40ed89211006218c44a82fd059616fc6b7812e8167155c2a482d51a5e076c4908895166206940d38a1c8133006404380970fee02ec00d806b0dda026405986a3266e3b244fa8acd16262c6c55c919b15460e7c35c86370f6634bc4c5898903b622d447c8b5b12420ddc382961c8167052c05d87f7012e021c04c801b00d602cc088898b18ba307c11086b9195e18dc4ca881913122d6c3b68acd1572466c16e8355065623e438281ff1242225409b8c7b12de30fa0a5c0bb0fee025c0438099003601ac05981111316317460f82210d7232bc4c9881b0f8e1f2c395872918560edc1a788ff02962afc2a4825f001205be0d380bc829702ec3fb8097010e026400d806b016604444c58c5d183e088435c8caf0f8e1ca43e583b70e561194423834f11fe32841aa8c2b0c6e264c40d8c5513222e4417d855b14f22d9c0d3877111b617dc05e863309220abc34941119b5e5bc2059cb13158a02cc6154099803601ac37680990222052c0b795071342313c352416f86c205bc4c582bc82e30d7c542416f983e088461586371bfa2afa0a5c9f5159a2c4c58d8aef0d7218dc2a4825f1d1e1ec49418445089a264c17282e310361a7c63d88fd0179026600d806b013227d45668b1316362a8c16b839f0d7218dc1ad91530f66262c4ca8c5d18be22d447c8db510324e946ad85490aae076c490869f11162254420959b1662069c8a24099aba6262c6e18d4f14e9021e00c80970fee02ec00d806b164a2c4404c9601183a231c0a580d7010e2b2a0a5c0192c021f2c4d088a115422c6431b89f1156e4cdc16a809d10ea076c0ee8265124206943e640d78eda4fb411e86ae8133006400d87f7164a02ec588809700d602645658c2b1342269c76c881901ae2b745be8aed06d20446312801b06c20ba40838ec5017e0d0c18d818f288d035e00c8b25159630ac4d3881901ae167c3128a891a8e443c32c9385156e0d84174807f0635035e00c8489159630ac4d2881b13423b644cd8b190c6e27c45768549151213547e1855f24ae069c70e8445019a031405e86330be623f403e85ad0d3e090417181d903fa20ea04cc01900ba1fdc3b6801b08562e34b1080d70bde1fcc6f9811115ba11e499e85410b3a179429980992b0656dc26c806725aa05c2088c0190eda035c2f793ed156e025c3f983d705f6006c3fb8b25163202ec58889f100d604441db83b502962bb42a48a670e52073a0a5c0190fee2c9405d8b110eda017421580d70bde4fb43f983d7012e04441da83b7073a2c6435d8ab71be60bac31b89f117823b1418f887b2a820c6c12c8a8903aa08ac38b87a1071e14d405f8ead01d224e44a288ad1b4a022c0b7832c8223096408840d780321db402e82eb0fee2c9408793ed04b200643b687f701760174592801b05d6043c9f68ab7012e10ac3f98df305f62c6458889f100d6052c3e587c7236e0e741db87290772211415a855b17823b14118887b013e2a2449c871701ae069c42b838f069a047215ac01913e20ee4284863715da15240e7807d0c56219c49c41cf8c6e1aecb8796fb05be28a20a5c019134a206cb5d411180321f940d38a88821f006c03586af057e098c91c839d0e2e04943e584c5124616fa04bc76d0036044404b8b8d0da2043a04bc05d0eda193c0a580970da2073a14bc2b5025d025e02e811100221db4215814b0c9e1fdc00d8d810d9e355404b8df326aa0a5c5e08f8e839f0dbc355411180ba052c3b6864f0e2a006c0888a3f00ca4d540e741118c9e492202ec01b0e720174088879709f2330c51f8baa8223017438e87f70176006c088823b050e1f1c4d087bd189e0af66e18326850f00645928acb15122d2471640fb81f611bc405885082230064088805d0e3a1fdc05d876d026e0af41b18b25159a2a2c6e18ec3050d0d8e00c80bb0fee1c7402e876d026e04443e389a1189e1bbc5658ec3010d0d466fb8a78857b00643b683d70fe617bc3fb871d057a1db43f985ef0176373c49b898b046237dc5fe83279b5e2a12118c0192d7504de00c801b00d604dc1eb87f30bde4d648cd8dcf1bee231c565910f156d04de12c81372f3a262c4c48993132a307c5ad8c5510321f1ca6f8acd16262c6c55c8c7b1b261a0435c863703fe0b746b1823122c50a1e4c58995183e20648de9538838715cc2bb859f252904de00c8b251596500c544411180321db43fb8f7100ba1eac32981370e0e1e64088861d0fe614cc5058479020e19c42cb81c3017e05942bb85b08387006406d85b0826f4cb430f81370fe602fc1eb80d90385044600c879b0f2e1c24329863500ba1c743fb80bb0eda006c035801302222c945668b1316361ae4a348ab906aa) (ReplayFast.packedGroup 6 0x2120e4c6af080a004c3f98109039108ee23c859c83831fdc00d85510fda016c3f687ef080a19240e0818304751546a068084864b060c8de4085810a006c05d81f90fee2a8c3da898b183e574c466866e810b006c05d8a9d010a2a6c35c83250fee2a8c29fc1831c910c9699c80ba810b021419245338c7e49c4a2e43418c7e1d645f043258fee02ec0fc8b931545021654e801b153e02ec4e481d306d61fdc5519339010a0d0454787250e4e2cdc4c589891326307c5ad881b0f960edc5a68325069e217c29987a712421c140ff832b07c6105434985f30c5914ce469894f22760b841f58086868302ec55193391ba108163da80ba816f15248e387ca812b1b3c174834506824e8c19c81931c02004c18d83fb016e02543a58c98812b0d841fb8205016e4e0c033875307960252298c6bf148514be36882110d6104663d18118818f0b54063452d8be238a2293c2592af9021e3d380868a4b1e94538433d80ca2f92047c42b011d0ce619c833c8a0f16cc2f545058b66189a280c5b30bcd137e2d984de829b16cc0a644fd8b661882035c5d300d513e62e6806a89ef173c03544efa87201aa0a3c14700d504f609e806a89d3171403544e78bae01aa26ec5db00d5136e2ef806a89af17240354139827201aa264c5c700d504fe09f806a828b051403544c18bb201aa259c5dd00d512c630b806a895b137403544ab8c2601aa254c4d700d5129626d806a82331e9408c40f98962461203dc54900f503de07c80f68937267c0454215842a035a194c6dd0651078640b81e088a313ac228448d8a921ad219ec33d11510d4e1a989ca844f1ae48b1401f803e089a019c6db006511fe06e8cb4822f045c5244023804628b2010c021145111ee032976e88bf1b5c49243318c960cc220dc2f11e2510361b09726880f0f9c51244018ee64d1a1ead0a7039d0bde2f09172829f0bdc0a742cd89120b321e8cce3086500f600d803c871b19241c643cfabc206121dad3d303090eb64c181ce871f03a47dd438b8baa01aa0e2c6d104224d1c64187ab03890e262978e510f160b141a443818b3a148c684848286df1eac328821928410da63268106862f069c1af8631062e10a20e1c0df038503561cf956e8033006406a4367803224ca1b2c019213505a600c816881eb006407a436380322d221a6c0191a150c9e00c8b5880e3006403840838032020a17ec0190add01be00c806e8583006487442bf80322e2a01ec01900790af600c84a8856b0064bbc428780325ab2137c0192065099600c95e484830064b00423d80322e82115c0192969086e00c94ea83b3006468f41cf803227c20cec0190b55061600c8b1e8303006455b415180321ff20a5c019164904ee00c8adc826f00642d7410f80322bea06cc0190b61035e00c8aec81770064550409980322a2204bc0191631022e00c8b1080bb0d5461c404b8032006c3fe4047a62215142d6401b8dda02ec3fb8097008e017402587db1a0a006c0358099011608ea04cc02313ca27a44ec89dd0d723b92045c08b15d23ef45718a5701b22b9a045c08b1faa17c42f9825f15ee1ae46d7951b1d1e262c4c983b7076a1134004881b00fa3ab2045cd4f1bee002449b898b0c5a18ac3da841b0f9626844cd81851db2233c42094530b7623bc530842d2035012e00c87db1a0a006c03589f1164a2c4458c8afb16922bb404580991c06035ca298445046224e449b8cc1183e234c30191b7009609a206bc90f17ee3b6465e89371342180c31591b700f9021e2dd85c103024c9202ec05d003601ac05d87f7012e011c043855b01ae43144c58c1f0476332c08740d780322c945a496011b662a2202ec01b00d61db43fb80bb00ba011c04b808701ae0bec2ad810f821e36b46d3410f821e277457a878114fe1ae46d7835f034e37dca8d899113265a1c2fb85f3076e0ed45c88c5510360ee419b8633108a16b403e877109220aba087c54f0be237dc4e28a830c6e03666d7808b131605dc6e740d780320bbc5928afb16922a24143890d034e10ac55b8e4300fe0d8498e4099876e1972045c7291b9e372449b84e50c55021e00c8b1915ee17c46fb8a84808f025c02e87f701761db4043809901ae022c17580d9026e011c7628259150a2b6458d87b5034e0b344df8993073a206caa0831b063e18cc115826e81b3022c3b6805d0132035c04380970fee02ec06c82eb171a37cc00987f3247217bc092810f05822c4c4948c4f0221036600c861d01b21504291965a81b31db402e80990116006c3fb85e50c3a10ac05d80d911ce165c23c85272b06117c283814a81b3187400d87f70bca026404596210eda017421580bb0276019c06c814ba5aa0baca7c831b2a8208ac3d0413b89b2141c29984a308bd011e04c808b05d61db402e842b171a1fdc05d8ec5026e052c023857708ba4494ba584fb04c61abc009813b0fe5011e04c80d701761db402e842b01160bac76287f7026e052c0ce8087280e025c12c87b3131631746578bc10c6a58845c6801b0fb61bb44ea84010fe6004c1eb8509008e13dc27e821b027714cc1c78590808f1ecc4ca88191326206c4c48b5b13222e444c58c1f18ba027c17592d500ce53e418d954102a204ec0ea822b017e1e8407485351d6e07fc10081cf0cd2011c340869522c5011e3e587c7076a1ca402383b912ee)) (q (ReplayFast.packedGroup 6 0x88c2d983d7052e0992111c8bf05d635d43d684db0966019c0a3847b044638042e780828b6700ac2c48433030a1c8c39080bb0b6623244d781c48ba72fdc62f821a838b02ec0e787e1188a17243aa875f0b220cdc0e2966a8b934c444db87e08b671c8c39081cf1db2228404c821b819e0d648178e1b0fa20cdc33188370ac5063e2ad83670131049e0748da0800f195c01581850b1210cc15a87230e4218e40e785b3000e17bc2fa86010bfe172405d85d307be086c45085d5024e1a4c12488750c7215342a585d700a6119447b88651af204c40c789648baf152c2a68639074e42141bb81db117200344b188f71af1049e450834f024e42140ed885c8bab228431c875f10ea41042a685d4843702ec0c281cf116e258410d83770bae0e9c5a8421b81760dac0c281cf0492092c349885d069e03441d3821b024a13dc1c584b32c1607148c245d3817610cc2ff8601030a18e41b285d28baf0dfc3818125098a0e2a2eac1cf0d260bf41a781db2109174e74283df073e26bc4d68875208222d42a685d306ed172621985ff0c0217d42d981850c72073c1ef85c1012e0d944dd89af135a21d482088b512be15342e485d38492092c17e45c986ee35e41d18d228b8310cc1b185f50bde0bbc2ad80830acb1eb46ba95b71c0213dc26d84b3001e25240334007830a1c8c2c4802b0b660dac31c85c1000e172405d8565281a31e4368949d1efd173e25884ab0025084e2a482131c390cfe10c833f1e0a020a2b2c433021e151c1ef88752929049e0688ed9114215943319084800f001c21940d583020fbc1b580d5144d001e0c087230e4218e4093824b06f6001c1f781cf0a92286c4d689b3116a206c1bf8b470c59049e0c083ef0b9e1d743af86f306f6073c2a6854b106e201c19b8127074655d22e7c1cf254a1fa441b89b326360cda2e0c1850b12170404b45cd8176172621985c787be171686680988b8310cc03a8f348b6716cc2b5c43306ca0b5c05d82e306d601c417287a705a63a144d78ed90f5a026468b86570046158c060856a8b670b5c05d836b00e2156c21985c11366206c2d982308b833e5c2d9c5ef06c616c66ba81070105063e45e837e8057195c15a80d70b121c7401584c10fb208bc0ca818f0aee15cc27a84f900d606440b18fab246636fa0c7c4330afa0f7c0c28097137626d440c89ad116a0d941ce85af0b5615c40c784f70bde14a42d8859f0b1e026409d8dc721ca1aec1a5825901760c4443445b18bde10cc1ef8185012e26ec4da8819021e367c0e5878b027602640d3842525520b2429a8d8a831f05ac2be839d024a52dc8b28f1b06f2086c0c7818105a60c4c1a1419589821f6432b85a70b5e16ac2b8819509ee065e2f690d4832b15f41ce84330bde14a40ca8da30c46163404c8b3f144e0964aac4195886615f41ef84b1032a065c0878c7f136a20641ce8099006a371c05d834b04b20c441a145af89f2555c03545aba04635c43dd84f68b4f10cc26087d9073a15dc2b984f500d6058c8b284c100d604941a6857d07be169c3f18181135a22d463c821a89eb408c27a9125241213dcb488fb302c63bba2d3c4c100d60d3409293b30fc508be26087d9073a22fc9dd822f0131168605d81811e46459a0e5c185012e0d940e589de8b2b1944a97422f886608bc1eb83e907ce09941158595135d08ae26081850b420a5c04b822b1e6916861788185021e277c2d380968b2b0bc405d83590982228470a93930b2a043c2d085a79b8219440a385a5914e367c27b45a1830a18e404b836513be56d44d6813b12be345422984c50aee1c0c86a8f268b2b073c17b813b052e025c1b286bb261e3234939846a852f37044aa865106de12ac0a38b82845f02ec26084331f2623145f587e3045717bc1a684f709ea4482015c589086617d4115802b07ce1f9c03ac9b3103608c2015c22b0cae0ad406b802b0b1210cc0c287230e4218e411781850bea1f7c4d688d3099a01d42be81cf0b7616fc2ca8557034a0a5a2cac185099a17d43ef93e7135a14e4469895f027616ec2df87030a9e049411f810f05ee4eec7e8422f845608ba2c8c1a5033e2942117c589086617d40c28723039e31d4522422b8b120614391822b0de210cc3af875d0bea073c2df88d3126e2912115c1850de21624219875f06ca1d743aa8657056a00ac2be85f50e461c840e7812504560f5c1f48265186a26dc34680bb038a224419b81a5076208bc2dd892d10322cc2117c2f1039e153c4908dc1021e06b41b788a6845710cc2fa81cf0fc626cc40d8a44838b02ec1a581c5045500ae2c484330b22162421983df06d617d40c287230e4218e40e788b511a6165401586f70b4208ba015c589086617d40e781850e421c8c2ca895f11a618e4015459591a617d42ca422f8b7a08bc95245a18f4e16e41bf402b8e0616ec1258555005516563ae875f0de216fc095812914a10cee46988b521b604a419d4591935a227a2c4c6570fee0ad2117c57d05c608ba2b7c8d30ade160e26785ba8adf234c47c915d05c6273a062c0c5004515ae6a886548aa30ba4ad381e71b7d07263eb9722837b070404282e900361fdc0c18017056a2c4c59089f5159a2c6c35c87230e4206f435781c90ef22a2c3f9835f07ae31ec3dc8bd31322265413f8b911032224c21382cb0eb60a8498741bd837a) (ReplayFast.packedGroup 6 0x51c1788369017e107c189822b1f21107e1788dc1149e051c4378b830b9e585c1c58479102108ae25993ba826b043c1b195a28237193477a40b98c921b2c8a64035813204d40a580070116021c0c2871d006a02ec05c88170afa046c04b8bf92d21046e045841f07be069c6de89bb074626cc268881b19f100d60d38135029606143ed8087000e022c0e7871d05f60d6401a857d0ab237fc08d8f9307ae099411582f1051e26bc4d6809706ca22844af863f02be359c00e415f89c6057c815411b826a052c01a857d000e022c0d381cf0e3a046c18784ed098217d49f388cd06c9156601a857d030a001c045813502960bec0d381cf0e3a23144658beb103608ac2ac8cf9023508ae3ed818507ae099414780971e6e130411593bc8ab30d640d38dbd119a025a01ac185000e022c09a814b06b2069c04390e507be0e7c01a88c7118a36f408788b517d6025c1bb864917f21b143798cf70fce13841a644d1839e1344142801c89a30f7c04581cf083e00746e3827925b504d63ed8134883f318412c430f873a0ecc3ec814a82370ebc1d8801c81cf07d464e87eb0d09021e07380870269039e043800701161c740a580e7023615f403882d7017607d440b95a70d064fe4007411b886602640d380b901761b7416a818102363104875867f179604ec04b93bb0fb213046908e5d021e0da48b4411b813202ec1ac86dd034e06140f98f0b0fb20e749dd845917f21b9404b889d1b7a2fac1eb8f370455039e003814b010e10cc04c81a70f4e0b4c04581cf0e3a035c08d80bb05ae0b541ac80cf0afa060407381d503e6107c3ec839d27760c3c27188a518be2ffc46396131bfe007220fce3f0bea0ffe26d824c81cf02ec06b843301320ffc9dd87d901ce38fc36e83630bea19fc3268369028e02fa1ffc4331c7e17bc2fa84b317320ad60a384f68427051c035411b81ae001c0a5808708661e9c04581850e3a0e340fa809706ca046c2be80710ab23a1208dc43307864984ad380c104ca15845ba89ba810f0b4c003808b0e3a084c0c0807105aa02ec0fa8087029602e445f83c324c2544c3a883ab02360194ad240878426060416a80bb000e022c0fa82e105be0b7403881d30f4e06140e7871d0dba3274342843b0fd6035c043855e8427084c2f782b5000e022c1ff841f00a7014c239c7f70295107e04580bb000b07d41b0800487ff0b4c1ff857d05ae318405d43ff802e370488493ed0006572cb0b4213856a0b4c003808b0e3a084c20f80bb05ae15f400b8dc107fe0da41a18349043e08a4001868522d211642b493bc883f084c1698007011657e445187ac8427074c04c80070116035c10980c1019e57e405d42b58132043c1b187f705690cce40b85151d850ad60e981a7029624347218181074a005c2be428f8c923702123d5d713bd057e11f93bb072504d63e28150810f1c9c4878ed9119e26847658b4d07d6217c04340538f8a1e9c3d28ec105aa15f400b818080571fdc219401d80a625b4398400b8f4e17d461387de800f002c3d38007005606142c484330cae0ad43918721003a091c16d8135135e3b642b080cf013104d617d81cf13761f849888c450fc6172415380970ebe16442fa833710c2071406883b1026a057c46342478e3a061439087230cae0ad42c4802b000e002c00e855b0f4e0b4c2be8433017622fc123828f24c2544c060811b0ac2560c4878beb137631fc3f18097021e17bc04142a78fc21d7c103428f8afa02ec1e182d304360d840b28125086606040f88067096617d49608e1e849b12cc0334247800e15f432b82b5078600ac005855b05a60c6418d83ab0437393c43780e0840f4c446228692803b10cc13283d70ab61e9c169857d013204bc05d82db07d20f9c71f801d0bea17fc20f8134803b033c1ac81a707d20f9c71f8d39165617fc48c801d076220e2097c3c3186a0eacaf6400b8cae0ad4003857d005606142c484330e461c840e7812f012e002c2a68547040e09941f283e707d2026412381a70ba60d640678855135a04745ee828f0201081e1038181030a1624219812f012e26ec4d78ed9114200ac0978657056a001c2be81850e461c840e780990436091e05d83c30aa1081e015800b0b1210cc0978365012e001c0c287230e420c8c10385ff0fd226bc4d688ad12be091c12c832a848f10cc2ff854b0a9a0d9404b8185039e07fc41b8807066e222c1538b9f0a1606949f342078a96153431c81550e46073c12386010fd226b44af824d03fe201c103424d8c021fa44d788ad066603bc04c424782aa073c4ce94f50a8e152c390863918a636ac35d865f08e6237c47188f110ba162c2688247173e20fc4b2400b8b1210cc0978097000e00ac0c287230c7221d44d789bb0866061404b83651fda17fc30085fb0c7223e44a5887512c205541f283e70d261a3444488e10b6609340da800b18a636ac35d84728b671a4c4788639173e35e400584311b1e314a0aac5f50a923fb2097c007005606142c485b30a9218e48a08549086617d439187210c72073c2b08875125245740aa846510ca04ba0bfc6cf0132033c4d880ba825f152443a8929135e16ec8ae86f1014604bc0bf87e88b6700ac0c2858908661c8c3908639039e16cc08783630a8e21d449c89af25f2444c5a887de8b67195c15a80070afa00ac2ad85890e3a))) (q (q (ReplayFast.packedGroup 6 0x1b0c6288576832b06143fb84330132069c0148339073a0f0c007857d0e960f7c6e38dbd118a025c5f58bf90116227c0ca433980560ba43ec8c5b0667037caf64315894a16ba015c7f704ca10cc0158735030200a404c81a7062a355c2604315830222fcb4887d900e215f41ce8dc7118e231445a8beb06f2387c09284a500d5065e75087ac805700ac0c081970982387c0e1c9b3103617d4118419783020c5419981e1005206041f2818503861f8c70f89bb069a13dc04b830d17aa44940cb8576866706041f285ef0fc6078401481c3062b043c15bcd870131070e4da88190132069c211839d0fb2070c62d41e18e8a205cb4881e10a2a1f640318065062a3ea2014c7f7005105861af8a8281034f1c546407986be29ea01bc06305d200da014c079010200a417b804504b20d2c2f0806305d20adc3d68515067a053401b411f8ede4e62040c07900c6096462d897a80530d2c12c802905d201e42f08161023e0ce424e83cb07ae0ccc04083468667018c0749165066616bc254893109ed0ce61748f1d19da3a8436b833887970d7c5468a7f15062a142fd86b928f90cce1af8a7914fe2a341ef8ba2823f178409b811f1a8d05861e580bf826e15ca03cc25905d20d2c007831b0632037c83e402986960964af38f0b05d200a418d83cb0ae60f0c2be807903a602fc09b402984b20d2c199802901d20ba41a28081841201fa03cc259066610cc1ef8161086604ec12c8333005203a463c8097010201e2014c34b04b200a4af38f0b05d20f2c06f806705ee047c03f43cb863615dc229800e80531fdc014411f8412047a014c02902c3043c0b0833d89820964174834b008a0adc1e1814d0aee3544892810709f20d1410685ce829b0ba40a642b784b20ba41a5831b04671f640c9c0df18b5058612c834b017e01140b083c30a41058612c80bf0696148412c80bf05d20d2c0a6c3cd00fe08240bd83450466064c15b840e817f0ba41a5933b06360a541e183cb1e1600de2b985771aa22dfc0838c21029a02fa014c43304b20d2c03c857905d222345d183d707be15f41e18c4306360c640148161006e31e4896836480f315e41a5833d098204dc11e91250b5e01acb6e8079117d0cf62608579086604ec045825905d20d2c18d833d0aee0f0c00791250a0601ac27c81910c52367c91085a7039517661b183550285175e0c38eea8bab17d4752420b95b627b410545d3948a168e2fb869287c30f8445745899c1e510c3c48c628adf019c785857302d61f6212ac3df0fd209544d682451f3d123e24783948ad350dc1bc8ac08ab31b74b1d452b99f6052a291c63503b21c52290c2ef140201fa1fac13f1f46051a100c3f50ec608044a345018ca23a72279c7ab028e0e62235cf3908d61904403446b9e721a6434b820108d511ce327877f08e51346268871289c31c4c95984d1894a019a25dc7df1bd218aa250c637012d11ce2568712884b192467b43ef8d7e51f21ddc4a509f10ece3aa937e858b04fc03542bf8a9e4a342a2860f259237e46c642a99572005c5664299a7760e52142c54909f109562a483df0fd226b4469848d0add08767d6867284371514520420f8c921b1462541cd81161b7408d867f0f5602fa073c6dd01cd059621d8956810f1f64039c3cd0aed00761b1813b00e6043a003c01d0866001c01c87f7029606143928727010d05562dd90f70c59021e04580870fee052c0c0809903de15f452781a704b20be40aa82a9017601fc733839d053105563bd87790fda2db4009408781161fdc0a581cf002e15f461589a1134a269c450881b1032318405d8099039a069c1ac83bb07b6447c2578632807300742198473000e021c00e84330072055404586dd0176061400e843303a600e404380070116035c2a480970c7e1c740fa868508765bf20aac1d301ae061404b863f076602da01cc0070116192400e84330e3a1b1481484010ee619f4a2480e10a4600e2070c21d0f41016e38e838c8073128427f403585d60f0c45f821b0a560594280401d803a001c045871d071a02ec3658649006a1e5402d81810d5a07ec10e85a321d6052a01ac71d000e022c01a801d02aa0e3405d86cb01ae1f6c043820f0eaa368c0a890eb023607540708255042212ec06e8039069202641eb8f11219a15f212ac08b0e3a0e3405d87db04ca3c8c3f089af11420c1c1ce839f0afa0be4712420f8d9619243d0867d0fe251220aac6cb0c921ddc10782cf0d661e843f8867c803b00d406b87db010e001c04581850e3a025c1b28155003a04d40a882518c7e1b7408d82790bde173c79a82cf135a257c0a3828509b612cc3eb806703e6095412842858fb201ac9dd84c509e61c0c17c87a1047e0b141cd42798dba046c0a3819f8dba13dc1c584db09661384b0580670a420b44116401d800e021c01a815506ca025c06b818504f215f40c0863f0fb6022c0e7871d057e3a143e289af135a26d48208875116a257c40c819f073a0e7c14283a30fb202ec26d84b303ea019c128801d047e40aa0cfc3ef033d09e62be80070116021c01a8155030a025c31f83650fb6035c0e78e8507be26bc4d689b5208221d445a8819057e1f140cf839d073e5c8405d419f8a9a0ddc1bc824904f2092c41b88071122259c43182cb0e621094027819f026105560c2809702aa035a115ca4f1b82) (ReplayFast.packedGroup 6 0xf34702826d0cd219940ee820b06121bc43d385ba867307e43da899318aa537c4c48beb182e4c2c3ee82b11036262c62f80ed0a4e350c92182ff0eba29145cb4333817e00a409b90d5067a15c218ac13f067a08f2189ca9b15262a5c54886bf0c0a33f2136ca9f15262a5c54e854f0c0a33ba10fc4330176043c2be82c105ae27f20f6c605158241141cf83df0aba16dc2b441e1952e181460741938aee449403541198fb20f1c9dd90d50ada456c11a92cb09b2004c1fe819881db336476840618ae64354030816b078a27cc1764061a25a2f7c03082ec8103435419e403782d6058c19e85768057262c4c48995116a2fac5ad8cbd1032305c21089f9162a2aec5678aff07a20b7437c83770a9e12a419d928304e60462014c7f70102064c007803705ee12242f0833909c60f0c1ce802b00521ed44c589891326265418a88d317d632f440d8819043e03b437681e1159e2bfc1ed898d0a9e12a40d38f0914da18c2076cbeb05ee03b458a8acf15fe2c8c31c854f1a2a12a443984c506e6170a076d30b0bd61d543ee86cf0e960c5a040c193001e00dc17b84530102178419c83c3073a00ac014857701820c4c2d784a500fe06b46ba87b5132226244c9826d17222fac62a83d729be0c4458a8a8d159e2bfc59181ed07b626340d386b9023a03a4076834710fa07ecaf9431187be56b4adf426d931226545f58819084657f493e8093aa5656fa01bc0810666024c0228036829b14e42f98630806f064c00785e107860d840a680368127064c1e1800f079202041748333071e00a401585e106721ed44ca88191326206c4c48beb13222e444c5895f0af20c8c271839d01260f5c1368311162a2a345678ae1164607b435f83dd07b60d0425a892f0c222d9a188c3e907ce0f7cae1954b2a8629e45bb86bf034e319403b888f2b7655246d585b3036a2ed2136c3c3001e0f24174838f0f5a09b43a585e106720c441b785770b9e13d427c438f8f5a1d2c2f084a50ca613e408384b10b9e047c2e895628127262c4c48993132a22d45f58c551032537c210842324fa49640d381a5012629e2199c0810326003c2f084e307860e740158029026e351c0d6826d0f6a0ccc3768989197a2fac4c588d3062a087c1c781e1a6160f7c0f0851b1ec22b02199c989197a2fac0d68315043e0ccc1c7cacf15c22bfc1ed85f123b649fc88a8469022d0cce1eb930b0bd60f7c3ee8f19071e2b0218ac989132a2fac40c8d3f043d09b62f081e5062a15ca10fca7f14f239c454641e187d20f9c1ef8693158223c44be40818fee064c00783c3005600a4040821f05ee34540f084a4843f02040c983c319fe003c2f08339073a00ac10f826d162a2a341e88bd284db33fc507979c843f02040c9800f0e820f0c67f85e1073a00ac01484a50b5e13e403585770ae617bc0c8812509f604dc08f85cf047e4fac35b87b5132a206424d95752ec502060c983c319fe003c1ce802b0052020417b87b5131226545f58819043e26ac546421f98fe34fc53f408183260f0c67f800f0bc20ce41ce802b005209b40408391043d02065e9808084db00a401581930786003c2f0833906661d2c20584e307920e740f2840f1aea09b4188857709ea0cf427c84ef0b9e368c1678b6a86230c440cb440f885e1ed44c98c5529be265440c898917d6262c45a8cff081e126e5e98a8c881f586c3f086012cba108421181a501250cce67f81370f6a26245f58cbd03ca305c207821f95c21afc58a41e583ca15ca0c9c21f1e16064c199423394f2172c56041938326176c10fd69703271fdc0c941e787ae4b7467f4193846617740c941e18f6a33fc4c4899317d6206c60b85ed151a243455d4193832608cc0f0873f250a15cc2bb84a305de0c7c18d81e7043e1acc6df433d80d6408c27b42338326037c19e82f700ce516c0c981e1067a08cc26085a71c0a00ac014851519fe126c4fc8b23151a2aec5678b1d01c637dc16e898b131217dc2f988f920162d6c2ab81e30655126e2d383cb135e313c3d9849b0d72111a2d3cea10ee90cf62d3833d046517b62548c888bd756fcad78c168b4f00acbce898913262fac40d8233098217ac67f84a90b4d17ae28a82328bcf316c3ec45e5895218aa2efcc5b117d07962d785ab0ae1064e0c981e50bbb0ccc78541e583ca064c2edcf0b0e86297403f45a7982e2fa20f2c7f703263c2ca2d81e48a43400c2c8862c83cb064c78581e506670bbc4a441e5805200ac0c984c1102e3c2c2908333008a3a84177807f0da20792290c1930a2b053c03f45038f6a264c62a94df103617d42fb85f314a62c545468abb163a069c756811d024603ac24881e31e0512a62f885f515fd103e67f8c1701022aec2e58afe879b2b5c57a91f516190f2e2fa95be870b0a844c48b5b131631741c2892110961c844f182ca872333fc7a743338f6a262c4c8898913262e445f58b5b18aa537c1998abb162a2a345708acf16462c7477d86bf05ba0e44857834103fe44ec490868c866733fc60b419383c21f640c9874b08b9065658a913f1639064e0c98576805700a40ca802b073a0f0c00787d706720ccc2298ec50aed0cce3fb83330af90d366e38098866710cc7628577013244946e3834d2d6100ae0158195067a0ba4199912c867b516c785419580560654af38f0a8673003c1e1874f08b2)) (q (ReplayFast.packedGroup 6 0xd3c0658830843718e44c482d510e6262c62e8d89132a20645ad842714be0e1494b413795c210cc699899310363ab429d85f715760b544c58c5d162a1afc6c481a7029a26245ad8991172227e458e85030e0a078c065929710da57ca044c0f1003a022410d808b0bea00a405d813b0af202641ac8137034e370444082930c6a194c04b809f0d763b4c6ed82f10646069c2fa87350a8a1f8c3ef860b0d1a0f5c3aa884f170e0d241a1810127761f5c11482250f4214d427d86310aee24e40608804843700a40fc80890e6a03c400e87b51312264c5f5881b043e1f8c3ef951f07ae1d545c393bb09c60be404f821b05260d241a18229044a12ea11ec2cd127d086e0fc87b513122fac3f1899318aa537c66c949305fe086c70f8a7684371ed44ca88191326206c4c48beb0417068c35f81a72132011c0348337105e07746ff8dcc811303c404485f5003a02640d381371bb637040c28f37012e19440f68f890a5e141209bc1a70bea35340c04089843e00a40fc80f1003a1ed44c48beb0fc61f7c1eb823d1b8204dc04490d503221414284821b041614bcb1c421b9bee29ea105c02903f21ed44c98c5529be26245f58545132a206440d898b18ba156c35f9003043609b46e082f1005207e43da898917d61f8c1eb85730416163c6a9408985e20e6c0e88f89114e0224282421ba006537c54f8a750436068c0d38841066e1dc43188dff036d04de00e802901e2087c0fc87b513122fac3ef87e307ae08f46e082f113263154a6f854510362554b3985a92b9a525c35f9003026e082c136cf0b0c5a09c42c8420b805207e43da898917d61f7ca4b86350fc60f5c4ca88191326206c4c588d318ba1f142bb843b1946199432a81dd04161bc40e88dd50b7d04de17890d5026e0e6c0e888a6847b07e43da899318aa537c4c48beb0fc6206c4c58c5d1a863364a4982ff0d7e400c6c48cc9043629dc0d18336843f17d407841ed92aa0fec1fe810703d7502c2ce41cb899e200a09bc2f121aa02241fd886f06de120c1e3915b0b3903c601484c1013617bc0788433023f37dc54640f1803a00a4260809b0962173c08f85ef01e201d409b41b7892e125450f41378fbe1f8c1b283d7026e099208fc4c104c6047c39a84a5277903c601481f9003a130404d84ab096217bc3da898917d606dc2b985770b1e449419e82c50bce0f141c387ad01e2051c30a94912c3506de00e80290982026c2f781f90f6a26245f587e307ae173c86a833d0ae2163c0a982f1285d054e01481f90f6a26245f58cc90a2504de1b78dc0813713dc27c90d5224a15da00ec029003a026c09b8aa508660c840818acf162a34041cf898b0032292a09bc09b003a00a409b873502a602ec087808b0afa0d8c16b839f07be3e5c97f89ad1d06148a0a9c1370e6a026c00e802903f20c4c3da898b1312264c62f8beb197a206c511930b182e570caa582b10fba400c0a98019060e0c2c1ce815d0fb23c2c824931904e229420a9c2d30f4e50dc16b8b792aa904de04d801d0052087c0fc83130f6a262c4c4899318ba317c45a8beb1036288c0f6930b182e11842a2875d2b86552c35f8d890a41026e04d84c1003a00a439a87d91e0e117411e409b8982007409b81e4803b00a400e84c11e16026c0a98aa508662b8457f8d01131232f48fa8b1d0ed6193c95941539e1609745a084c1005202fc09d80bb021e022c1b185230a9e38e40c082f116f23dbc6b68096817f130478583c5005207e4601930b182e1d541eb87d2813700747858271098200a404d8aa5086627e41908b23162a2b8457f8d010c7212a435f854f0806262c4c982d905b6234c40d8cb30b7618b40a983ea813700742f08029017e043c1b1845d013604dc2ba409b8132026c0d383d727c502fe00e84c11e160f1401480bf03f2300c60b83d726161f7415887b51326206c4c48cbd1316234c1b581370bda15d42a78df90bae10ec2de8693024a21841ca84c705e20ce205fc01d098200a40fc8c03182e0f5c2f0809ba1aa25d200ec02903961cd43ec839d27760f1c11780bf027610cc087808b06c6153c04d80c10aee449417a8097198e07ac00e409b821e153c1b18029027609b419182f116f2025c663801d8c6e41fc04d801d07d20f9c0db8d8e84db16840c08d83113902fe11784fd03f21ed44c48cbd017e2b8457f84a923ea153c58e88811c6d02fe0fc87b513122fac1178c1726160f5c3aa80bf026e044c86a915b0ae2066489284fb2e960bd41318485070508be252806b028b0fd40a2876e839700a4136813b086602ec087808b05820d8c0e5822f0a9e38e40c080bf1b8219441788e0101b602d404c8c5b061e3fe41eb83490432229a117c26d01160c5462d822e84db00a40fc87b5131626244c98c5d197a206c1368aa513f22c8c58a8ae115fe18e435f8d89056612a4801927f0a9e100c88a80ab231e201c88983b8856709b45918029154a07e43da898b162a2b8435f863915fe262465e89911722317c18a85e7073a0acc06080be85672c543e883090f4e0b5455d803b163a34ac2368bd10bfa1862136c0bf018200a40fc87b513122fac1998c1707ae4c2c3ee8755132a20644c9881b197a262c4698c5f18ba1f1409b90d50ae210ec19c82f1072a0e6c1ce93bb078e1f5427184fb13e6456c4538089056612043d086a90d6e) (q (ReplayFast.packedGroup 6 0x7e4030801d09121ed44c5898918be2fac65e808903c2305c9858a232a960ac43ee88d31f2e182c56091db0a9e463c17f82ad057d022601481f90f6a262c030898917d622d44c9881b098200a40368f971c3a29e2036c5ef1c1256b427b83df2d85018600e802900c22a94219832101c6022417b8a8d277602040a78f0b1bee17bc08c82f916460974076806d0edd053e03084330112007417b93bb0b3e44343ec85730bce10ec38e80db0b2a065208cc1a7132a20644c58c5f18ba10cc58a89f90bde17dc2f98e0f163a1ae4b438d89043e09b455d82d507c2402c89d80b307620d3a040c09b01010226014806106422c5407189931036262465e898b11a6317c552801d0912156c57f80890a9e476c25481191646053c4408b1d0c0611bc31b80290642038c4c9881b1316262421989f9154a12248c7887305b6200c54688ff034e5a1c978414f89522bfc21991db0a9e27e42448abb05aa0a6c67985e5034a143403e84e50b75046621991db0a9e2c544fc8639231e23e416a82db157600ec58e860308de200c34f88ff11aa18ac5cd853d0e420652044c08917d1018600e802900c2022c08c82f70b3e4eec0a7809b0bea06fc39a80970ade09740a989af136a22b440c81cb08360a4c63e41cb84e218dc2fa80bb039e3c8c132818105aa375c71c870503fe248444a84bf0131054e3f187df07ae1d545c3414f803a046417b93bb0b3e01840148007030a0b0404085f502a626bc4d689b5114222b44af881903960bc46e0941f06ca1bfc11f83990836435423c8573178e053c08341cb8bea061400380bb039e3c8c132818114be0b545f38dd71c7235dc074855717aa025c1b281ff07d659420a9ccc91e6a060404b941f1b8102062cf80290982020208cc061011600a405d81cf003a043c1b18153013613f42a78735023226bc4d689b5198246544698819056e06041788881012e18dc0e5830f0132181c7c98f6107ce14da0e5cf0b0fae16f412e81250731046639a80290fc61f7ca8f83d704ca1d541788b871ede4eec1e387d702320bb20a9c061011600740a989b3103606ae1b1823082a706141b1810f005202ec0e785450fc61f7c98883d704ca1d541b2875d0d260bc46e086510416027c2a781cb123a3d8405fc463167d018601481f91806054c2fa801d017e0bdc9dd859f0052305c3ef83d70eaa06ac3e9806083570bdc9dd81ab05e237041c981d10caa041c5ea41ab85ee586c5ea830d12e903b612e82f727324cf426f40bf82a600a40fc801d091213f43da898917d6305c98580ed056602fc03087350fb24eec1e3811988a6150c0d581190aed0ace15887dd0f6a264c40d8989197a2fac4c588d318be0acc18589dd15f22bd4b3b860b0eba2bdc349868d1b82194404f81cb0f4e24840ed862d082a0c1a0e5c8d3231e072c2dd430b85621f7465e8beb11a6153c7b085d718761a3447082ff25921a1c3479497171e463c29b42ff886216ea159c7dd152e2a7c4ef82b281db00a40fc87b513122fac60b930b05621f7465e898b11a6007424480ed07aa524c689854f1ec2175c8c78c3b00ee25dc17f86ed055a1d9217fd0371a860ace2a78583057d0ab631b853682a7007401484c10136054c2cf8081a21a02042b94153803a00a40fc80890f6a26245f5815305e23764105c09b098200a410593bb078e114c2bb90d513e61692105c4c10bce04fc1ca40f19326206c4c48beb0c19026e26087350fb208bc9dd4089898200a42f784f7027e179c1e293bb08a6250a00ec0290112007455284330642040c5678b1501c6262c4c98c5f1036356c00c84c101362fb4546401d81120074078820a85430d6404c423d97d6227a105c0290afa02ec751809881e300a4044801d03f203c455e81379806227a078c029011200740fc85f50f6a26245f5889f181e2b1453c87b513122fac44f89d11326206c80189951032262c62f820b05b600641ae401d811200a4260809b0bde007404c80bb0afa069c87290a11195007601481f9003a02243da89951032264c40d898917d6130404d80f1026e17bc2588f9714f2438426081a70ede1cd43ec80dd020e0e742119605062d04de01481f90b9e17bc26081e50b1e16343da898917d656fc3f187df07ae1d5435440f18052130404d85ef011233fc07880bb0afa06041cf8f97176e0262078c0291e46130404d85ef011203c45588c39158903c60448cff0052130404d85ef01e22a4c55e81751f2d03c601480890982026c2f78cff07dd022600e80290f8a03c40448aa508660c845468b1515c234cc0d386bf1322264c5c8881b029a04dc591823d1b8222041498635163a37dc2f785f70b3a118c34b82af04f908f6591843315c2069c6998993103605344c48b5b1316317c58a89f915760b5414d803d163a18dc38296870c5a34cc4c58c5d0bee1a4c47d834f0e5e032c11e8502826f0224219801d151a03c457081a700522a946998993103605344c58c5d162a1afc1908d89026e37dc136c323086634cc4ca8819034e2c541b585ef0bee07b458e9687043e0fe43ad8225855a03d210fc9f9084e297c19b88d70b5a0a8407a41ed9b8219440f64137886634cc0d38993103618b42198b150c7234cc4c48abb05aa21cc2ab898b2016317457086bf1b12069c4c9881b029a27e42db8ead0a7604dc343821b07c2) (ReplayFast.packedGroup 6 0x46c09e958109ee4c9c9f585ce810310cc040857c810f0064039864b0e761b74435867d03e61164785826a80e7007421980290176001c0c280730afa0b5c1ef8087012e0d94742863f203e59444d78875024a13142dc84c100d5021e00e80730afa10cc0148019010e0224053834b12123c8a053c5f50c9202ec3a28bf921d61b140ea8cf703520f7c1cf82d7060e319c44e82c917d6470c3d0408982320062043c01d086601cc2be8029010303b405d4073803a10cc00c80a7030a025c09d874500e6070c79b40738032007404b836500e609440c24073830a18fc003810f06c6277c12389af135a153c70a895f0982322c37e86b7098a046c109406d85ae0e9c0ac40378e762cb200ec7f700321d1400e803708ae310440a8086806f007403980190e8a02e401481f90ab600dc03689f915c22b3c0818b1d0d7a0e7c36e811b0572454c04f898b1322265462f88b51b6a2e4440c8d5b011207544358b23227614cc1a0868d00ee2114403889700c2075c926406d805207e460685f517d6227c1a84037803a01cc00c8745017200a40fc865709821f641ce8f070f6a262c4c8899500da317c45a8b9110322b845678103163a1af46ad8f650dba2e240ea886b006e0cf45918067024a14cc1a0827106fa1a340d8923e80db00a405c8073003a130400c87450fb20e740368f0713122fac04085ef0962173c25595bf0ede06a4325818c810313dc27c81631a3901b60fc87b5131626444c4899518be22d45c88beb16b632f440c8a2300da178c7cb8ac7157a2b045eb86bd1e2e11b46959137222a1e8c2a98761142a1a6c08a9273022d007603980190e8a00a40fc801d08ae1b6c3da898b18be2054372401d810201cc05c802903f200643da89911312264c5c88b5b18aa206c09b89f915c22c7454686bd034e053400e8b230c96370455d82d50e0a03ac09c83e301de202209cc68d00ee280c23540eb818603ac08e401d826e2a346fb80b9026e2c7431f8029003207e40398081003a1ed44c9881b15c22a340d3814d0d7a27e44ca881918aa26245ad89911722262c1b585ef0bee04e455d8dc106d2585c2318483055e0fe40ab41398bee18fc0d3814d18be0b543828db5227616b42ab81e31d5a1a6c29d84910246032c19b83af106a027209bc029003207e404087b513122fac3a285f50fbe054c09b80810bea00a400c81f9017201cc00e85790fc6387c98887df0a8a2f7479b8d4307ae573434682f11b820ae442790dd0c6a0da44c9809f18aa206c08095fd150e04843188491028104de04085f5005200640fc80b900e600743a28ad90f6a26244c9899517d6206c40c87e326221f7c2a2809b20060f5c3aa82f11b8231c41b48fe10b520d24542822903460c5c1d78c6c803b1d1425487b513122fac65e801d026e04e43a2930b02a7054c3aa873c826f00743da8989197a2fac2548b1d13d22b6457b93112616054c2a78df9222a15149dd87d70d1a11640708b88803b1ed44c48cbd17d612a400e81371e6e04e657091f515fd04de57c8e9515b500763da89931036262465e8beb09522c744f48b1715b22bdc988930b0eba400c00e91150a8a31b43468271075e3c2c3ec93bb08b23024070c2d916bd026ea9b8b1c810301cc00c8745005207e426087d9073a4eec22c8577018237140ea86dd179501ce01481f9154a02045488137010200640148745017213043ec839d0136115c0398c4081372a9454883df153a2a4c35e8bd314e9020600c80290e8a2a9405c81f9010217d404d8a931d16192cb39926a81372a942fa8a9d0d7a1ee44c48beb1c3e1f7c54796252ce5020600c80290e8a02e454e8aa503f2130404d87d92ce62a7c1ce80e115263a2c04087ab20f2082c1eb8dbc81c318fc55286bd0f7226444c48b9117d60a7434b87e10fbe2a5c2318cd90bde585c6e040b9805207e400c805f0e8a2fe487581d50172029c08c828d0d8a19240fc8acf0bea1ed44c48beb0fbe1d5435686ab1fce0382053c0190e8a2fe405340b980321d145fc802903f22a9405c8a9107be3d3c08cc6c50e8a43ac5fc864900be13043ec934b052a00dc0b1856f07521dac27b9335147e1aca05cc019014f4eec3ec80b91e1500663fb8018811304ac48b4061834a029a00ec1a519e5006600e806101122c54014810306422a94567839f01c6262c62f8309018210cc6ad81190b3e15cc00c84c0823300a40818321154a2b3c071898b18be10cc14d89951032264c40d8aff1eca0e7c54681a721c618b459883db0bf21baa044c0610052022405d857d07be04642fa87e3136a206487280988233007408c859f0052022405d80610afa0f7c2608573018204e42f787e3135e228459d8098827313042cf857303ca0bdc27b8125296e02d42f48139203e194c12d83b2823300a404480bb00c215f4076c39f07be043c7fc8098811300a403080890bea03b40fc855b023226bc4d689b51142313c45a88191446370c53c82d707be0e7c6ad8e0b22520c241bb81b1025a0a7c8a28841110e1a7c80591508233018404485f51f2e0d42076c1f91806303a044c0ed003a02242cf84c10ae6018408c89af1142313c01481f9018201846e182051cfe29e20a7c1bf153904662e785ef0982167c0f287e3144e0f5c5bd80dd0b2650ba076c01d011213042cf85730052435427b40898052))))) (q (q (q (ReplayFast.packedGroup 6 0xc57384871556012446187b515a20d2c09781f88093000c5718ae7090e2aac4c4899317d632f440d8f970fbe151497c8c7f157e1d744db84b507ae23f4428804905e21afcb5784e304224eec24740498eaa2aac5b380bf213d010e2fa80491c0a18042ff8003021207e408587b5131626444c4899312be2e445f58c55039605045879639161a2a6c6f280770b161a3444188f71042075c166804315065db4a9a41d7864621dca5341418006012408481f90bfe180408581cb0f6a265440c898917d626445c8898b1c0a050410289ed153e075c58b42058f6a26245f583231316257c3f083e700ee162c44188f7040a21dc1f6420587ce1a341eb87b51316257c62f8bf713d2552454e82f103c2057c1128c6c828307e43da89951032262c3008b8f0fba59cc0a087570ebe26dc12a41cb8f6a26245f581cb161e2c346b98ab0839706c43da8995103226245f589911722262c70281cb04f63cfc66c81d78d72075a0e5c1b10f6a265440c898b2ce6087c0a0cb170d72072a085c1f915d62b9c574917502822a541f686b906d63ad43d9898b1322081462e895f17220f9c6c48077021616ca084c0490c0217fc001810904260a4c14e86a513122fac74287e1158a0f5c040429d8bfe180402480030212084c14983231c0a0a741eb83df07ce020403b858b158e2b2453c888311ee36bc1af898b07da257c43b429d840a2c5c5f78dae840b1f8410289af189e111a149c27b29960f9c1f28f3f03ce2ac46d7823f131626444af8b910b6509ee13d8c11156109ee5f7811084d701dc2c888972625084e30085ff2c721f741358b170ec60ed46d7899510321a044c9881b13162fdc2c58905150e57f4b438423017a084c86f426b8eae1d7c4db817104ab22443da8995103219e4989421f8fba18042ff85fb0eae1d7c4db8ab3108222441aa8b37131626244ca8b5b10324c4c0d281a7043d04265758ae715d245d435c8eb5155608141eb83df01022afa024c0490bde000c084825503f22b9c3da899318aa2a6c2f783671505095600181f70b622b14558835504a9042602485ef0006042413581f904f61ed44c4899317d63154742829503f21ed44c48beb0fc20f94149429583da020c0749610852707e43da899318aa0a4a09ccd9102710a4e114926684f7000c130898917d61f84b2a83e503da2aaa135c00303ee16c467081a9858626ba084c0490c0217fc2f780030fba09ac0fc827b0f6a264c62a8109153e0d9c54341098f6a265440c8993103631544c58bf718ba1f7430085ff0bf617bc3af89b7052618e4a6f80830352042435b941d18950a4e44888410c721ed44ca881913122d6c4c59313034a069c53b821fa4da087c16a880e84f709844ca827b103210e455f427b83da09b64c48b5b04521602135c00303ee16c41358ac9156a0f3c12ac255166d09ae00185b104b21d7c4db8639000616c413587b51316264c4ca8c5d17ee206c40c827b04aa27340d486bf04da2aa213dc7b5132a20644c9881b13162fdc62e863913a206a435f8abd04db0bbc2b281de84d72afc555835504c209564c48b5b1fde08a60748082809318042ff85fb15f22bd48228049290a1d5c35c8daf1d6a12e44c589911312257c5c88beb294e26ec6f2822391d201dc478888310ed01262fd89dd00062b8c57a86010bfe01240fc8e090f6a262c4c48bf718be257c5f581e104463a143f095ad07ae0f9c1f2868d0b5a050c178815f066e089614d87230f4e03842228158844707e43da89951032264c40d8c551316317c5fb8c5d1c1217ec4ee86010bfe1d7c3ee89b703521afc5068a7e809317ec57a80492b5a088c74289af189e230c59b87b52446050c1a5812e844717ec111835f14fd088e30089b711221d7c1ef85fb0f6a265440c9313034e29fa097c2110129012600185fb15ea0bac11187b5009226245f587e107ae0f9409781428447176436889b0809317fc300875f0b16238c4db889110821f7417d86870bf627740018ae30f6a262c4c48993132a31745fb8b5b197a206c40c81a90d6e1afc23b9313034a069c10f89b10091087e5fb926d01a610720d4c8fd1b22082c19b81a90b2214f42118213889638c2105c7231af6199a102cf83137507de6ba82230786316c09f91a083cb12cc1dd41e1a7ca584a0ebc6370972317c5fb8c5d04ea1f846f288e910ba2074b098fc310d9072e3b187610c021f7413a8a5f0d0220aa0e1d15d0ffe01a20d8c3d5139106a62c88632832b30c44ee418d84ca1f820b1c1850c7e001c0e7825482b331745fb88f92dd619aa0abc5d707f20ac4112415385ae0e7c8ab8d5a82832b9c5748a9522ea1ae41ad8e932ca904e66c48336826f2afc54a917507be05d4b2a4119945e2b3a08bc6e3199903b61e1972081d72b3c198886b05ce2a9205ccb5300520194b4840a7905a3a12044c00307ae0204132408780060f5ca65808185d604ba039cc5d17ee23e4b758bbc80bf0d5477d40378a923f0a014cb5309a1007613d8764803307dc56940038fee00640148037003a061400e80190052017c04b84330132000c0d3810f06c6376c4ef4029803a10cc01480bb003201cc39d864b010e15f416b839f07be020444f89ad116a0ddc11f87190e2a39043c8867d08b2137a040c029003a021c00c80730982434478380810c961cec36e832910d6) (ReplayFast.packedGroup 6 0x10cc132808300ea1f8a041c18104ca035c2a3810f0bde035c0c7808310a603a45ad88088087009c01f8433008601d401d40438bde000c06b8547021e020c1778564807f00fc013808b05820614001803901ae10cc078810b0176010c09389ad1f2e1f8c084857c824f022c06b8bf718be23e48c78fcf02b2584c16d857d057a008c04c817f06b2490a085c027000600e40c282c1007e03c4219803b03ee35d44d7887500e2072c19f8107180103c634384330116000c06b810f01e202ec021810b123a26b487c87df08c61d5459f410b821e4a6c0e78c5d11f2463c0ac82db088a112c48d800d0cce256c36040f1821e10cc00180d7007626bc660906d01d231e400180d7030249a404c403f804e0d8c2f7808b0582061400180d7086600fc05d804303da171c2be4043817610cc13281811e460b5447c8873118e26b4487889d1aee3f0c0e2403f804e000c2e080d68077332423a8180804f010c58a8027166e36bc01d40278006010c5788b15164618e44fc898b1326265462e8bf718be234c40d8819004e15245be803711f2157c2b0844501e207e455281e1007e0b5435c803b957600ec58e40f1814a13542a482fb0216444c70e85bb01e218aa085cb150be6042c58e86b91f9227e4058927d0101042e4fc803b15762a3400081a7019b240405e40b1834a057405e8429084623f415185ac810318e4319807d00931c8c41a8666807f317409c8d8917ee18e413a8048804f009c021810b1519009e0218b15004e2c7435c898b18be2fdc62e800315e22c8c31c89f9007e07e4552827503c2362409c8049906e23e416d80230ac60c0ca3b403f80863f240218a8d0006010c5918b15004e2c7435c81a7010e00fc0248081159e262c62e8af11b22265440c8993103626445c889f901620ba43d680cd074618cc2998b310846143c5268890819b0cdc41b81ad0ca902c65678995103226445c889f9157633fc857832f262609fc449408180062a341b582fb0af2262c62e8af1162a2c7435c8d910bde265440c899318aa2fdc4fc87c5034e049c04080b107fa0fec06680130ace047425e80e90475049e58a8b1d0d72069c043898b18ba36444ca881913222e444c989f9157642bc09380f2810f265440c898b18ba021a093c1a710363154066863306a6247a079c3bd08aa50c2024c98b18ba2bc45918b15163a1ae46c885ef132a20645fb863913f223e40248a8d034e345c0588acf06c20b8c172895f17ee18e40e4893b09f2008c2628723048a1c02058c2fb0f8a0dac04083d70161012658a863913162c744fc8abb24da253c54686b9132a20644c58c5d034e0124043c723106a2eea024cbf7047100fe4c58c5d00062bc458a8b1d0d722fdc31c89f91a0a2bfc2fe803f010e01240fc8e0904ea362451e404980062bc44c48cbd163a11c43e282fb1f920122043c6390d7200fc4c48cbd08e2262c47c89911722257c17282e30c3211bc43e880704921d6c4798d788093262c62e8b15163a1ae46c889951032262465e899117222fdc4fc81570d0247dc1de83370a6616b201fc98b11f226445c889890a4a49b44a78b42804f010c01d85ef132631544c888eb1316317c5fb8c5d0006010c5788b15164618e44fc8abb06aa009c01f88f900922a940f0804115c211f42ce81271519012655d83550bde26245ad800303ee2b3c114808c807f0b5416e8aa503ee2b3a013c00300862bc458a8b230c722aec1aa8d0515fe056c08c8aa5004e2b843678ae115fe34144c98c55131232f4546819d034e03cc0908587007e118c76b4043810e01240218003025e2b9c58787b50f62070e2a48069135e26b44d98ed911a6206c2af81338b7618ac21684cd09261142097c0870092000c130813312fe1ed44618b17069607e41e7812f15b504ce0438003008601241308dc30a9218e43da88c306b601a44d789ad136601ec76c887511a6206c2b080370b7603fe31580a501e3133429e80d310922412034c5490fbe1f8c3058f970eba105c034862d10c224e449b8ed9017f234c2b084c722b9021e024804313122fac3ef898b11a62fdc001860b1f2e021c5738b0f0a921d740e18560810f26245f580490c16010c001808715d615244bf8986810f26245f585450fbe262c4698a410eba23f4043848d1326206c4c58bf716fa5aba043c0030d8e37d2024c0490dde0124021898917d6021c5878f35161902c634083bd0845021e109857913122fac02180490006381405f80f12b7e075c58b8bd70d7227b44c9881b22263e5c4c88b91132a262c19187e32622127c04384b50d1a07e454f886510a2042c13a813301fe20ac05881dd100e08662228ca2842726245f580430092000c70280bf01e2075c58b8bd71326206c65e898b17ee0c8c57c96f90a8e11c47668fc3040b4c4447c88e5015618c40d3811483af26245f58f3502162a12078c2f31936262205fcaeb15ce15fc5744049817e012435240bf808603c40248dc311861ed41a581f9025e29ea024c043009203c44c4899317d631547cb80bf0086000c3f183d703960a542e7821906de392c48141cb85d216c43d6836f0b9d02fe021898917d61f7c3aa8989197a02fc0858a7e817f02fc87c40f181e25e72085d1cf13250126021800315d6121c55580490216050612989ae8217000c7cb87e3157e04261eb82968093)) (q (ReplayFast.packedGroup 6 0x24e3a297212bf215643eb809281e301bc01d803f02162c7457f802701da07e43da8989197a02d47668ae10db61d1408d80f11f12051c31186290a8214a43d0806b05a20ffa00cc01900cd042e57f80270c920a3c76180d9820607e49d6406f807e009c037899900fa07e43da898917d60224adf80cf8bde02ae06e80270e8a067c36e8999011243743d683692c2e0e0409e84ef07121e841688eef00ce12cc3ec4089a1ba0bc46e08369028e022415a85cf07f650ca044c7d7083d01f6013899900060ba47618369011201f42f785cf2b7e26bc62787b5069608341a240898786107a037c03f064600ec013800300de02240fc87b513122fac04687b513162fdc0ca8989197a2fac05a85451e6a1f7c9888af710662a743ae93ad16c602ac08a869305b2033c4a64089807e009c01d806f011202344d78c4f1b861ed406c854714fd03661a58ed910ea07243a295f90ab2024e2d585ae811b0c44049408981da009a037c00321d6192476181d503f21ed44c5898918be2fac14780890fbe3e5c0378755195102267048d5b2b5900fe01d8027007e27e455d8355166e02240468aa501b2042c43c8ace82172aec59b898b18be03de3a282790dba046c2e7814701ee1f6443784db09661eac19440f7873a1f5c04e833d2001036658e8abb166e26245ad835505aa1c1465e89f915fe11c408c80b520722d8c23780f7141206b41eb82f9028e229c1ca8d9f0fae0ad205ac5ef01e1023655d8b3713122d6c4c58bf706aa009c3a2800301b202d455d87450b9e04245678efb011a1b740fa8559059e07ec0748237008a12dc253859882130bac1e188bf099221ba05acabb166e262c45a80270e8a03fc5678cff05ba1b740fa811b033e049405a885906f103fe01380f18e8a09e206ccabb15fe036408c843b117e48d426d84b3028e361403380c108f5022655d8b371316317c013874521d619240ea838d154a02741ce80890fb10366682855e807f00fc06c81f90f6a26245f5961b0c0217fc0d880270076020c2bc874501e22acc3ab825119c103c63da8995103226245ad8beb1316317c5fb83e524da35cc3f08a9d0ebe0b5494b8a5f1aee203c41181af1971036601f979d13122facb0d979d007e17fc013803b010615e43a286570f8a262c4af80d915661d5c4dd8ce107ae101c0f382eb117e057c4b5823f09b612cc37f806704e21cc206cc995103226245ad898b0c0217fc1f283551ae649b43f085c9054e1d7c44880d90f4e4c5440740d98ebe27a44c5926d06aa265440c899310362fdc30085ff129e23e440182dd2cba22fc26d84b31a52157c2208067087a02c41388c6c8107020c0d4961a8107050ca428355180635ca01fc03b004e1d1487586c512ae075421d803f03f21ed44c5898917d62d6c65e8083084a35c405784b10b9e368cbbb40af8c9213e4044c4db09660ca2041cc5f17ee07e4988808319921f7c2a28d13151e1d748368c2f1c0e0452041d31118be17ec2ff81431c120f9493682d51972203c3f0403f8e8a0e3201dc03b00062bc4013803f22ea2ba404181f9026e1ed44c48beb2a2a3cd44ef83d70bde2b8c6e090dd06d23f8411582b48107020c0a087de810717bc2fd8ae300fb3b0c1b48597022e036201fc00321d619240ea8ec303f22a543da898b18be356c6e08abe8077000c578802715560f941aa87b513122faca8a8cc9199e17bc571910905de09b2013c0270006035c01f8433030a022c1608039007615242fa8185039e025c1b28f371fda349400589af135a26cc03d80af1db2257c40d8fc30abe1cb4a8184d50c56111403e81bb04860bf201dc00301ae152421985f50076010e05d8e3f013100ee00180d70a9210cc2fa808b05f600ec4d789ad136601ec76c887511a6206c7e18b7d0ac216ec70e80fe807f009c219803f06ca025c0458185000600e406b80430a96151c2a680890646020c05d8099039e069c1ac80cf021203c479a92a9135e251476c88571142048c0db8a0c81e317fc30080f082130d640d383e7137636f44d783b1128a284c35d8a1081e3033c1ac84b505fa21443e8810118dd020e0138433030a000c01c82c1007e0d9404b80d70086020c4d6895f0dfa13144d9881b0112026470e85ef050a1f5c2a840898006035c2198265031a26bc4da88ad103201d60c087a7039e026412c81a71f0e1c1498981ff10ba224a021c027086600fc1b2809701160b040c280030072035c021857900ea02ec07883230132073c08580891e6a26bc4d68ed910ae228408481588217033c47c887310aa243c44e85630213112c50640898c0217fc2f78359034e0b6408483e7137659446de89af098a0ec476c808909f1042616c82db0d1a0bf4427844502020564b1940f1886606047e3818c80eb009c04c8027086606140018039058200fc1b280d70116025c0218083135a257c37e84c5135e21d4a8181bb047e3b6403a8d17011213e425580f10afa09142b540f18786106a044c4db0966157c2b0806704e20312041c4331d0a1f84044857c80eb10cc001818d135e26b443a895f05a601c4a8183c3047e0e6409f83ab0bbe25241264043839e043c1b181350f52277c83f80ab135e26b476c8cc112be3f0c87c95030dfa11bc0dd8b6e807f009c00180d7007e151c087804300ea17342be81ed09560a1c14b40758176) (ReplayFast.packedGroup 6 0x2fac4c58c5f17ee06c4988806f01063cfc1f383e519b22f7434686931562078435c863704ea217441588f903ba086407040838e6a1f843f187550bde10ac15a84db0966019c27093bb04ba13ca037c7b513122fac988899510322d6c0d88ae715562ba452b8a950d720f946678de50d022f7416a880914be4a0c3f08207015a0d3cb43880e80bf00c40fc87b5132a20644c48b5b17d6002c3768687002233fc35181f919c24c444f38f69054a2a9c8948a8e8023002c39a876b0c9e1c4c2528145002210ac27082f927760e5462384db0569010e2ff860104d500c6013800b005233fc376803513fe262c4c48beb144e000c013800b005200cc67f86ed006a000467087350bde379417785ff0c0216b444881e5001e5a4426d806704e200c455889cd0222265440c81f1165e09c40f8931319ca11342c840318c0217fc6f285ad112217ec1aa8b37131226541658b5b1032109c0d38030807318dc34886891562017c5ae87b080032a9c56289d106aa2cdc35c863713162624100947d17ee2d6c2ff86010d1a0004941899d23e500063d3925f000100d65868ab3158e04441aa82dd08ce30e2019caab15d208541f28355131626244ca8beb16b6206455f9655143633ac1f883f30a3a020a014c735028a0f0c45f8e4f09b612ccb40402780161cd43b5864f08e6476438a84a505de003cb4884db09d2135c01484e104b60a2412b840b063e004cac181130331006640d84d48017006400180d70066152421985f5004e00e43a2806f0086035c2a484330bea06141748035012e0d9431f8f3702c63fb400589ad0afa04944af83c308861bfa01ac0d70a921d1487586c50c92255c01a843b0afa157c11e890e80df152421985f5030a073c13281810fc636a44d789ad136610ec76c88d312be253c40d89570ac2457424685bb09aa025c1b280a30cc21334267863f0dfe200c121869280670064219800301ae009c019806f0afa0f7c04980758b8a02ea037c0330032061421980030072035c0138657051e025c1b280890c7e043c1b189df0a8e26bc4d6824720fe3b644af86fd1766379a019c019004e1d1432b8265030200cc4d789ad114222b445a806f0afa01c403a80bb1e460e7c7058d9d060e0c2409280e903aa03040e64075803210cc00180d7006626bc0378071004e26d440c88ad135a09943a2838d193a025c1b2863500ea23e2037c027003200cc4d9881b013202d470e4033803206042198027031a333c6648365021e17bc057401980de00640138745000600cc0468af1164602fc6e18a8c817f15244c58bf70ac2157c060843b12ae2c7489d95f9020502360198019004e1d14001808d017e1ec43da8657076a17d40e140bf8a92262c4c48bf717d6157c0b283ca811b2afc0a0889e806701bc01380330f6a03b40fc4033806600640018af100de009c4c58bf701da01a655289ef151900ce1b58019004e1d1432b80330a9202340348b17015626bc76c8c4f0abe1ed421d855903f102ae2fa8c170f82182c4308091126e262c31684170f6902462a48bf7017d01a62fa854900d226bc4d689b31db2313c469881b0abe04cc3d840698bea1f7c2a2875d0c1601a434987b527ba21844c584c7012100ce00c806f004e000c2fa808d22ea2ba479887df0d7a26bc5688c4f00661e72046c0190bea01bc0138745000643ac3628649006a07e43da898917d633c43ef407d8a92384c60b405d95562afc2fa805c80df0064bce898917d601bc5918e1f156901be013979d13162fdc00c8745000601f45788abb0a9201bc58e855f227610ec16a8559154901f600c979d13122fac4c58bf7000600ec03785f52c3501be2a4806f004d00ee70f8aaa8033009c00c8b2300760234aa180ab08c21f8c03e80ce81572b240ba8093153d023601d8027011a2664044408d80322c8c57c85fb1bee2a1a01dc0191646532c55a83cf166e262c4c4899517d62d6c40c8c7f00762b246708c4526220b747b48083806216b40d3803f91224c4a01dc0191646532c55a8b3713122fac63f8af91316317c013803b00322c8ca658ab5166e26245f58c7f15f2009c3a280ff0212173a01dc0f7153d0066013803f0c6a18fc00c8083007626647618b1d158e2a74aa48175183202aa01dc083003200fc31f86350076009c06c8b1d290a2b1caa4808d28fa26bc0ba86b7189e2a743c287b481b31e8c31a874512ae3b0c21d81f910b5020e00c803f0c6a370200cc03f0c7e1e943d180270106006467f80d915762c741aa8b370d8a02bc4c5898909622d6c6d1814881b30064041803f0c7e009c06c81f90f6a262c4c488b517d6338451386fb0bde02bc54e8a17073e2b1a057c7450d8a255c2128d71015d036631a8c0a803300fc31f87a30076009c3a2801903f21ed44c58bf701e2036458e40f1804e1d1401d803f0f4600640fc87b5132a20644c48b5b17d6262c62f8bf70362191c31f87a501b2586c5598a9d1e7e4c442ff91eb14be35dc4154083807e18fc01d80270e8a020c55d8b1d15fe0d544ab843b1679020e01f803b004e1d14041895708765e743d18e8c81b31e8c037c74525da255a00cc2eb078622fc59984db09660064694403f8076009c01f806f01b226640448acf01e22a94081839f1b722a32078c027007e03644cc808901250366037803f0076009c57f80f101b2))) (q (q (ReplayFast.packedGroup 6 0x25c06b81cf021e09bc2a38cc5198e41fc17282e308de0034482853d1cee18c40d3802e805300040058011086600d42be83df0e6a00a43f189b51032003c25987d9073a0d32017c7e3135e330404b80d7039e043c1378547198a161417282e301f5003e00580110e6a003a014c735004f00a4007c00f2d22136ca2d806680230004045800301ae10cc00587350dda09940c0802701763c8c16a8011004215f41cf87e301aa26bc4d689b5047e228445a88190a4602748178d771e3649b4b7b4021801600f40058735028a4eec5ef802f0042311c13184f3297100869dd839704ba00c43ec40118002060401380bb05aa3c8c132808b0006035c21981cf001617bc1b185ff0c0200a400880970c6e00bc2be839f004222dc46489af06ee108474282ab04e6071a017c145277600cc12e8fd08023002c39a876b0c9e00440df87150e264c9c3688a6b0a021e841688266804f096401340298bde0792013c0010866002c014857d0116009c04b863700e20604132800301ae073c376804f0fc60dec4d789ad136626d42a5854d115a22d440d8819103e3fbc382911303fe201c431888b005e42c41ba824e809f0004219800b005215f40458027012e18dc03882fb0302099400180d7039e1cd437685ef0bfe18040f2969109b6019c1388021116e232449c89af00720fc431b85ad0d2621044308889066e1134b7e854d133a04c4413837f1156454462e8bf70cd620a4b6f8cf8804322b443a899d103d00060058001006a000c02f8af1162a2b3c1e887b11316317c0108103154a0e7c21a402180be000c578800b162a0f443d88993103626445c88001006a2b3c1fb8b1d05f601bc01083d707ba0f6c027911300ca027c049862b0a223232032c7352d22023425280ad0e6a5a442528065006a029c91082bb2731013e01a8acf07b60f7417d8b1507a21ec44c9881b13222e444c58c5d163a18dc37687c50bde023426d84b300ce09c40418c8d0a3223a42d6809311f623f402781a50e5e34dc05e40838a3a09f2037c05f1f9100865788b1507a21ec44c9881b17d22c541e887b1132a206458e8681006a2b3c01c82fb13222e444c58bf713f21bb43e285ef00de03d464684630a320234041809303fa0082041c5ef0bfa2bfc31296e880df0f443d8899510322c74376806f054a49f4213406f8a3a1ec44fc876712e20d3cb438a8c80bf002c00080350006017c1ef954b07ce0fa44e88abf00de07e454887b507ee262c5638bf718be078431b86b90f6a26245f589911722262c62e849f04ea020c346882b01c20774674406f806a0f7c55f806f06be29e2037c3df006a23045638daf1326206c4c48beb13222e441f483e707ae0224889806e814f5a44252806500c60ba405c92210ca650846cf409f9b5e264c40d91132d2a024a037c6370d720ba417d80350e6a127c752875501265a44037806300ca129405c92212732194c6cf82bb2841024e26d84b32d3a029a044c2e907ae1f74ad683ed03f61894a10405f8016000401a86ed00be022404981f91f36262c4c4899518be22d45f58819013e0fcc1f88039188a081c444815315361a04053409f9f36265440c898917d6262c5628a9113a21a0452f86b904ea31149888de51055024e044805f00160004049835f013e2a0a056c76f032201aa04fc34b05d2002c39a86b928fa17bc03784db09661f5c5a7409385d20bec34380350e6a1ed44c58991131226545fb88b517222fac40c80931f2e3a141f9803907e2311463f85ef0eaa1a4c037886109b612cc0338271014e279457a86250f5a041c04f86350b3a0e04098882308c60b8c1bf81b50d361adc82a40a78b5a21043da898b17ee0eb435c8829066e4074b43908c81272b144ca88190d0227444c98c5513122fac1918c45262231fc6f285ad0d1a213c3128a79013e069cb438101084604740ae83368113017c0058001006a02240fc87b51316262462f88b517d60fdc54e8ac7073e029c7cb40898016000401a88c1158e05c4044408d8e6a01ba044c6ed0f6a26244ca8beb10323a1462283f3003a0a9433c842680df0794b48405f8016000401a800315ce2afc1fb8ae90d7227646d78989132a51f45f588190bfe18046f2869314fa0d7c6e3968704fd00d60a28035007b12cc1174035846a0bc49dd839507320ff412e801300ce12b426d82c48067079427b803189b6019a000c00b0dda000c3e2800113f22bc458a8abb07a20d5459b898b131226545fb8b5b103200c458e8637006633fc5678681103e07fc01c8879004300d47e18020807306941d184228043008450c8226806b18dc41b8a0512ce089c651844d0e5d00ce31b8b371326206c4c58c5f17ee31741aa83d113f21bb43e28029154a0b540f093a524da09d494180331422217450c84ed07c218ac28c851d020900ce1aa82d5166e26245ad832b03fe0cb438280c71316317462f93a517ee078431b8993103631544c888eb24da4a0c508885d0082286467c884d141a2992018c03d0015000600586ed000600c402f806f19fe00cc0fc86a30f6a26245ad8beb131622d462f81b119c24c4462280350ec61a4c00088890072054c47c8a8f133a0caa041c6370d721ed44c48beb13162f7413a928310ba1a4a03bc5ff0c0212d403b8851112e4c4c0d3910b1a5101be005805f000600c40fc87b51312) (ReplayFast.packedGroup 6 0x262400d8b210e4627d40e982d70aba0e7c805854f01662bf41b68ab8804700040a8401f8002007c0a580bb01ae332c4d08ed9261a026200fc001003e05a454a401f83f2000400f80219626353c54d401f8042008c3da898b183e332c00087b5132223ac4c58c5f17ee31744fa8adf19a21afc0f08275008214c47e180730f4a18ec14d801e804700040428aa313922a9454987b51ba21afc225825f131626444c489932632060c3958729137e1e9c5fb8b9117d62d6c40d85672092057451a834f153a1a4c8f583f7151d00860fc800100422bbc7328a948043000401080231a9e2c4a011c0211cca00043da899318aa262c62f8bf7004212244fa8a0d1515008600080851546272454d8aa51ba21ed498c81830e56262c4c889891326307c5c88beb10361f2c82483b7082628d40a78a9680131ec4004898a803b00045898183169500362aa8557100620341f5800d0b7d00063fb800080331af4568400f8bee05e4316400d8be6168a005c30d2b0611ecad240039a2e0312000c00300160004006801d001e035c21980190116008c2fa889f004215f2011c64b0a921cd44d78ed90abe10ec01440218c961cd43ef87e30eaa0f5c32180208033152421980bb039e1bb401380190afa227c16b83f7135a128447c40198bea0dac178802b135a26cc00c802280570dac2a485f50c1615143f18023118e24dc824862d0c56011c20c88e500a200dc487802d082e080a011cbf72106008a013c5490bea2df4487891517ee2fac5c089370c161514824862d2006261c2c886370d7607745de400f803a0004001800f004d00a636e867c804f07e43da898b17ee01a4578402397ee15242af8445231e29a4048402185e2023c14c401d8016008c32580010006007406b8549086617d4010857d0662227c50389ad098a3a7a011c01d01160004001801d01ae152421985f505f6002c37680210afa227c45d89af135a26cc03d8ed911a6206c2b0855f1f8645742dd8e1d088a028c28584d301a6212447b40218002000c00e80d70a9210cc2fa800d05d20f0c0168935046100760078fc9001a0ba40058c710002000c0078af10a921ed44c58bf70abe264c40d88d313124f744fc82fb00161bb458a84bd1f86111400e8acf1f5e00842dd915d0c56142c26980a30af500862a487b513162fdc2af84451f86097c1e88993103613544ca881913124f744fc84a90be606fc0588b1d0c6e4a0c10e80a5108223f40b780d2803b000c007800115e24f74060800d05d20f0caf640118bea15244c5898913264c645fb88d317d6261c40d80150abe16ec2a28609085a341a007c0110002002c3768003001e15242fa801d07be227c45d947d00fa26b4275849311a616ec216850b09a62d5c29e401d8bea152400e89af135a26cc76c88d3103600542b0855f0b76457426a862b085a23d4263401d8bea15243058c170a8a1f7c0558417003a145c0aa40118002002c37680030f6a26245f5860b0022003e2fa8df714f900360008003001a195c0078f230042073c21980d7030202ec2fa8e1f0a920b5471f8be71c7226b413b8cd50372234c2dd915d086e02a40be880b10a203f2010c00f1e46002c00680010006008457885490f6a262c5fb855f08760432010c00f0016000437680031e461ed44c48beb0076182c008c5490bea261c44f80aa801f002c62c800d8002002c39a80030f8a0044006800f0866035c04581810bea227c2a4837b004226b2007d4c306d6003c5788b151576152459b83d106aa0b7412f8d2913122654747928315c22d6c7d78819089a18dc0508039163a008c0df83a10055003e007836b00ba15241aa8ab112fe17d444f8ab3135a1dac32788d309e10046008843301ae022c0c080bb1c3e17d42a489ad1c720086469863503b213c2008cf230dda00444fc8af1162a2aec55280e30a924f741e882d51316034406480f91d1e246c1d7844d14320cdc4e38dcc80233c8c007c6ed0bea1ed44c48beb0076524c2a4897f2632261a006c00100060bec006843301ae09940c0857d0bea152470f83c305d626bc4d689b31db2234c40d85bd1c3a049461a886f082205cc2b0800f01820d2c18d400f935e22b476c89ad0a9201ec2b0809101420a2a006c001001a33fc5678aa7220a305a006c00d023e0964006800b0002000c4128c030076524c4bf809a801b002c00086ed00061f1400689f915e22c5455d85490be617dc1e88355166e3a3c694825f104a264c4ca844d01822c7440d881924c202c40ea8227143249f46ff400d8bea00060058001001a0374638400d80160004325873500060084006800f01763c8c21981810afa0e7c36e811b2b3a21ac74081d503e60ca45fd813d113a00cc5f5859a801f000c005873500020084006800f0dba21ac08d81f32b3a192c7408329027a00cc2f78011157603ac5ca979c802307e4974400f83f21a8c67f800b00062b3c55389d1157e2cdc4c48beb16b647cc1968c7f03f6003c563870519922cdc4ca88190bfe18044ce8076801f1dac9a3400d8c961cd419886db140e1294a6c9691093200c2000c00b0006000421980d7002200d42be83df00ea00040058011006a15f4191808b08661cd400182e91182025c31b80290696009c007806309c612cc252800d03ca01ac3d685cf22ca17447f0400d87be1f8c4d9881b135e)) (q (ReplayFast.packedGroup 6 0x1ed44c58989183e32f4615809a813b01b43da898b17ee307c14187c70e3a027204fc01d00121adc048809f03ea1024b90806b00c6116c2ac409f80121adc0488023011f007417481f5093a1034afc972106c231a4031816b1fc2019c20282d10ef2150411640098046006c004802303a61ecc4c58993183e315404794df1d361ecc4c58c1f15922b043e38a5b0c7e05da004c0910046006c3d9899318aa0024a6f809f000b00746308004813f008c0e987b31316307c0478e9b0f66264c40d89911722262c60f8aa715922af43e390af14b61c9c3e583410dc2174a004c7b3132631544c58c1f17ee074c36d806d0f8e537c38e8009013b00740e980050ab210ec04e911714622aaa04ed117157d00260048a7c813708cc55340918046006c0c1853f01221ae46f08ac681233784562408587ba2002036c01d12ba228c34e406189ce45ca029c2fb003b008c042801d03f20a82014c20903d10076011808503a60074014806d0ee651242318053021e14b40284053803a01b43248023003600a40038185010a014c0e98c23013204ec0288241039e01845a589bd034e191c32289a70196030c64b893d0d3e206429d8835066d01b601480510482008c00d8007030a021402981d3012e18fc036810f0a9e23b2036c023003600a40c280970c7e001c042805303a60074030c09900a209040e787c7016e26f40d389a5134e035c06080cb192e1f9440d88190d3a10a441a813b05463ab4316853b095d00a6011808503a6007401487732892118c03087b5131232f46a791db005d018600e8023005210040fd86c50c921dcc04281d3184633dc3da898b13122fdc5ad806d008e27bc0278bf909fe23345d8805f00ce083c10b806080db007432487932ba500a60118085003601b43da8d4f03a600bc02c804d0a9e18fc014406d8046021400d81d3003a026c02e805900fa0134023863f0f6a00a44c889930f4e15242ab855517223154027806d00aa024401886bd06821af43da8993103631544c48b5b13222e4400786c903c61a6a048c69d0122030444c406d83a61ed402c863f005215240278995103226445c8898b18be1e9c00b802100da0e7c7b28d5b07b60c24214883501821a7401886bd068216b432d40918db6167c34e8457222205b426185430121026e0118d4f0109024e64f8f7500cd00961fe802480eb2b1c35e8abc80af2d343e3401597ba2fdc017806900ea015c66790f91d9a1f7c00a868f0409018606d847e803f13742738066803b0074028802303a602ec04581cf003e156c00d80070582014c3379187134e155c2aa8819048226f464b81dd03b6248434f8895108201845984001800214aa048c0010a0d012e000804a811f0004110408d8002466a00bc001002d0226000870c81070004182407d800231ea03dc001182501de0008d1a80eb0004a8b407380022212037c00127fd01b6000966080d70004967406980025222032c001299d018e0008c9880af000402b405f8002364a02ec00113e901660008b2080ab000455c40518002052a027c00115dd01360008b1a80670004594403180022b7a017c00115f900ae00083d2804f0004589402180022b3200ec0010042000400e802f004e00ac58d4027800200bc00d86370d7202140e9801d0f66262c4c8899518ba317c5c88819195e015459080291b121e9c01883b1034a14cc183842903b6009c16540318002074c35c87b30c6e006c014854f0f4e262c62e8b211b12265440c89911722257c4698c5f131200c45668017157206cc39083b91242076c0ff8f390de620ea018c6b9073e356c29981db001a24843968721077100be00e802f153a30140008d45163500be000801d003e1ae43d9898b18ba307c657802f2c0e2ca2017c0010d721ecc4c48beb13222e444c58c1f18ba18dc0198aa3005e4c4401840338066013c35c87b313122fac4c88b9119a618dc24f93110b5a22444ca8819009a0ec4a57404f8d721ecc4c48beb13222e446698637093e4c443498843132a20644c58c5f18ba156c02783af03ba4e94921805905b6446c6ff404f8d721ecc4c48beb13222e446698637093e4c44349834f2d0e011e0008a8a8083139c117403d8b9e12b41c5403b80022c6c24f868d17b6162c47b8b21299e3cdc43b8daa80671ae43d9898917d626445c88cd3131659ec31b8c5d183e00bc4ca8819006649641f4967d006b278c98940338d7200c638f88b0805f1cac3e482810ccd00b63aa8ba8804f248444a401d8046006c0138023010a301460f801c805300040144027804e008c015cd4b003619ba013c001004602140e9801f0ee6006c44280270d7e2b7c7598afd0a9e1ed4014c98b131223e42ae82d50551009e000802700362c843b989f503a61ecc4c58989132a317462f88190cca199c6c481db00522b3400b8ab905aa402c47c854f124202cc57e83b11d660ee42248ade805300043b989f503a615742a7892115fa22547598adf08920e7c1dc806d1661009e000801b0ee6074c2ad80270d7e197c56f828d159a005c55c82d51d662bf42a792051a01009e000801b16421c8c39089f503a61f6c34387b31316264c4ca8c5d18be206c40c8027159a005c55c82d5201623e405983b108ca0ee41a7884711b224840ed87d10cd20184227821b029a0f82013c0010f66265440c898b18be) (q (ReplayFast.packedGroup 6 0x600180470026002417c835f0032074c0008015014e013c64f801127b9000600180090032006c00b805500261dcc0e9804706be000401387b50d7e26240188b5b197a172c017879f18c6077c0fd87f301d20f5c75b40198026006446680088033004c0018001004e1afc018806d008200cc023835f00fa01ec0df87b500b226244ca8beb1032172400e803e8007000c00980a70e3a26641634013800200240098019009a1af4018800b003e013a00cc02303a600642a480130012006c00b825905f2009469489a10182008200fc02303a6152400980090036005c12c803905f2007c972808c80330024011801b002e004c005803900021adc17c80191556007c59b808d13160eac60f80911be61de42a087c70e3a046c3d082d11e55009676c8c4f24ae5e7406080a48043395c056401980020064574401f80021adc004806b00c6024a009c0030002009c35c804c80070024011801b002e060c16340018012000446680028003004c00f804f0046074c001800905f2008464f80010023018c00840218026007c02780090046006c00b80210f6e262c5fb81d30006445c21d80ae80270024011804b002e096400f81d300060be43db898b1322264c4ca8bf7183e2e4462a881929be009405680c10756495c0488ae914fa2aac5758df3215e1c7c00985090b5a015a012c39d2a35007e004800b0005005600580088027002417c819b07c60d4c211839d00230304056400b80721b740588bcb193e023c04e4003804a011c005804f0012004400d801700421edc4ca881903a6152402a80591316253c5fb8c5d00e6009c03e80010092000c88b4011804a002c02780471b8626245f5801100b2009c4c58c5d1b2201cc4ca881906be01f40098049002900761f39020802b011c1af803300ba01043f087e30ebe010a009c025004e004402c8073008e370c4c5803313122fac98889911722257c0268cd31ae600ea008c0090dda0094005804f008e370c4ca881913122fac1af803300fa004498881450026013400a83d70122025403184a505e900563f08ce713cd004e01280330016013c0238dc31326206c4c48beb00fa319498886ed0022265440c8cbd13222e444c5835f004e002466980150b5a224400980772625002e0128047001200f400e801f06be014c3b9801700fa0154a5d89891326265465e881b1032172c0178e3d015618b42f794250fe6502c1eb859d08460e740054053804a007c023835f0f6600744c48beb0066305c020c3d7013601da00fc01d004a00f400f87b11326206c0e9807d00d218b200ec025001200f40208053002e01540268059008e0d7c3d98991172242bc4ca88191326206c62a802700ba0dac180807d2d0e021c00e81a30bde17dc2f985ad112223f498980bd07ae1b243f9875500dd014e012804706be00cc03285d480830094026803d00e60164013804703a600cc032835f1d6a1ecc75283ed131626444c4895f17222fac6698083093e26ec0c38222807b0094023835f0f66264c40d801b008200cc2fa8088804b008c004801b0306005c029401f8012007c055807517aa018404a800a803f0be405980ab028e007a009c2f90052009411a803d0025014e12c8e488083002417c80a10082051404a8067072a023c26e818a803f028c00f8192803b014c079400b80160072059c197003902c6073801c815f156400e40ad9cce0072055cd75003902a6630801c814f0e3400e40a5abf20072051c47b00390286b10801c813f569c00e409da9f2007204dd40d0039025696a801c8123310c00e408f81be0072046c31f003901fe18e801c80d70efc00e40638782007201cc1f5003900a61b0801c80130074004834b0046096401c95f92e4205ac0158291005201e400e972100c607d403586dd0ab2023c22d407980fe007201cc03900120d7c0234039803a008c00d8183001205841da863904b20ba41a5808d00f21afc01c408d803a0024011801b076a18e412c82e90696117c0b886b90071017e00e82e91ac210140bd80e4807300746968b391b99008602a8357008d00260048021006b00741779108804300d401080090046024402a82dd004e025401886bf0f66074c00d80730042015416e898b11f2265440c898916b6317402c80270fb60174343805f011a082c01c838500fa109a04ac01b00e64eac3b981d30a92153c0278eb3005d02460298027012200c435f87b31312074c4c58c5d132a20641b6802f0a9e3ebc65e895f03821f6c02e8687003601640398a1f0806199c224843f05ca200c4038971008e02546bd83b907460684211409586e21bfc1588df90ed1024622f801c80b7016c00e408583a6008a03ac01d05d2507c3d6406d803a08441b08094806b007400480230036374438e838d0305002600e8009009a008c0e9807d006a07d436e806d0062011435e87b9131226545ad8cbd103247d40178005011a1a2c02f406d8dba011c00d80590042074c047805505ba01d4036802f0a9e0cd203ac04f1b8615245e1403580a60074004807d008e008c00d8059004201340e9802706021ed435c898b13222654b43808718ba257c5c88819006a0ba40de836117761cb40ea8319073a021429986eb166100d6010805d00aa0234857803900690026004809128e201d2048c023013e026c00486b7013a024204dc02303a6) (ReplayFast.packedGroup 5 0x5006a000c0048001010a002c06b804b000e1f1c4d08ed9011600dc4d38819134a206c4a2800d001e06142a480050d0e026412c81a71a2e387405e85f31202020448386c0801f000400180d70f8e323c5be400b80020014007805b133206040058099002615f2007c0050156000c000800d04b20604011801b000e061400281d30132022c0f781a70f8e24342be89a1134a043c4a28857103638f42c4813b1d5a18b40db85ef0242509407481ea801b00040018023001e006c00b857d064a269440d800c801f008c1b680058002000c011801b000e00146e78937001b00040d540058002000c01181d3003606140038011000a00343e389a11db2035c0078039222e495c21d80c1015e1d1c04e40058046001400740118002008c007801b000e026400881810026002c2be40138006418c8de40118152003e0008003001200440c080230036001c04b808b001e035c53381d30a921f1c4d2881b13423b640c2863f0132069c7e188670199004600080230036005c2be800100060024011801b000e025c045800f01ae299c0e98549030a1f1c4d189630e5a269440d89a11db218fc04c81a71a2e3f0c26a80bd02ce23f43ad85ac801f000401181d300220604007810f121a0262007c0010006002401181d30036061400380110302025c3e389a312c61cb44d2881b1342385445689450116026412c80130f4e155c2aa801502761aec756800f1466078c24595f2802b000400180110046074c00d8185000e003412c81810f8e2684456809700261e9c38285550aae02644d18963011635846f980150bde16d401687f2802b000c00480011ac237cc0d382f90f5a001c0e98097030a1f1c4d189630e5a266c32a81ad03a2200c17e839b07c203bc09281888027000c0008099034e074c0068181012e1f1c4d189630e5a269440d89a11c2a2514045863f10ea0b7c170801302761aec31690af146617dc21f82fc8027000c000809905f206040e987c71346258c244859f1ac237cc00985ef0b2e1fcc186875526420e6a009c00300121f1c4d2881b1b92359426584cf0a3e14f2006c001000600240c080970f8e268c4b1872d1336233c459863f0afa01c419383a507b250ec1bb8129048a092c124800c8023000c00480010046006c00381d3012e06143e389a312c61cb44cd88cf011618fc00b857d0022043c1b182690a9e32cc4a084cf1f5e04ac096875b05f9004600080030046006c00b80dd000e1f1c4d089450116061404b8029002204ec02286bb146e075404f807f02d600ac8dd820900f10046014805e801300040e7400380a2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458267 : (runProg 6 (evenMask 217) (s2458267,get4 s2458267 0) p2458267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h58 h59 h61 h76 h84 h97 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458267 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,Z3941,Z916,Z916⟩,Z1575,(R u48 Z2392 48)⟩,⟨⟨(R u71 Z309 71),Z3501,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),(R Z4023 u76 76),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1794 u97 97),(R Z2591 u122 122)⟩,⟨⟨Z500,Z3691,Z500,Z500⟩,⟨Z1275,Z4133,Z1275,Z1275⟩,(R u70 Z1949 70),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3837,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1456,Z2188,Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3353,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z980 84),Z3961,(R u84 Z980 84),(R u84 Z980 84)⟩,(R (R u32 Z1609 32) u64 64),(R Z2429 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4060,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1826,Z2623⟩,⟨⟨(R Z552 u44 44),Z3721,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1321 u122 122),Z4160,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2759⟩,⟨⟨(R u32 Z751 32),Z3876,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1483 32),Z2252,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3412,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1006,Z3983,Z1006,Z1006⟩,Z1698,(R u57 Z2502 57)⟩,⟨⟨Z421,Z3611,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4080,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1850,(R (R Z2672 u20 20) u56 56)⟩,⟨⟨Z618,Z3775,Z618,Z618⟩,(R Z1370 u123 123),(R u120 Z2043 120),Z2787⟩,⟨⟨(R u65 Z821 65),Z3901,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R (R Z2301 u46 46) u61 61),Z3098⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3443,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4003,Z1043,Z1043⟩,(R Z1744 u97 97),Z2557⟩,⟨⟨(R Z468 u76 76),Z3645,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1232 57),Z4112,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1901 u69 69) u97 97),(R u84 Z2688 84)⟩,⟨⟨(R u70 Z664 70),Z3805,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u84 Z1403 84),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2823⟩,⟨⟨(R Z868 u20 20),Z3921,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u32 Z1539 32),Z2372,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z926 84),Z3947,(R u84 Z926 84),(R u84 Z926 84)⟩,(R Z1581 u96 96),Z2396⟩,⟨⟨(R u71 Z313 71),Z3519,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),(R Z4029 u76 76),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2595⟩,⟨⟨Z519,Z3701,Z519,Z519⟩,⟨(R Z1292 u58 58),Z4138,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,Z2733⟩,⟨⟨Z709,Z3858,Z709,Z709⟩,Z1462,(R (R Z2195 u44 44) u59 59),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3373,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z986 84),Z3967,(R u84 Z986 84),(R u84 Z986 84)⟩,(R (R u32 Z1613 32) u64 64),(R Z2433 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3572,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4065,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1830,Z2639⟩,⟨⟨Z590,Z3737,Z590,Z590⟩,⟨Z1336,Z4167,Z1336,Z1336⟩,(R u71 Z1999 71),Z2770⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z3880,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,Z1488,(R (R Z2271 u76 76) u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3420,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3987,Z1019,Z1019⟩,Z1705,(R u121 Z2516 121)⟩,⟨⟨Z431,Z3616,Z431,Z431⟩,⟨Z1163,Z4085,Z1163,Z1163⟩,Z1858,Z2676⟩,⟨⟨(R Z627 u69 69),Z3784,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1374 u123 123),(R u57 Z2070 57),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2311,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3456,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,(R Z2565 u58 58)⟩,⟨⟨Z474,Z3654,Z474,Z474⟩,⟨(R u121 Z1246 121),Z4117,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1915 6),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u70 Z674 70),Z3811,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1424 u76 76) u96 96),Z2154,(R Z2831 u56 56)⟩,⟨⟨(R u84 Z875 84),Z3927,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u32 Z1544 32),(R Z2378 u112 112),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z933 84),Z3951,(R u84 Z933 84),(R u84 Z933 84)⟩,(R Z1585 u96 96),Z2408⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4049,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1806,Z2607⟩,⟨⟨(R Z525 u76 76),Z3708,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1301,Z4150,Z1301,Z1301⟩,(R u7 Z1968 7),Z2745⟩,⟨⟨(R u71 Z727 71),Z3862,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,Z2205,(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z992 84),Z3973,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u1 Z1653 1),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z391,Z3579,Z391,Z391⟩,⟨(R u7 Z1130 7),Z4070,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1836,(R Z2644 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1347 u59 59),(R u71 Z2004 71),(R Z2779 u56 56)⟩,⟨⟨(R u1 Z798 1),Z3884,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1493 32),(R (R Z2275 u76 76) u112 112),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1028 u5 5),Z3993,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1716,(R u121 Z2529 121)⟩,⟨⟨Z440,Z3627,Z440,Z440⟩,⟨(R u120 (R u84 Z1202 84) 120),Z4102,(R u120 (R u84 Z1202 84) 120),(R u120 (R u84 Z1202 84) 120)⟩,(R Z1874 u5 5),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨Z633,Z3791,Z633,Z633⟩,Z1379,(R u57 Z2078 57),Z2797⟩,⟨⟨(R u65 Z837 65),Z3911,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1530 u96 96),(R Z2326 u125 125),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3481,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,Z4013,Z1057,Z1057⟩,Z1763,Z2573⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,⟨(R u121 Z1255 121),Z4122,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1926 u46 46),Z2703⟩,⟨⟨Z682,Z3820,Z682,Z682⟩,Z1439,(R (R Z2164 u105 105) u122 122),(R u120 Z2836 120)⟩,⟨⟨(R u84 Z882 84),Z3933,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1549,(R u48 Z2383 48),Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3339,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z942,Z3957,Z942,Z942⟩,(R u32 Z1595 32),Z2422⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3557,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4054,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1820 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z538,Z3715,Z538,Z538⟩,⟨(R Z1317 u122 122),Z4155,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1976 7),(R Z2751 u125 125)⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,(R Z1479 u125 125),(R (R Z2220 u105 105) u123 123),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3386,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),Z3977,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1661,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z405 65),Z3594,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4075,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1846,Z2649⟩,⟨⟨Z610,Z3760,Z610,Z610⟩,Z1354,(R u48 Z2016 48),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z808 1),Z3896,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2294,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3436,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z3997,Z1035,Z1035⟩,Z1736,Z2547⟩,⟨⟨Z453,Z3635,Z453,Z453⟩,⟨(R u57 Z1225 57),Z4107,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,(R u120 Z2684 120)⟩,⟨⟨(R u6 Z644 6),Z3799,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1387 32),Z2086,Z2818⟩,⟨⟨Z852,Z3917,Z852,Z852⟩,(R u32 Z1535 32),Z2361,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3489,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),(R Z4018 u76 76),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1777,Z2583⟩,⟨⟨Z493,Z3677,Z493,Z493⟩,⟨(R u121 Z1261 121),Z4127,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1941 70),Z2712⟩,⟨⟨(R u7 Z694 7),Z3825,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),Z2170,(R u120 Z2840 120)⟩,⟨⟨Z896,Z3937,Z896,Z896⟩,Z1560,(R u48 Z2387 48),(R u128 (R u120 Z3295 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z919 u20 20),Z3942,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1576,Z2393⟩,⟨⟨(R u71 Z310 71),Z3505,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),(R Z4025 u76 76),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1795 u97 97),(R Z2592 u122 122)⟩,⟨⟨Z512,Z3692,Z512,Z512⟩,⟨Z1277,Z4134,Z1277,Z1277⟩,(R u70 Z1950 70),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3840,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R (R Z2191 u44 44) u59 59),Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3357,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z981 84),Z3962,(R u84 Z981 84),(R u84 Z981 84)⟩,(R (R u32 Z1610 32) u64 64),(R Z2430 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3568,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4061,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1827,Z2624⟩,⟨⟨(R Z553 u44 44),Z3722,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1322,Z4161,Z1322,Z1322⟩,(R u71 Z1991 71),Z2760⟩,⟨⟨(R u48 Z752 48),Z3877,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1484 32),Z2257,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3413,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1008,Z3984,Z1008,Z1008⟩,Z1699,(R u57 Z2503 57)⟩,⟨⟨Z424,Z3613,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4081,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1851,(R (R Z2673 u20 20) u56 56)⟩,⟨⟨Z619,Z3776,Z619,Z619⟩,(R Z1371 u123 123),(R u120 Z2049 120),Z2788⟩,⟨⟨(R u65 Z824 65),Z3902,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,(R Z2302 u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3445,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4004,Z1045,Z1045⟩,Z1746,Z2560⟩,⟨⟨(R Z469 u76 76),Z3651,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1234 57),Z4113,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,(R u84 Z2689 84)⟩,⟨⟨(R u70 Z667 70),Z3806,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R (R Z2141 u44 44) u58 58),Z2824⟩,⟨⟨(R Z871 u20 20),Z3922,(R Z871 u20 20),(R Z871 u20 20)⟩,(R u32 Z1540 32),Z2374,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3323,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z928 84),Z3948,(R u84 Z928 84),(R u84 Z928 84)⟩,(R Z1582 u96 96),Z2398⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3521,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),(R Z4030 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2597⟩,⟨⟨(R Z521 u76 76),Z3703,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1293 u58 58),Z4139,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1962 7),Z2736⟩,⟨⟨(R u71 Z720 71),Z3859,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,(R Z2196 u59 59),Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3375,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z988 84),Z3968,(R u84 Z988 84),(R u84 Z988 84)⟩,(R u1 Z1644 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3574,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1126 7),Z4066,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1832,(R Z2641 u123 123)⟩,⟨⟨Z596,Z3739,Z596,Z596⟩,(R Z1344 u59 59),(R u71 Z2000 71),Z2771⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3881,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,Z1490,(R (R Z2272 u76 76) u112 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3422,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3988,Z1022,Z1022⟩,Z1707,(R u121 Z2519 121)⟩,⟨⟨Z433,Z3618,Z433,Z433⟩,⟨(R (R Z1186 u20 20) u56 56),Z4087,(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z1860,(R u84 Z2677 84)⟩,⟨⟨(R Z628 u69 69),Z3786,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u57 Z2072 57),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z832 65),Z3908,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1526,Z2317,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3458,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1752,(R Z2566 u58 58)⟩,⟨⟨Z477,Z3656,Z477,Z477⟩,⟨(R u121 Z1249 121),Z4118,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),(R u84 Z2693 84)⟩,⟨⟨(R u70 Z676 70),Z3816,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2156,(R u120 Z2833 120)⟩,⟨⟨Z876,Z3928,Z876,Z876⟩,Z1545,(R Z2379 u112 112),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3952,Z935,Z935⟩,(R u32 Z1588 32),Z2419⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4051,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1811,Z2610⟩,⟨⟨Z528,Z3710,Z528,Z528⟩,⟨Z1307,Z4151,Z1307,Z1307⟩,(R u7 Z1971 7),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3863,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),Z2214,(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),Z3974,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u1 Z1655 1),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3589,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4071,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1838,(R Z2645 u123 123)⟩,⟨⟨(R Z604 u5 5),Z3757,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1348 u59 59),Z2005,(R u120 Z2780 120)⟩,⟨⟨(R u1 Z800 1),Z3885,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1494 32),Z2276,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3432,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z3994,Z1031,Z1031⟩,Z1730,(R u121 Z2532 121)⟩,⟨⟨Z442,Z3629,Z442,Z442⟩,⟨Z1216,Z4103,Z1216,Z1216⟩,(R Z1875 u5 5),Z2681⟩,⟨⟨(R u6 Z635 6),Z3793,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1381 32),(R u57 Z2080 57),Z2804⟩,⟨⟨Z840,Z3912,Z840,Z840⟩,(R Z1531 u96 96),(R (R Z2327 u105 105) u125 125),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3483,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4014,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1768,Z2574⟩,⟨⟨Z484,Z3665,Z484,Z484⟩,⟨(R u121 Z1257 121),Z4123,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1935 70),Z2704⟩,⟨⟨Z686,Z3821,Z686,Z686⟩,Z1440,(R (R Z2166 u105 105) u122 122),(R u120 Z2837 120)⟩,⟨⟨(R u84 Z884 84),Z3934,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1550,(R u48 Z2384 48),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3341,Z35,Z35⟩,⟨Z950,Z3958,Z950,Z950⟩,(R u32 Z1599 32),Z2424⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3559,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,(R Z1823 u44 44),(R Z2618 u59 59)⟩,⟨⟨(R Z549 u44 44),Z3716,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1318 u122 122),Z4156,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1977 7),(R Z2752 u125 125)⟩,⟨⟨(R u32 Z745 32),Z3873,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1480 u125 125),(R Z2221 u123 123),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3388,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z3978,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1693,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z408 65),Z3595,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1148 71),Z4076,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1847,Z2650⟩,⟨⟨Z612,Z3761,Z612,Z612⟩,Z1359,(R u48 Z2022 48),Z2784⟩,⟨⟨(R u1 Z809 1),Z3897,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,(R (R Z2297 u46 46) u61 61),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3437,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z3998,Z1037,Z1037⟩,(R Z1741 u97 97),Z2551⟩,⟨⟨Z454,Z3641,Z454,Z454⟩,⟨(R u57 Z1226 57),Z4108,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,(R u120 Z2685 120)⟩,⟨⟨(R u6 Z647 6),Z3800,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1388 32),Z2117,Z2819⟩,⟨⟨Z854,Z3918,Z854,Z854⟩,(R u32 Z1536 32),Z2362,Z3211⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3491,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),(R Z4020 u76 76),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,Z2586⟩,⟨⟨Z495,Z3682,Z495,Z495⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u70 Z1944 70),Z2713⟩,⟨⟨(R u7 Z695 7),Z3830,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1452 u61 61),Z2181,(R u120 Z2841 120)⟩,⟨⟨Z898,Z3938,Z898,Z898⟩,Z1571,(R u48 Z2388 48),(R u128 (R u120 Z3301 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3320,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z921 u20 20),(R Z3943 u76 76),(R Z921 u20 20),(R Z921 u20 20)⟩,Z1578,Z2394⟩,⟨⟨(R u71 Z311 71),Z3506,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),(R Z4026 u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1796 u97 97),(R Z2593 u122 122)⟩,⟨⟨Z513,Z3696,Z513,Z513⟩,⟨Z1286,Z4135,Z1286,Z1286⟩,(R u70 Z1951 70),Z2729⟩,⟨⟨(R u7 Z704 7),Z3841,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1459,(R (R Z2193 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3359,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z982 84),Z3965,(R u84 Z982 84),(R u84 Z982 84)⟩,(R (R u32 Z1611 32) u64 64),(R Z2431 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3569,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4062,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1828,Z2632⟩,⟨⟨Z580,Z3733,Z580,Z580⟩,⟨Z1330,Z4165,Z1330,Z1330⟩,(R u71 Z1993 71),Z2761⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3878,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1485 32),Z2263,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3415,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1013,Z3985,Z1013,Z1013⟩,Z1701,(R u57 Z2505 57)⟩,⟨⟨Z425,Z3614,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4083,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,(R u120 Z2674 120)⟩,⟨⟨Z622,Z3778,Z622,Z622⟩,(R Z1372 u123 123),(R Z2059 u112 112),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z826 65),(R Z3903 u76 76),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,Z2304,Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3446,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4005,Z1048,Z1048⟩,Z1748,(R Z2562 u58 58)⟩,⟨⟨Z472,Z3652,Z472,Z472⟩,⟨(R u57 Z1235 57),Z4114,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),(R u120 Z2690 120)⟩,⟨⟨(R u70 Z668 70),Z3809,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u84 Z1410 84),(R (R Z2142 u46 46) u58 58),(R Z2829 u56 56)⟩,⟨⟨(R u84 Z872 84),Z3925,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u32 Z1541 32),(R Z2376 u112 112),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z929 84),Z3949,(R u84 Z929 84),(R u84 Z929 84)⟩,(R Z1583 u96 96),Z2399⟩,⟨⟨Z315,Z3522,Z315,Z315⟩,⟨(R u70 Z1093 70),(R Z4031 u76 76),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1802,Z2600⟩,⟨⟨(R Z522 u76 76),Z3706,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R Z1294 u58 58),Z4147,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1965 7),Z2738⟩,⟨⟨(R u71 Z723 71),Z3860,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,Z2201,(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨Z88,Z3376,Z88,Z88⟩,⟨(R u84 Z989 84),Z3969,(R u84 Z989 84),(R u84 Z989 84)⟩,(R u1 Z1647 1),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3575,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1127 7),Z4067,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1833,(R Z2642 u123 123)⟩,⟨⟨Z599,Z3741,Z599,Z599⟩,(R Z1345 u59 59),(R u71 Z2002 71),(R Z2776 u56 56)⟩,⟨⟨Z792,Z3882,Z792,Z792⟩,Z1491,(R Z2273 u76 76),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z3991,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,(R u121 Z2523 121)⟩,⟨⟨Z434,Z3619,Z434,Z434⟩,⟨(R u120 Z1193 120),Z4088,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1866,(R u120 Z2678 120)⟩,⟨⟨(R Z630 u69 69),Z3787,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1376 32),(R u57 Z2074 57),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z834 65),Z3909,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1528 u96 96),(R (R Z2323 u105 105) u125 125),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3460,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1055 u69 69),Z4011,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1754,(R Z2567 u58 58)⟩,⟨⟨Z478,Z3658,Z478,Z478⟩,⟨(R u121 Z1251 121),Z4120,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1921 6),Z2700⟩,⟨⟨(R u70 Z677 70),Z3817,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1433,Z2158,(R u120 Z2834 120)⟩,⟨⟨Z878,Z3929,Z878,Z878⟩,Z1546,(R Z2381 u112 112),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3955,Z937,Z937⟩,(R u32 Z1590 32),Z2420⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3547,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4052,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,Z2613⟩,⟨⟨Z529,Z3712,Z529,Z529⟩,⟨Z1312,Z4152,Z1312,Z1312⟩,(R u7 Z1973 7),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3864,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R (R Z2217 u105 105) u123 123),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),Z3975,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u1 Z1656 1),Z2488⟩,⟨⟨(R u65 Z399 65),Z3591,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4072,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1839,(R Z2646 u123 123)⟩,⟨⟨(R Z606 u5 5),Z3758,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1349,Z2011,(R u120 Z2781 120)⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1496 32),Z2287,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3433,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z3995,Z1032,Z1032⟩,Z1731,(R Z2537 u97 97)⟩,⟨⟨Z443,Z3632,Z443,Z443⟩,⟨(R u57 Z1220 57),Z4104,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1876 u5 5),(R u84 Z2682 84)⟩,⟨⟨(R u6 Z638 6),Z3794,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1382 32),(R u57 Z2081 57),Z2806⟩,⟨⟨Z845,Z3915,Z845,Z845⟩,(R Z1533 u96 96),(R (R Z2328 u105 105) u125 125),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3486,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),(R Z4016 u76 76),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,Z2577⟩,⟨⟨Z487,Z3666,Z487,Z487⟩,⟨(R u121 Z1258 121),Z4125,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1938 70),Z2706⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1449,(R (R Z2167 u105 105) u122 122),(R u120 Z2838 120)⟩,⟨⟨(R u84 Z886 84),Z3935,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1552,(R u48 Z2385 48),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3351,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z978 84),Z3959,(R u84 Z978 84),(R u84 Z978 84)⟩,(R u32 Z1601 32),Z2425⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4057,Z1110,Z1110⟩,(R Z1824 u44 44),(R Z2619 u59 59)⟩,⟨⟨(R Z550 u44 44),Z3718,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1319 u122 122),Z4157,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨(R u48 Z746 48),Z3874,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1481,(R (R Z2222 u105 105) u123 123),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3390,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1003 84),(R Z3979 u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1695,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z411 65),Z3596,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4078,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,Z2655⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,Z1360,(R Z2034 u56 56),Z2785⟩,⟨⟨(R u1 Z811 1),Z3898,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1506,(R (R Z2299 u46 46) u61 61),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3439,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4001,Z1039,Z1039⟩,(R Z1742 u97 97),Z2553⟩,⟨⟨Z457,Z3642,Z457,Z457⟩,⟨(R u57 Z1229 57),Z4110,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1892,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u6 Z650 6),Z3801,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,Z2126,Z2820⟩,⟨⟨Z863,Z3919,Z863,Z863⟩,(R u32 Z1537 32),Z2363,Z3231⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3498,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),(R Z4021 u76 76),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,(R Z2588 u122 122)⟩,⟨⟨Z496,Z3689,Z496,Z496⟩,⟨Z1271,Z4130,Z1271,Z1271⟩,(R u70 Z1946 70),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3833,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),Z2183,Z2843⟩,⟨⟨Z911,Z3939,Z911,Z911⟩,Z1572,(R u48 Z2389 48),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z925 84),(R Z3944 u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,Z1579,Z2395⟩,⟨⟨(R u71 Z312 71),Z3517,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),(R Z4027 u76 76),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1798 u97 97),Z2594⟩,⟨⟨Z516,Z3699,Z516,Z516⟩,⟨(R Z1291 u58 58),Z4137,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,Z2732⟩,⟨⟨(R u7 Z706 7),Z3854,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,(R (R Z2194 u44 44) u59 59),Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3372,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z985 84),Z3966,(R u84 Z985 84),(R u84 Z985 84)⟩,(R (R u32 Z1612 32) u64 64),(R Z2432 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3570,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4063,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1829,Z2633⟩,⟨⟨Z583,Z3735,Z583,Z583⟩,⟨Z1334,Z4166,Z1334,Z1334⟩,(R u71 Z1997 71),Z2762⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3879,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1487,(R Z2270 u112 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3417,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1017,Z3986,Z1017,Z1017⟩,Z1704,(R u57 Z2506 57)⟩,⟨⟨Z428,Z3615,Z428,Z428⟩,⟨Z1158,Z4084,Z1158,Z1158⟩,Z1854,Z2675⟩,⟨⟨Z625,Z3780,Z625,Z625⟩,(R Z1373 u123 123),(R u57 Z2067 57),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z828 65),(R Z3904 u76 76),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,Z2306,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3452,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4006,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,(R Z2563 u58 58)⟩,⟨⟨(R Z473 u76 76),Z3653,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1237,Z4116,Z1237,Z1237⟩,(R u6 Z1912 6),(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨(R u70 Z670 70),Z3810,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u84 Z1416 84),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2830 u56 56)⟩,⟨⟨(R u84 Z873 84),Z3926,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u32 Z1543 32),(R Z2377 u112 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z931 84),Z3950,(R u84 Z931 84),(R u84 Z931 84)⟩,(R Z1584 u96 96),Z2401⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3524,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4048,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1805,Z2606⟩,⟨⟨(R Z524 u76 76),Z3707,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1295 u58 58),Z4148,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1967 7),Z2739⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2203,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z991 84),Z3970,(R u84 Z991 84),(R u84 Z991 84)⟩,(R u1 Z1649 1),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3578,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),Z4068,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1834,Z2643⟩,⟨⟨(R Z601 u5 5),Z3754,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1346 u59 59),(R u71 Z2003 71),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z795 1),Z3883,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1492 32),(R (R Z2274 u76 76) u112 112),Z3052⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z3992,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1715,(R u121 Z2525 121)⟩,⟨⟨Z437,Z3620,Z437,Z437⟩,⟨(R u120 (R u84 Z1196 84) 120),Z4089,(R u120 (R u84 Z1196 84) 120),(R u120 (R u84 Z1196 84) 120)⟩,Z1869,(R u120 Z2679 120)⟩,⟨⟨(R Z631 u69 69),Z3789,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1378,(R u57 Z2076 57),Z2796⟩,⟨⟨(R u65 Z835 65),Z3910,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1529 u96 96),(R (R Z2325 u105 105) u125 125),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3477,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1056 u69 69),Z4012,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2570⟩,⟨⟨Z480,Z3661,Z480,Z480⟩,⟨(R u121 Z1252 121),Z4121,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1924 6),Z2701⟩,⟨⟨(R u70 Z679 70),Z3818,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1434,Z2161,(R u120 Z2835 120)⟩,⟨⟨Z880,Z3930,Z880,Z880⟩,Z1547,Z2382,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3956,Z939,Z939⟩,(R u32 Z1593 32),Z2421⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3550,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4053,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1818,(R Z2615 u59 59)⟩,⟨⟨Z533,Z3713,Z533,Z533⟩,⟨Z1316,Z4153,Z1316,Z1316⟩,(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),Z3976,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u1 Z1659 1),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z402 65),Z3593,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1144 71),Z4074,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1840,Z2647⟩,⟨⟨Z607,Z3759,Z607,Z607⟩,Z1353,(R u48 Z2013 48),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z806 1),Z3895,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1497 32),Z2289,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3434,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z3996,Z1034,Z1034⟩,Z1733,Z2541⟩,⟨⟨Z446,Z3633,Z446,Z446⟩,⟨(R u57 Z1223 57),Z4106,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,(R u84 Z2683 84)⟩,⟨⟨(R u6 Z641 6),Z3795,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1385,(R u57 Z2083 57),Z2817⟩,⟨⟨Z850,Z3916,Z850,Z850⟩,Z1534,Z2360,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3488,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),(R Z4017 u76 76),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1771,Z2579⟩,⟨⟨Z490,Z3670,Z490,Z490⟩,⟨(R u121 Z1260 121),Z4126,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1940 70),Z2710⟩,⟨⟨(R u7 Z691 7),Z3824,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1450 u61 61),(R (R Z2168 u105 105) u122 122),(R u120 Z2839 120)⟩,⟨⟨Z889,Z3936,Z889,Z889⟩,Z1553,(R u48 Z2386 48),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3352,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z979 84),Z3960,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u32 Z1608 32),Z2427⟩,⟨⟨Z368,Z3564,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4058,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1825 u44 44),(R Z2620 u59 59)⟩,⟨⟨(R Z551 u44 44),Z3719,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1320 u122 122),Z4159,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1979,Z2758⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3875,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1482 32),Z2251,(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨⟨Z141,Z3410,Z141,Z141⟩,⟨Z1004,(R Z3980 u76 76),Z1004,Z1004⟩,Z1696,(R u57 Z2499 57)⟩,⟨⟨(R Z417 u105 105),Z3602,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1152 71),Z4079,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1849,Z2661⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,Z1365,(R u120 Z2040 120),Z2786⟩,⟨⟨Z814,Z3900,Z814,Z814⟩,Z1512,(R (R Z2300 u46 46) u61 61),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3441,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z4002,Z1041,Z1041⟩,(R Z1743 u97 97),Z2554⟩,⟨⟨Z466,Z3644,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4111,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1900 u69 69) u97 97),Z2687⟩,⟨⟨(R Z656 u46 46),Z3803,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u32 Z1394 32),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2821⟩,⟨⟨(R Z866 u20 20),Z3920,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u32 Z1538 32),Z2365,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3500,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),(R Z4022 u76 76),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,(R Z2589 u122 122)⟩,⟨⟨Z499,Z3690,Z499,Z499⟩,⟨Z1274,Z4131,Z1274,Z1274⟩,(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3835,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),Z2185,Z2844⟩,⟨⟨Z913,Z3940,Z913,Z913⟩,Z1573,(R u48 Z2390 48),Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458267 ok2458267)
