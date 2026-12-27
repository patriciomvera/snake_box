import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2472388 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7449960551) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 11275477032) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 122060489179290)) (node (node (lf 647175) (lf 8389361724) (lf 647175) (lf 647175)) (node (lf 8560118005452542083208) (lf 138550948364346) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630403) (lf 436900847076180000)) (node (node (lf 1252017190627065862) (lf 3178785) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 8781505959783715651750) (lf 14027432139) (lf 130307497435301)) (node (node (lf 3394471143134332141588) (lf 1089543) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104465954029718) (lf 414379549934518292) (lf 131407546245323))) (node (node (node (lf 1597587) (lf 1080995317913796782) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 15704662122) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 68725718556749)) (node (node (lf 139273) (lf 7382745150) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 125359358771296) (lf 129204361715875) (lf 129204361715875)) (lf 15638143175) (lf 9445746397716005191888)) (node (node (lf 3246879172297385738248) (lf 3211569) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1466419) (lf 6375989323) (lf 131407143297191)) (node (node (lf 6375612447) (lf 14630469637) (lf 6375612447) (lf 6375612447)) (lf 12416524441) (lf 14497136790) (lf 62129722712141))) (node (node (node (lf 581639) (lf 141303419363537) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 131951596797976) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 139103322218709)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 58829979623499) (lf 106993846205060452603936802)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482805) (lf 1712209) (lf 66528037642281)) (node (node (lf 8191210140627843104918) (lf 1187847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 1777817) (lf 110016824868412175078228012))) (node (node (node (lf 630829) (lf 6577340466) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 119858847760436) (lf 26940786663461) (lf 26940786663461)) (lf 11953868503918561476612) (lf 12913153249393756454942)) (node (node (lf 86321931657363) (lf 3211535) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 129207314768067) (lf 59930430971941)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 6107586627) (lf 15638241449)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 51133398278171) (lf 139104127590605)))) (node (node (node (node (lf 286727) (lf 7449960495) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 68725987057755)) (node (node (lf 9961593105864873607174) (lf 141304224653501) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 126458065109076) (lf 58827831894059) (lf 58827831894059)) (lf 1892551) (lf 123710025212121)) (node (node (lf 10671562903) (lf 3309861) (lf 10671562903) (lf 10671562903)) (lf 3288703017) (lf 14027432133) (lf 1062975421309026468)) (node (node (lf 14832345243) (lf 1089553) (lf 14832345243) (lf 14832345243)) (lf 3825639449) (lf 120960776315076) (lf 131407411962059))) (node (node (node (lf 73733) (lf 1974385) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 16644186232) (lf 125906229436579) (lf 125906229436579)) (lf 4228358193) (lf 105181121517887267174711324)) (node (node (lf 1187977) (lf 141304224751841) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 136354475212896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15638077637) (lf 9445746397715736690848)) (node (node (lf 101715094462613) (lf 3227955) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 15301640197) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 66526963769429) (lf 59930565189677))) (node (node (node (lf 1630343) (lf 141303419347153) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 801725406134829203) (lf 3350935) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 138555109113976) (lf 11879686309) (lf 11879686309)) (lf 12175256455500821782594) (lf 15369789603)) (node (node (lf 50031738707987) (lf 3195211) (lf 50031738707987) (lf 50031738707987)) (lf 29140480991253) (lf 12396716465226540220432) (lf 128108608659625)) (node (node (lf 2214830105) (lf 10201653272) (lf 2214830105) (lf 2214830105)) (lf 103916399583387) (lf 123709622493337) (lf 132507057873101))) (node (node (node (lf 1679505) (lf 141303956185305) (lf 1679505) (lf 1679505)) (node (lf 57727649128457) (lf 128654940913716) (lf 57727649128457) (lf 57727649128457)) (lf 117111747289283) (lf 15101321423)) (node (node (lf 117108525670547) (lf 3326223) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 1053962173263995074) (lf 468429893160960036)) (node (node (lf 981886983952629915) (lf 3195245) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163456660) (lf 48933972369429) (lf 16712016041)) (node (node (lf 2886000675) (lf 15436144742) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 423388948615282714) (lf 8855504637150434525356)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192090855) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 14630920282) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429847708) (lf 51133398294557)) (node (node (lf 1302663) (lf 140754468831420) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 138552693194836) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15503843527) (lf 123710025179345)) (node (node (lf 1302679) (lf 3309863) (lf 1302679) (lf 1302679)) (lf 91882494582086001678942224) (lf 15906480325) (lf 495453140528414758)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 120960574849172) (lf 1071986469458690250))) (node (node (node (lf 1122437) (lf 508967238281003088) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (lf 34088887451696) (lf 139103322218715)) (node (node (lf 1204243) (lf 141304157634784) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 131956697071716) (lf 4094009387) (lf 4094009387)) (lf 15638143113) (lf 7181475939)) (node (node (lf 101715631349909) (lf 3277117) (lf 101715631349909) (lf 101715631349909)) (lf 12550840499) (lf 16040730831) (lf 66527500755045)) (node (node (lf 12819112095) (lf 15704342533) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 15101272277) (lf 62129722662989))) (node (node (node (lf 11342651529) (lf 9445818464107210014896) (lf 11342651529) (lf 11342651529)) (node (lf 127005338443943) (lf 125355600674856) (lf 127005338443943) (lf 127005338443943)) (lf 15235342531) (lf 9298154428528259072156)) (node (node (lf 46731190509587) (lf 3326217) (lf 46731190509587) (lf 46731190509587)) (lf 15906218149) (lf 120410416455883) (lf 15772442819)) (node (node (lf 10404369013426501148690) (lf 3211601) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 252230719546621972) (lf 15101206733) (lf 16712016103)) (node (node (lf 87046200935750735069642768) (lf 12080701492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844221082) (lf 16711950553) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 140754200363192) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325256) (lf 116560715481146) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 15369609413) (lf 1008928926708908190)) (node (node (lf 117110136316053) (lf 3277077) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 6241755211) (lf 128108474425541)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 12416508055) (lf 51133264076869) (lf 61030211084363)) (node (node (lf 6644129827) (lf 16107233392) (lf 6644129827) (lf 6644129827)) (lf 8389107765) (lf 122610379350219) (lf 1957999)))) (node (node (node (node (lf 1204359) (lf 132507192058031) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 15302008932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 516155) (lf 68725987057749)) (node (node (lf 1695903) (lf 7449862207) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 128657491050586) (lf 102815948431523) (lf 102815948431523)) (lf 13356277897) (lf 141302345490593)) (node (node (lf 48930482233365) (lf 3244331) (lf 48930482233365) (lf 48930482233365)) (lf 797232803100295312) (lf 5436465223) (lf 128108608643271)) (node (node (lf 1302559) (lf 12482723845) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 14966907031) (lf 1071985919098699946))) (node (node (node (lf 1105927) (lf 508966138500743216) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 121510733455517)) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 131956831289446) (lf 7315267629) (lf 7315267629)) (lf 1044953874094915720) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3195205) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1466531) (lf 14966972615) (lf 66527500754985)) (node (node (lf 14966579355) (lf 16643981317) (lf 14966579355) (lf 14966579355)) (lf 279256166205636634) (lf 1843417) (lf 68726792429645))) (node (node (node (lf 630801) (lf 9445818463007429755056) (lf 630801) (lf 630801)) (node (lf 15503515811) (lf 136350717116456) (lf 15503515811) (lf 15503515811)) (lf 46734412128323) (lf 6510338127)) (node (node (lf 46732801155093) (lf 3260685) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 129207314784459) (lf 59930162520133)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447573) (lf 8855446076609906966672) (lf 16175145189)) (node (node (lf 725166411895472272) (lf 14228185172) (lf 725166411895472272) (lf 725166411895472272)) (lf 1548349) (lf 1794139) (lf 132507057823949))) (node (node (node (lf 253969) (lf 2072701) (lf 253969) (lf 253969)) (node (lf 101716705222793) (lf 126456320278586) (lf 101716705222793) (lf 101716705222793)) (lf 1630279) (lf 53332690051105)) (node (node (lf 7822230220957683957892) (lf 3162395) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 7315529805) (lf 125909316706469)) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (lf 12819161239) (lf 414379549934633028) (lf 495455339820105770)) (node (node (lf 12013838499) (lf 16912539772) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 122060556427466) (lf 62129856897103))))) (node (node (node (node (node (lf 286725) (lf 61030076833871) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 12080021521) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 1810525)) (node (node (lf 385055) (lf 68726725247036) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15503777987) (lf 436900847076114464)) (node (node (lf 10268893331) (lf 3211553) (lf 10268893331) (lf 10268893331)) (lf 1450033) (lf 13758980293) (lf 1062977070778040516)) (node (node (lf 10805813403) (lf 1106053) (lf 10805813403) (lf 10805813403)) (lf 104465551376534) (lf 121510599237781) (lf 131407546245291))) (node (node (node (lf 1597603) (lf 1080995317913600174) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 16107044881) (lf 125905424130211) (lf 125905424130211)) (lf 12819325103) (lf 68725718556701)) (node (node (lf 270353) (lf 7382745150) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 126458870415456) (lf 129205167055019) (lf 129205167055019)) (lf 14564253833) (lf 8302034753247350751392)) (node (node (lf 3246879176145877778440) (lf 3309873) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3959857203) (lf 7449731147) (lf 1071984270166999238)) (node (node (lf 4228112411) (lf 14630821978) (lf 4228112411) (lf 4228112411)) (lf 16711622825) (lf 122060287819926) (lf 62129722712109))) (node (node (node (lf 1122439) (lf 132507191877809) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 136349643374616) (lf 56628003266595) (lf 56628003266595)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 50033081278531) (lf 15504023779)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (lf 31339638579237) (lf 62128917192783) (lf 132506789404901)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 16711884953) (lf 110016824881924623227781164))) (node (node (node (lf 9887797121271134814212) (lf 1859763) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 123157382692916) (lf 26940786663433) (lf 26940786663433)) (lf 11953940561512599404548) (lf 15101321435)) (node (node (lf 99516071190675) (lf 3244303) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 981897982156300482) (lf 59930162274341)) (node (node (lf 120409073868947) (lf 3342687) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 6107586579) (lf 16712081641)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 52232909905995) (lf 139104127590573)))) (node (node (node (node (lf 286739) (lf 7449927759) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 14227767313) (lf 29139809902627) (lf 29139809902627)) (lf 851282596235411612) (lf 53332555816989)) (node (node (lf 1302673) (lf 141304224522429) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 128657088397396) (lf 58827831861283) (lf 58827831861283)) (lf 13893165251) (lf 123710025212113)) (node (node (lf 1253527) (lf 3162407) (lf 1253527) (lf 1253527)) (lf 62125695672361) (lf 14832771277) (lf 1062977070777794724)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (lf 8120639541) (lf 990910679573102740) (lf 131407411962027))) (node (node (node (lf 172037) (lf 62129856946257) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 16912449553) (lf 99517413531813) (lf 99517413531813)) (lf 4228358177) (lf 105181121531399715324264476)) (node (node (lf 1319057) (lf 141304224686305) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (lf 15638143173) (lf 9445746396616225063072)) (node (node (lf 101715094462601) (lf 3277107) (lf 101715094462601) (lf 101715094462601)) (lf 3959840787) (lf 14027448523) (lf 1071983720075411622)) (node (node (lf 6375858207) (lf 15301910628) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 53332287332377) (lf 68726792478797))) (node (node (node (lf 1122313) (lf 141303419314385) (lf 1122313) (lf 1122313)) (node (lf 11342766243) (lf 116559507521576) (lf 11342766243) (lf 11342766243)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 12175328513094859710530) (lf 15772475619)) (node (node (lf 10404224882845128286226) (lf 3293515) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661720085) (lf 15101206735) (lf 136905372803303)) (node (node (lf 53328528777241) (lf 11274616839) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 16711885013) (lf 132507057873069))) (node (node (node (lf 1286277) (lf 141303956185273) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325284) (lf 131953475846196) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 125907840311491) (lf 15101321375)) (node (node (lf 117110136283283) (lf 3178773) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 1679437) (lf 486444291670442020)) (node (node (lf 981886983818403986) (lf 3244397) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416606359) (lf 51132995625029) (lf 9150666052579048063144)) (node (node (lf 3422871587) (lf 15704342535) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 423388948615217178) (lf 9298240007368015970476)))) (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 15033171985) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022027194524) (lf 68725718605901)) (node (node (lf 1433735) (lf 140754468700348) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 123159932829786) (lf 96218878664867) (lf 96218878664867)) (lf 14027382981) (lf 141302345490649)) (node (node (lf 1253401) (lf 3326247) (lf 1253401) (lf 1253401)) (lf 132503030849709) (lf 15906611405) (lf 468430992672604198)) (node (node (lf 14832345237) (lf 11275378728) (lf 14832345237) (lf 14832345237)) (lf 3825541145) (lf 990910679573102740) (lf 1071986469458690218))) (node (node (node (lf 1220741) (lf 508967238281003056) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 102264782405656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34088887451680) (lf 123709890977949)) (node (node (lf 1812111379) (lf 141304157569248) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 136354743648356) (lf 7315234859) (lf 7315234859)) (lf 1044953874766020804) (lf 6778806339)) (node (node (lf 101715094446217) (lf 3309885) (lf 101715094446217) (lf 101715094446217)) (lf 12148170915) (lf 13893198023) (lf 57731273498665)) (node (node (lf 14966595743) (lf 15704563818) (lf 14966595743) (lf 14966595743)) (lf 34638710399027) (lf 1777877) (lf 62129722662957))) (node (node (node (lf 6198790635083801870468) (lf 8892402629997261095088) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 126455112319016) (lf 15503532199) (lf 15503532199)) (lf 15235375299) (lf 9298167940976408625308)) (node (node (lf 46732801122323) (lf 3178765) (lf 46732801122323) (lf 46732801122323)) (lf 15906349229) (lf 129206509478091) (lf 15772442787)) (node (node (lf 102815008792731) (lf 3342673) (lf 102815008792731) (lf 102815008792731)) (lf 270245118056103956) (lf 16174948557) (lf 136904835915945)) (node (node (lf 123705863954589) (lf 12482723847) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844155546) (lf 15101272217) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 140754200232120) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750308872) (lf 119859250413626) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 15369674949) (lf 1843297)) (node (node (lf 117110136348821) (lf 3162391) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 7315497035) (lf 128108474425509)) (node (node (lf 6241361947) (lf 3309935) (lf 6241361947) (lf 6241361947)) (lf 12819259559) (lf 51133264076821) (lf 61030211084331)) (node (node (lf 3615787041520735256611) (lf 16643981319) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 8389107757) (lf 122610379350171) (lf 62129856929895)))) (node (node (node (node (lf 1335431) (lf 131407411994831) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 516143) (lf 53332555767837)) (node (node (lf 1695919) (lf 901214) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 131956025983066) (lf 129204227498147) (lf 129204227498147)) (lf 14564335815) (lf 141302345474265)) (node (node (lf 2066179465188917542920) (lf 3260715) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 1080961229026328720) (lf 6376005711) (lf 128108608643239)) (node (node (lf 2214846491) (lf 12483338298) (lf 2214846491) (lf 2214846491)) (lf 12416622761) (lf 14899937478) (lf 1941613))) (node (node (node (lf 73735) (lf 141303419363565) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 125354526933016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4765294659) (lf 139103053766861)) (node (node (lf 3422773267) (lf 3195139) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 1044953874766020744) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1466515) (lf 16040714439) (lf 66528037642341)) (node (node (lf 12819095703) (lf 16644087928) (lf 12819095703) (lf 12819095703)) (lf 279256166205571098) (lf 16711950553) (lf 68726792429613))) (node (node (node (lf 368645) (lf 811091) (lf 368645) (lf 368645)) (node (lf 15503581351) (lf 138549740404776) (lf 15503581351) (lf 15503581351)) (lf 55530505150531) (lf 6510338079)) (node (node (lf 46732801187861) (lf 3293453) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 120410416439491) (lf 59930162520101)) (node (node (lf 120409073885339) (lf 3342685) (lf 120409073885339) (lf 120409073885339)) (lf 101716973625493) (lf 6107603027) (lf 132506789388457)) (node (node (lf 1008894837821505680) (lf 14630469639) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094124085) (lf 52233044189259) (lf 132507057823917))) (node (node (node (lf 385041) (lf 68726792364093) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 128655343566906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151012419) (lf 53332689952801)) (node (node (lf 7822230220957885309060) (lf 3195163) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226791) (lf 6241755205) (lf 130307766132933)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 104465954128038) (lf 414379549934632980) (lf 495455339819909162)) (node (node (lf 15235063971) (lf 10200743953) (lf 15235063971) (lf 15235063971)) (lf 95509714816837451367415836) (lf 999920078253801626) (lf 62129856897071))))) (node (node (node (node (node (lf 548869) (lf 61030076833839) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 12080783412) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 53332555817045)) (node (node (lf 647199) (lf 68726725247036) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 123159530176596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1695943) (lf 436900846807679008)) (node (node (lf 10268893331) (lf 3277089) (lf 10268893331) (lf 10268893331)) (lf 3288719401) (lf 14832738507) (lf 1062977070778040484)) (node (node (lf 10537361557) (lf 139269) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 119311307415701) (lf 130307900334251))) (node (node (node (lf 873787397950718084) (lf 1080995317645164718) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 16107315312) (lf 99517413499043) (lf 99517413499043)) (lf 12819325087) (lf 105180088500219139439820828)) (node (node (lf 401425) (lf 7382745150) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 128657893703776) (lf 129205167022243) (lf 129205167022243)) (lf 15637995657) (lf 9445746397716005191840)) (node (node (lf 3246879176145877762056) (lf 3162419) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3557187619) (lf 6375989319) (lf 1071984270166999206)) (node (node (lf 6375596059) (lf 15033171973) (lf 6375596059) (lf 6375596059)) (lf 16711622809) (lf 14899789974) (lf 68726792478821))) (node (node (node (lf 1237127) (lf 141303419347177) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 138548666662936) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 12013707411) (lf 3293443) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 136355548954736) (lf 12684992683) (lf 12684992683)) (lf 58829979639883) (lf 15772459235)) (node (node (lf 32437539397651) (lf 3342663) (lf 32437539397651) (lf 32437539397651)) (lf 33538661834789) (lf 62128917192781) (lf 136904835916005)) (node (node (lf 2214846489) (lf 1187975) (lf 2214846489) (lf 2214846489)) (lf 103916399648939) (lf 15101272277) (lf 132507057873125))) (node (node (node (lf 1286289) (lf 1851570) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 125356405981236) (lf 57727649128487) (lf 57727649128487)) (lf 14295802051) (lf 123710025195727)) (node (node (lf 117108257235091) (lf 3260687) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 1053955576194228418) (lf 486445941139456068)) (node (node (lf 837756402579759250) (lf 3309923) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 12470404363979179180050) (lf 136905372803241)) (node (node (lf 3422855203) (lf 15301927012) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 52232909905947) (lf 9298240007368016167116)))) (node (node (node (node (lf 548883) (lf 7449927727) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 14228267092) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913260) (lf 51133398294605)) (node (node (lf 1433745) (lf 139104127525053) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 131955623329876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 10671546515) (lf 3211559) (lf 10671546515) (lf 10671546515)) (lf 7583703085) (lf 15906513101) (lf 1892455)) (node (node (lf 12684894365) (lf 10200743941) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 120960776315028) (lf 131407411765419))) (node (node (node (lf 303109) (lf 62129856946225) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 16912621692) (lf 125905692598437) (lf 125905692598437)) (lf 4228259873) (lf 123709890978005)) (node (node (lf 1450129) (lf 141303956250849) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 126459138850916) (lf 3288703019) (lf 3288703019)) (lf 15637979273) (lf 1859683)) (node (node (lf 119309428007063) (lf 3309875) (lf 119309428007063) (lf 119309428007063)) (lf 11289668610479358230546) (lf 14027448519) (lf 1908841)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 66526426865689) (lf 68726792478765))) (node (node (node (lf 9739988966106397196292) (lf 141303419314353) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127004935774371) (lf 119858042454056) (lf 127004935774371) (lf 127004935774371)) (lf 15235326147) (lf 8265136760400524181660)) (node (node (lf 29138736029715) (lf 3211529) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 12175328519692063703115) (lf 15504007363)) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524986916) (lf 16174948559) (lf 16175145191)) (node (node (lf 6509830173) (lf 11275395112) (lf 6509830173) (lf 6509830173)) (lf 102816351084699) (lf 14564368537) (lf 139104127639781))) (node (node (node (lf 1417349) (lf 141303956054201) (lf 1417349) (lf 1417349)) (node (lf 3837138962656239321096) (lf 136351522422836) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 125908377182403) (lf 14967070927)) (node (node (lf 99516339658901) (lf 3195157) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 5436448843) (lf 486445941139210276)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 12819308711) (lf 51132995624981) (lf 1925227)) (node (node (lf 6644097059) (lf 15704580202) (lf 6644097059) (lf 6644097059)) (lf 4094074925) (lf 414381199000682522) (lf 9298226494919463764140)))) (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 15033573472) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 68725718605853)) (node (node (lf 1695879) (lf 139104060407996) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 125358956118106) (lf 102816082665643) (lf 102816082665643)) (lf 14564253893) (lf 141302345490641)) (node (node (lf 48932092846103) (lf 3162411) (lf 48932092846103) (lf 48932092846103)) (lf 132503030849705) (lf 8707854109071898132676) (lf 495453140528185382)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 8120639529) (lf 14967054535) (lf 1071986469458493610))) (node (node (node (lf 1351813) (lf 508967238280806448) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 34088618950688) (lf 121510733455565)) (node (node (lf 3422724115) (lf 141303889133792) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 138553766936676) (lf 3288703013) (lf 3288703013)) (lf 972891882010476680) (lf 6778806307)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (lf 12148170899) (lf 14966972619) (lf 66528037642343)) (node (node (lf 10671579287) (lf 16107044869) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 16711885013) (lf 68727060930637))) (node (node (node (lf 237585) (lf 9445818464107209818288) (lf 237585) (lf 237585)) (node (lf 11745419427) (lf 128654135607336) (lf 11745419427) (lf 11745419427)) (lf 1017924579749298371) (lf 1826911)) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486564) (lf 120410282221763) (lf 8634112179769926238370)) (node (node (lf 120407194837147) (lf 3195219) (lf 120407194837147) (lf 120407194837147)) (lf 270246767524872212) (lf 132506252353741) (lf 15638257833)) (node (node (lf 123705863954585) (lf 12483354682) (lf 123705863954585) (lf 123705863954585)) (lf 846779546229620890) (lf 136904298930329) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 136904768684216) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 123157785346106) (lf 128105521160359) (lf 128105521160359)) (lf 125908377247941) (lf 53332690051161)) (node (node (lf 6641530511650192507012) (lf 3227927) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 5436448837) (lf 130307497681093)) (node (node (lf 2214830101) (lf 3342703) (lf 2214830101) (lf 2214830101)) (lf 12819259543) (lf 48933972254741) (lf 59930565173291)) (node (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (lf 8389107741) (lf 121510733373595) (lf 7584211051)))) (node (node (node (node (lf 1597575) (lf 131407411994799) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 15436226662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 516127) (lf 68725987057741)) (node (node (lf 927837191354318982) (lf 901182) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 136354072559706) (lf 129205167038635) (lf 129205167038635)) (lf 15638077639) (lf 141302345474257)) (node (node (lf 3246771085906328846344) (lf 3309867) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 1080961229026295952) (lf 7449747535) (lf 131407143526599)) (node (node (lf 2214846487) (lf 14227767301) (lf 2214846487) (lf 2214846487)) (lf 12416622745) (lf 122060287819926) (lf 62129722712165))) (node (node (node (lf 188423) (lf 141303419363561) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (lf 1044953874766004360) (lf 7181459523)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824099) (lf 16040845519) (lf 62129454227497)) (node (node (lf 14966579351) (lf 16912449541) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 15101272217) (lf 110016382146554406048989228))) (node (node (node (lf 368669) (lf 811059) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 102266661453876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042021443) (lf 6376087631)) (node (node (lf 83417800140907063963435012) (lf 3326221) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 129206509461699) (lf 55531981545509)) (node (node (lf 102815008776339) (lf 3211615) (lf 102815008776339) (lf 102815008776339)) (lf 103915996881045) (lf 5704933443) (lf 16712016101)) (node (node (lf 1008894837821472912) (lf 14630838362) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4094124077) (lf 52233044189211) (lf 139104396091597))) (node (node (node (lf 647185) (lf 8389492828) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 131953878499386) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1468216364241534982) (lf 53332555735073)) (node (node (lf 1237015) (lf 3244315) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 7315497029) (lf 130307766132901)) (node (node (lf 6241361941) (lf 57349) (lf 6241361941) (lf 6241361941)) (lf 104465954128022) (lf 396363501956268052) (lf 486447590205374506)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 122060556427418) (lf 7584211023))))) (node (node (node (node (node (lf 155655) (lf 7449960527) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 12482723857) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 53332555817037)) (node (node (lf 647215) (lf 141304224653533) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (lf 15503843527) (lf 436899747296051232)) (node (node (lf 10671562903) (lf 3227941) (lf 10671562903) (lf 10671562903)) (lf 7583703087) (lf 15906480331) (lf 1044961022799544484)) (node (node (lf 12684861595) (lf 1187845) (lf 12684861595) (lf 12684861595)) (lf 3825639465) (lf 121510330671253) (lf 130307900137643))) (node (node (node (lf 1089541) (lf 1076488969238724782) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 16643981329) (lf 125905692565667) (lf 125905692565667)) (lf 105015844126878) (lf 105181121531399715726917660)) (node (node (lf 663569) (lf 141304224751857) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 131956428636256) (lf 837765199746654370) (lf 837765199746654370)) (lf 14564335813) (lf 9445746397716005126304)) (node (node (lf 88520954929301) (lf 3195187) (lf 88520954929301) (lf 88520954929301)) (lf 3557187603) (lf 7449731143) (lf 1044962122311188646)) (node (node (lf 4228112407) (lf 15033475168) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 1777753) (lf 59930565189709))) (node (node (node (lf 1368199) (lf 132507057856721) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 98967321215016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 3615931174303144902723) (lf 139103322218653)) (node (node (lf 10403111059) (lf 3326211) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 138554572243056) (lf 15906218155) (lf 15906218155)) (lf 58829979607107) (lf 15369789635)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834773) (lf 12396644407632502292496) (lf 15638257893)) (node (node (lf 6509830175) (lf 10200743943) (lf 6509830175) (lf 6509830175)) (lf 103916399648923) (lf 136904298930389) (lf 139104396091627))) (node (node (node (lf 1417361) (lf 2039929) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 126455917625396) (lf 26940786647049) (lf 26940786647049)) (lf 15369543875) (lf 123710025195679)) (node (node (lf 99516339626131) (lf 3293455) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 1053962173398221003) (lf 486445941139456036)) (node (node (lf 981871590655615122) (lf 3178861) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 1744981) (lf 16175145129)) (node (node (lf 6644080675) (lf 15435874311) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 423388948615282762) (lf 9298240007368016167084)))) (node (node (node (node (lf 548899) (lf 110620845065368920025317422) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 14630469649) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913244) (lf 68725718605909)) (node (node (lf 1695889) (lf 140754468831452) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 136353669906516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15503777987) (lf 123710025212065)) (node (node (lf 1237139) (lf 3227943) (lf 1237139) (lf 1237139)) (lf 7583703081) (lf 14832738501) (lf 495453140528414790)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 118761551593620) (lf 129207851638955))) (node (node (node (lf 565253) (lf 62129856716849) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (lf 4094042145) (lf 123709890977997)) (node (node (lf 1712273) (lf 141304157634800) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 128658162139236) (lf 3020251173) (lf 3020251173)) (lf 15638143185) (lf 6913040483)) (node (node (lf 88520954912905) (lf 3178813) (lf 88520954912905) (lf 88520954912905)) (lf 1482931) (lf 14966989007) (lf 62129454243941)) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 66526963769369) (lf 68727060930661))) (node (node (node (lf 9740061023700435124228) (lf 9445818464107210014928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745435815) (lf 123156577386536) (lf 11745435815) (lf 11745435815)) (lf 13624729795) (lf 9298167940976811278492)) (node (node (lf 46730922074131) (lf 3227913) (lf 46730922074131) (lf 46730922074131)) (lf 12684992677) (lf 113813212455107) (lf 15504007331)) (node (node (lf 10404369013426501156891) (lf 3178833) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 270246767524986900) (lf 132506252353743) (lf 132506789404841)) (node (node (lf 6509830169) (lf 12080021511) (lf 6509830169) (lf 6509830169)) (lf 855787295844221098) (lf 136903762026649) (lf 130307900350669))) (node (node (node (lf 1679493) (lf 140754200363224) (lf 1679493) (lf 1679493)) (node (lf 3837174991453258285064) (lf 138550545711156) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 14295867589) (lf 14967070879)) (node (node (lf 117108525703317) (lf 3227925) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 5167996997) (lf 130307766132963)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 12819308695) (lf 46734814781461) (lf 61030211084387)) (node (node (lf 3422904355) (lf 16107044871) (lf 3422904355) (lf 3422904355)) (lf 4094074909) (lf 423388398255423514) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597573) (lf 132507192058063) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 53332555767885)) (node (node (lf 1433759) (lf 1153060608667254972) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 126458467762266) (lf 129204361732267) (lf 129204361732267)) (lf 15637995717) (lf 123710025113761)) (node (node (lf 18143619751945) (lf 3195179) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833321) (lf 1695823) (lf 495452590436827174)) (node (node (lf 8117414157133615939732) (lf 12080685108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120639513) (lf 14967054487) (lf 1062978719843958954))) (node (node (node (lf 1613957) (lf 508967238012370992) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 119856968712216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 32989107322912) (lf 139103053766869)) (node (node (lf 5570207763) (lf 3162371) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 128658296356966) (lf 4094042157) (lf 4094042157)) (lf 1044949476048404616) (lf 7181492323)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1532083) (lf 16040714443) (lf 62129454243881)) (node (node (lf 12819095707) (lf 16107217008) (lf 12819095707) (lf 12819095707)) (lf 279256166205636650) (lf 14564368537) (lf 68727060930605))) (node (node (node (lf 368657) (lf 9445818464106941382832) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 131952670539816) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 6510338139)) (node (node (lf 46731190542357) (lf 3244301) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 129206375243971) (lf 1876069)) (node (node (lf 102814874558611) (lf 3178845) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447589) (lf 16175079633) (lf 136905372803301)) (node (node (lf 123705863938201) (lf 14227767303) (lf 123705863938201) (lf 123705863938201)) (lf 855786745484361882) (lf 16711884953) (lf 139104396091621))) (node (node (node (lf 918828892453732484) (lf 1153058409375531192) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 125356808634426) (lf 97318121808009) (lf 97318121808009)) (lf 8412670172895966150788) (lf 53332690051153)) (node (node (lf 7822122132367603810436) (lf 3277079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 6241787981) (lf 130307497681061)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 12013854871) (lf 51132995510293) (lf 495455339820105802)) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 122610245001371) (lf 7584211047)))) (node (node (node (node (lf 1335443) (lf 1080995317913796814) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 15704342545) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4228341807) (lf 68725987057693)) (node (node (lf 1187857) (lf 770110) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 138553095848026) (lf 102816082649251) (lf 102816082649251)) (lf 14027382921) (lf 141302345474209)) (node (node (lf 3246879176145877778452) (lf 3178801) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 1080961228892078224) (lf 5302214727) (lf 127008828350631)) (node (node (lf 4228128799) (lf 14228168788) (lf 4228128799) (lf 4228128799)) (lf 16711622837) (lf 14899937430) (lf 68727060930667))) (node (node (node (lf 319495) (lf 132507192074417) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 128653061865496) (lf 56627600613411) (lf 56627600613411)) (lf 5570601027) (lf 123709890928845)) (node (node (lf 3025491222364862709779) (lf 3227907) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315365933) (lf 131957099724906) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 7181459491)) (node (node (lf 7969822190145161576584) (lf 3162439) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824083) (lf 8781650092566125297862) (lf 66527500738601)) (node (node (lf 14966841503) (lf 16912523388) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 2040025) (lf 110016824881924623630434348))) (node (node (node (lf 630813) (lf 679987) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 116560312827956) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 6376087583)) (node (node (lf 83418980732527781374738436) (lf 3162383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 129207314800843) (lf 59930430971973)) (node (node (lf 120407194820755) (lf 3277151) (lf 120407194820755) (lf 120407194820755)) (lf 6936804533563976614036) (lf 5704933395) (lf 136904835899561)) (node (node (lf 1335331) (lf 15033171975) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 51133398278219) (lf 139104396091565))) (node (node (node (lf 253959) (lf 8389492796) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 136351925076026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1468229558850871302) (lf 436900847076180048)) (node (node (lf 1252017190694215686) (lf 3277083) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 16040583343) (lf 7315628109) (lf 128108474179749)) (node (node (lf 6241624093) (lf 1105925) (lf 6241624093) (lf 6241624093)) (lf 101167016493206) (lf 414377900465750036) (lf 495454789460115498)) (node (node (lf 12013854883) (lf 11274616849) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 120960977551514) (lf 7584210991))))))
set_option maxRecDepth 524288 in
private def p2472388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e4008806308c20c9c068855f069e05fc2bd4c5b85b62704486824498ab082451086b118aa200405680a90e2208f43b3827e98b31dfc3bc84f30991315e06a834e98ab1cc42df8a2898a720045104c5190021c42627c38b06460f6c1a64c4d8eaa1c8a625c253070531264698062988f105444e4c438caa195c6214c4581b215ea621c5f91421310620a83ce987f115c25b4afb91722bea61ec3f1110130ee06c834e92e7022440788e712c225ca582c10b1609228620c88a0928f25e44a3440f8896140c23b440d881e01c42064c39912622443258bca986f094c1414c359032095c3924c339642138a60ac491182930c62878476985f019c03480af0fda2162616c9af135630ae3618706985318042fc85a5018e18f40b24c278b3e126c2d24b0d8c7a2c32612c4870e45308e2db85a08d1f1a3c09c4c218caa307e3f8889a983b2164179884e9837092c1bf4c19865e0d9260bc669090a168a60ac8170e45304e5de83829823125c2c74c0f8c8230362398592981726c43d289a898130b7c21a4c07859e01da602c0510279300e1d5887297af1b2c3914bcf8bae21d25c4c5d710e52e1e256859296e326b45b089a892ff08f438a471f845e1d6c38241158d8a2192000c0fd022a1c7c4dc8001072200b4015802906aa0d44092842b10be073c5c389a4918308bc3ad819d8d8a1f1438240018e3e26e41cb8995065e045407e802b005200044be8125033a073c08089a511ea23044718b71135a25fc4ce85b9179d2e1628d8bd692ff073c4d28b850b6210542cf83830cd225fa5b8c32f16e210541c1837d047a0e6c5c489909803122425d4ba5805e00ac5d248e98b66167a464c089119223a25fcc3e707712e0e4318792930b217c2be471f8b7e2e0c0d3841501fa2614000897d0832106c4cc8101066e23d41c188c111c602245fc8bd3135a168438f8864970716fc5c14bfb88f216925c1c0fd17052f561cf8874972b058c1eb4b558fb201da08ac115137203f42d6899d0b4e2e0c07e8985000225f40d3841b020223d44608b430b3e238c244865517aa022208ac11516aa2fea4bfc98712fe096c5ca4bfb8b4e2faa5aac0fd000225f45fd81a7020223d446088e30b4e26144be841b01122fe45aa889a972b2e5404e4b5590161ff44d689b516aa22b44d24bff85f6109a5fec3a30ed221d25fdc5a717052fe632a859e97ef11cc3814bcb8fba2f2a5fac7f717e71abc3874bf18d5e1c4a5f7c6af0fee1cbc3884bed84a61c925f5c02d005221cc43783a30e5a1d8c4c889b5061e09ca5f4c80d11392f9e244872297cb195c5f1c7f711352f86015802902492f7e17d809c97bb1d2c4374bdb873e21ca5ecc6590d0a2f5e28e889a97ab26b45e9c80b11352f462dc859e979f2d144d08bcd8cc6167a5e5c7df00ed2f263b1886e96ab16ac5aa4bc78912168a38bc8010e2d2f16237858891f325e447c4bc3913e14a444e4bc18112053447088fb92f623ea5dfc7af0e5e2cda5dec415113d2eee20083d097730d743844bb78ffe22725dac8a917670e7c5d8c5d110e52ebe2a78854975b0cbc1cf837c97570f844404ba98cda137c300446988d216225d3c7e300ed2e9630c85809747202c5d0c65911352e7e32a889a973b123c2d24b9b8b6a21d25ccc5b510e52e5e40688a4968b00bc0158b44972b19ac2cf4b938b7e21ba5c8c76916d92e3e3b48b6a971b195c44f4b85839e2e144d24b898e722e225c5cb7b0e452e26016802904dd2dc64c2897d113e22742948b70970f00bc015857d133a2e162d88b838b3e2e0632a889e96ff1fc43924b7d8e4a2dee3f8889c96f313843004b7789062ba25bac76910e12dce31685fc96e320340444b6f8b762cfa5b6c5bf10e92dae1d4887496d31adc5b3c8010e1d2d963fb889c96c31abc5b04b638f5e26a25b0c02f005a1ba25afc41908612d76173889c96b70cec19c8024921f25dc4874b5986462d5e016802b06a12d564ce8b5389122d0a5a8c7cd11212d3e2e5886e969b12243934b4b92ee250a5a4c6b710c12d1e23c870e968b156c2be4b438b6616825a0c32f073e0dfa59fc8ad10dd2cf624485bf0b41246e47f897112352cee19183e706992ce62878076966f1abc3734b218a0a2c8259ac5b50b3d2cce4a38979126d2cc638387050a221f6c03b4b298a762ca2597c6b10f3a1de2596c6b10f4a1dda595c7a515c92ca617f809c964f1b3c0124b2589c20a940124b238d621dfa58ec6c716392c86283888e963f0f1c2fe4b1d8d92009258dc6c910c92b8657080109633032c2bd4b17832a0f4258ac1630bf92c4e2d3859a96231b2c4324b0f91760042579c011042e2bca586c63b00ed2c2e2028aea96130cf419f8024960f1e4c3cc82d30a0e01da582c5c10b412c0e17d82069603238457fc063117a235257ec7f30e212bee45b801095f31b44270879695ef1b44369802495eb0044579c063116e25e44694af18e761b9a577c0890a8e2bb646f8979129d2bae3ea87d300ed2ba64318ad695cf1ebc572c3f110fd2b8e244859a95c3022445d897b11c12b7e470808895bb1134225879095b70e8409f4ad98216168256bc2530e4d2b56117870695a7299c39a8a6a95a32a2439a8a8c959f11cc2c44acd959a2acc55d872f15892b365668aad0e6a2ac2566c7310e762ae2565c033018606140b2808b00ed) (q (ReplayFast.packedGroup 6 0x2882600c7f70e1d234e4468d051802286451686031422270404f8987187a21f44408bab140a1eec3dc87a507b20fd4504806314420cc446989791a36237c44e889f0a52197c044880d19e930066828c0100ca01a43278651145a22343018d21111a02bc05586a9115e1d646894d21815e02ac35488ad166a28946908a09187a2c745028a211a4f0cc408a4d25866e348e36188649a43106444e87f10fea1fdc5108a1d0d8a1d14392837110e934063ae8d1299bf105420c8cde980330046808a250eb2215a680cd01111634144468d1b1a461d1c6904d23815e02a425d84891a432d9450e4d1f815e02a4396873519a212ea68dc4151a353476247859a9a37022c032841914120cdc1e88167018e167a680cc011a0a284444680af0156019403486a90c9a34045128d1b1a25340605780ad1a01346e68d87471439346e05780ab0d522f9450a4d198cae226a689c473015e02a425e4c019a0a02bc0548d13143a1d1c6004d158e8e1c0a689cd13011a023c38688249a27341444680af0156019403487d71a261b1468a864d1a2f1d645fb4d1591561aa2689c7d7015e02b403280691a261b0c3a1870310b222ac239864c9a27023404788269a0b16e46824d118d8608bc3a4870698ef1f5c44883d9197a28142008c771411343e3ce8d0a9a1b28843ce88b71a171ac43734d0991c60222683c7430e05341603280690b661932681c761140134063eb8854963b1e7c43e4b098042058c63d478b963a28623c1c9c513161e2c3c18865161233fe2708af9079a180267ec3e7110133e63a68759143a1abc50c4cef8f5e21f2676c8250f2122364468a2519de28b467c86550c0602bc056889b10fa1fc43cd88550d1a22c264fc0af0152327a446c88d0caa33b46614cf999de22342da8cf910ea21cc3468cfb8ec622ca67cccef145a180c67bc39f187a281267acb11143933ce05580a9021633c61d2813e99df2234047808b0c6e19043384ced8b6602bc05489c5131612245a984b5021e11940128b2719d70ce44324ce98fe61adc3874ce7866e0f3a64dc47919353386075836699ab02ac0548385072e27f408585b7027d308e0858c22994f16bc6534cb3842a2cda446ccb30caa01a4032888d0c9a17c42f98cd5144a336c3e380af015a338460f885499cb08543744ce38b86300a670cce10f8e0234033888b107a1e543c8820510c60a9c5de83d099c3307c42b4cdf9412337619b83d099b7288444d87f1100228743a68857815e02b442b888710a533664538cd78ec62e4a66ac88d00d2019432685f10caa321c5108655011a019c66a86cb10ca0cdc19c82a7183e1e6266ac6551985334e3cd86e499a3122450e4ccf97c6333650e8ccb815e02a4664c4890ea216fc25d4cc78b56329a662c0d906a1330e5f18a1c99831d444374cbf8f8e209a65ec5ad188922363318a11141a156c3468cb30caa180c05780ad0bd2179c44d889f028612fc3f884150832282419b83d1111a21545128cbb8fee1fd450e8a210d961e4265cc419113d32de085813e996b01944c5810b021e03da659c06900ca194c331865099630cbc1e84caf865e2812656c01f00421b52593c9c513161b345934cab815602a41c28397027e27f2654c7311431329e0e78680994b0f644404ca3842a0d52650c30f04e1327e39684bc993b0c3c4194c9b8fe21c3a64cc6370bf1325e1ec8894992b09643954c9384b21c9a648c5b31419323e3188892991b1fd4645c419113932265128c878fea226a63dc4e50c0131e620c8b8c98ef0e5c05780ad0832227421987f1039e21544558a1498e71b544324c7187b2032c1c2835906aa281262ec39f18f5315632a85f8916f170451085b3141a22dc51687a50b722854479c61910f922de62a8a01042a084c10685bf18e616cc50689fd14521cfc5028a210b4e023c0348065131623cc065835901ee008405880c309ca22dc63c48b99156225a45bcc7d1382261c04f8c7108ba004445b88b911a6018c30d81cb0af6156c5088c5d0c0131c635886e518e21e6c301889491e716e450a8a210b7e28a462a8a010e7e082410a821318e616cc5068c7d13fa0e1450285a71382261c04f8c8707b231dc20080cf01ae28240e78063086610dc469841704ce22e409188f30201321e1978366990b1e6c44a4c83839e320620c843298e731cc2e089fc98ff15742af8af498e7315450085bf1452085450282090b4e288463985b1142a31ec63b80cb183131ee197836098ef0f6463b4c7382261cfc10a8a05041a084c10485a7141a31cc1ec8c7d18f627144c580cb18d20d9421c8333066a009263ec6b10f4e117c3724c7b98ee31e62dc8a1498ef0e640e7843718eb099c0924c7380ca262c1b08369066a03da638c6b10dca16042bc87a70aba31a2637c74b114e21c2636c7a510fd31ae1cf836498d327044c3809f019e035c57a4c678d621e7439d86e498ab315450e8209015a02a41298b0e98cb072406a811e98c710541c148bb92f622ea630c0af01521d5424484b6961f1d5413f48bd917a11745874c5f839a2c06580808898bb19543404c5b85760ad421b4c5594421ac462a8a250f3a1fcc39782090b4e02b405486e50e2220cc11e81e1056a09ec62d839b1409316e12f89c1130e02b4054809f0e221c3c4188833047a10ec27a827b070a316c45e88bb11aa) (ReplayFast.packedGroup 6 0x237c0444da5858e0aa26d1c61f1b430fe44404d9f90fe21f41fc83f70c3a018a6cec65b113d366e0be834e91b7018c4b088da9b33216c3724d978f361c226cac79f10fd364e3048a829b2311e42cd4d8f8c3a21f26c6c6af150d22ee45d80109b171abc3878861088a11f25c1cb83079d24ee4bb893a9b1312245eb4d8785460f3a49cc97b127136163ce8a8a9b07030c0c280f883ff07fc0fe83ce9b03218c36286c905520f3a6bfc0510bae04fa6bec60910f935ee16183ce9af30bd41eb4d778cae35d6400889a9ae71524576caed011135c615283ce9adf119c3814d6d8902166a6b5c303047a09ea6b4c75f10e1359e3d788329acb137422a4d6388e21c0a6b0c3d7079e061c5834b558f3620e23f3c7db16a91f963f280750fcd24fe4bc893e9abf1b9c37686b308c13576129837a9ab71cf464e4d5984b20e0a6abc07300e21fa26aac6371126354e2fe85f905a6061c59080769aa3121c3934d4f8c3e22040bb868099271b3c6494d4d949e2a9c53a8d4b861e2d7a6a4c4251651351e325864900ed1916322864700ed35163028657194d350e0398075081535060df84269a7f1cc43894d3d86ca0d840c880f69a770f8453d4d39806e1c1a69ac2230e092f7e0238bde9a6700cc01b858e9a5f1d5c3854d2b8596102a682c5b50b19340635786b1156d237e4bc88de99f7112c2724cf78b962a7266dc033006e164265fc323069932be5108ca98f4a21f263bc79b10f92d6e1878838964b1cbc3724af7866e0e0a471c5cb1a010f361e6886486ef0ddc51485bf11a622341bb8a290b3611e42cf898b138a043c5ad88650d5a2bdc5108b2711c6287443788010e5a1c3a471c88d06ee28a4469859f021e2c942cd8b5b10ca222c4538a2511c6105469a4b5b9a6632a45ad48e3811601944c589c5011e01a443188e318ee0f3c0b24ca9889e180263bcc7710c931ee3c78600964b0ddc51488d3111a180c592862d0b76167c2cd810f196a28b44c589c5187a28141cf832f06ca21d44328b2715ee114437981fb0da92c961bb8a2900ca01a43018b250ca531de57b845118f530fe3ab8874964b28b42da8cf7128721cc67d88748f071abc3998ce486ef0ddc3c1478b8b662b8a3c1ca2d0f06219c3c588b091c70234033898b138a32ba3c5c60310fa1e6c469888d0d36167c2cd810f175630f45048a05091211e450e878b0e6228642408d388f17287442b898b138a1e2c387880114422bdc3c88b250f25215e3568d1c8f1702344c589c5011e209c57b8d1c8f0728b43c58a2511a6223405780ad011a023c301887d11021e6c42b83d910aa209c3f8889d082a2eac66f8a091a661e0c1e74857815e02b43cd885510b220443a18a210f4a28621bbc78b144a22341bb85a50b3e238c2478b5b10ca1c6438e885691c71e2c5128a1d08f20234047848109422d6c42b88650fe2209c35686c519521c3a1bbc8d30c62285431b8a0d0b521e2c512898b138a03f40878cb5021627f41bb847911c6250c4458397039e047c06c8a05065e34124a1ca1d11a618dc50686031a5632fc396870f10b61abc63b8a1891c72c9c2478c0086ef043c3c58a2511c62c9c3a6872706ee2192471c10f015e02a450e88e30e5a1cc425b8a1908ce34e2471c10f143a30fc46986310c6e285450685a90f162894301894311c530fe469888d0116262c4e288011a5e28824a1c0af0152216c67c8c3f0af1238e4698631142a2874446859b0f1628944e0809f011a023c38787111a76336c413865b0cb2215c44e875905ce286404488b711c61ba44bb843b128611f269dc8d3111a043c045898b138a34be57b8d2e9a73262c4e2802516b62c6a69bc021018e31ea668c10b13f91e2e66885b30f1534d6690889c9a5b1e3c1eb4d218fee1fd450e86cb144132be1028af7055130a63e68cfe8f17283466885a7111a180c6968a1d0e6a1e2c61484790b8232bc4fe4c29911a234c6688a0d1a4234b450e878b0116169408589fd1a6a288435b87f310ca0c8419b832f141230a450284bf072203643bf8b65076a0d3a69ac08b131627146974c0196b621923c5ca1d0e6a262c4e28c010b4a043c57b8d0d0f1530063568a1d08f230025adc98b138a2d6a699c08b00ca0cdc698c33b02c934b644688d31a4212242d2810f164e20a4045898b138a34b4697c8650b4a043c19b8339185213840124d2d811a023c432837710461caa690ccd100ca01a42dc86529a3f1b0c68ec32f10c93346446898b138a180c6688a2d0b3e043c68e8a05065e2c746968a209a3b167c0878a2d1316271458e8cfd1442282457b8d1b866e2192668c88d0b3e180c44688d30c62285431b8a0d0b52347c085810f0b3627f423c8d1b19a232be3fb870f10b615ec43280d9195d346e3568b2718022872682c86506ce11440fd802499871fcc51048d3911a02bc055806500d23414469864d0ca21aa4455888b110e289468d889d011e01a43fb8cbb143a347427148d39a0a284444688d30c8228546908cc3144934b657b88649987195c5718cc29a4334144468ae31a5a234c3208a151a0a2844446888b1a4134b650e88d30c8228545088657113634ae05780ad0fe2200442a87c7144132fe05780ad011a023c42b8cbf10b134a66298a1c9a43195c68d889e99771fc465d4d138ea221d267ac0af015a1e6c3d288531022))) (q (q (ReplayFast.packedGroup 6 0x268c7388e6e9ceb1ba456f84fd15fd39ce3df806312dd39c64ee8c79152939be63c8a4c9cdb1e2c54b4e659436279c58049a39c9232e432a89a313be2aac4d28a13134e28545278a931552298c619865d0cbe2a943c58e65154539ae2db8a118216167a4d1ccb90caa392432b89a3149a284454f8a9d18662a643c585b3152e1ce4734c8010d6e399e6c8870e9ccb1ce472f4e638d7a39862b088609cbf0c8c35b88610ac6158472e8711100a342445f828b041607ca72ec241047e2b8272dc6c50f8a345a72cc78b16a62f9c29e81bd0ce1395e383870305a208ca72ac7d7109d394e18784309ca3042c1be4e4f87c63936108834c9c970c3c4e84c338f9a30cc6a3888e9c9316d4723c75d10dd30ce3f186c511220b3c16287090f261e5c2368537186539161ec88969c771b143e68791111e22445908e3a9c872a946ba8aa29c832a2471fcd75151538f636287cd111e2244381850f1c7706543264e398eae1c1271bc6c317ed38d63738adf0f4e2bfa719c421083e2c02718c86306f938be2e78e248293052457a4e2d91de235a715c0a701461a12714ca11003a006400d89489c4326844ed8a0f149a2a7410a838f1c41389e2318011127938961d288729c470c8c4304e1b9c36052a417c82f0a913886191886106a232fc35986b501b6034c1f18afb1892387e30b8e1d88be15e270dc8fb15bd38663408bd90c2e2c0270bc3950716291a4eec3db13b9385614b87949c2714bc29c84ba9c2337ec22885a09c1f0a946b04e0d8a8a150c5804e0b894e12ac4294e098fce01dc23a87089c0f0be417e82069c0b095c3954e03854a36b43c94e019b5a1e426ffc7590e0537f63a687229bf7012402285a09bf3073c3414c518d6e31426fbc7f30eed37d60dc81649be734046f8c7a50dc937be35886e49bc3378455f87a5156134e601a8d389bdb00d401983649bd71b4c19988649bd31b444324de788ca12d26f2c6cd0e45378e39e8741156537863cf87af155d377e2c6858901e633ec0b285fe9bbb1b4436980249bb7163c0c985889bb30cd44324dd7821e0df26eac2c10f2534364a4860912f527a600f833513d12fd602480470e5527e6432858d0b120c8406280cb08da0d3c19c8970939b07dc4e649f58d8a1e4c3828203139927c610a8b3a93db1cbc52949e981d627961b28363059e08d24f0c5cb1a2527761918387042a0d324ecc5cb13ab1d7443a49d1839e0e4c21b49cd858608ca4e4c213166d271639d8d0c93871cbc5fa49bf8e622d82012c9b70049262e4cf89c4930726fc4e1497b934e25ea4bcc9bb12f125de4d9897692e3265c4b84969931e25a24b2c9af12c925864d5896092ab264c4aa494b9336252a4a4c9a3129102764c5809c926b262c49a492d931224b2021c031008500e64c0803880a700c4029404d81420132027c0a1009d013601d804c809f00ec027409d9306027200ec01d0139006e00d809c8033006404e402593e200924e2c9d90049270e4fc802492f72784012497993ea00924bbc9ed004925c64e8802492d32724012496593d200924b0c9e5004925564e6802492972754012494993ba009249ac9c5004924b64e180248127024c012409181220092024c0490049011e02380248087010c01240398072009204ac09500490116022802480c724d40314011926a0042489c9351225234649a88d08113258404448c592c22312495c961129523664b888d8918f25c446348c392e2230a472c97711c922fe4bb88be920f25dc48348f592ee23d2477c97711dd233e4bb88ce8acb25ec2b2492592f62492494c97b12d1249e4bd8948922f25ec48b48ed92f623b2473c97911cd24564bc8914921725e448546c192ca1b022b2c9550ac90cb6495832c924b249c19648e7924a0cb2472c92906592376496832c8113239c04448d991ca0222031c8dd00c5235e46b8062918f23640314011918e0042462c8c50021230e4618010917f22fc0084d3f8d5e34fa6d8c6c51b6131961c48c64985f02b461747178d6e1c5a6a4c0491a91356619c8d589aff0eb46bf4bbb86622eea659c733196530d63678c348623029418841d18146074206fc02b01bd0876016821c843300b410c421f805a087a10dc02d0435040601e810081ff00f407f4245807e0912123c03f048d11f6020847c88ff010423f4463805e118a230c02f08c1151e0538546809b00a40264549814e1522027c029009d037601580dc9ba71d745b64cf38b8633ca618c03718611566057855881eb00cc07a40f7806603da07cc03301f10c660568318863b02b418e431f815a0c7a0ecc0ab03b1077605581dc80a7010c0294b2980922ca207dc03301f50c6e056831a847700d411d41db8156076a12ec04704b911de01b8476847300d411c4235806a08d211bc035046d08ce01a82329b0700cc6c14cfb8a0633ea207c037081d37463af88749b9f0cdc6ae4dcd839e0e242194dcb832a194c6e4c0750825371e3fa889c9b8b12443954dc390a214c442c4dc189be1b2c40d87909b7f014425d4dbd8fee311a6ddc4890b7212ca6dcc5b90b3536de02881409b3f1e1c2ff48e1845a1c1246acda3100e0224470897b11aa367c3d687ab00c536d623384549b6711c43854db18f9e1e4428187029b5f06e41e84dad8f921f2c03b4dab95d622426d4c29d079d369e0be888091bf) (ReplayFast.packedGroup 6 0x3c3e24485a4917b3afc43086e9065222f275fc6b50d6622ea5c4c9a317123afc5554ea38c6e3a8a786c6c30d8a3c2e551880115493b2e46489630cc13afe5278419113e195444e87f107b60e1c7548aa1142a269c1d88ecb1aa6224458682cb1da635326aacaa70fea2a925c4c9a31aaa3afc5c48a451e13106476b4f079d1e3114782c55d0abe22ea781c5bf0b3d3c0636287049df707f41534b8994b63bec1c78ac9070a2e2277dca5b0bb23bec7418ac89dff195477ec5c314213bee51589f708320d2e1a58c4e9d7f355475f89a29def036c0698c4911ae2bec467823f009a09ba76bc3db1b993afe75f8ed71dee385c52c4ef99de228ba77bc3871dad3bd677782590b4a19b475b4ef38b8212242d04ef18caa3b42777c25909223ada776c37711253ba605080a504e53b8632a8a109d0b0b7c174826a8d830b9458044418b523b821a5c5a9113e196432d889d1d72082c01683231dd208441058215005a0c8c30b8e8f1d0a236c56f88611012203417286c108820edc1a5857c9dd33b7c774855d0af23bae22088609dd3230c45f88ff1a12053417283be9dcf15ec2c08e7908be3122772c14307713b8e46f8adf18923a3c22f85809dc3237c6848adf18923a3c22c88bf1dbf157c069857a88b3157422c85789d973b2c7644ed79972196c32c8419113a195476b4edd8b4e16a476dca1114853b667688a429daf0c8c20c83db1b9a176475c834f01a63b4476ac9fb138e0ee45e083b69da71d644284ed1821617042cf4ec1970a19fa75fcec1070e3afa766ccf313f93afe7608c8b1d9a0c8c1d88ecb1972195444c8ed11d7e224c1ec83b91d8b050c2fe4ebf9d921e6c3f883b10c7618f41ed8dcd086232cc1878ec5136e3afc5864ec59d8a2f2a768c89107b232fa75fcdcd1d7d3b3e2df8cc09d9b08541d88cb90caa3b2c7648ecc9d97019403383770816224a764cecb1d921f8c5868d529d933b2c6a9863d17963b22766c3b11122223c6a1863d0816226432a88910596223c31e837707b208543f8832307620d3c06c8ecd1d9e3afe7298ebe9237053448d828e9d7f01b475f8a409d9f1d5c4284ecd80da3afc51d4ecb93561f343eb89b30fea26da764caeb1d8f2ac43fa8aae9d8b263c4d785d717b93b0e2df84bc9d8328044c98cb90caa354c586863d0c760ec464587f111320f6c75f8dcd145d3afe2e1859f0b36042408281650c0214cc22784e51bf62bac75ec6d31d770a6c3c94eb986460f9471dc0db069d35564d18e3b1aaa3a9275bc01d0032011a75ac77909e61dfa752cac91d4a296a759c6c50fa21c22758c4730b213aae36187430e093a961c78a2b13ee3a926aacd551d562a3a757c7b10a8a20c2756c6b10f4e1de273ac2150d5e32cc4068e749c6b1ac44048e349d57292c1c789d714163a9665c865b0cb205be191841907b605ba6aacea5070e3a9431b8893111e0b4c1ec8cdb076232e432a8d550bfa17e4034808f15963aa42c88a190f9a33ea754c215197d3a9e10a86ec9d4b18dc66d8a011d47354c750c655197138ee4d18e3b1522296c5a789dd156a1d5c3a28ac7157a3a5e3fb8c8a9d2b2b1c3fb8abc9c7738ec506899f149632e432a8d53161a3a6c74b8a870fc63a525e0c2e5178105be1a783b90862373421980b302de0c1406f88ef1a113a6e1c2838d10e6170c51a4e97941a267c65c86551aa618f474a879b15d62f2c5458a8d0fea356a74ac89107b21064218830f19ae2a326a9c8931aa6223a71dc3b10c6e224c71d888e9d2314d467d4df58c6e224c44782d319b6355473b819100ee2c842ff80c31be939de31b8d049c770b4c68281910815268e4d18e219cee298a4d1c9a31c422aac74d8aa9150a293c5498ea115420e3c2ad8a13134a277c1918e911972195432e865f1c760d441a7820907b22d44552857b0b4e16b451c8e971cbe15fc55184571c7b1d1c6154e3b9526197c32e8a85149e3a84550855b142626944ef832301a6218474a8aa51c7638f43f88747113a2a8c20f86b90d762b8274ac65f0cba398c74a4e97949e1ce455184890216168a74ac6bf11763a5456f4e91949e3a341c78a13134a277c1d886030c1a184457f8ea30cba197c7488e969d47284c4ef83b1113e226c7488421083e2a944038ade9d430e3c2ad8a13134a277c19182150e7e218474683510d5a1acc35a86af0d62036c0698aa3154a2bec624845f0dda1ec45538e9f89121d3474ec8110e453a6e4d18e21150a293c7458e83147203641918e9987b60d3a74bcadf154a3a5620f8e9390122272748c893111e0f643e38d4c9d170e141c688730b8628e2743caa30fee2a9a73fc4f50d0d388619189a31cde39fc65c86570cb6196454189a113b6283c54f8e210b522a547438adf1a123a2c4308e8d1d1e15e42bd844101a622fc0f38c4e9d1f186c30b8afe9d1b0e3c727c3231c9d3a2e54189db134215742af88bf0416313a710c38f0b52219c19182150e7e3884744c3510adf216c2b786e89d0328d4582c489160939fe65c865715062a747408e7e9d0f107c44e87f1101238ec54c4e858416084463f4e818cae0c8c7408a371d07170c7124e81842a0e346624e7f952a39f62df8e469cf71d146154e798aba157c57d4e718b7e21ca622c5ab1889268e4d18e71149e2a844ee8a629ce339c473bcc7914c1158e2b188be9ce3)) (q (ReplayFast.packedGroup 6 0x34141f185fc9ef314cc2724f7787c634127b2cf650bf105be33a816f10f222c27bac7c50e053dce38489cd0f2d3dc62a2867e9edf0cec4324e5f88f2308a6c5c7430d861f5c3824c8595821ac4559434b8a7219c20b7c34b02de2aac5278cb90caa32147358a38990b19546428a930cbe19745548a13134a277c3c58aa30e72397c6c58aa49edb0ce4786c6d310c9362e1c7873918ae3a3450989a513be0c8c6c5889d16ca1fc473a8aa715421f5c786879307b60a1c1db4d8b8226195450989df0646107c44c8d091696362c2d98aa10b3e2b3c239810f0c9603d42c74c8582262aa431b85fd07c6164422b8c8508e62a827b5c339163532161c78ea90e7e3a9c1ec8c849ed317a427885ee82df05bc65c4f678d863d6a7b2c1b90bfd3d8e46c89049ec31a1427b86809ebf096c3954f45897e1e42752c25506f50f8e0c280c301e905be1a5816f08323b5c5f0416f8696159c75283e30722195c32a834b06460ec40b78f45149905be1f183910cb2196c32b834b0ace3d7c4ed8a0f02dd3d7e1c8865506460ec47a2c5b31e893d761ed83b89e8b18dc66d85890b1a17f42fc80cb030a030c0b2844b0a060d3c04c808b07b21394575889487c70d2c32a8f4507c639ac4fd4ed986463b6274cce6b146d0f8e32a83e31cd6271a1f1c38f0cb2196c2b3816e86970d2c5548cb9149e0e3c54283231d320f8a7adc74717cd2f06191834f07720edc06981a5178122f62d38a1087c73bc451c434b87c632e432b89db141e29345418a9d08320d2a1f1c8bd07c632e27abc7cd11293b661f28d9a87c7180c19186550cb6196476c89ff1322272c52c8a4b0bfa050c7788a2f072203641a783e31d1e27e444e83bf07720ac41728e8f15bd3b667848ed89e8713fc57f4ed98caa3b647104ef995be245c1474ed98caa3b6477c8ed113f53be632a85d908320d2c76889c686970e3c1a548bd9e1222f2105c20b06a13a6606c8e989dbb1f343844c5786460f9462b4ed5814e028c34348bd917a3be465c48bd9972195445e8e219da228d245ec6551dba106444e86551c4222f476c4e218cb2196c2ec83231de23b7c1ed8ed4917b0e3c75c46758cea22f47104edb87d221fc15983b693f3108420f8ade917b19d445e8edb14be27e45d58cb90c0619547a14f558f76272279cc4191ea927e633a8a6d117a3b6c52f8a631e7232e452385d91406273c4ca86550cb619645d586030c3a187c4fc889d1eae2b7c47d8aff07d221fc1598f59876e0eec195814c93f30e6450189cf132a107c56f8aff07d221fc3dd87ad14ca29a436285b313f13d5e406878b14cd3ce676d8a5f14623ce465c4eff88323bfc44f4f5587c23d4e0e784329ea3281400c801d003625c24fac9f510c93b6e5318e6f8c322eaa33ac6751cde0e1c76d4d938c32364a76dc6751db639be7378a4e9db719d445e8edb08322a4c1f3832319fa0ee42ee889e9e9f3c343824edb8cea22f420c8b8d1342283c76d4f4d831e05027a5ca3b160a2ab27a4ca890fee2a320d3c1a7033e048a745c6af0e661ba233ace8b0bb222f433a8a4f08320e1c50989a517330c8c1f38cfd10fe13fc72786c102e60ee2360c625118e256233ace8b117a106433a8a4b0d822e6444f4f47803625525ccc3851e8e2e6452c4f4787223d1679c8a2e8d83227c32c865b1b46272c4c889ff07ce33f443f861d0d813d0e2da8b4f0b123d0624b859a8d830c8c65f83b7113a0af43604675870e19d2795c0b301bd3a6e00d897897c33ce452146759e563a6a003c89f19fa19e433a865517c2001c0508e6b166a3cf64fd80fd0245001e67e865b07ce393c30e8da306463b04463800711fe05341dc4f2b8bb233f43018f2b1e7a227a79fc5490d093cf667e86550cea19e476d8be197c239ac4c64e9b9e7a3a6c4eb8a0b133a368c44f8ec18cb2196c67e861d1c9e2bfc7608ade9c5b38b406f4f3597023cd279eca0b133a1764547838f1db70c8c1f38cfd1b460ee444f861d0cb63b6a79dc80115753ce632a8e6a9e6f1dd41474001805600a400081209e6b3bf451a4f3388e61c2a798c4730b1d3cbe085813c9e5b2e143414f2b86460f9c5058ea9142e0d3c0658eb09e5332fc727820b15e93c9623685889db70c8c727834f118e02cc47f814c9d1722f420c8ea31d16227c19183e7034a0ee2745ce8b1d83227419183e705ca0eda745cec1149e284c4d289df1d162f0c46f8cfd0c42188c7278c489d83293c19183e715520e3c7548aa110fe0edc44e879b0ee60a1c3f88f0d0f262a92751c61919f92e262d385a90b563b6a4d1c6591d81116646f845915bd22f64d18b89132e281453788bd1d46297a45ec8bd14da10647924f278d6229a2792c89d19ae16fc6608f2394d61fdc5334f2194d21fd45354f1f81ae049278ec89311221f8c5864ec98d861c1245eca6f1406273c4ca8a63148e16a420c8ec90e7e227444f85290caa196c70b88bd041a084c78c8305086a3b4478dc1cf14613c662d488df15be3a3c782857b0af2117c22e8c4901a222ea45eca03139e26547428adf1da228c40e7843307be0f7477180cf0ade22f278bc74d17cd3c5678285789d9328144cb8a4714ca385c44e889f0fe219547648891111e0f64586843105960c3c7698a6a9e27084c788c5a911be2b7c7478f111e0a15ea788c0d7019e116662484591175) (ReplayFast.packedGroup 6 0x3c41b1505180e601c43f6504f87b20d9a826c7630979412e203840900ed2ce6448888f080e102459c4c079122223c3828195180d4126215811ea08f100c2028d4700ee14444474df59bea18dc449888f080610142888076a08b156c821c605188941060ad85fea07f1f14427503d8aae12ea81dc2c707a940e61e882c507ad40de0d686a2a06b0b840f4828c9b4b32c41ea82f71b4940ce1178704a0630c3c3a088369fff1ab47ff86e49f57151c7d58950a05f0fd40e48436a05b1b9c815c85d06993fa6320888f11260b4c7f480770a1a40a635086ab036607627f4c18d03223fa2813c4ef08c1409650a801b003225ea579c20f15e53a763658e9ca0470fdc810c7bb10fd407e35a832510c1405e357872f0fee405c387501d873e0dea80cc0412031405e3fb889b0a4a010444e901703561cbc35787af1fae23244a286e50a4a406e21d847ca0332bfc809501785ce2fba80ac6cd0d9e25da809c525202306ac56f500f84a60e8c140500d819a0c9c1a74afd8d6e2bf2805c46f1a99402600d801d0089401e32e8bd29d530e3c754500590221c92801caad1aea2aba800c033006e164a3b7c76f0f793ffe22b85889ffb17444568bc89ff711d46834ff98cba226a7fbc55b0bd13fd645588929f0f19043168a9e824f19d40938b9914ae10647c34ff39fce0eda7c3cf87113e272c4c889ff07ce0c8c67e8fb70c42188c57f83b91faa2f0c0d28ade9fe30e2406f4fe783c60abc1474f87939626444ff86731f0e227a7e0c73b14a13e260f3821a9733049c33a8f8917313e1e1f3832319fa21fc7db8fe707721ed40b986c09c9f03640904b999972106451189b517320e1c1f38cfd10fe18843118e4f11b625b47c389f10f793e1e1918fc097330e1c3398a23136a0f9c67e8f8717313fbe3d788389fcf197c32e8cfd1f6e184c30a8aff1fcd3fae3d788309f830edc3b9889c93eb184c30a8e32824f19d44fa8fc114b632e42e8865511523fac0938a4b07b60c8c1a780d91d0628ba7f6c38918753fae1c288729fd322a432085930d5612a44374fc193ea19d47e08f89158d3f062e883871f81049e45486411f8a2cd47f481270d493fa645486411f8a2cd435280c1031603d27e0c8a906463fa47f58fc107b627747ce8e8314753fae19183db069e032c7e24fe99152391a7f3cadf13f22eda7f2c62d0b193f8e39e8ef89fc3200444e4ef9842a343a607c89b190e1fdc55b49f5981e296c4ff89cb14b2295c20c889f1faa22745e187f10fea1fdc52a8a531df227d45284ef987b60c8c62783b70772083c10b81a51df13f7e4a785469fbb19ac3348eb69fb7043c07a4fd9807600fc4f1821504dd3f5e05380a5106d3f5620f8bb6974f1f845d34fd39dd2085450b4fcf8d8a1f3401a80370e1122364468fce9fa300cc01b899f0c82164a446c0ab015e22343554fc58c821632607c675070e303c7e28ac6981f0e1c6078cb89f9f02ac05786a89f9b151c03189529f97117c3d88ea69f931e743724fc78c1a15e2607cc0f1f8b10641ed8e529f8716e43208ace9f8327745434f6393ba2a52607c3230ce62b144f78a23071e10641ed8c0f069e0ee41db8bc3113a10cc0ba81a505ca3d8a607cac5071e0f6c7548ab106460d3c7ce80cb151a17146074acb8b722b8a33ac00714c607c433a8cb90caa195c32d865914c2106450189cf0b7e22742cd848914ce20044068a6915be280c4ca83b117563ee4301861d0c3217e42fe8aff14be13641558acb1a093efe3a588749f7b0e4c79c4fbb8c3a1ed443e4fb98c3e0fac4404ea586723a927dbc3e91f6b1edc43f467583e221e445886749eb71b0c5bd8f5a9f671eb443f41f1800e19d453781f1114e29ac20c8cb90caa16fc2cd848916ca299a7d8c603192d3ea61c981cf086925fe23c897e83e3001c5368e17000e07c451884191de2227a0f8c00714da298c5378fa914be16a450189cf132a291c33a88b5105210646a281cf1906227c5e1889d086a0f7c1ee865b060a3c4456f88c91a12002c007832911f625144ba88f5029a11f41df8101051607c40f48123101e09a43894faf841a3c427d6c6bb047e1c424fac6cb0f9a1d1c4fa4fab92722bfc1098d5e9f53001c5318cb90caa195c53086370bfa16cc0b78ed107c538de3a38e369f4f233c46b4fa5839e037a7d1c67f03421a1a7d0c55b0af13e7e0e6817d0d013e6e2398d4c9e9f032c2c84d4d8b6616220b7c6370b19001e33a816f000e293c6a68aab1e9e3e6a7b1cf6303a13d3e20c889d070e0f9c43f879b13ba2cec55082090eae3d3a7cdc0070cea05bc6a688b29e6f07c479b4f87864617741dc4f358a8e20d277fc5d713a93b063da88309a9b293c1d888a707b60e1c6a6400782de3e1c77f816f000e10647518f3507ce0c8c44f8f9d071a3e6c6d1899d13ae3b027cec38d18753e6e50586190b563b52003ceff02de32e432b8419070e001a7ccc76310e93e5e18587b710653e560538e0c9f271d1443a4f918f721eec57f4eff82de3bfc7c3c4191972195476b8efd145d3bfe0b786751f0e106476b8eff14893e3e11e8bee9f1b1d445f34f87914e3e1a7c5c3a51a253e1e7848f869a27175c6894cf18216170c6784f879f0e3e2620c83db070e394a7c3ceff14813e162df8ae29f071ab45a34f818a5a15627bfc0cb1a093df62e58ace9ef7)))) (q (q (ReplayFast.packedGroup 6 0x178e012906115c9147e0f88033006a0e6c1b244ed802e004c00a8c2b12ca07c4019803509da0f641b3897107e20fb41f783db13063f3c4d986b70bc6009461687f30a3e1c422f1c7d72155147e00b8013002a25944d986b71312009c3878b5d2202003c0f581e90ef23ad43bf88610f36312428f90ab128e009426485e3181d440612f91012207243412251019312009c48b8aff206a3ad2276c037006a13b43cd90ff8ec21c2a87dc2e721f543f60f581e1069943ee16d843089db005c00980151856259412f89890062009c01a90fb004a30b443f89831f9e26cc3f986b7106220cc3bb87790e220c0c183830d03d208f4122827b121e13b41d0839b1232235c4b4897118ae40d2615c037006a30aa76ec6c51db943ee00b8015002642ac3eb887f130543e64cb81f1006600d482750f78d0e146c2a45061802e00540099060a1eb15fc2d680dca1e707c4019803521e310041b350618f3e1ebc83089770d8a26aa08cc9891302009c38987110a4e2b7c57f845f1d161b9410684ff1e0a15e408c857ea1df34cc4c550ed8c1e2202875c8a717b943a62ad860f0af5439e4568bdc9c9b0fb472650e587da0d34871c2b5086102fe06980bea1c316dc2c750df8c3230f286ec2a307ad436e2db8d32a1b3241c10d50d78a4a1c3a86ac2a30f31434e1f88430a1a30fbc71d508d806e00c43b3908ca19f1d4c43a50cd806e00cc2d8858aa19716e45e650c993122604863c89f17863b2a862c8bb2025430e1f88c3aa183005c00a80130ec641ce3a89072a17f3c1456f50bd8fea2cba85dc80711bd383601b80350e5a1ce47064937926e232c02680d908c142e63dc8ea7216f13ec43e50b58166052a859c2f5055142c61fb8fb4a15f00dc01885570b7212f2856c70b0fd61b1438350ab806e00d43ad870aa13f05dc2a48686a123195c44f85e9082a050c1e84931918e24c2841c55b0afa1b744304c2b8e9230aa7e8c017002a004c4c585c71fa141ae310887ca0d310f42644c2d8e5a00dc01a873b0e6a30b2706cc2b135d365e02781209a7337b44cb41f190c600dc01a81f11326420c4d587610e0d0b964c48981004e07340e38e0c83e307c400b801500260cbc4b883371336424469c802510c600dc01a830f13ba20cc6cb89aa83e31fc41728017002a004c1978337133641a443c8d39004a218c0f887f7135e36763aa8bec8d3310846ce468f872230ea172c68f05ca0cdc197906900da01ac01980310b4e41ac4c7810b213e102c09c869911251a3e01980312156263c17285a702161a3c84f42e5a15a267c0098017002a0b92855d0ad133e005c00a8013065e25c4834906b01b242aa856d069006e00cc3208590a157005c00a80130c0618c44a490a98ab615ea853c43502ee10c2852c837085a1a1a84ec7fd174142061e282a6826f04dc4c750698026005c00a898321024274834887ea1330f9c43f506b802e0054009906b12f200dc01985a70b5a4262851c97121430e44797898ea123005c00a80131a720094835897910c61cb439d9090a13f16f42cf509d802e00540098d39004a218c830c037006a4182172c32f066e25c44cd83db05c9426e10b83ed069941a61f39068a133163c4c5508585461e4a66dc017002a004c301861919b6262a69cd099002e00540098863131200dc01380351a72420c4d587070e121d6c3a1879b0f8a1f5c4aa89651366260c62886b710021ddc43f887d07e6226c1208b67113a0fd42789018a107421400b801500260e14190832f066e25c44cd908307b627744cf899318760e844c74d39802e0054009906b12f2218c3968d3913561cc439f89af17da264a84cc017002a004c3f88c8b2101424e849887ca12f1b742be50958aee0d42849c8610db215e2848cd391355423e2d98d32a10b005c00a8013065e25c4842898b2107005c00a80132102005c00a8013006e00cc2c8860307b61064440889f2106260a846c5570979421600b801500260cbc4b8908507b64202845c489135d422639f82150dcd421e0df81b907a5421600b801500260cbc4b88017002a004c835897907160c8461d898f066e266c17285a71e5d0b9620c8017002a004c835897907160c844c48981004e0d3c1a68eb9076e0ee444e889f178610c406981e3056a0b940d28bc10bba1162841c0370066005c00a80130b2218dc32089490cae269a83ac72505de0c62835d06b20d141c635986b515f541ae2df8013002a005c83a898320e222a4453906b0026005400b9075130641c445483410ed207c4840c337129541ee0368031006a0a0414282ef063541c65c98013002a005c2df875d0ed221cc4d58955042a0e1482e899f064241c41a85075802e0054009907b0eba1d443b19074a0ff005c00a8013115a2b9c012507d8fee20ca83ad07500493cbe01980311e5d41ce8398024a0f741ec1c28b6ca0f7218c69c89ab20ba267c2df887520f641c606c9070a0f70c8400b801500260e8c4aa9079842a0d4283bc5d110dd41d64d59073a02e2592838c3a5131d41be0a0813d035e076a836c7c70f2141ae01b803100de3e0625c8f81097941a6197899686e70dcc3955067a02e0092832c2eb1601418e22f845d15e941863cd87af0e1226aa82fc5350bfd41762da8d32a0b71eec1f98884a0b316c42c64d0b842e342a82bc7d10f9e01da82ac3ab20a7) (q (ReplayFast.packedGroup 6 0x5c00a894905ca26ac4aa873300da343420a8fcf0846145c18c910f12e2085459b879b1ce2227c44e86570fe21fdc4d389b7115a2eba738c0150026005c4b88955026e06bc1d78b65136e227c44e86550cae1fc473589a7133e153c7388852a21f0b944d589891302005c00a8027002643cc4c1889f113a197c4068adf11be43043dd87b9189244361fa91018c2a2202860c2e513561ccc3578989004e21fc4e486e510fa0fd427d8afe9a1b004c035870d215a059c00b80151a1a43044b84d0d8026005c00a894903e243cc4c18d0d07a1430600b80150026255409b81af05ca26ac0f88341042a43041d2905d12d2267c06c835507b20f42866c2e51356262401384fd08ba0d7c62450c18e1a07c400a91011af335e412e4d0d87b222043018d0d0c1e43344c550ad83e2005404b81112209422e32f889e9df310647f04ded9bda265a706d08f13152f5e088837c976310547f045e38606214a1afc981004e0c9c1928afa826f005c00a80130bc625e45d88137004a41ec4aa82e513560d7c23c89c321150d7e18782e513561cec01b8031002e005400984b70a8220e4818879d0fe21fdc4bb8bd7135d04de09b899b002a004c00b8ded12e20f6c19182e51356423c4cf81af03e20d7c706837d06f627741a7899301b2093c77c898e9c1b266c00a8013002e37b44b883db1762178c4bc82e5135606bc0188035082a3aa44c98285060610c21afcbb1006e00c48564137976207c401b80330062005c00a8013006a04dc1af8971215e269c7068fcf215b153424284b69c1b423c4cf81af03e238341be4fcf884a108c04e413787b204dc7e74dcd88f234fa09bc0150026005c8798971026e2ec48574137a11e267c0d789a71c1a269c0f8806b006600c41be8415084a37340ed81369c1b005c00a801301fa042c7068968a147073c08f4fcf83e200cc01a806d00d60d942094bb183e200cc01a8bb11f9d3be6083809c976306bc847899f176226dc738876713253bde4c48981004e15f42c0885f1cf213fc8688c489ce31cb417289ab1312260400b8015004e004c10a874d12ca32cc745845f08ba3714193832515f622fc49b835507da0fbc46b493785ca26ac22e845f042a26244c0802701b224dc77b82b904e5371617289ab042a26244c0802706a2393406c8ef6976306bc00b80150026178c39682e5135607c44148bb112aa1dac10a830f1df227741358977129608f4365837b084a108c04e881b1b892ec64148017002a004c0f88bb112ca39c41bd82e51f1e26aa738c017002600544148bb112ca0b944d5806d006200d418d8f8f04f52ec60f8806d006200d485645e3802e00540098e71134e178c4c188a91761178e73889a7002a004c00b8ded12e2428c45685e2a14739c44d382e5135617448608876a0c318648304e71a14639c2885c751096d428e00b8013002a43bc4b481cf2146260c4538025006e00c488586850a8216fc25e875117c62592885c1f10026005400b90a3130621944538655002e004c00a80250b7e0b944d58017002a004c43a859b08f21c644e18964a147005400980171bda25c484790df133d4186861885f1889400620e8b008d3f30f44c141af802e00540099061131606bc4bc83851bda25c41c8898f0b9a004c00b801520c2262c0d78979070a37b485141af870a005c00a80131bda25c4884806b006600c471785cf028204f480081af0d3e076a884c38912d143be2e18f2ea0c300540098017070a37b44b89061070e2552830d06113760e143b4907b070a43ba6f6c1f11bd943be0f88017002a004c6f6887112e222b445389a721be260a807c031006a1d4c8075061870a07c4019803520c142b61298d5d063609ea830c38b1f9f0d944cb4c2d8bf214f43c84aef833e068444f431b85e20c6a4d9c10b0b7a2f32172c037006a0b944dd8aef136626dc3eb8d2e93670b944dd8c2d136539ee17d825c985b00dc01a8e7a936720a45778fcf13660b944dd8037006a30b4385879b20c20e8c83d5061802e004c00a89650fe6255471ec30f0e6e20ca706c1cf01b2047a616c2e50eba26ea577c0150026005c17289bb130630b40128aef20c21cb43af874512aa44244b24c2d8026005400b898305ca26ec6168971006e00d46978c6b8f362b92616c1f1006600d46354aef80da00dc037803521590b9617289af006a00dc71e44ed847a0e0a172c017002a004c2768955185a383443381f1006e00cc018803521de0094187910b0f361c2435686c513661fcc3d087a3106e1c3c38885410a3211e411e8241096a0b941ec8367188e04b61bd8383025a0eba172c989130210dc21882e5033e2bba885c017002a004c27689551c1a43bc0129109861e41f2877c017002a004c0f88037006600d487787090f361f5c4c1887f15ca0f641b38996a1df1b144d986ad002e005400984ed12aa38340f88989130200dc0198027006a43bc4cb836707b2200444e889b16ce322c20e841b0a4a252c46f90f3130621fc44087ad0f56180c62485910c46267a877c017002a004c27689551c1a1b144d986ad21dd441e1938860a20b09741c150ef900243ba880c1f1215543be1a0886703e21c4411e8c4721570dec1c18d3982160eba616c1f1070a0e3c69c4c2b8c0621f25aec7f70e29147e4b485ad21dd13b600a8013002e147c4b8838b09d9) (ReplayFast.packedGroup 6 0x2ebc2ba8e8a823301bc01385a7026e269c08c8993074642343b4907a826f16ac4c783a521dd046601385a702320b944d58017002a004c43988a920fe260a08cc06f002e005400983a512d203644218baf12c901be0098017002a3832035c6cb103a4212013c06b135e009c582898e806b08f404e4027826e01bc4cb81f10392071401a90f31336105c08c81af002e0054009839f12f20b944d5839b12aa1cfc03589891302009c20c8bc3113a10c416f88c9061e2b7c4ba880f15fe31f40f881cf134e00d400b8015002600cc4c5851d8c8241620f8c06f132e00d4879899b082e06bc640406d8a3a151a01ac06f132e07c40198035209e004c00a801713060b944d58c6d12ee21fc03589af0d9604dc037899707360b944d5806d0f361ebc4db88110e9a41d403589af0e9a214c2a08557134e073c66d86868233005c00a801305ca26ac08c898309371eec1afc3f310fd046600b8015002604dc03789970736255418481af21e6266c20b8b5e80df01bc03589af03e22c42037c013002e00541af898b12920f641ed894b20ba004c00a801702260d7c4c5849b13060d0409b82e500da01bc1d78119134e073c4cf87e9161f22d4448499f80d626bc12981af03e201b40188015006a1d3c13f8303062a10d41548c4082330b94036806f0232225444988ab0fd125260098017002a0d7c4c581130936260c1a0806b135e04dc019899f004a34341d7894900d626bc12981af006200d40e7843706062c3a686c017002a004c8078fd112aa392c4d3499f8026005c00a835f1316044c24d898300d626bc4cf85cb21d5267e0098017002a0d7c4c58113068201ac4d78137035e00cc0188035075e094c3a7827f060610dc0e78949934e046482c449b868201ac4d7813715ca0b944d58017002a004c3cd87af0f4a26dc4bb88110d96126c49bc74f17d9126e365881100da0ebc3a58e9d0e4a096c18c8853093634ca426c6cb1d3d0d7e06c82e5135606bc261835f026e0d04089825f075e01ac4d788438ea200dc01884890b7e12e234fc8a920ed0d7e03589af026e06bc00b80150026264c1d189791326036417289ab131200dc018802706be0d44868820f0d3e117c57f88cd0eaa013c24481250972073c2dc89a68d3f094c17289ab006e00c401a857d1dee216c372872d0e76122413f84b7136e210c394406b826e06bc17289ab002e0054009806b04be0e841cd896912e2423c4cf80d909860d7c1a88013002e005409b806b073625c41d18979074225a4847899f05ca26ac0d7825f01b2130c1af90d121861cc435789891302009c1078ee70d3e3bdc372469f85ca26ac4c4802708be2bfc46388cd12b2013c09281cf2106189a1afc0d905ca26ac4c4802710be15f422f845d06be232c624804f03920492261c3ed042e0d5208cc017002a004c30186410d3d0276184821304d501ae08c8937134e432c17289ab002e00540098137035e046449b89a70cc626cc73884c321e6260c80b89b712aa1ccc386806b06de0dc4088894903b20b944d586af002e005400985b9215e155c2cd86a908f212144268b67013a0c041518976926f130c00b80150026255409b81af1f2220344058fcf12e224dc4dd83a520ba34344b4493785ca26ac00b8015002625542618f91101a202c7e78971042a1ccc3578137035e219c84483af21b6267c7458baf09fa117449b835f1b893f3e09b82e5135626244c08017002a009c009839f073a43cc4bc89691306073c66d8ca70d0e21f482d88810cb613e41fa8b009f232e7c26181371f223f3c1b784850b493e4626182e51356005c00a801312aa1ccc357870d026e06bc0f889891302009c856809b04ba0e0c07e810b12d239c40e790f313061c44387889d1136048c120901304c643048178f90a15b1c3485684c305ca26ac00b80150026255439986af026e06bc0f889891302009c04e82d71da225a473881cf21e6260c388870f113a226c11e90130706430407e87bb0f72048c57f8263205d39c600a8013002e25c44aa8969075e4174686c99f01b22ebe17289ab042a32cc745835506a20afc1f790cc929342b417281f1002e00544a4881318e5252617281f1002e005404e881518e5130e08c85d9002e00540098955026e06bc4cd84c3132e0e744b484170832322c6418433101a071486444c3a21e266a08ccbaf1336046420bc3db21f1046600b8015002625544a48baf133604640d7910f132e105c15c8b5e882f005c00a801312aa25245d78d0d1336046417289ab0e1a04dc0d78989130200dc0188027073e0e744bc89691d160834738899f0ab615f42bc80d7019e13fc3028aff1892269c57d85b9082e11e425a84b90aae1daa20bc2e513561abc4c489811a7e111c120826109862b7c20b84309ce339c44cd4d0d93360b944d586af002e0054009910f132e343419488610ab63832887c2e513ba26aa686c99b05ca26ac3578137035e005c00a8013073a25a4686898b1ce334cc2d88c83134d343617289ab13122604013855b08be1174430832b117e235c30881470392035c0c0411985ca26ac3998017002a004c09b81af1966265c4e48b37073a25a435781f1131226040198035083232e45b286570cba197c4db89a719162004406897715be43044c188ab0f8e0d9c44783d90c8210c4219899f04c2072408c4baf8026))) (q (q (ReplayFast.packedGroup 6 0x433422e8a0d0b2203041bf50cd930e027c46b89c1219a08fc45f4da787f2369c1aa50cd9382027c4c388d7189222fc48a8325052207ca694c0ad01521d9c1424c898d96287436886d3126a02c460986ad138202b4054809f011a022c4c3808f10fa1b9c3728cb3042e083c22b84fb140209ec11e871308762bec62486230c2a28347148591018617f2630c8790e3a28643568a21116e30be3d286e68e3b28643c48a29015e02b405480690e5a1cec3988a25143a1b2c8568c2f10a61c7425b90cb0b8a22c2609c78914521ab40348c131912286469486cb144222dc3d286e70e7e28042d990cb18c134a63c480ad1452304c6448a19143a405c51280af0caa226c3f88731113e2f4c4008a211a52165c42986d3082a218c0468767220934a620a88630d5a270404f89870f361e1443e887f0dca1b9c1ec817f057613ec1e78e331411322632a889b0d861b146944c138caa304c5108c89182602bc056808d011e43bc50c86c30eb2433487550efa1de28546098a2110f2019c03486d70f4a1fb48798fff11e62832877cc131442195443c808d0116019c04780690cc638a48778acf14321fb43d28c87144a3ffc879c789145202bc05680a90e5a1cc442984bb0e3a2872877ca21141a156c307887d0bce1dc444d4c138caa218c05780a9011a01a436586c50da61b4450e8a19126a405c51290ef219612d425e85990ece097460950ef8caa21e403380650b1a030c075841319be227a866c0af01521d6437a84b70b2a12f2856c06700d21b2c36187eca1431ebc3724d218c1e21f23c4c5bf0f1133d61ec83548f130ddc3c48b279a4228923c4c377215a28342c480af015a0234047878914321b0c36286f10dea43aa3c4d0a1114e28b41bb90ad141a16343b18789164e33d4866478980d20ddc8568a0d0b12113436b8763214222b44538a2d0b1a02bc056808d00ce023c3c490cd126a1b4c3f690eb904e214a866ca2d011a022c04780eb15ca3d423c4c0af015a022c047879b0f4a214c51087890da624d406180c10bfe19c42cf50ad815e02a40348567215a432c866904d1449436e60f8852a19b0ddc690d0c91a41432e22684769a43348444d50c9815e02ac046808b011e01a432a86a3142a166c2cf86571886114471484e50bfa1b4c0638934a15b1b1436180af015a02a4046808f215a28943ab882710a61bd482650c18caa321a857c1630bfd42b63ae88750d8a28843618a1d0d5a02bc05483a314021cdc25d847916cd4286437875d1432023c046808b10de21cc5e48377214228b4447879b00ce01a43f486cb073e3d4450e876919662802850cbc9144a286480b8cc11439423e2dd888ca11b17f47145083815602a41ce813e84170c9410550818d46285283fc06315fe254c56f8aef1e7d41ee078858ca0eb1ba442e8350a0bf113c3c8505d8112244412250578f9e11ac3c8853b08a9413e2008331079d412e3ce8776a08f0dfc73d837ca05f008407b5011854a1e5a581c36506c20644581500f86620d84804c3fd07fe01da7f4c3330d920d941b087050e0e06442888b0385a601da3c0c6d30f020b445818b06976f0b745db4fdd90fa22043da83eb18913f4602984b69f9f1b243844f918b6a16222b1c513032a01da2b0c5610ac53cbe19890529e3b0ca44304d738cae16a468c857908be3fdc44f89a30cfe068c1758d729e0f3bd43238645136e3bde20188909c3717bc2f381a302e6386a77ac893111e10144db4eef933e10244494ee78aae17143504eb78e9e09443924e9f91023a7633c84329ce322745e18aef05be2b7a708c02f005a1bb2707c98d13f6236a706c06312de1ef2704c6db2055380e07580f302cd380682f85fc9bf7073430d86809beb064407a4b39861a2c02009c013167137b60098df49b8b004c8234dad8026412a6d5c0131fb935860099008974f004c5d34d538026415a6a3c0131b55301e0098c069a7b004c7f44d338026354a686c0131e39336e0098eee9903004c75b4c4180263bd261cc0131c1130ce0098c3297eb004c7014bcb8026383a049c01301252ebe0098e008123004c04840458026011204ac0130129011e009804696bf004c6fd404980260122598c01317e92c360098e109617004c6a347e780261f9a322c0130c892c1e0098d6095e7004c6d64aeb802634f24ddc013187126de0098bca935f004c58649ab80262cc203bc01300ed269e0098b06933f004c575499b80262c2a4cbc0d9039e005c26181251e0e23340274993832a06241e9498f8a06138a4c4c2c5210126060c3816492d31ebc59b494985860a9a20bc013082d210e0c481668d2f35d44b2451f8a36404220bc7f10fee2fd44b242e586c60d9c1d4823483e3004c0228047168106be365872a826f117c22e8af282330b9c862406f8d5e00c4013803700dd009e59b89c9004d01be72e8adf04d60ae457f403784823a143884033901a1c42018c213004f083457a4017841e0c941a840158ba23302009c017002a004c01385a70062265c019839f073a147c4bc40339bda00c60138031006626ec1c28017002a004c877910880670e142d390a08063009c2d38037006600c400b8015002601bc08c89790b5a16a44c789a7021604e409b89af0912168c34b84b4826f0b944d58017002a004c08c8979004e01bc2d6898f0b4e3cbc1d08955042a) (ReplayFast.packedGroup 6 0x329c30b871d0dca2cdc22e8577116e316c09286d30da2235c49a88cf0162009c027471d8f1228a408e871d145a0ddc5028a0d0b4e00445938a151bf617044fe8397039e270404f89870f3622541ec8433086e106c20e82b91c312c9e2dc811d8e3a28b41bb811d142a22344558b26930b0d940608aea84870e4461d80d9130904763c48a29140a304c50c8731023a004403490cb0e3a28b41bb88630d5a02bc05484b508f21664389823d04862254621837f13fa0f644318385039e318c2194c4387b21e245148a05141a16a46098a19138202ac054809f011a022c0328987011e04fc09c8385019631c41ac8f5101f237ec1a780b110be04dc2be42438d5a304c50c878914521cc45028069219602bc05484b508f21c4c3878451097a090c3698c528487304c50c87891452281450687310f362cdc0f086ad0dca1174174870d0e3a28b44e089870daa24d43e380b10ed622ec12f9102823b304c50c878914521cc4356859b0b3e11e4228870f18a61b4c08e4011940a28341bb8789145202bc05586550022169c2d490808023304c50c878914521cc45028a0d0caa1ab400882430dca117463488b718861b4c36881e1126a1c4c23c8c89821e1692634c3772191310e6218529182628643c48a290e621ab44e0809f130e16e445b8a150da61b4449a80b1117622fc4a0847d0e260ba432d8d08988719546098a190f1228a439886ad1382261c387871108f2149423e81e10b36250445b88bb0da61b440588934848700446098a190f1228a439886550d5a322438784790b4a166c45b86d30da2047608789348023304c50c878914521cc432a86ad0dce0044389871108f231a42cd401198261ab43c48a2914321cc43738a05141a1ba422e8c430caa270404f898719121c3c23c852508fa166c4a28b4b0b8216e446889fd142a196c68482430482004402780cf039e0472644c377219231a638e8a2d06ee1e6c44a83d90f1228a42e085b913fa285444c83971ea5310e6098a190f1228a439886550d5a270405780ad013e03f40d4859f0b4a11e422884a10e1e1c4c2e085b90fe214a417489fd142a342447a8c430dce1e6c4298101144a02c44e286d31269310e11e8a05141a1e245148c131432270405680a9013e261c10481e104fe3c4c5004b67857210c2416c79b105a22541ec8430940b0ddc621844d0b66163450286d3126a03045b38b4284eb0e0c13a837c96cf304c50c808f011a022c1bb85b30b1a310c2268a050da624d40758f510d5a1e2451486cb143a1cc422b86e9042a28040338239015a02a423c84971a7e08f413f4a05944228142d980af015212ec2448a1d08f2304c50c878914521cc43568b66940b28841bb85b30b1a310c22b872d092e2d0c2cd80c118d21d9c50085b31886115c6098a190e3a28b41bb86ad0116023c37286e90f3608544478895140a22ac33884011bbd31a66098a190f1228a46338a2498870ddc6a64c138d861b1438e8a2d18d2304c512837719122854034808f0d8a1b1c2728a211886321a644c3770d8a288464385b92191304e05780ad011a023c6094c6998d21d645124c6986ee340c38e8a2d0dde22541ec86ad0e5a1b0c50e878914521b1451087f30e2208f436486c7126a218c187839508621054630c10f0705304e3eb90ea8e3b0ddc38e496982c60f5238ec789145202bc0558c130e3a1a8c50a89690b5216bc5068e6b13f925a638e8789145221e44b48a0d159e286463087310e76287451290ad21e5318638e8969141a16246098acf1432113422b8c610d5a1b943d28a210da631a24b4cc610e3a304c4b486c70d9231a649a80c10b3d25a660980ab015e1c743518a150c323184065857b18c2304c05580af0e3a1a8c50a861900d2159c8658a19193e0234045808f0ab621f471487a50bfa28844b48d8298c3304c38e859b08a2167c64489fd015602bc3518a150b1a283430c8789145216a4046808b011e31a449a80c70bfa38a42ad8c6110fa15e46228a190f4a1b7c50289691441322660980ab015e1c743518a150b1a283430c80a90272040c2cd8451126a31a636486d3195e286238ec08b011a023c60980690e3a1b1436384e50bf238a42d385c113fa3244630c55b0c1e1b14510878914521b0c50e88630d5a02bc056857b01960364502857921da21f458e84fd07b20afc3cd8a2506ce1bcc117885314021fc439c8fad0e1e10ec634471d8b4e304c43c808d0116023c38e8c610da61b4449a8c89070a326c7a885b3141a17044fe80d921d238a458a8a0906460f9c1a74da78f7221f2694c61310f9326e2d38c6110f21c742d989698da21b4c49a8a190d9628746d38c1310f2218c046808b00ce01940478069141a432c4b48235193525a66d38c1310f2218c046808b00ce019404789690412326e1b383d908222c548768e2892d31ab405780ad015225a43738a250f36326a644ca190d96287436886d3126a218c35680af015a02a46448d291b4e0d9410489690dce1ba4512879b08ae326e3b384b71936214a6d3cc13011a022c04780cb018603ac2fe8a0d21d238a2694cc1310c60234045808f13d2279450680cb018643a48464c8994321e2451486cb143a1b44369893501621db443186ad011a022c033808f1ea208e464487af0f721eec5128d29140209741c789f1042a1ba401b84571b4e)) (q (ReplayFast.packedGroup 6 0x147a50ec041202528663678e04942b1b4c8084a0d887a409a504c2b31e6d262617a8efa8407080c4c4494983ee2522500c6cb202927f625c852d09792236008801b003200744b24377984a04760088019003a006c598408f94b2094c55d408d80222f7a045c01b1901019e30c8880804f08cc3844011911a009c50c80110eba1cb43ac8a250e8e28743b08a01061e023c0468cc30fee22d44128067145a0ddc4474011811e023404591031ea200441c583891a1d0046008811d145233cc4fe8f5310c9047650483210239282650a8a09145a009c50c801114422894766870306ee2832510c08f011a022c8818f5114420d344148a09145a0f644468867116a3bb2600c8b5112528560138a1900222852510c027143200441048a158e0e119c6004a0d811e023404591031ea2009c50c82090e0243aa504ca090f362884506888d142a1864047808d0116440c61e8f50a1930fc41c48c9e9c53115c3854a21804e28640088bf680cf004450490c90f3628841bb889b0f26019c3c84cc38f3638a46618832a207004468e50f9873e374a879c01f04522baa877c0cb0b0143ae64b834ca19b0cf44324c5f838e317a864c79f141142b61a6835521070c9c06f4e29804e28643cd87cd1c514206197810b073a0dfa810c01f01e93b360138a190f361f5c7144e7f865e2bac4c2801f208d38a65048a2c9b330e7c1b04d0f9d9a28a267cc3a51dfd335632a8bbc999703c41d3836494130044432808d0116023c19b832f141242647a84b7f847a2dfa63ac1f704692d1e2008894926324c41fd4ae3968e12d24e0c5cd0b19261e15287928e3b10cc21b82dd06210fa600f81f515d502be6cc8578815b1ad40f086e681571cec68740a9901a22741738f12813f150c3fe883080d30fa48104065804203d2013c02719e60ddc008806500d2341404f8d1d01e9027e0088f6e80d3009c67c86d7015e02a4034809f143a1fdc51285bf0ec6413425d844908ed027e665802799f2223450a8a290e3a28743fb8801004e169c2d485af141a27f466a810b0155009e4468a1514521c7450e87310d5e009c4fe81cf015a1b9404f84fb1cfd027e4468a1514521c7450e8731004e27f41cb81cf015a2cdc62d8cf9101a202c3fb89c1013e261c571865b1132022446f84350866248c624831102f631d2571c71d143a223450a802713fa33e4406880b0fee270404f908115da2b8a033c88d142a0234045808f0caa195c71480670bf92b8e0e78f3e815b223450a8a290e3a287401389fd039e0e5c67c87f7144a203440588010fe2270405780ad013e1e6c09c8855116221e43c487bf12ce420446f478985720afc21b413989fe13e4343402799f21c7450e88010fee28a408585c1004e02ae35780ab0152027c046808b130e023c09c813f2106032c1d08f510986280410a90891d160d5427e83ef07e239ca38ec7890e3a227c32a8ae2a11f0adc18847898f1228a2846c39d06c142064468a1520cb196c7d7c41d113d1e264468a1519f21fc43c480111382027c4c3848917ce3c5c2d985c10e561d545128a0d13fa08f450087fd0ffe0e5c1878fa9013a09ac20e8fae8f130044396873f0f1141861cf8b6c9ea7223450a808d0116023c19b832f14123c247a8406789c2019a789c6af0e2133e644e871d88321c745044ccd8712418265dc32f203931a63d286b118da281637383d904120d824e2c609195124d60fa823491c71ecc624406781160194033801f054a0592033c08d00ce24d40b182a691a71f1c447488d98d2283444688d31452271451688e3143222b451290171999234e6348a0d0b8a234c05580af0d462b3c50c8655140a11e42cc8489143a34fc11e8cb9113e282457bc41515ed28164468cbb144a31a450685c511a602bc0478a05159e28644e28a2d002202a403484b51bce12ec22b84e30e5a33e4422883d0dca1e943c88a20997731a450685c511a602ac05786a3011e28145678a19138a28b432a80a900ce01a441490170fde28742448de71136138c65d4e1982f210ca6efc6150c262bfa6c1c2a7196b20943c948d398d2283431688d298d331a42e98cb49a070fd466fc623110132d64e28c690ace02bc05580a900ce01941bb86a30caa32d444f810b073a04e42098d8319bd32d62b380ab0152050465a813e99a30e9443a4ccf8756344a59cc307167132be2e88874995739c42194c9f81b20d5264dc7b710fe0adc4194c9184520d9a638c41b17d131a605780ab06ee31a451485bb211e1a8c4568655199e2892634c9fd0b5a0ddc4e28a2d138202bc055809f011a022c4c3808f0b721a8c32a86631c52183c2ad857b01ae15e4876887d1fee179c44d889f09de31a24b1c06312c531a615f81a30a464192631c3e110fd314e1f98430964f146c2948830938b02bc05589c5164e19542dc86a29887425c6624c3b89c217e256bc74915ad304e1878436911b16e44464b278022227c20c8d1b1411281605780ab0cc61a8a4e2c63111a522de3a08c9c8f132fb4500471d866e04760088864804f32ac1cb8cd08023009c0088a1d00d2304c50290cb015e02a425e87190969009e0088a1d0d9601a46098a05219628643c48a29015e02a424484b70e9a27145124011982628643c48a290e622814506811d0b4e00445938a150d5a270404f89871bf617044fe81cf072e) (ReplayFast.packedGroup 6 0x482e3988f12a4131fcc35b87350e1d201612088050e21481e20387df112143c619890f0a40b380467d85fea40718dc686888f0f9a2e9c0c381911c0217fc67d8590a403204c40a9026a3ff1d6c8a551fd8b8a47aa8fdc32b10c147e62db907aa3ef16dc8fa80f10b1a143c5858dad04560da28fac0f121c147ce36187490e4905260a38148a3e30e5472951a1891246828f7c103075d47b63cf8c9ca3d71b0c3a39130a3d306e419b83d71b5e0b1415451e78676006412d8c60a3cb011c1c151e3867202428f0c1611119477e1eb82f5070547761f38d94a3b716cc88e51d992461c728ebc24f070547561278380a3a71a4c8e94b778eaa2dda8e9c68d0b1147460838380a36b123c0244d498922352421184252369473e732872695af1b0c56b51cd891e1caa8e5cb532393043c8d34ff58f1616cc2978de69bbf223c6ef8ff4a38f14f40df82ff00353c7e0e48f1ea38b0dbc1b151c3903a206c81351c1902e206481351bf920e235a8dec32f073635728ddc48f0922006402451b987b20d8a8dbc32f073646628dad15d023a1c642d251b384b6336c2d251b18e82294a8d7c8cb009d46b60c980f6a3570cbc1cd8faaa35311d42c451a78d9e1b3402251a595d603dc0388234a3471c9412d8376a3431d54394519f8b9244ec2c6519d902a0c54429519b8f2a1e4410282a6a177202485d519984a60dfa8cbc60f0bd9465611e9080a1a717f42fc815b09b201da7a1c3f121a610cc5728c3d057239c40bc8f42a3270e941d18052a32316d42cd4da9880636a28c7c769231b172c8c5c3a310e946261cd832f1605461e1cb8a3e937726ec6ef91859122223c3248daca307088c3835181873e27828bfc22106c145f6449888f1bbf1f746d649f59faa377c4fa917b8ffa3fe24fac4211f6e27d446f8fdc9bbf3f547db889f1786197c46f8adf1bbe3f728bcc2a1003545de20a8b8ca2eb10641db484b90961a928b9c3d5036e059a8b8c423003545be44a916d880a100c03b516b9126223c2028ba6a2d313045804f0791563c1a4b9c89d178625ca5b3c2bf16cd438e15d90e2a2cf059c03b81b70806459614c83cea2c7458c52887391559458e398873f14a51e0655a873f14b5004600887808ac700442b14b0380222c0a807c011201d3f460088fd09e0f00447834ef580223bd27f4c0111fd1004e00880129bdb00446f64dc5802237126d6c0111b5936ae0088daa9ac300446b04ba780222e9a6a9c0111aa5351e0088d46980f00446034d3d802234f2699c0111a6534360088d0c99b7004466d4c418022310261cc011187130ce0088c3297eb00445fa4bcb80222f2a5d7c011175d006e008801a8033004400c401d80220072585c01116151f9e00887e69a9300446a4464580221912583c011160d2bce0088af2937700444dd49b7802226da4d7c011135d26ae00889aa80a700440294b2980222ca203bc01100ed269e00889a6933f00444cf499b8022266a421c3d5079e06dc42151618e62085c59b82bf0699457e3a68817090e1ca28aec0110116006400e801b00921ca28adc6af0e621b9265bc3a1196d45663e38794a2af004431c863500ed4556078818f0b1930be3588c2ea2a70e847285151871240328a7c0111b5a22448a6c2d106cd3a6e008801d1d35452e008822f20661c1c2888b02a01300448045149859e0654208514785a60b441b4514591da240a8a1c619195145060088751096e12cc2eb8052a27f00444cf87929e8f004400e8f469d9b00441bf87271d9a1c9289ec189209536be0df8daea277004431f864300ed44e65438ab3152a351451d51378f2e1e4417c82a6a26b004400d8019003a252a899c0110c7618f46d68d469ddf0044777888ea26300442398acf0e061c1c6ed851305a201da897c533089e138a896c02309ba0aa25a6c755169944ae1118e069ae73464302855b0fee35ca825c1b5209544a610482d4a24f062c0ec51258f3e29a2891c1bf036e17f2890c15b07a9447e3988a66a23b12142cd4eb78ece3ada88dc3f3061a10c285ac5ed0bce069485a410d821a024288cc1bb019109e6008827900a5445e33a8a5ca22b405c535511385820c62888c5bb0b35443e12d8724a21320045345105859e0f3a0f7c1ef051d440e44f889b0bce0bac29189729be31ac46f850eb8a0a1392861ca77042a2922851c0710ca5415e53e87af14ed412e0638164a04f004400c8d60999b333454450158d5e4052592c6af164933365338aa3199a28f280ac70f0e661cbc52b50139b262a143078a92a0233fec30085f90312142c3294ffb8a5614042ac4fcb881e18042fc81890a1e194a7d5c24f06f53d5606c8389214530160ed81dd031630126bfcd7f00a2076c0c5813c9ea706442094f3787460f5c0fe825c9df7004400d801d0032260a776c4b90976142423b4ecd83762ca275bc0510505399617e808a9cbb04442cf408b8022022a726c047008a0e0a5ccc25f1731001e1a08006899f1b442674df38eda37ca685c7a91a15375e19d8dd6904300440c28076903f207c04d88209c0b029c7d542438b5a090a018c02d006104de0168136824f0d040934d0f807e3972267c4cf20ad33ce1cb90c2998726b47324c818d62412a612c38921852f7e1c38e4c945b1f647fd4a298e7a3f2a4e4c733139128963998f549443206475b451f814e))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c14752e196ae265296cc01b204a3bec914898aa4d72a9457e8aa2a26b03642be50379c56284a10cd1bf04311c6e2be817d0af11a4e1878a50852f0e6c975411d823a286459842758e364b3c96c8275095612a444788b50cce40dc2fe42758e364b3c96c927f26164c4c9708895111e49ac34986550cca3f9497a819109b201dc16282970ed6307c980913f261e09d214bc71b259e4b8444a930b262649ac44786931fca4bd426c8dad0cca0f643aa82970032006c89a8f511d363d1c7548960a637198c2fc53138e364b3c96c9222a61f0304022530b8e364b3c98792e18e364b3c23b840f092e01cc25592e0a5cb18645514d83950e4c2c54842a78f220be43cb42978d9620749808793052e0a9c2c6471b9e8219bc38d427590c609d238dd2d90e364c4c7a087550cda2234255849725ca11bc32a8d830b1a455c2f88c1f1c29360e336888d1b064c6c98e488d8032223298ec655052e419e60f8792911b3bec446801b20cd360e98d807701d2360a98dc6d32605360e6c1809306724bda6c1c01b1b054c6600c8efb111a006c4b080250f5e456a98bc097104a4bf2979c5f909be163493592f3262b025c412415f82be02428f1c33b23c54c4e38d92d90ed612ac24b93130d9637042cd8b530cde409c8e187930e560a5c4c453138d9637046188477081e01d43cb8f6522f244da38dd2d90e3612ac24b8755258a4c4644d86550b354c3e25592caa61b08ac1b0530b951a405c544522f8caa4886607922ea1432a849108aa68e374b6493f84570e5a12ac24b871b25964b34985867524ee29dc53d8a7d0d624282985c76b260e4c262d0810f16bd4c1e1999224a5974b2c90292ed0b194bbe29b8cfa8e371dac6188477081e01cc2ff8f65209634c438d52e3821e168296cd2d9092e12ac97792cf11a6225441e92e308de05bc6d6819108163af4981530587ce0ef2981c5a101822d7a980c6d322f21e4a97fc6d305361e5a977c76725dd4bc67b284d9012e4bf42fe81bd0cce03249789232a5fb05540af92f100ed47be1c1837b23de0112977d2d9092e12ac97792f6a5f7322c53f52f9997244d2153c077054e03a404952f78b42219408786d300894bd62fc92ed0bfd4bce2fe926b1042030c978cebd01214bbe1978339067625c44c1895512c2252c1f08ea912f14bae1be837b008a095481352d9a5d64b3c96c84ab092e4b3c971920502de4bb60dc925ca5c74b3c97152e1a5c217fa38dc8650e360e0a975cf4125d31cb43a6865508ae4b7a973c66d0cde16846eb90271d4a2d7a96fc89f113648dc96f92d2a5cb30c4971c477081e17fc03992e1a096168296fc8011be62af296ecaa9148616ac54752db895612a435052d98bf24b2c20752d7883229da96ac419150148e653f841924714b4e20c8a7aa5a3085453752cf8c6e30c2966c62d18614b2e2fc926b013233ea964ca8b00ce2a92963d295110232a469d52c5a58a1fdc3fa8ab6a58b2ae44008abea587199429f52b786624ada960c2f705e20b5295fc29d0f2d4af62d48a4ea577113468d52b990ca0cfc19e8b5ea56f0cf411b528d86624a3295ad24f053a1e4c3cb84df10494ace198886487970f2c30052b18376409a957c33702294ab64d784031a194aae2f887910a7a2092954c63300ed4a9e199833516bd4a869508a8aa54b1fc439552a386ce0d841ce80f6a5433f84544529f832606541b3529d8736306294dc20701254a661ce8c18a52f06ec0db80910676032294acbab14ed4a4e4598bdaa5231ab43958d00a51f494443e8fc887833d5c2018405078201dc2818796a51b40241b3528b8ec61d4441252898f2a0f2c2ff5287808a168a935d26b0bf94966559925915914a1644a8403080a11c403b5283962a49d42fc5281803214d485751dd94fe2b045648ac523ba29b2670c33519c149fe66a8f40a4fb208c08e527b94f21fdc53e527994fe29b419183b8a4ef2a040938a6e931b0cbc4c2837e800300044c64f5d86463d725accb59133149d667d844b012949ce8618a5ca4db16c49365109a212299a938c66d24df007400c8b5ea4db167c2cd9027021e122c024526ba4ba49a6255858ca4cf2b0c4008abca4cb29ec53b8a7f18ce29f2931c3a706c549862ff925f82c62d7a839c98320e625824c0c9811129497606181649f932ad45618fc9158d496e6f0887ea4b32aec80b8ac4a4af01cc03a8410a4ab0fc453252519bc2494455a5253853e081a928cac30f3a2b1a927c2ff05ee1e4a926ca5914fe2e64536524ba48e19d4924ca7714f2405c53e4165830a0592923c675150149161918bf881f304f409f818b01f1490e35b8710a48329f45358aa71dae290291fca8b0d6e2a2291ecb65158d3d062558f40a43b4874543523b8dd237cc534821514a948e65608fe115753cee79d8ac0a46f2abc4008aaca46b2b046ba8abaa4670c644588854a2ff0ea48bf523187520d82917cab91aea2afa680cd01155e1adc556522d958648ae6ba8abca45318642bc5227957e295c5588ac514d61ac484452258d9e2192911c8b5111d488680b8aa2a43f2b0c0558ab4a43b1864550521b8d621ba290ccac7190e2b0a90bc40500ed105e20b87f70fea28044b2521589ee1b02833d06712c1484e03b84d9175d484619887930f922bcc890d0092241483e55e860f152d483610a838704dd) (q (ReplayFast.packedGroup 6 0xa74151878d00ee06449b792f12501497e07a827524fe497c6b8c33d1ae1497e255827524fe4c0c431925f07a14c0e94d849709561bfc07a865526ca103c981858c907f4adc28192b70bee35ec6168655078a0f5c14e82a300ee064465a883f250132d64b28be300490f1619f83c5012632d294dc7592535419e1e29066a56f17fc1e48796a5371bc437f80f5249609d493f8c2d24ea17dc9b58d7b867a35ea41fc1bd01911bfe07a924b04ea49fc22b8b150bf217f4869936d09be058414e86ff107e1d9c94d83cf067a25e40499318a5370a740b08b15163e0b3c94d86d3252520fe37f803901ea09d4869829d0bfa05842fc84df249649fc22b876b26e20f3c5c192b7107e0b529b8cb15163e0b3c9b786d31796381c00d536f92e225844b2878312a91bfe13a80f521a60a7437887930dfe17e426f924b26de0b5441f82f310494dbe07a82750bf2137c2fe816121a60a7437886ff162a492c58f8759253503d607a876726de492c9b880390e5a195422b8d011136400c88486e9042a4dde529880114a94dbe07a827526de0cf493f85f90bfa4dcc25584a925de05840ad8299079e100c165885511621a8c50881d8a6eb080499e40f584ea49fc01c924b26e24dbc917833d0bf217f4207815b0956007c432858d04024cf407a537184ea4dc49b753738bf217f4281815b00ed4dc637890cca6df492c13a92830caa3a449aed0af12ca35d44bb524b84ea49fc9258dc100d61d349ae833d054a006c0b083d6a6bb492c365827526ba4dac9b6c27521a6100c44a535d8eaa492c3a382750d9600e422b872d26ba4dae32a936726d30cfc4325367a6ce00929aecb1512e200944aa896126ba260a9b3c41711354d9660f8790a4971d3413a920502c6492c9b1c6cf2199095e367925304ae006a9b0c33d24f94b469688a5aa6bb1ebc753527d81260254048927ca69f1fd456352e7a69e2a3296cc3f11b2940760e78a3c9af70a941eb403984ea49fc1988039203a143c2c39157201235ec946501d89564072947c4752519407601c827524fe40743a6927f04ea00e42c680eb01e60cc4237900900ee0f3c14e8299249725dc94190c1004940762c680eb01e60cc4237900900ee0f3c14e829912ee4a0c4b282978caa35d201cc27524fe00e42878c31201232c40b1924a807309d493f901d215e2d1c22b872d25ce11dc254849700ea00e43b187690ea20a5c9498a151a024944372928ea5871864545528f9a022ad490e928e852f42bc5a392f32526285440f92c3111a0a7c18f8255060100e6973827524fe40748578b4700721d349ae829713162584012898312f64b2630c8cee852f0cc49124039a5ce11dc2758275168e49fc80e90af0662115c396935d052e1d9c01c8a150bf23d9432a866d00360a7c1e783d920064b246f9922a807325e44c5895512ca024c4b08039125a260c04a809112f61abc2d4861925b21ba42ae855f006216040bd8880852f4b9c13a927f203a42bc198876b0bf23d943368296a6bb09d493f901d26354d6e00d825524a54bce0b086670bf5494e929801aa5cf09d493f901d215e492a965ca15012a49d63c882a71049492e37f833108e24024658815b254540761988503081e402437f83cf19624a340b18821053a0a6493a4275a4fe09d49ad924b259e223c44a886910d6229c80e8d43092e11dc965875125ce4bca80ec27524964d6c967888f10d222546d68503203a4bd40b7501da4964d6c9678275112a10246d68503080e223c435927f0ed21d44698901ca49709d43a8924aa59b19d4998933314ee29247f18a5ca49709d43b1924aa527024c04a80911119492e13a8769259a4d6c949924aa6ab405c53b5293a59a09d42559292a59b09d43a892cca67f049c532532384b60dea966c2750ec609d4254933f0b8e3f949ad92cd24fe4c8c074818b0d561a8c43586650cce22347528092a6474d6c13a933f0b8e3f94966935926b609d43b4935d267e11bc25485c71fca4b3493f9317262622342e3935526463a94431935fa61e411a9aec275267e171c7f280eb26b64b342379359262e4c4c6f5809311194cfe9ad82750ec61da43a8935d249609d49ad84ab08ee01cc20784a9186249fc9aa8d3106fa412c2ff501da03a24d499f535d84ea4d6c3b4927f08ee01d4197839f203a24d492b8360a6b71d7413a5359a5ea481467d935781324972676c2a7185a33b29aac86b074a40a29a9caad14a627745335351865e0e7c60c886503f627926b3c30f1acd4d3e5638619154d4b969728abca69b0d9c1b083ab01ed34c62ff8f651a6109d613a86f10956219419c833b16bd4d2e23c8b68a6933a5c563534791020f8461e8a5ca68b0f841f88a5ca6872a8c77c8a74a68329ec5618aa514aa3ef451f533f865e394473f533d86f604a41c1507b8b9241ea99dc179086d4b269648ac2a673227c969880126514cde3cf8832a66b29ec6288a78a66729f40938a6aa66329ec0938a68a65f031c0225125a24a29aa996c67514e94cae5408a750c3229c2994c41914f14c9e077858c985b137c6165179a2f24a6a992c32f07360d82991d31d10c94c5e9898667262e17f2990c4ab092e4c7e331859aa63b0ce419d894b024e25c2989c4df0cca17e294dc7931cca4a6c412530b876e068c0a652eb906e0ae44184c139826294a147c3bd0772) (ReplayFast.packedGroup 6 0x252e0758590878b3e0c9bc42578ec21bec4a582570f9a1b143848759078a4db29bcc231135e3d5a9b6c7cd0d8a4db41678f8319d608ca7c1c2cf0f9a1b141148dad09b244da12bc257078a29fc3ac933484af0f143ac92190792095c9628f82a6eb322c5384f83a6521cb432a8f8284af1d8412b53739916297212bc759078a252c39682570f364b14999883319160c3c5244257a58a385c9b693312666226c1ec8fd72432322c0d5825726520b9c4e98a490d6e1c3c18790310a4a20cc21b84f911be19ec7ef536d912a343431888b4a413188c3108c488b3b198c2dc859c92971d8490486c512961d641e28a7f024e347453652098ec21d644a58ac914b22b14560879f15761fdc3968c9c929748244a5875926d94dc60818044a6df0cbc38483650d8e1b249af536da63a4cd69628c8a9f0734747c19164a4131d841e28a8112961d645248a7914fa1fdc39685d9113a226c904931d8d8a3472904ca790fee281c99a8a7b04821adc3cf8b69163a1ddc50e8b27088613c449384c88dfb1bf43e78b0292970f143ac92090d8a1d8493b894b263a19d24a5c76126661bec53c87f7113619544a5536b8b4a4c0e250859e92971b1443283390676252c61d933918ef180c63b5209878a1d643b0933324ee4cc498181270cea299c2dc86630b3611e4904531d8b72198c2cd886509024c72981d33126664b6452e52cb81e64c0a956c1a925594aee1f38323076d4ad61c7839914614ab60d08122a0f718b483d46fb8df600e21e2c3c50dde346a90cd2c51139479632a8c0ea167455c2fe45f782b6104a1e2c039257617dc362870926ba42cc8f29339078a26bc7ab840500ee136485792ca878b1b1416792b5078a3d5a8f2c6c50eb620f44e68792a1674ab444745f78ec2346c3ac92bb007217dc91189af08064b146238863243247922fbc6c90d8e218c9628631168e2254202840300ee154428a936b0caa17dc451841521654dae58a85fd078647928b8c42522e142ce1eb90b323dd4d9619e83d70602058400d4969867e25a29aecb47046226ba927d24f037e4a2a95dd2af25754ce627084550f2214ec93a5319942a0a9410384df0f260bf44125303a2ae1642978c48108a94ba62fe85f902b6135403b52df958633a456352c38c0612fc2fc52bb8eb24aa468d886323ca48bc95bc163162a40e41e8860122ae4a1c0ca85050ca5479636486c710c639348f252a9a58a311a94dc0390e114a2e00c8e9aa10b20548424d87a49e361a943c62f255144168828232a4ff137c4098790a4c318b42c44fb387ee3eca8b2cc8922c9497e81c9156a4972034387521982c60f42851c075214545e694f92a2a2cb39342d2507399620f5417b82a8a0cf385c44e910920ce3f8450d89e7135a3d0c55e5067943e27ac4d88f431585393636386c9008937c600e81610c0100e601c8f409a770fc45364b1f970a20da23bcc3d14d107fe9468331058607fa1e2d2bf053a17d426f8b1f20720f141e9427580924a1a01cc47704ea260401c844d089248bc32a8cb591361fc47af4c2d85f20bd439543cd8caa0f2201cc039079a26bc23b85f324fe19543a683c915bb0cdc81c43cd88ee09d401c86550c060f34233925110fa48621e6c0390a1e0f343318653032a11dc2f9865524fe115c3968add0e9a337496f4add88ce09d2255d109113511de13a8c2115b90f362328275807249fc13a850f0caa12ac23b83cd0eb21d1c19f833d196912ae2f984ab22ae2c7c81c833f16bd2c7e19e829907ad2606336866f003925de29e882290d34b0c552484b909637bc534484b9bde3a9c52a403980723d0237fd2d71be24b5234bc84b0d45095e9698c51265100e601c844b0042095c34b85ff1eca260234bc0390896095c22680f50caa115c39684670d2e486492886fe907f32e453a46ff90fe227c69d8def25ad1a5e01c82570896113407a846725d10f2699c889a878f297c10a8a4a84af4aec01c41ffa0120f3a07acf65185a0a9c00e403984ea00e493f825703fe03d458a85f925062c7c1e3840f0956163468d93751be90f1e3788d1a81eb07fc12b80f504ea195474890af0bfe0f1c1e4888f10d2229c5af922524410f363788864879309d407a81ff04ae3a442ff83c70792489432a86ff24410f26748865507920f320ffc25701ea09d493f889503fe4a0c9b9833d22c907fe7488f650caa1d8c1e6833d03fe0f3c14f8205003614e429e872b24410f3674890af0caa25dc83990af0e8a1a5a1e4c74b26b9095e07a8275079a20fc58a85f90bfa434c9b68b1f02c20f24167876309be09d472686d304ae45e2726c76309be024c94587930de2492a41fc3cd01ea09d493f9067107e1014201888f00ee21a42819260907f1bfc1e6927f04ea419c41f8e4d215e4adc925c6cb2525393693f827520ce03d429a8d2d0ea20f1443243cd81ea09d493f8d71112a0f3458a90d30126025414e928b17050f3637f927f04ea35c407a883f1c9a42bc2ff92930d960f343cb4e4d8bee0f443a8833f252520fe3ae80f48dff1d8c07ac0f5249609d493f86ff20ce393492f883f1a5a42bc2ff8093012a0f2441287949c9b1d9c92f927f04ea03d437f90672536492c01c84a91c99419e50a85f71af5393683388631a5a42bc7264d2d90c617dc696506788ae4adc281916d256e17dc32a906707ae))) (q (q (ReplayFast.packedGroup 6 0x1bc0188aaf14aa0cb495193950c6e26ec4228cb9168e29ea9cacac3156e226c4068bd3136227ac50f8a2519a647d451f9261154a16bc6a7907f1b4f18746d352618b8a4982669c72d08ae334c01c539395fe152430f81cd0d054a8e52a8ab7155e34049c98cb914f6227c1988401082a413c5dd815b02c64a8c63ac2c318e94e4e5458ac3113e226c4068bd3136227ac50f8a2512664e066819000865b00c452a8ab704ae2abc4d889eb143e01bc680872d065a377c552939315164d061ca865b0cb245e444e880d1a122d2c6f98f1924572d9c4e45179872a196c32c889908363eb41d98d091392084c15c82bf119e09cc4e8804c865b2b0c52a872d065a19548bc889d0fe216cc735937f1e82476c2cf84790902162408781111a7e01148ab862d1ac208f418993410532108c9b251798e5a419e44c9380865b19541a0832d07323b4451f43b38cb63c62196ca8b126602a451289b1143e176468183b300c62f0c4a2832d1be7003c11f847d0e2524ce22f87b90dc90cb65e18d03136227ac50f88c715fe312456f8e7915de196c0d4886108662a941f089b3065a28fc05a85ad023d0ece54589b113d6287c44c922a806301bc12b872d0766294c556803112662af4707889e926726b44f38a1b185e37cc6548c6d042613ec0bf8c491136227c20e90ba80632ab44d689e714363404414872d0bb224cc55e8e0f113a2f0c4049393151231f46ef8aa30cb616a401890bb15be08344a786e70a921ea46618e8f039a1a1a6efc6311156377a018cd01155a383c544832f113a20241ca865510ca419c65686e7006208242af8861065629e420092a322f2056c2fe53938c6e26ec422938d80723532018cc7d178626b44f38a1b1bde1b9c22e8031117e05b468489b72725419e44e8809178626b44f38a1b0bb21e6c3d4939320cd383e20a9329065e10048278bbb02c6056c4db8b47135e18dc161917892671e944d68a1b185e37cc6548c6d0576083427d817f11b6018c48e894d08ee2cb43be880907c20a3223bc52120d10ece03782571a021cb440084770766226c4ff89cb0dff20049058b691fc2149420d81ab011234244888b4b048a4e2c0f58860876734041ca880106821764905889b16d20ecc43c86ff00ae01540518059014202947748437065e322c10483d907f6281c878836112663c1c065839d1426383c756c5af02491bfe7f081ab0a4a08fc120803f1002287468489171696322c9c586ff10c10ece7f08b691002482c11f824111360d0432a85d907664b0c51543b38356149401f8a1d1a12245c5a5938b10c20ecc37fc6ff00c20a34756538b8a4a111423e43b387620ecc63692d48dff249c48b938a88ef200403782571a021cb42ec8a1714a211dc8018b69100a3f842928415143a4b5c493904f050e1dfc75a8443099111de12b8a51100201bc680872d0bb24e041a08a87156a278c50b89a91002340444d8b69100a3eb47f08525143a06ac7828d0910c22d2c09689250766019c765412d801a11f2037c2571a0220a4396847710f204b450f89eb13622abc55b8a6914aa422410a838f0f3600e49c68a8b006f08541c786e908ba422427e80370dfe202c037841d272901be1c788df12ce1efc02e9161064e01ba9cacb670f7e259c4b688df11b62bbc883c3ef08651bfe10a838f0dd2117401b8fad0e1e1c4444d889d0a4a06ac50e8d0f1e0a441a096c25708ee3404396812d14a6299c5569089042a0e3c3cd87a90f4e00e49c68a8914ce294c1c78aad042a1bfa9c6c6370b2222540658cf48dff26b44f38a1b271a201c37f889f083a38d406d83ef06a91bfe40388090bb2226437f939395de196c2198aa307b218c445c538d913622740d5841b27194e460d6938f830607629c6c6550bb21bfc32c8aa30c6222ac2ab85b90d411bfe4d689e714363b2c6618f19064a4342096c80108ee095c396889b0caa04b431b8d330bfa211401c85890b2217341f1412d98a23f84173880111362da4292803f1c2e34042ec812d16c21bfc5018a4714be28747d6841918fa245c4938f0510c24e2e492800d09921ddc3bf87a920691bfe17381ab0a4a00fc68586ff13fe292c46f808918fa312448880db002e091237fcd0b05ce14947e984192112085437f5389a06a1dfa096cfe1082a2da423c8c51047a200444d865525ae166c19b812ca70f226c387889d143a10ec9c2c93908c14e0644d93810e1d48ee94386a0a457226c3878fad113a14940d590679e323b2a73ac80b1ce92cae10a8c2e88ef095c680872d0bb2419c23b8a2b157a2ad456192d514b648ac9338a6f18a22da496883b10836342c84485250dff287437487a7122e249c21d903509922c8a23bc72d04ae385c68086ff16562abc5348a5508ee48ec1f882150c06115c7a7cf4f06a92cae37f872d04ae2cac4008b692707226c9c0c4790caa4dfe2d9859aa58732a49618b2ca1572dcc2ab85c50c5a3b9c34b8845035a060c01c81d9096a04bc2c546ff8e5a095c70b937f1656200464582570e5a385c9bf8b2b20ce42ac190833716924b1c37f856b14e142ae39682571c2e4dfc5958c51047a419c20a90aaa6ff34045578a6914aa2a2c23b923b07e208549bec57706a92cae5338b2b15594dee087848100914de655c8c51157d46268c4925726494db61ca8397145d3e0e53c880114f5) (ReplayFast.packedGroup 6 0x264444d880b101a126c174889e8767253c2a4430587661abc0378257006220a43968b6127324e7c4dd830515222a1424d90b717a6227c20e8adf11be253c9c949bba06e282c2d48a12860b22c4414889b060a1fc403a87c909b2154c4aad23310aa0bb43ca43b38cc62552182c6af27322d843b6889f076628941824955865a00c2257c3d1079e056c9c343b3a73e1abc9cc8b610eda2f4c44f82e9060b4e7401b8a6e85d342dc9c0406f806220a43968655137601bc78883b314a62a245518395095e29e432d89ad13ce286c32a876d060a322c174897304263a12257c7c71e2a0a742018af912d22594369833d24fe361c8f083d4860b10548bc932885d316a432d8973113a0c1474282e9214e10d47d4820d04e219e402688cb119a39e470e8afe8767195478888290e5a12bc4c889cb13fe292c52789551492001c9cb8c8b101a0ecc1cb8ed1145d0ece35783b321c62d9c37343b38cb6196456f88ed0b5238841d98e8f00be002c64b80dd1dc525563e38f15053a100c57c896912aa1b4c19e927f1b0e0f540b08f46a72f105420c91791491388644e880d15be237c57f891f0622429a257c3950e5a3c442578a8514161f1c43c86550eda20a49cb922b1c4224e29cbc415083229c48bcc3371b523c52710c05f09d62a1432d8a0b0d5e4e645b0889d1cea297c6d688950c06388464bc1cf0b5e04e434384f522b524e632d939f0d5e4e6432c8adf125224e45b087bf15fe456c59b81cd08c210ec38787131132098421a44af9e221f1c25780a70146029450985a90d0e180c64b8436895f1cb478887c7105245e4257523b8172047a8bcc9c90d5e4e645b088790eda00dc5b39179213f48ec53144af9e221f1c414872d095e1abc9cc8b6110f21db401b8a630e5a12bc91d8bc3213d48ee20a841914ea0cc45a38da9135d427e39684af273e1abc9cc889d0fe20cbc32a85d910ca3b2c6f586d1033225ec9a08c7f89423222037c9bb0caa00c4414872d00de286c4f389ad14a62a2455e8bcd15464b9447986590cb616a444087b90f76427c63f923b07323b4451e523b9d0a227416e82e704d531fe10686e30b0215e40bd8c7ea13f279c50d88df213e330a6b0c7c900723582037c9bb00621cb40378991139627fc5258a5b179a293c85b88f301521eec9514bcd8caa0cb62ab85b9179a044490093410f96211491d406f865a26ec018839500dd388632a8e20a13f253c84f53418b36167c2428481021e4c0413a44afa73e1abc9cc8b610cb2196c1d993971a1101be39686af27322d84458806f14562a449a08aaa80df01bc05380a31416284c2d486190d0d01be51290b70e5a4e7c357939916c219549518a8500de1274257859aa547196432d8adf15fe37ce30f892d87ea2202037ca25216e4e7c357939916c219542ec8d0326822bfc037889d17861fc456f81a1086a10cc18183e110aa29d43cd87cb10fa180c869432d84ae155c4dd86af0caa00c43968cd325460d046b0892d065a4e7c9ce83951be54e7e120880d1e254e7620a92d5066240241e78d7107a20a7411a882106cd37ce54886af1be54e5627f86e49be72f0c9cc86730caa17642dc89b30b363b2c522847915de16b4389939508690cb63968df3065924b61ca832f014a028c49684349be742dc39680a90d5e4e6433985d900de22745e187f11d962bbc1ca8655033237ca9c3c29d00ed37ce512872d0d5e4e645b08d03086a10cc57f8c4907c225046f98e7910c2239c05a80b1001a11f438982610dce1e6c43d857b0b4e166c2428481260201226b0c7c909b218bc28a492d814a028c20a8419086e281c1ec83cf1ae20f4414e8163250e30ec496432d815219cc35785d9065a0e546b04e1987ea38644404d619786282c9cc86730caa17642dc8ecb03322bbc219859b07b20f845e68485090229c408780451ac2108c6b8432d94161abc9cc8899065942de3dc90b722b54a8e39686af27322d843b6882926064a8c537803715214a8e39686af27324e1c9515399808200fc38953878bb219cc0378bc3015219547658aef0352385c5b086af0b724e1c6c88712a70f3d0c21a8263136628c42d6812280df1abc054889903563c4c387803f00dd4c0e501838f1fa54a8e39680a916c21abc52f89d7078e282c1c790b90dd24e1c44c8f429377195412b8031155a29444dd8f11254629dc33a832f10ca37ac3688961021e4c0c64452a38f8e3c5414e840315f225a44b086d3067a35c493f908507aa06dc00d4f15935e434a788c6311156234a4ddcab51376215c54389e3142e26a43b688290e5a4a8c550921d0cb2196c2d488f311020afc788880d0112342456f896d16961ef46f984fd1e293c464f18a1713523eb43888241232a3c4451d52a3872a17643968a1713c62a1c33992a327314e6e26c851498a70c246295399913a20345e1867313c6285c32a85d91d9616e457784351366166c51d84790b5a1c4c9cac263255926ee55a872d14ca26ec35693950832346c53b4cdf87f2337a9cac38f13c6285c4d48f4293772a1c4f18a17135226ec550921d1b46196432d85a91dbe22041fb9395101a342422c9397969637ca9cacfad0e22090422c49bb93c6285c4d485d90ce626ea951c89903561c44387824100dd26ee1c78f431132106c196c1ab0e1e01be2928eca8063095c414872d1a02)) (q (ReplayFast.packedGroup 6 0x3ce468d86d3177a25e48f781631af10cb65478ac915661abc52c872d065a2aa44998a250cb22fa260fc33f256d2fa65368a2713e626e41c389d19e8606b620d9380806f00c401c8037035a29fc65c86550b663ce42c780eb1bd609d20d6c6971c4206b44098815084a4a2a01bc03104ae2acc01b8aba92ab08f41bd416597d22b7c7dc8afe806f29640b280370beb32e453f432d8cc60cb201bc037177a388403a84d90aa6307c45889548a2b1094211928a8307071c34140378aae35848048e21006e199c332928b249e0a8c36986d112d225e20b2cac9007219540b284d90aa614543018f390c02060c50a816312f1059632a8ac9144a2a3c01c86af0e5a2f3455486190cb2196c79c893302ca060e5d58a7e82cb38846238a2713e626e43f8880d15be2bfc0b680770ca63af458a8978806f40241988037162a30ec2fc897909be1b4c152908507aa058474d4037a50e0a7457c896907aa25e42fa8a148063095c018803702ca060c3cd87c70f962bcc55a909f108f2b94532418382ca095c01880370d2e060c31b8f111e3248cc8f0418384ae05945288aad13c6285c01b856700621db44148ab51c1e2a844238a65071e368c0c1889b17a6227c406841d15be2b941f88c3d11da24a430e87bd04220c245ef835513a2420a0c1c25702ca29444238a65071e00c401b8e0f0cea29dc5508ab513c6285c4d4869703062b9461e841b0cf218743c492a29e731b4427092f0908f095c0b28031006e383c01c91f514a228ec1cc8aa1156a278c50b89a90d2e3ce453b8e21082a060c44f4165806200dc0b286370f8e4e320b2c031006e1a5c41481651e8e1e6c3e58845108e2bcc8ab8f4f213e41fc55e8ae514cd41fe12b872d0d5e334c83f509fa2ae4b2c07992689e9f1714355818b1fc93d1e0b28031006e1a5c01c8e0f213e294c55e91790cea299c53c8215071e226c3f8889f082a3d1c1f88f4ea2f3227c20a8e212651427e3968257105200c401b869702ca00e4707907fa0fe26444e589ff14b6293c8338a2f23ea385c44d8a47101620347a190b7083a126c6d18b00a0ff1abc2b3907f0cea385c44d880b101a2d849819399113e1054357876d083a2b7c46f88ed1252253c84f8aab150229bc96890891d1645e419b84fd064e12bc3df83d900ba0c2426190ab93a2037a84fd0b7144a2bfc9c983f514c6220410a817d06a941fe8fa86af16c24e6444f8415273a388465c8a75140e28cc833cca70b5e226c30f861d1016203424d907e9e8f180c8ab8881053a0f645c14e21866240242574e0f807249820b2c031006e1a5c32a85b302ca1f2c8ab90b3104216320b2c031006e1a5c0b28abd0caa01bc5518a53072a383c53c932907c23a7a707c031006e1a5c0b28abd0e5a294c24d83950caa01bc55189ad13ce286c0c1841508360cdc95184af2172402453346978f9213642a9846f0c6a14520b2c031006e19540b287cb22ae42cc41086af19a616420b2c031006e1954037872d02ca296c34b8a4e92e30aac03b469793fe272c4c8858ba16e126c05492a282cb00e43578031006e195403788290e5a162c83383950d5e4e645b0889d24561fc449c81650cea491c7a18a5c82cb19542b3876d23ea059430186969273028c052843482cb17f461d894b0b224bf40b24697872a4e7c357939916c21a5c5558a45192e24e234bd0b717564a8c53a458b872a00c412b872d0b16028c0529303086a40241988415095d162e1ca872d0d5e4e645b0803720ce060e01c8031006e195444e87f1035a060c61d8b1521a63af44b88f431305060e32a806f1162455c14e879310c6060c1658855093a4dfa0d6d009066235340c1d157053a427c3ca406f8b8a18b45b98ee70d2e4c4c61d8845107a060c0d6803921560764980858b01ca012201bc03104ae01bc01b8a53155a38843e380391f523c4444f84151c1e19d47a38a789c432a244d689e7143620a455e8e2109d61f2426c8553007214546b08603154616a46a788f31136227c4d1937c9c432af4544872d1c414df63dd82eb20fd38861ca8cb914f2227c20a8337095e0f64804887f1102299c7048215060b4df4374403780de095c01883050f8e00e47d480371c4148ce8b692178f8e2252710ce21113d478633a8a769c4310547a392d6806f1f1c01c8fa910521cb478880371496293c2d48a4f13fe272c4c886af11362f4c4068e210c06185c30d8f1920fe19d41558a4900ee101444a40379e221f1c01c872d006d45e63579089072a0d345ef8e8b07de13f473950378a321c3a01bcfa9006e40da84fc5f507a940de65c8a71113e10547a340378d5e226c4068b61273226ec01b4fa98f8e13642a9863b0a293886340867f15de237c4a7854908be13e43724037913e10545e986af0f8e21e43b688291972107401b909f1c423ea426c85530a293ea678c8a5d1e8f0cdc6d4c4af1b52485a78ccdad112938862d488df11960e5430189af0d02329c155842d009a3c641068272860b01bc12b803110520c144d48a1713c62a1c55a8e21154248742d48d4f11e6220444d8bd30cfe0afc40684f920fd388652888290ce6155c6b089e3142e1db41ca8cb9113629dc405880d1a06227c20a841d066e2b7c46f8929120212bc1ec900910fe220453286210f7a08443c4835501b20742182c06f060a296c52589ff1396) (ReplayFast.packedGroup 6 0x18c469992b707b2100c16583a100a2367c13d4f8f8716299a6cfccab1b3e3e3c85fcc8b14f1367e65587f70ffe1ff47918d9f0716286c4f389ad15462a2453c86ad064645d434c8e8910c2078c85f4cab944626d44f78ab914d62a3453e86af071610641918e8910c2083c7828cab20fd4ade01882e90c6222d431e8d469b3f1fc43fb8f23227e29e414383db064645d2699c03105d218c445a89af0c7a0b3c6a3406f82b6367c037459d8aa24e6a13ac2e904ae00c43b5827505d200c445a82570ed6167496292b7173e34ca95bc63b135e36b4899c22b26491bfe9628a2313de2ae455f86ff113532b61978a1121023944336866f011916768998eee84eb16742dc86631ada18c498d840f136609d4432839b0b3632b422886d503f62baa13ac5b90cc635b431885fd26363ce426c8dad1e321f544cf882102b20d9c1108274a49f1bfc6ba5233955616bc5225067954616bc51e505d86921ba2800ca870b5a28ea313c95b0c4d388644e886105ce07ac82e459da64249822c5c2a5040d0ba6018825724b21cb42ce82e90b162ac455687f711361fdc5508ab513c6285c4d48c9b113a106c7dd92a28b171cb42c58ab9157a2a8c71087af093621f444d909d113e187430f87ff083a330a710caa3157a26b44f38a1b0f5e126c43e86770c3a20c43ff92a28b17162c56387f72706270a2c5c72d202e288c4da89ef154e3884535838b0b1642dc7a18bd30936368c05490009c43405c4f789b514461abc396858b20ce334c8fa8a4085d31674018825724b21dac71082e9156a2a8454390df14c90ba612b80310ed649642ce923504be1cb4357923305d22b1c3fb8cd324d2226c32a8ac70fee482c5558a2b13ee1abc44d8b65213a196c37f8415083602245618c1f12223ce494981df04893886710923595722ab455e8a8925ca33ba710c72d1c4226a450b89e315622ad4550921d0fee21f464d889d11361ed420d92a29c431cb491982e9158e2fbc9348331047a2b1c3fb8e21113941ee36982069c4310541cd837a85d3405c51189b513de2a9c2c58bd305d1167601888af04ae49643b5859d246a195483d924f1c422f8c5584e218ace19cc12f85d91c424a265f18ac69c43405c51189b513de29ac1c5889b1016203485b8f430936388283dc5c50c5a41ec7f2858901e612a481452358c5a4b6c930459d8cc61672174cb610d5e226c44f87f7101a288c5638f1105d1167601882570b3a48d4927cab9155a2af45738a66a46b167401888af04ae493c55a8a65246a30f2927c59d0e5a00c494488af249d4a263019288a54f0e2c51852898d5e19cc2ec939925122b1c51587f713862fbc44e8b8911354a2680b888107e229aa2cec031115e095c2ce8ab9155a2af467792358c06493a2cec03104ae48d42ce8ab11d2e29da934cac71d2e2a020c6c18b031a0d8a2cec031115e1674927c5b90d42127624e859a8b3b00c412b876b246a0e6c2dc8d6d0c064a1c927822b022616726b6cd6d254d16764c283610b3a329423c89c3158d493e30189b3247328cc5d58a44a46b00c445782570ed616e491c923520124c9291cc22b04424a1c9748b15252548d631785510d4148ce5469017152148ae05b80dea403157c06e51fb9cf247ec57d51d988f22fc22fac7c90be9471619e83d4a2f30bdc1e85121852a0f3a812c01d2049385657988151c293a267448860a233007c07b40318ece00c284fccad26d1420e4d785f10be6100c14e92bf10c60f5283fc3db071610c27d4ca750646298a7a7c8c9128a4e2a7a3c1790e393c463dd86e7057621fa422c84516bd3af665c8a5c9c430fc47104e9b849e022a710cc3d083a1b04044817923b1383e1a4857c806f1f2c01b4c7f87fa08ac1988360979b29a41f38a7a97130b9c29281ab1d9525e68118c48908b1b4c93f801b102a4c023efcbab14f117d626c8a14879713640c98076865b10541eb41ff867e4adc88c801882cb056c300406f8662448403b403787fa0c5c14e822b05a900c603780370fbe26bc3e3884500623bd491c406f8062383c01881ff14fe095c01b8ab315761f2c5798cb902da29fc52c865502ca427c037867482cb29fc56486af144e27cc4dc872d151e2f3455486590cb624cc5128e3302c907fe0188e0f006200dc3cd8a5904ae2acc55d87cb15e607fc84f8cb314d907fe564879b151e0cb433181fe865b23cc55441ffa50e434a01bc031065a48e401b803903fe18dc6a641ff80622aec1968ac11aea19540188a8f065a00dc0ff8a6d1e0e2aa45c4936b01fa042c7aa8a4283ff0cdc32a825708022d1c31d89af0c7a21949b58cad021603dc8e281fe865b00c401b832d0bea00c401b80391f520f2c19b8da9037e108c94584df10264564944829d135d0f2e018803700723ea419b83cb1b510cb632a8f1100723ce47d48e2114fe19d46d68f19112226bc41e8ebd12f231fc1964e219e2a100c14e896912f20f2c6b84037806200dc707d2351576095c5598ac110022b2432a92c297d320049614037806200dc5f48cb91c1e29fa1e5c42508464a2c26f881307961e52707c5b3065a19bc336928b102a0a8c84284231a5a1e525f4c6550b660cb69b5811124024d0201bc031006e095c01c8abb065a2fa26bcc163067e4adc5d483d71ac319bc151801897971b4c19e8bca97d300c465c8a7f066e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c86946ff958a22d49458627933e18f428cc99b112512c659b81370dc9127606a8031013e2b1455d82e9116a34cc762928a82330cec087936b0be6032206ac09f157600c456282e901aa1f543318f15251503561748631013e2aec0188ac50072167444a916d2515027e01882570e5a176404f879b01aa279c55c81191a024b1455b86e5106220cc6408c87113a13d45c28bb720d2249c28f411985d20354018809f0e5a095c3b5827501c212745338a3d157204642588a89133e16cc2c68191180112c65518391157226b44f38a1b01b2005c96d8c0f14f104664cf816d14ce28f44d689e714361e6c43c85d90ce6046454485c51fca49847ff8191031603a42328ee5219a259208cc39101b216b408c885b10ba310a08ccaf10dca085c31340d58e5a095c018876b05d209d4070809f093a1e6c12f85d9119a4b144fc85190dfe04642b380d483971634587858881ab2d842588c5500be28fc8ad89c30722072c06a85af08760494230804f11a224f208cd2c50d5e097c5b084b11062046430d86771c7d1bfe39686fe8a331cb4018825705d209d4070876b013e127446692c513f21e6c12f86730dfe12c6258805f166e20cc41889c317de083c16d85190a8e253c48582448dff1abc37f4b0f87c64812466c72d04ae00c43b582e904ea027c3cd825f133e05b44668b0f16c31fdc35784b116c22cdc419883127322fbc10b82db1f2a196c44d4b0f961e00c412b876b05d209d4070809f0d5e1cb424e8cd31a9a3d3c607c99b18012c3e01882570ed6097c174827501c2027c3cd899f02da23343968673161e12c63fb8b61166e456c7eb88311386085c27a84b0961f19cc35788790e5a176451189b513de29046698b3722b6498410b8a8d0b5a189e22f813700c6189c76f48cd8d5e1cb45358f23140626544668a630dce20cc7578bef056a02b410c48cd932a280c3968673119a297c2e29261095a45d2466c6af0dce456c41988311386117c15a84b18a323f3224ec79b04be17643018637135e18c43ea8d0102322334533411984be4bf49628a6b1406298c5348c8914be02bc63e8c811066270c9108fe1213a41a45db89271439027e070827505d2095c018876b04be1cb401c849d1a024b1404f81191572315455b4119a58a12c44fc86ff023216441f191e50bf9046645a8e45023112c6962926113f222541ec81198dfe4b145b08fd72732270c5f784b1072243f4806924f048611746078119243127e65358c5514d1027e018849d04ae3404070827505d21dac39686030c6e18ec318809f1436279c55c8a67147a2adc5449067072232f40558edf18ce0b8642f90d1026d027e962825f161e3d3c71082e1150a275c5058a8b14e21e741918c6716922d94418809f087e27e427a93849c43280c4e789c31c422fba587d16d161d0b865b08fd72732270c5f792f1147228fc2d4879d18ce2cbc6ba8fe11dbe02b422e82e121894bf696286ff16c23f5c9cc89c309624bc4927d24f15154bc61c880d9197a005c7828c0f12824e2a974c5af0b5a2a12258d24f147d127612b80310ed6097c17480e1096209d453388cd09394b6e1c883230d323f5462b909d0d1e331415d8440919b28f41c889ad13ce286c3018637135e18c454482ab1546419c06c8cbd002e16047828e7908be2334624804f03960492710ce2111353d3e51189b513de29ac5208aa7151a29f41c885ad01b20c8c4308e89069e15742af820f042e0f9445f813711ae185c2c044b180620ba425880e1093b488c01c8f390b3a198c2dc93170bfa4e3c24e86a29c4314945318a5d0cb63f54655cf4f1c41322653185af14612b8e14e896889630ba4318863704ea00c439688b5259632ac3fb8ae3096212845f7823d173e0ba43188031116a095c01c8f39135e1dac44892e919124dac1b58f0d00892b8e396803104ea0ba431b8631116a4b2c65587f7173e2b8c252859a95c700c4396827505d218dc31888b5259632ac31d8ae2a59718ec8b68890a56f068c4514c559902321c25f8c5495c7270c57184790ab214bc2cd4d6b82c60252070c03101c24b144e0cef1113509ee125827a81c30ba412b80310ed6270455d8ac501c235ac45a928b13363b12945c7f725f53b168b68ea18c76223a6b5c0510ba635ac96d899e9ad718c43fb80390b3a45b497d40e18062270417480e1116a34cc4cf863d112534ce44882e881c300c45628abb0fee0ba43188d33133e1f5497d81d702b6434c0cb86650cce038494582a307aa0cf42ff84e1012534ce17486311129270613a82e90bb234cc96583d91d424bc43cd899f133606444e08ec504ae00c43b582750e5a4adc3fb80510e5a20cc5f783a11ad54bc601889b3116a34cc44782e8a5d30b3c165827aa5b7075c0c883a102813b1650d89e714ce2a249948a7907160c8c1a780db1916227c5e0cbc317813a869658d3304ea0ba4018872d157229ac3578cd31d4222d4447899f133606442c88caa9d43174c7628889133e266c0eb8a7d1d421a92762c3d90b3a45b453e8419064632e41dc86551d894b2e69982e9006226cc60052b784122cdc5338c4f14f132ae5358cab07b629f2772ca67265229e41c583db06460d3c0658ee5032d45d63fb872d10621504571c72d0d5e1fdc6698ae29b3f267c44a4d3384ea0ba412b80310ed61cb431b89af0c7a) (ReplayFast.packedGroup 6 0xcec37d42db8e5e0b6a981c86326c141ce1989072911b007444651e9812e47a28a7c075229d00461528010a5031cc40544da5866236925ccc3411731494e2c39358a4830ce49ad517f867a494a7fac4851fe9201635b88049eab16ac7aa40bf8abe02fa620c25b188132b61ce8cac9c2b01c470a40f58da203d2896c323260944ae9408b14a0d30ccc8bf4c958d9e3252781c6c92255082e1c7820a99b7096c66d4bf58da62fd271fc6c91c7d13be31b858888ef13bc23b4e4d813644b2722c4ef20d128b63618a2c931f112c4c7456385a6158a697c67b08692fa615a82bd18b619ec41c4b978146029421b4b938f9a3c025c4c1c70d011fee3fd90fb0e21259620d8b96881f1f145c4436b81660a3a113cbe912ca34bc113869f0b7e167c43a8e451ff60dac20791931d850dae362836b10c9114e9208a7c875b1b143e683c50e09089e697896517d22e4c45482270b862f3c2cf859b075a0eac240848526064b32113c22708a617f478180c71c9a21941b58dd2911322246d98dac88a7089c9c985fd0bf24c841cf832f26a23064432822108a61b52989c5070fd1089e98993931726259444389af17d24e1411393978b7e167c9bd859aa72b0e945e7539392ca2e4c4548d2f259a2fa49c7c3a316d9490620c9240a70b1c1436385bf0b3e166c242930297272fa45c94d2f99b225925fcc8a71a1a1f5c44789af05960b3c42c84a71a5d25964b28be917f216ec43a859f06d6043c7268864a6074e147224f4f984a4c0c7a7538598aa33ec2728e4d27094e3688b800714e24c0e9aa8a75260628e29c2c5070e054e0e11793249fd308a47f453818a1e1c0a9bfc4a710b14df62ea937c995f0e7c6574cd18baa33429bec3ad10ed4dae1048368a6870a9c4a48796a6834d0c5525303934a277c509933f14c549261d58efe83bb1b1c3814197832e06c40ee496597f225942dd8abd15022fa459f934892cb4dac9248bf90b76167c888936b09024c0c9948efd021e28f44b28a1b13ce26b46459341258a37ac533530397f216ec9b58be926054dbe1cf8870a6074c0c43a536b97f222b45f49076a67f10649a04c2594f22a245338c2514794c0e1cf83a324c142868508aaa97f34cfc5fc8aab134a277c5098a7508320e7c531867526820eb451c4bf9a67e2fe454092d5073e29bc9238ed7075a29125fcd33f26060e7c5fc93558c324d1a9a0c3891e852fe65388a5f064610642fe814317f1246e990836306ca495c48d533f97d22db299ac85905e6209a990c0c3030a03da98bc5c3262b0eb443a53038c062fa42df8875073e4c0a989cbe920c12c66190885f16320d8a612c32318494c0e981934715014c0e1d18674a5fb144c2858858a5e319d453852db94ee292452e8fe314f54b1e532879d14d14a2e5328d5b148d1bee08790468ddf1bec377527f94ee29945508f0914752fa60188be926d616fc0878e450b36113c29980490672219436984e500e618ec82585fc9f9b0b448a38fcd06c1415e6e38aa49fff4cd453e46ef8ebe0e7c3778d1c9f9b031407b4be997d23ffc5338be914f23f340188769024d3ffe018876917d23f3455c8abd1ffe2adc962879f0e5a32745294fffa63a415c7ff4be980621d7401887691f9a2fa4930d33324ee3f9480b933ea4bf1fdc563524f8fee2ac28f2c099262945d65408aab148a29bc89ed2d51dad1bce28987ee8ddf1bcc377936ea1e718b42e3858897d300c43ae8be8a1a70ccc8794be980621da45f48ab51f9a2b1c3fb80310b7e166c862c47920292fa67e68fe517d23a5c5585067a61e27925f4c0310ed22fa282bc76900612fa67e68be91fff3e8c0184fe5a6aa29f25f4d01717d22afa7e6c763006138962ea8e249f470e7c6f5832f26a2219482386d1261d3d3e5388ec519153b9619088609d8b20045454ea18fc23a82722c5f9227a1802070c0db01c138fe3f182270e11388611887089bef29d45388a5d1eaa28ca69bc53709c934ce55281cf147d334e117929c92370b3c16cc18700ed066e218843305b2066c48d4cab89f64e52644ca650d5e299a63dc3db14d531560638d370c0214142fe4c438d6e37da607c1b1037604fa600c87d11020f8482b4b898d8a49fa5b0c61915112bf6282860093f32bcc93f48cd871e27c237fc7a9139117ce2f9925e8b3b21a4561449da58e4cac90e88690f4a318a174c16318f625a2170c681175629d216dc7fb1e260b6c41942578f62312400b83511cf21b8c2be41378ff620ac7d18ade81c3034c09b40d58c6e224c44784011b5a1444283809fa5ea1642018c2e904ae00c43b5825f0e5a027c50b89e315622ab43fb80d5154203846808aaf16d22bf46ba8fe1213a196c1738caa84eb3b8444d40e1813e095c01882e901aa2ab455887f7116a322c53b86272596488a06acaad15621fdc4f18a170e5a176433980d5155e226c5b48afd17123f8206ac631155a2ac43fb8c8b14ee03543ea88cc81ab18c401c859d22dd027e396803105d2027c562827514da038452180d50dfe0b84560849d15750b865548ac10f3a0b8455d46ff813e0ba4318803101aa1bfc562449d9aea1fdc32a849d0bf10b8651389f30c0618dc54785ab071202bc59b8c451dbe0b82468c85f21a11bfe5608abb0fee4c6c24ec4bf1901035604f8abb00620ba406a86ff093912c635784b0919b)) (q (ReplayFast.packedGroup 6 0x1404113866f0cda0e7c08c85971f31211628080f5108a35846eb8cff093a491a67fc76519fd375e66c80f49ac31404113866f0cda03d46b08dd7248e4cb488b90df25e1375e337866d0eca0e8c6eb88749ac3229c3e388d3112226bc2f882c51c2a1e5c213808b204e2fe64318382908b1404113866f01ea1d5c5fc884519fe491c67c938c99ff4c5c7a79174908b1b1475087c51ede16fc2338844961b1b248664ae3a2f20f524c0c6d109c2260440a90d48a0316fc07a876310ea3bb422983371a360e7c8c98cff15c63eac84f8485090201248b88205079e2c346e585990bf23f2c27285011d852b8e19b85bf0d8e1b245714cff866e16fc6b48de915c74e5c5af8d611ba11bee42c884f05e60c62174c33110ca0ba41cf86fb1cfe07ec67f86c726a231d49908ae29ddb229c9658ef50c7a26da74dc7a514d1391e08890269aff220443f859d0f4a48726b4c33d1e19309606c81248ad31f9c3814509897612e4284855881f70eac5e740f98ad20d3a07ac0f501f622cc6b485bf17b6491c07c8c251c8e498207cc5bf02160e9407c85a1094a21da6b4c0fb16eb22cc5ba40fb81ea089c32a80fb244132b625285a0823304645a040f9995a042c1d286fb01f1114e2df8bfc823302345d640fba19616fc5fe80f5044e19b477e8fa30cde37446bf927f265a114c6b4886b21061e6c01c888f1e7218f44d785f101f64bfc08c8b5e88a716fc43780f5044e19bc6e88bfd1afe19b477e8fa308a649fc0298d690fee420c3cd8e9b004243147764e9ba6723a6c43250cb8b7e2ff407a82270cda3bf47d1866f1ba235fc93f86fb10e64ce4432833916be138493a879b210635a45515083a22e19d46598a489aff16fc08583a50b4235fc37d848104aa011a77ec6c50f9a21947b78e9ba4ea0ce42708b5e9baf165c74d8d7f86fe0e0443183390676109c17b82ff2746024a6b4d329147a299c76b8a7881eb16fc07a46ef874635a218fc60121d617f207ac0f50dde22cc40f8b75245e0cdc2cd859f272e1214088917100360a7c12a83cf063e0c025bac3a316e91bbe07a86ef213e16fc6bf49978b56265a6bfcd7f0dde03d440f83371a362ff46eb8dd108462c342cc8dd10cda19540298d1b1dfa3eac43592cb26b212d428890ca961b2c3410083829f5712e42268eec9dfb108c680887527561cb411e82f5209e400c77e8d7514ce2ae47f18a529dfb4b143888ab69baf346c19b859b08a22d7c1008205090a45c49b283cf063f0b2c18f4dd18cda19bc00d92029b0f0cdc2118faa9aff0ba477e810b074a19bc6bf4d798f3a356a62ad2c714d51bbe2df8d1b0d921b1c43186ef01ea2d7c0b18c550cda19bc00c8ce71ac3058c174810f084603241e8819101f5339e1d18dd098ab166c2cf8c550a661802153c63d135e2e9c47040f581ea0cc46f581151bd201bc67340f5a55e03d443c82a70da21b4c673d2931af2058c5d4888d884610944464c1b859e08ea153c0f5255e21e415390cd26d24a4a153c87909c20a9c3798c3b0bfe26040ad82a30f320bfc67382d30825189e0858c1a81eb4abc6eb80f5156a2af45378a5b19661e6c6b086d10da6189a6b0c337054e189c1529319142a1e4c11d84df104a0b3c6c346278b7e4a4c9cb9203084635e2174c3371dfa042c1d28e510cda45c482340f58c4e03d431388632672058c8418ba907aa358417453398da61b444318b5f008e0114436837e8c4f189c9655083911645b426c90ae81eb21942df80f49baf0cdc68d83a31bd21b4c67f8dd702c6043c2128ba9208302341bf4cff808a011c1bf40f5867a0cfc5af84e101ea267c443904081eb03d48418cfea557137c2ff5211845e48c2676cd7515852b8e1ae83d48beb415c55341f186621b4c15281f12422204c00d816107aa17d480441f1902a0a8c908406f880201bc57181f080df26bc5a387d300dd0a9e2708ced26720a9c9558fca8fd701cc03887eaa76f1f646b1535d866240248078363046203b403b46efa76a1004198839f0dde3fa41b0935d174e056c6d253b58d8a1f349ae870900721c129d9c41b1fc14ec61f78afea75f40e415453ad883610d29d5c33706f54e9e4658c49009a08441394ea18eae3dd2686cd0d1d4245b2342d3a70d094ea60e38684a74f228c2168836a5974b2c447511594ce299488a8a6ea62b175c3b49314a74b13846f853a389c21e62379d0a30de53cde19b837d1e6e0e0a9d0c89f11364e7e20a87f117954e761d289f98bae3e620b2c4df02ca27e29cdc09702c217f430085051b96428c32983d5032607fc9c984e500460aa29c9c4e1054a02424eac5d113a93dd63628f74a70b21846528b18a3ab0e848ea53618c6222a43e6888e983b22b43b1855718394d6e7f68a3a97f3229c3ab8bf910dd4d6628685589b7f174c2ab8dbea60b036c30d857aa607036c2bd52718f66085c59b4e758e6639d246ac80911a93f767db8fdc87831f341e0416b803e05aa69ec8a91a791bee00f86faa40f0cfc98152038cde49c28fbc673000d47a60df91e880230cf40085197874e47da8bec55b232d02fe19380be81eb138407a4c6186763182619d2031865459e45592070c8a45f212bc7b304ad265e1c489969c6b201c71a4e059c223812037c06f00ed07fe0b181fe9ce302947384d5f9c22357a0b5d16702d534f62e38d3c8df7) (ReplayFast.packedGroup 6 0x3f3e7e78600a553124c429529387420144280528594063f4c4ff52838e7e295a93fcab51d16296a8a6c563229949d655a8bf31579460e3b09182a4732af4533909914f11c1e3a386c30e0d3f3e299844f063d2cce1148fce941b28345998e44a43f3c646d6914ca40f2b0c3588ab4a3db120c22a51e794d61cec53251cf9a8622528d2c6cd0d9e024a8bcc75504f9450618b88529d6708c4759512b8d8a1c1a885c4ed0e2543ae1ce837c850b0c5c1158284a19b0c5c14282d110a537166e28892a13f2ad4537908914b5420e563873b1569404636686cf01213fee5638c9d14b53bb690f8ac69beb2b0455987a5159137c612887289bdb07342194dcf86624a341fe82c307a937260e78a3a9ad7113c6f24c358d9a2192618c3392449307e1ed8430972b0cdc2f94b8b870e28ba5bec6c522612cc697a858c95fb4d4c53c4aeb9bda13ba06ac63701aa224c6f68df50b21280612983a31d9a35724c1c8a910dd25ee53e8a4914f647b45404969911a113c86a4871a34a27920c6c18d03b5009611380251a361b3436786cb10e205840df86a690e325a44388eed044e346c012866d12f6006421191e692f71b3c36691a712f6011c4c5809313062d0486f8f5082571b0c24485bf1f56168443a812b00a525a611384d110e3089c3a8887092c32c848574871844e12241138d1b0d861b2c36786cd004a21c404d852f0a7a02548958c31166121c6438808d0de61ca2438c87122ba1ca404982f5172921c64bb82f9172a024a353c09701220cfc20b46918a7214f4391468990fa22043d79254882f4ebc1eb436d8d221a5443742ef85ea0be439240438d121a344374025844e010c26882271a361b2c36180430d4e1b3c366836d05de2804012898312c2105c961436d80861a9c1138d1b0d9e1b3404a8163183e2c5430085370a661d44394836d10e21a6c43a472184b23542268c8ad0e9641da246c29d0f961e4a08ec4930d45010e11380431dda047436786cb2022058c58a82ef0c02428c04d84d112d10bbe0b18afd1629047611380430e96123461a811d01322baa08ec22700861d2c2468c35067a047420a8df102c235ac5c582ef1b9240241fe90830aa60c645be872110a5372619e801f07aa07dc9a6929f0bf90bbe00f83a904420bba5c5c74b171535ae246811d00863bb419e82270e9637c40b084151ad60f540fe8b7c9ad7372c2fe4b0980e63722246c22700861d2c5848817111a1c8c300848d1ad52c260218eed023a089c3a58df102c2105484f8601067e02442278b8a92d3194c154819512d1010e0218b09044e1b3c366809502c6180429985371ff61b0c58a8c310ea22cc6394825322812c26021811d082a089c3a88227013602645bd837693270a641ea4043844e2cc46e786cb0086264c0b18afd95fa2c226e7c11d22e2373a84fd2b32735373e6e78ef58ea2089a6e7cb31023a089c6f88dcf24c2058411392b31dea180422792069b9f05846e74df1a1aa023459487249b9f089c95985fd0c02372c28284e10ca63f2c0c9833f182b2b8c0ff4b31844e1d441138d1b0d861b2c36786cd132618ec61891788de70bfc411411d844e1bcc3a58eed183e404460a936302392bae40b837685df27e4575411d9dda307c113874b023a3f2c5988dcf089e37c4300881902b61c9432982ef0a26142c4294fcb808e01243934b318bf217f40b090d5089e012208ecc1f023a20445798b3102b62de26e7ceed2146089c3a587270e46206473282a902c24acc6e583d28087089c36686cf0d86010a616c5370a6632524c9c2270d9a1b3c36592390ea643aa379c227213e442c8e78c1f0de63f2c8088dcf1b824334851927d236a11542828653132630b415451cf844e442c8e784910b7e166a8e7c63b1a361b2c5849010a2172c5468d90118d9a1b3c0224dcfa13e089c6e78c1f239e1b3436780439f96404402480432215473e6e7909f044e473c379875124ea047660f8efd00d6007400d80490239473e6e78227239e1d4493ad2610906481c43252618e4e1c8c17e8822a39f307c1138efd18761d4408e80491796207400d411da39e04726e7d09f044e373c68d86cd0d9e1b2c91c863b259e15645848049228148e611386cb0d9e1b3458a85f9250601247fd9140a4072a343fa8a8aa2f315645848049008612da875cb150bf24a0c02480431ff612da6e7c2270746373a86ac7271cca1c8a84fcd25044d223629b85330e450ba69428702859722b43b2937c844f03d433182270b763ff41658b8f05d117de5798794859703d433182270d4e444486a84850902223440f909f00920cf4432820504024aa419e9365079e0f5c16585f6a1ab198c58693969e733ce452250cb8d6e1de2862c5d117f92e5619f8b94a10740241e185630a0e17ea820c2cb10b10b0618c82c105960f3a11cc2d104713e663e286c521093d3e53b8a7914fa405c5404f39947a290480b8a3a911b0cdc6f48d692526058c60f860109be2232786caef08651c1e38382d10e053bf66478161183e35ec0484c8f812e02649d246a7915218c464792cb080a45b42868b210d4e1a8497985d503b13bd604c939a9d8b3b145444dd7936227ac50f8b009ac326a44f18a171601011602480450b4933fe11d8e06908b042c1d290411ca1140618a824f05050b8630c9239039e0b8207ac0f5108a))) (q (q (ReplayFast.packedGroup 6 0x55c0618ba706c62d1c435886d0c9a142c28784bc8def0cc420083d520e601c437b450d80de3cbc45480e30662219428682a90d8628f45448aa310872a5c0e787858b56181432b86808a1b0cc407b886500de007c79788a901c6100428682e501964c8407383d50dee41cc4cf86cb168e28f45448aa3152e180c2d590a88def01d4163864d168d0b9603780f7003e3cbc454833108020b9403a80710c9a487a286c0f701d6463c9a842a981ee3cbc198840101d633841b1823110da2c2c2c6406f81ee008400f8025229e2c54857894b00de3a420eec0eb036f0e7c1b140f79e5e229c0718331080207745a381b705520e7c1b180f72642355c1ea87851a350aa615481dd168e1f8c3e68401036e038c9909073073e434a154c33103ba2d1c87886f710c906de0ee8b471e5e10040db8ba70fc203cc9e190f110da1c042c941b7908607745a38f2f114e0cc420081b70b960aa403b87e901e60a9417242a99e5e038c288850d09de0aa402989e910d612f20dbc1dd168e0cc4200904f07aa06dc1cf83632786380c2888d998b9613ba656c5890b1a1444410484383ba2d1c20080752049077679780e306621004443914f1086077458582c31b3107769a681f7058632b40ee902720d31b1c43241dd995a03dc03b836305ca143c43581dc9e5f100444990691e5e453e31b8024a0d3100444888930a263dcc198801f204e351c03b8da50186453a813c07103260b92797c4011122224c2898f730662210c1638b0b00ee4d340c981f705c9038e198840107563cbc1b08363004a03b407185c3058601dc0c688910a26224a656c09501260244024418d915206322e1c3310802409a0c6c0fb0b8606340858cac93d30cc4200836106c627a463a80f3204f45cc82742a9866210041d49069261a0d8c9e180eb01e61f4c6d28167012e06dc154904ea04b0e7c9e14e138b6a12243a8878b1c2614227b9c331080222444498b51174e1f8c0c4929f045241ca7a8c7af1af93bee20388909b0b36145434c9f8e7e2caa57bc6210f5621f24c5cbd31016149438a403390ba0c9419388bf1a1e00cc68447f38fe638f2045c7cd0d8a3dca022c98b27ad00764ab84ff1892189415e8c9e80370e2c7a1401980324be4813808b15ee227a00cc01d003600640224b5f8aae1d9c25d498b93364f9a024c5bf003a006400d8049204e168c32a93670032006c00e898b0b6a2d7a4c5d02701162d047a8801d003600644c58cd7114e22b477d90df204940f62e8876320794fee2ab84b4a4df169c00d926ea7f301c414e913e808b19540224fcb9f9621ca9fbc4790b453f2e43a876511652f1e2dc8bc69f1b26dc079851c9e070cbc8a54cf18b3206f486a4c618d2243540de85a08363035c2bd418d87560cbc6788e5103620632354c48919923e3429892608d432b5c24782530e921b0c6a8932d18c23f2c19c8d591e06391a0ecc50f06ce4a7c2c3864c831f1a84354818f03b14f4e29d84baa7a3158c0ca86d10e12143c2258077058a1e5a231c55b21da21f42bc82bf02f613f462488c700c623c449e896f08c603741a393d127a62182231c00d016a424c23153d18af213f476f93d115f545f600680b322fa3fdc979c521099545761cf8c6ea0230f7c9794fbf8cae2a7a637c5bf1f7d31068af902692371b3c80891a5012a4572438c39f13c2333c268839f18de4f6c197874b17aa21c42cb866f18820dfa438c4d10c060e7c1978c6f27b6009448d85fc818327940608870a7eb46642cb85fca7e729dc5408c6d14f54fc654a8a9f0f4a2a626f2c4831bc93d4e81c8f5307a137163208dc4a7df402423791f4a7db29f453b89c314f14fae3018f9093270cf44c953e9a61a01da471c7b111c54f9e44987d50c894f962e38982a7c708c403b53e184a62d329efc7d71a2d4f7659b8833015a0ad41308218a7b7404c54f8aab0c0a2a429ecc8a927af224444784030c894f56430901f06aa0c9c57d83ef18914f4e83886bd0f794f4680f83250f7a1afc43051858ac6461282ad05501e2222c6d6846f0b254f3e44684e4896f120c23384b6a79b01dc5d38d62a797042c09e804781c6011c84053c98442092c14053c787220c9c0668350a78b30bc1078d0b0d6232a46368cab068a0fe443088d70ac21b0268ac6c31a294556447850d0d552bd605a817b15e9050607983ab0b9e45540a044a7a6fe1c0c17984a7109d4dfe9bf8702a7870cc41b1900f01e60b4403b53c18d8a354c3848231045244dc28280769dcf22ac77353bf8c6e1904539865714e93756336848924c11f2e3e58dd510a14ef61188704a7771d2481953b98f561eb446b506b8f6a41aa9a6d29f26990c7e0b0831ea75f1f6c42947238d861d0c39153aba5d228d42d48a38a41329f453b8a81265633ba7eecfb724123f729d2ca8514be3b5c51a53a395862b1c39a9242a737494443e538d8d6221829bec14d07794da636789e4a6cb08bc385535385860aa299cc30d0f4620ca875c32f21d54cb612991f2a1d7041c87552838f460c2c4194fc19bc62b149418ab09bc7378c7e08a58a63329c42d48a74a62f2a8c39a8aa6a5ff26ac1168076a5eb24e459c8aff07ba10c2979c3dd15fd4a6e3e6929b17254b3e5458a8718da2a42965c9dd149537c63aa8df0a58f2a945508a631fc6293a2f8d1570be23852961c5b31cb9) (ReplayFast.packedGroup 6 0x411a435c3371bba219238cc1db0806266c585888e83b7224c3258d46827f0e944f0413d86fa04fc09e8c0f01de076a0b7c5cf00de18dc0b780ef1b3d04164358719020a1682411c4571d151d4e3a8812b8256072a390d1570b121634902846f1041128e078906e866b172c4a142a790321ca20e5d42317cd031e5389203191503063318aca80df01bc06089af03960a9c2518407018e08ac1d4923106d20cd48d642a7839603043188cd900de089c3a282a709ab014c28444a388a603043188822854f1b0c15340c18182072e0378f8b044d031e66c806f044e1d447c2812b1ba903060378cd9044e072c39084d50042128c00f8025073e27a406080c70ea64fd45b549e9975a2d048918bfe89ab072c037822709aa17fc0638b3c92370e8c86744d589aa22a403780250e42072c0108cd9044e246c69b84e50a664b343a9896184a61ca248dc507239d1c860e5806f044e1b0c7b744d580de3b3c11341cb80de089c43581cb004a1354698886489ab01bc11384d50e8a21ac0e589610e423364037822709aa246c029807313d2156466449e9844e0056454801492c31d1443580911eca17e42478690923701bc4f4822689ab33640e584d51aae22540c385fe90d71b34367809089ab072c0378227004a34c426a8c35012113560e5806f044e009469892248397336403782271236072c26a80910d9e21ac44a80251a86128c432491b80de3bd2435ccd900de089c28381cb0ea61d143f48d5705a6224c454886b1f9a208e66c806f004a4b320e5c1cb1ad6246c9e741cb8a6e208c69b8097234a25a206ac191059e0d74205406f80de36649298e7680df0354454863700de173c2c4816f240a03bc0b081db02162582037c06f0b9618dc0e54961874a21d4256813e81ab453c0128aeb1126173c8b6896101a93bde8b58b0b0fc63bdaa1ad013187950ce533812714f150c63db907c971750c45c58a30a8630e241c98a46a85f29145558c45152150b65508aa50f3a2a9aa15c0cb19a545a61268b4ca08b29cc5388a33208a2972262c4c522d150a63e38792a84f29342ad8a4aa84b026404b8826a6ff106453940c981920242793cf2714c90b96172888e894f4dfc2538704a84716fc3a884891f0a14f497c492b8a420a3448e892b0112197c23b53b78eb24edaa10ca550f4a2942a0fc46d0e11507633a8a48a8371aec43081eb0e2517d653a84190be94a6e52b8a49191a295245cc64111713b763e686c51dba4a6c0ec5137866644da930c74724c13d360768f4c8a1316fc3ae8cc909123d9c2988508911b4d0c446898ea8331b2411944a7894e0b2418c4d078d86341aa0bc333066a02429f1c0ed073a0d8a0ecc1d911294f067b987cd1dde2d4400981952781039e0738090a3831f8c9de5179a7c60d8289bc331066a44dc22580909c731b143e28e3881172c84287808a867f0cfc048423984a61d3c6ae919903763b348e086cf04a61d3c394915f00320c542809179093e08e442951d187424742a0ac8df2827247c38e54118b962df2a07c98f0a6e1e4aa06c813102a0062a05c4c306a2005c1aa832707de418a9eac387042a1ccc3578cb30dd2130c1a884fd08ba217c9ea53c789022b62712c8a91c49095e2d680d907221ecc9e3857d0486217c12b53c781b20e4400b86e3278e0d540bf9062a813174445950378e5e1fe481b883088b722ec22d8afea80f0cc41ea54058f2614dc3cb540386622c447d1540187c60f429ffd00906b21634287858ea1bb108c86e53fd861e1cf413544278132026c2134ae995d246629eec72f24e21ecc9ee53e7869215fa9c9c33721214a262ad8c44a42703642c051c599d22a627ccca850cae2a0a61dc639044d03a60748090962b30ec58a80909e2b4a2455e440f854a47120ffc6c5081e1f147cc848d0f221e4c00c921327262c5478a819303fd4f0e406841f11394eae89787949cc31ae4730536788e6460a241c48326a31194259534d8d9a123c986c59b0cd24be62d08cf10b354b8e65a85a723d54b7607986430b19381e7038977104614ec2cd527d8fea28fa8d3ca410b5a2a3265ad29f0912169c2d0859b0caa06f4334927d0032469c65a529fa7564b7293ec5a709124b8a86ac6c30e8e1a4634890d4a36b1d248da51e3a3c62a5290fcaa10cae2a526a8ce1113511c963928d511045478e39d8a9aa36b1b0c8a544a390c60ccc19a927c812b1fd4562409389461ca2048c091012a024c00c415582aa17fa8b9c7c90aaa213a12bc17f04ad42be129874f1ec541ce547860f1539206640c88170031409e6d585a4a04b1cfc56f88c915fe25d43dc90b7101e21f4802c4f716b53d8e36590049e5f1b2c5d74e2d952a1cf45264ce1950e1cec5464cb7873a3942603c5c5159d2d7e2e9805116bd30163eb871e9653083c0058017069a05ec71641b380a228440858cb703663012500d32d0d42094c56b8b2903760dfc24791e293d31d7c56b86c31402252e19d83392369027e8ab809e914f1904449486d91360bac44f46f78ec22fda286c6c50f9a223c38182e58a1e301a154c8930c8e351a0eecf63149903de288858881c7100419880f703ba038c79788a901ee01bc28682a905ca007c99086f70e1a0e7c5c88fa2855301bc07b801f1e5e22a4154886d255e1bda436c06f05523cbc45480e308020cc4908805301ee)) (q (ReplayFast.packedGroup 6 0x1cbe244931e85c30b843978a71044e29cc3ae897b0c1e1814540869f14e925ee4bd88290e5e089c539905b05c21d742e88bd505c21d7452e869f187a2a024bdc2e114fa33e4397822714e629c466c8a810c1e4bdc2ad8a331ffa29d42d58c4519522972397c2e1175a29e41708c3b0b8e2cfc53e872f0fee22a48c78a490e6e25ea59fc757167d30ee8c782e119f2172c72484730eba014c5ea84bd097214b45d78ea110923e0c5fb86c917cb2e7c9cb4baf88e64d642ac8bf70e1601d4a0c472f9c920b822f8cf0319a63fa4249c6c70121076e0ed91851ddd0b863978cd905c2124c5398ffd0be12cc61d18fca8be317c434bc39f066917c65408a750c124d1a249c2e10b6a1cbc24987652315124e17085b514ee29e45248733092629ec7c18bf308f20a5c2cd449385c216d439784930da213845988c3b22ae2ebc70a940d1ba2044459a449385c23e8c52e8f6d0b6a1cbc66c8a811ede043c59a866f1ba2503457286970f3617c43b18f911a0a124c0748853062601da397c2e114f229dc3578a7d1fca1cbc5408be514e618dc8c78f912492115c93986e8a0b7504453a4be594f23f945408be514ea0b847128d3c97cb29e45f28a7c85c329c41138a730ab6504c519905b25b629d43028657188a297417086fca5b7504c1138a7914e629c42e892db19b222b45408bdb287b183c9a352db8ba228cc53e8fe515022ff44548bb5171649cc96d8a5d0552036467a505ba82628cc5388a790b5629d4a1e8bb51ffa416aa1ed413146629c452e80d90b4e29e453b8999140e274c5fe93d51491504e53c83a528262a044fc8fe4a8273364712941314e950ee2e78874a8731d7c382543799b25042a11c0eb0229504e33980f514e6504632b86fca7eb083c8a7901ea7df32ac70e53e384a6059c1c145298a520b7c46f53dda82e0d9a9b0d0811d72093c6d5531d8b7e4c6e3a88bd4a4933e8c037505b9fca2a02654c56722ba089c53982e18ce633646548a77150229d492482e099533364540855b14ea18242bc90e91332281c70f845d1952340c82d8c4911f2251c8bec55b0bd2179c8be814b010a132a97bc6571ffa29d2966c22d0c894aae3358109178d4a9631181b0a533340c57b8c49035a42ec44e528782f2504a93dd0b725022c02938c7b307da085c8158af0a4731ffc918c41b1139484e7a88a7ca3e3073c5ec51ef8caa1664952889a9713196c5c4446388c643a2105c38f04160d441aa906310ba0afc84451cf871e1cfc75386e9243639cc15f8e08a35b0e848d2c5c1036545d619380d306a1453e42d885f1d11437675f86e70dca083c22d50cf88ca162283ec6cd0d9e4c3a837c5b322613ae62de8a1097833ae45e0506780c24f72267c879099d127643c849ca06f03ac8f74fcd8d5e40da7c2c5ab24252bd60158af49edf03ac97b48858c322212313d41720cd0ce619c86268d4f05743534f3f8e5e49c2614cc29067d3cbe19793e29deb20447974ee78c823b9a65bc33721b92dde1978cb686774d84037416796ee03ae19c8166812303ac048415782ae02420aec15d0121043e087809081cb0394048416382c60242062c0c50121030e061809082cf0cec04840b181620242010c02102cd007e00f81669d0728d451b90ed148939de526860f1495377624285c10b45376652491f114f937562d691349b33070c3514d6b8a9612142594d3188e6376a606c55b0c1a13d42bc464381de190c2e48c0c95b7014456d4c359f7e3c525bac7cd186a027c3e28b7499d734645314c35813e16ec6734c15867e0452607ca61024e29ca37ec89b197249ea04fcbad0f9a1bf43e286c5013e346c93b409f813e1bf43cd8c6b14c2348452f4bff9a3629ca5e7c0fb14812eb63ae941096f32aac0e78a4496d737646f480908dfb0cbc37e4b3d8cae2a5a37ec39f0dfa4182500d20f15111e1e459936e813f4c7404f44cf98c64caa04fc6c50f0e1f44267809f135f3dbc7b680908f0f1f343c3879b135e29bc53188f314bd26be3c387cd0f8a26bc2678b3d24ee45d41d08a00967b1e1c3e684cf167a4cac61e4b3d8f3642624d7c7cd0f8a133c4d749e9a5ce30f24d7c79b247249a43cd934510fd1e1e3e892871aa64c6c33187870bfa13840acc15901211f3e39a907c8f0f1b14675409f89c211b404f44cf899e354c3e783370caa056c44f84150f0e12bc0ca92aa8f0f056c19b90dd003236bc212819507ae1e1c0aa44cf9aa6056c2678d7b081e06542fd84df22e1133e6a9815b16f20cfc3e887cd162a133c048856303263052267cb1509be18040c4816300ee133c048499b8c420fc44e888df0f12240400e81d0867f0cf419f45c38b72305a161c193161618dc07582c30b8515ae42d887d0ad61b92435cf611e7d13be431837f0402411a252c14100ed05be078929881f7175c5fe80fa82070cc49f7905281f703ec0b78f8b074a33e419b8103094a29ac1f8887f10d63782252c0fb02de21e47c5818d866e0e942eb810b196e411c8b88c17128503ee0b78a7d024e29ac1d588790bae3e2c07d894302160cbc840837d182e411c12a8d410232168c2528c0e82df2b1c0b78a6b031a338a0b7d31506824ccc5638e8311522a9c7c5816f1536195c08583a5066e2ef41be413d82160e9419b8ad9027a12945e7416f8bae089c277816f08de45b2081c01f0206) (ReplayFast.packedGroup 6 0x166a85ecb810b4939de33a8025027d374643c8dd1187a39dc85e860f15363dec54c50bd951a3dec54550958d8e043a608c5bb1821416e56390bd1585413619c9360a07b185446b4f7b8f3e1fca7bbc2ff25613a6e4ee8a569bf304c48aa4dd1957a374455c4de18c1e2eaa6e8c879156e280458e4c1d946e03645414bc994ca29ac5cac7af18c52c3e3658d1a95db1b340874877865e31a22d5c6e510fa115c9f5449f915a171c43b427990f237840eb8df504f24e74826427984f2169c6f0887903ae37d43b1849f0f362bb484a85ab24a622b42ab8c1d10ee213c8c988270a7640f2576cde110f2075c6fa876304f2169c5ea8e9b263e044c9f988291792463c45692530cea04fc58793f10c12195c44d8801101a202c6fc89eb143e15248328aec961f0cdc3b18bd50e422c3c6e88423052a0f5c5ca8f76961f1d8c5ea8f7a84f3044c6f0887903ae37d43b18279212a172c5e488ad24a6073c58786550cae4fc45ea8e9b1ef73dec605c60318792c3e43c81d71bea37843b192530d02180c3048d051f224fc42e58bd5161d2f2643c81d71bea37842e58bc884f3044c6f0887903ae37d43b1849f0f3616fc60588ad0aae307443b8859109e09e49e98826981721e40eb8df50b7e127c2b382271bc21d8ca1a8bd51d35118e307846296e70c0c42a4921874e128a0ebc867263e127c6808de110f2075c39680310ece33049f8942112f6443486b41d79bc224849298557263e127c680879b10f2075ca10905b22c62dcc66090d7083a2bbc2f1c89d086a1fc42f14b73893e075c8b1887920b6378449092530aae4c7c680879b07ea340c44090950c0618540bc85c527e210dc18188530fe2226c387865508f217e497784b283af248492981d7072e4d448264921a63e31c49f98ba320ca37cc96d41d7a63e31c424f8d0118164fcc4908731155e285c91b87ad1fc235d4645841d03ae312496d9019122a14849c4871683af37849f98c0b263e24843988aaf0f5a278c50b8c711aea4a8c92985570caa21e41fa8d031102425430186150b8a1a8c9f88b7303ae4e42490c25f263e31c424f8d0127e6378441493991982248420e928725b6413402e805507ea0724a0a4921a63e31c460593f31bc220a449c8e1916ce2bfc96d892115de504a943c3a104be4a1c74d849f1a024c7c6608c7127e6378420e90f325b637cc9295287893e340498f8cc1273231c460593f31bc220a41f88c3d172e006c20e92db11be017494353519bc20e141c58e9b21e701449e485570ba636fc25e8449279543361d081b29d6f12049a84e5d8cd2476a6dbc66b1cb9075e6f0855700a212f4232846f0742075c07780e500ee092c18b8eb683af37846df80510aae127c6db81d700ee4334949853b104d3c3620e8f0ca0a70e748294039807243caa21c7ad1aea3f8480c8b68a1af127c680931f2732302c9f992db21ae20145574da18c2a368298fc49f263d51063018880a87f058c06454198cd21e2aa09c3110869258e4b18660a7e71ee43d58aaea753325408783790d9a1caa5fcc6690cd600624b0c74f12c10dce431837295d3096c5fc8f5e893f37843a684891926127c0888ae8893f21e42448b05209a2d4c2d285a1212a19542dc85bf24a637d430c8ca685e3094c8af81670e9a35748cc81bb0032206417885011be2127c42953598cde19b400c4dc390a2370c413531f955a1e9455b531b8ce619d297bc675027d2ba640c8de5021d252e1d0810b15d2252c8cc5253a4a62a8296dd2db155e1eec6eb52db8f5a1e946b052538f4a2a9286bc7a50f76287c93d8ab6a12b2a2c3d28a86a0b7416c1c2925121ae425452d50d7a842416c1c29251212b0e544fc8df4a0b7416ca10839320993a6e74d8a64a0b7296c1c98a44a09b28fc3d28a3aa08b15344274faf9f5e06d400f4fafa65e06d40104c5f8cfe1a0427c8c5e99832f4c40590d698773b341bd4bdd8b7a2b624bdc65f1f5d1c1e3578861177e0d1443f448787e243b2170c6dd212904fe24382e1002a30ec53a8707027e0b847c585d9073e4112383c2e10ea22db2243c2e1090e1c1c438c5bf109322cc660470795020b843a888710ba22f549a3448799b22a0443882e122ba4d1a09fc5cb231e04fc170848700a6416c5ee84731c6e2124826448785c2416c2438a7508e63df4383913a890f04fc8c7805305c2416c4bd8673090d461632a878aa0b7463c4bd9273027e29245198a5d07120b8482d8a81268a0d5406585cb0b1e11948c289af8d9626ba82dc13f05c2336453e87510b96260c82d44878e8a172c23984b9097a121c5d7413f827e0b82924d13b0b2533460e2843492f74604170487190e225ec5388cd105c2171c98d4cd185c225ec53888710b8e439c53e8a5d19a22a0457391fd14ed462e66d838299a32974668897b14e234f44384cd192f629c443882e10b8e439c53e8cd11c4a1d145408ae714ed3f2e6f5809090e329d47e58a7d19b22a043048a7305c221c43a5897b14e2180c2da8d051f223e2c7bd8dd104b63d8c929518595024d149f94fcb92f629c47e5905b231e292282dc82905c2097c7f2c0531c253f2e170897b027e29c270ac1f5046525ee2b3897b0ce618149958c3b987629ca654c65b275130ee170806f0d96300e3a881ca975b1754601497b85c21d4453a82e10ba2260c540860f14e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x289c5728c3d093e1e6c3018a2315ce4b6450b8a1f1a0a1b14065834f06a60e1c104943913fd127e67e8a0b1f12289c1f3887906462b9461e879b0c0648944ff87651a0a032c1a783850712127c4fd85cf1661489620c807d00f601e402c805500ae27741c38a171676082471c8eab1bae3f846614f8987ce0c8c7c480cb07160d3a806c6af1f3b17844304f8999fa282c1f388810c063ca62d9858c99fb33f42b386190c1e284c5078f29144e089c7c480d91f273e2c4fd4f898ace089c03e807b00f2016402a805707ce0c8c1a78353070a3e744fd85d51f26358410a8f889f3b0e347c4c45313fd3ca619183e70c1e1a3c4fd8a0f0c3226cc5094c578db63e224f8c38d07ce0c8c1a780cb1f3a40344f88c5704be0d0479489d713c64c6c4ef84730b8a3bae9128c3c887f10fc77552dba16a15fa73dc32f210239ec72852b988ca01942c7436584560cbc1b28de901214a1e11783d926494a0e035801880631d3c01851eb8b6647d46a6858f1bb6014c0488077090247aa93ec43d099548963018592977311cc2038591092603cc5d38bb9112d487e35a8f1ca41f242410d51258ec2143228cc519111d05560ca819102aa1384064504382160e0c12d80191ba316f46db4d5381ca163a5e6c0230da641da4c7c7ab28851fce167819100ed06360c683e9916616fc5ed418d831a1d445e6418d813e063465c813f1136500c3c2418d813e360c113818d13de26d45118a5715622a6c5638ab90e662894357865f0cba183c4998c7111be24b4624418d8caa027c6c182270ba235b44c7818d0fe62ab20c6c7f7191604fc1cf9397031a0fa46238cba931f2af41cf9397269204fc0c68e7f03f64aca421d017153d1fce80b87af241e21f2354d0a1243e142432b8fbf202e2a5a284ca9b0cae2a9a04fc75d0d52142436281cb013e089c3f94509867639f445986730d5233e402987850a12089c4218dd1153e2b0c55e8ac714b61cdc1878a2b13ee48947fd484394de297c53091251a411fce362898f0e091aa619d875d179914263ae86c30d510d6e54c860f1515039e362835b01ce354c382433ba1f20cec67c875d1cee1e1434f80530a1249f44218a8d1516292c3f98a8890871d7434f8e770f0a014c284927d1086291c5269427208628ba421c75d0d3e39dc3c280530a1249f4421889b0cae2a6c3f98a989087210c51e47f38e6e2e8c6bb8d751fae4a0c4ed89a114c228dc32d830f0fe648e47258adf106e13e49d8527d954e284c4ef8aa51526293c551830f0e6e1fcc912c837200e48e47fc84f91fbd39de3628b930f9a263e4e68703281e1e5a34fc75d0d3d0cee87c833b1ced25263628b930f9a4d0c381898f08e2119c04d894920ed3d4e19b858f097a0f8c2a68f53196e109400c51fd867e21928f5c50b0969471e36592b8a317073c1c98122a2ab155431f9028a1c30cc436993ff01220d9a83bc7930f2e14dc2714e9b9ffa41dc3ae8751027e3a6c2e88e97250d3a6e5588e9b14d52bae57582269fcb0f3c2128423003138de093813e9b8b22cc72441338eba11cc5cd813321c132be2e591ea8f0f02441b147858f0a1e1c563806f0946471c65793e51aaa195c5de87850f0e2b1c03784a3238e4b1465793e51aaa31e453e87f1066e37942da9225021e1a9c8c585a0995f471c3c28787158e01bc2518caf01c64dbc09f88a918f23552657cf210f0a1e1c563806f0946480c2ad8bcf238e1a7c8218d548f0f1e1c9018785179e32bc7908a23136a27bc99f83f114fa009487684a2995f471c8304bcd97aa50249b74787979a3c848e38bd5179a3c8443c91c70b8e1e1a5e6c5b50f0a471c962887910de22cc1f891fd22a91e168e38bcd10ea0e943c24bcd8bae1e168e387f51b8a2a946578e3724061fd493e878515863c847f2860f1532009409f8bcd06463fb27f2cf210fea1e1461e8ac29c6f471c3fa8dc5154a171c43a839f1c6d3ed61f98fb49d9f1b3436780909c6f3c843fa878515860fc49628ae524b61e6c71b4df98b9621226e2c6730f0a471c4598dc526de3c826e2c7f50f0a19cc4598ac315ce437c7638e4924051e163c2918f238e1e1496293e51fca471c3c28d3d874a50ea3c2d2c51f1601bc25192030fea49f469e88a91aaa34cc3c24d3d9d9e4b12453c5c7115221cc3208dc5114e34f42c98df922d9128e54d87f5153105061d585cf0282128a958c17519851bc6378858ea38f1d449625123873e1ccc43b4d2d866e37a468d8f6d162a058c65b85ff1c0200648918d2c9bbb0cdc0858e51208e13bc15291711bba471c29a8798808b22a4022528795722ff4529830f1c4a260c4548bb50eba299c5c58aad250e0aa402283d9265210c2943cab91fc62ada929c8110f2545fe22e86e88493026c124917e99031fd46404c378eaa30da749c41b1d253fe64bd88df21763fe28aad25322aa2b1a929c0fb1a79455655f8c6d15612ebe1f18f5286d7037c005836a8a5b11cc3ae85cb097a12e42968bae9c7f2d4c24484bb06e2210439442ef85de444c42941b7865e06da203cb0b080e38fa249c6c9092538fe3258b0b174e08c471f836710c6507ca0b4e3f961608c43258ba70b0e38fa86bcef70662435c5858637110e08c40ec83671c7f1c2471f8492a1af3bdc5a387d7116943563d98af0804f01d43f0802682133bcc2e0810921aa) (q (ReplayFast.packedGroup 6 0x1dc89d8bc4801300c40a483e711020d048fb8e17000e0334004403182920f9c440825f00620e2c76c4031a1320f9c44084ff006200b424f83230eca218420c83e7110200c495d924503c6178405e414983ba42641f3888109fe00c415e802d0772127c19189f308324aec92281e302e6236c4638c4912da25640a488610bc239e405e825f0c49052615e86db0eea1ef205ec03121320af41f3888109fe127c01688db123a235c48388c711fe0c8c10d8c6d051e02f40a6808303461afa004ced90646127c018802d07ce220484c84ff0eca218415e88db123a19cc1a7856d0d820dac2f0800913ae052414740cd8062426415e83e7110213fc01683b9093e0c8c4668419071e49141a78ed91c1a230c2b680cc86d700c484c82bd07ce220427f802d093e172481e4353a65e1692066c5e10d8100c619183e706a600ac65f83b9093e426444084ff02fa033436b8031083e231c70688ff11e223141c888610eea0edc1de81a301660dac0a648c583ba127c1dc83e71102426427f832306a600ac06686d702fa107c706879b123232fc1c28419070e3f8452c82f11575230e84c832310c210643ba92ba883f0c8c20c8eda8063033419183e706a622040be90990f36246465f81dd093e15b405b841f0f5a0acc76d83bd034617840a688fd11de037c1c8838d15822a3c54e8a590d8a00c45fb441f816e15b40be860309fe032c01588c711e2037c1c88eb1151d0b2e08780c8819b0c8c1f38353110205f40158cbf019a15b405b8ff107ce220484c84ff093e0c8c47588f111f2231c1598edb077a10842f0814c819b0c8c1f38353110205f484c84ff005632fc0ee849f10c20b2c1c880cd13e62acc838897885970c8c430909904f21db41f38353110205f427f8919005632fc1dc81dd093e0d041658ab313c638341598edb1c2e42bc1de8aad01661aec35c88c3118a23fc478891d083e0dae87680de85970f9c440817d213213fc015849f0646408c80f88c711b623fc478891d06d60a3c30782ca92330ee40ee8c4f15890ee60ee849f07ce21e41918341076220a484c88811b2a42c43cd84ff0f5e256c2b389190c2a0ee465f83530056231c46d88f1123a0dac1c8838d23ba2acc4f88a58877324641f388291b2a42c4440909909fe127c30a802d11b624741dc85e112120c8c4308b9918ad24664ad856707ce220484c84ff2162127c1a08afd141200b448c825f071e19d476c86730d81246657e8a0921321ebc1f388812162365448c4afd87620d0443c81dd105242643cd87af12b64774559924d13e31b1437b495b893e077459d89b910522a3c7ee891511f2337c4ad83e7110242641918b9915fa27c41a94b3b92b620a484c87af21620f9c6ca888114122e6448ccafd02e644b41dc81e321b2246257ec02d21321ebc1f3888109fe42c46ca849f0646231c46d876511fe242448e886104360ee405e81e326150b2e66f83e711024264191856d01a621840a681a3059528261f38881213213fc8588d95093e0c8c65f8353072200ac0be88c711b623fc478891d06d627c62b680d310c20b2c20fc41f084228249be42cba57649141658a0892b70f9c0ee88291102426427f90b11b2a127c19185d921da1854839899d13ae231c46d88d711e224745cc85c9197e0d4c1c8836a8b930f9c4408615213213fc24f832312b6172235fcfe725750ee61f38323077244b41718fe68b931d944304149a132159c3d683e718da220430184ff0ce6127c1918b5716760d3c76c86c101964ee4731858d120e17240a48009138e27c410d414989fe127c1f383230292256c43041498d7e1eb40a4435b8d6e1abc1ad87c5150e183c54a4ae193e626e457041499cc61dd40a4495b8bc215840f1912c829305241de4765857a46fc62b42cb810605320eec32315ca106461e879b257649141438cfd12b61b5c13c82cb1402077454482270d5e3e7454141dd864630f4572879b08324aec1438cfd12b61b5c13c82cb13ba49140b984ff1db6127c1a083b103ba17643b289910d8219cca0e41dd987a2b943cd841925760a1c67e895b0dae09e450092450eca1b5c1918341076207748068afc8ecb33f43b2918c85970f9c19185671d463fb487682cb044e2806365925285970f9c43c81dd15260b2c741495b99fa20a461e8419248a05cc57284ff0f360c8c76d849f10f22e2c5ab8b3b11b608244b687bd0eda09e4755895b0ace089c7f08a0092b72b9467e88290646106476d8c3d09fe127c922817317162d5c46d896d0f7a2cec95d87751212078c10d825f00c6256c312cc3d083249140b98ae509fe0c8c00388610ce617843124b8b99fa0d041c283871a0a3e245258b8b14a2173c61f4f8999fa34141c49315146a28ec2da8ce69a0b0e241f383231d4634147c4935b147222b43774f89859633e45504d05870e0d045c58a51149e175459f4cfd987a1064922817315ca13fc95d83231db6127c1f38cfd005602cc46d88d71892242448e88ef11f234149078ae71f1232fc1c480df1bc215b40a68083141221827c4c1e31f12086a907ca8d1fda2f3a7c4cc3d02e60d041d8825f26664b647f380830ffe05342ee88a09a0b2b9461e84ff083249140b983231db6127c1f392bb19fa032c3018d0499fb0d3c1a98387071200b40f18bcf11b62b9c907449f87ce0c8c67e8a0b1f12) (ReplayFast.packedGroup 6 0x9c411e80a30b92048c06c80fd14060cbc1c142a180f201ec02b807d00aa016408d8cc3014a02841368a270e7209c444d8655113a105411e825f014639ac4fd82a1024603f41c1859f066e0cbc2d88675140d0a8603c807b00ae01f402a80590236330c05280a104da289c39c82711136195411e8ee90412169c2cd859f08f2120424281110e1e2da4075810f24de1ab450f82a1040d0f1603c807b00ae01f402a805902360f1466140a7814e280c2ea9167142517560538a03083e01e403d805700fa015402c811b198602841368a270e720cbc774820901460d841b3839d01963ab44fd40a780f201ec02b807d00aa016408d8cc304da289c39c825f0146029c1a08ee9250a08243eb85d51156284c5cb83d9112a180c34386830b5e16a432a89fb1cd6282a2eac26d144e097c2ea8a1323ee281c6868ef7141e195c4dd45d584da289c2ea862513f6172406580d90a3a282a312c11b0b7a18922eac26d144e17544fd85a70236189608587d70aae1d6460b8e5517264cd22eac5ad1f86282a26ac657244109b603c807b00ae01f402a80590236330c1368a2b19b20f1651187f70e6e3f5a1c6c0451d3509b61c6826d144601e403d805700fa015402c811b1986405c6e98a16871b0e341cf8a02871b16fc1368a23071a285c3ae807900f6015c03e805500b2046c6618737078a082451180a5014e20e441b879b1e021e121e2c26d14460e3450b875d00f201ec02b807d00aa016408d8cc30e6e3ba41c28874871b01e403d805700fa015402c811b198608545df426d871a0e141c9826c871b1894501811b04be2e5c49c83d907c21054503836b8662317465d81f504ba026c17a8fe484db27e44fd411b871a280c1368a27023633643e5411b86d609b4513838d1406046c431805700fa016403d805500f2375c12f8a230f0a3f8c1e28a1703f21d1472b870109aa28ac03782e5141e22a468c8a1289ab0e3435f43c584da1754513426d80ae01f402c807b00aa01e41b58dd7014a029c1368a230e821352136c38d140609b439387430e5e0f143de472f871a280c136872f0f7b28ac3bac3f1172d1cbe1c6825f023607e4393874310c6395c38082e5115619d468d8a068e4f0e34501811b00ae01f402c807b00aa01e41b58dd704be358464f8a2b0eea07e411b438d865e046a136c11b04da046c393838d144d1c9e1c7826d865e280a08dc26d0e4e289c08d820900ae016403c807b00fa01546b0873f072a3ba2393c05700b201e403d807d00aa09b46b0811b04121c9c774873d14463364515915d0d7d1c9e1c28d13072627ea136c489023609b43618dfd0fe220640888b9f1e1d072e36181ca84db082412f87bd14461d1c3618741014a0284393823d04d913563fa88368237015c03e805900f6015403c836b1bae046c501872f144e22345158c9f142e015c03e805900f6015403c836b1bae1cbc513811b1406223451584d5144631ac75548c390323d9a26ac0a5014e1d0426a488d8236280c3978a27071e0f1439687471fa50f161e28a230eeb0e3c02b807d00b201ec02a80791b16358410a873f1dd10f161c787411fa61b0c1e2472f8e5e28ac66c85d594460dac2ea472f82361afa1c6c38d1f25046e08d8a2706d6457451185d580ae01f402c807b00aa01e46eb88290f0a029405388351fae1e6c3ce872d1d92285a2e4c0a101460e6409244d58f3e20e208dc39509aa032c08d80a1014604944fd841f211913562e489fb073213522e4c395172e0f641ce836882370e54433805700fa016403d805500f2029405080a309aa032c2e48a2b0baa358439f8271232a046a2eac6c325c61d1c07691c12799172626a80cb0b4e0dac2e480f1141616a4509872f2556283c30783ad1ece1d1c3618819078a288a2e4c8670142028c08dc9fb196a2d4c07e811a89ab0d9c20fc3d9172d0eb613c887c86d7107c36584d5144e0e541d68a1706d60f1605280a70e820f141048b550e090eb626a8a27075a28ac05280a70e7e17247f78a228b93172426ac3ad0eea28ac052807d00f601e402c8055014e015c2ea915d1446223426a8fef1ac113562ea877504be457426a488d8eea4574511825f0e7a285c26acccf09a9175620f888d070a0e4c43a85d513f522363ba83ad14561b2c5cb893907b20f8420a8a071ae20cbc5b547cb8c4a28aa3deca27195e027a3bac3ad14561afe5018625814a028c1f88387086d175e3e28a00878b1d0477443ad8bae285c365841f0f9a1c0c1d691c1226e348a1e0cb9312924ed41e243ad84be107c2eb8a17075a143436587cd0e062e4c5018e77139a37043c98797102220742818b99116a006450386310cce30a41e08da8875b189436587cd0e062e4c07183ad111918963e68b931cee273457c94228baf107c35f8a270c4a0e141c988750bae27ea312c6bf144e0294051862501c6281c20c84348c4b1894511873d0dae097c94246bf8c4a288c39e841f0d96029405083951fae2dfc138462599b21726513873f072a107c05280a104e208f47b142ed8f2621443e582ed0631107e20f83950ea2289a293c2c50c89127e45482a8883f1d1c396825f250a0f9e1978b10877b04448e143b988ca163a1b5c84d14450a3e365872b23860dfa0d1d26724e905ce36293bc82933eb411f8bf10a4e11f2066d0f70d0102f614e83d48063))) (q (q (ReplayFast.packedGroup 6 0x4ea201ec04113ce1d54129803b16a612240408b4c80771dd44f9804113ce275c01d89cb007e271c1cb872f13be00f44e7825307360cbc8db91bd0222122456591a1051e19a440c86f28103324c576403f8082279c01d87bd139500ee01f877513e600ec39f89e3008201ec4f3403f8eea27cc01d872d0e8227bc01f825f0082279c4e380530e5e277c2ab84890b7212ea03fc819234500fe3ba839513e500ee3ba89f30082279c01d8399160a271a01dc9d70082279c01f803b04de082403f89cf1fb200f44e38ca113de362c4fb90df090e277c4d989da807b1dd44f9803b007a16b4727407f8f96274c01d803f04de09c415a804113ce328420c89ef113e195403f86571596277a03fc04113ce2c1402a89db0eea275c02089e7010200ec03f803d12fa32d44e3812101ae462c4ef86611bbe25744fb8aff0c422eaa3e5c055007600fc137820904e20ad44eb87750082279c040807f007a25f43e58b77196a271c090812301ae032c87889f7231610b4217889f10fe220487684ff12c51f2e02089e7007e00ec20a8423084a0064650849113de20649d490bc8f7b1d544a547758b7e01044f38489180647242d047458d9e043a2eac7f11ecd01062ea804113e51cbe01d803d0b5e073c09145318cd23ae2020c72f00821dd44f18eb90caa14c219cc3a10671010639785c1008243344e54041872a0102298c5311aea226c4f587f10fee27bc2ab8759207d1cbe4e3872f13960e64020c7390a6200fc01d804104e21d1438b8bf10e2a0c0c4f789eb13c61fc43e28ed28e5f271c01f80410e5e273c69f87cb13c6169c2d689d70ec22df43de47cb872200fc01d803d008234fc4f187450e2e04844f789eb01b21b143e28d1713ad1cbe3978397007e00ec01e80411a7e0484a1589e28e5f00fc02085ad13ae189469f89e28d7f1f646d945318a6217544f988cd13961ce435f89cf0e5e27dc3e589e310ae0cbc01f803b008224644e9840104de082438b8edd13d524663e589e30d7e273c19784191fc204544f54531919a272c39789f7115614c44f748cd8f96278c35f89cf0e5e27dc11793250802274c46689df11563a5c4f748cd8d7e273c3e589e30e5e27dc46289c719a6032c2ea885713e600ec01e85af02412316669839b0672011c446c6c71a39215e4f98385072e0e544e389cb209a0ce46698047116a1b1c60247cb8baa27cc3bac03f008234fa397c5d513e600fc0208d3f0d7e273c4f1832f0e5e175443c88b10eea4e6435688648eeb1afc4e7832f0baa27cc3968739139616e4117839b209a3fa44c68985049e36ac2cf472f8baa27cc020803f1a7e278c35f89cf0c4a272c39c885727311afe01f80410d7e277c3ba89ef11561cbc3dec71713d51dd62ea89f30e8b00fc020873516b91cbe020803f0baa27cc69f89e30d8a27dc004872e8d7f175433988b5008200fc4f98d3f13c622c43eb83410e2e27ac36286bf0cea1cbe68d89d28d7f1d6c38282091a36313c4e945d58baa278c01f804117e21cb4399938f1395175687c8453139600fc020853113de1d5c5b78675027e1c5c4f58b751eea38e44e686c50f2e112c60a4531807e01043fb87370e29004e11780130e15135e799822d161511b611385c711522baa150c32f0541107e36486c71aa509b63a386c309122f9c259853125f106ce1978253237a0e6c8db8ecd20fa0d8a0a9c2a5053a05740a984d700ed042604c8fe4814f2a6c66c8a9c814b1ebc55040a38c423872050c05500523e9c027407d80aa00a401d8b0080ab01f405389ff00aa2e44513407d814e27fc02a83a3144d01ee244810880f316cc6984059880e164423a846d1b5a4f7202bc15700ed015613680a5014606cc50186bf172e10d41ed8415140e0cdc02a80a713fe0284051837b07060e8479e405580ae015451140578366280c1368b9707b6281c3ba8a2b1e0e107a02ac07900f6015c03e805500b2029c4ff825319861cd42ea4727858e32b235fc5a7083e06cc13686bf13f616b45058e5d1b6e00643938a07066e108c5018b970eea0f6451594011f891c9e0d98a0304da0f6c5cb46bf883e029c4ff810b1ba23ae432a866900322ef48ea441f814e27fc509841f0b4e16bc86689fa883f06cc501826d014e27fc05280a1014638ac32a8ed5172e10d430183d907b61054503833707a2454c1f189fb0246049407e80d9141616442c684950b4906ce0d9826d014a028c21a841516ed06ce4fd81b3065e029c4ff839b04da0284051812501960d8c136841e8c4b0e6c3b085f08367029c4ff826d0b4e06cc4fd85af0b5a284c5058db71cba00648d58415127106ce2d380a713fe0e6c82681b284db0e5c4fd826d070a029c8d289fe8bab3f5c3f880a713fe1fd43fb8a1f14361b2c6ce43c58ec23c0a150c0f1199608ac8cf426d870a029c4ff8397071627ec8268a028237433c07540a784da289c1ca807900f6015c03e805500b2046c661826d144e1ce405280a101460f140538a2b04e208f415087f11002287c5cb84350eea0f641f084151406281c1978cb117960e0c99786d12565172626e8018854301e403d805700fa015402c811b198609b45138739078a029c515889d082a02940508271047a0a8450585d513f616b42e445d5a1021dd450145c980f201ec02b807d00aa016408d8cc3014a02841368a270e72) (ReplayFast.packedGroup 6 0x2a0c2968c1f01c6298467b805319fa34145878c6e9a0b20a42298a4d07522a5454c87851af133f64148877150619cc2298a4d07522a5432a8d1b272e384c3698a9715321e746594cf790ee2a0c33985cf027931be5f18a968a5b114c5268393070e28dc2968a60983f04fc67e937f027e114c526830f18de307c5304c6f90ee460454148778ce6159c67b8a9f27b630f45d58a61027e0e7c43b8c6f07d121de1cf8453149a0ea454a8a970e6621dca018a9899ef33dc071813f10ce029c98e8cfd9d2e2a5a67bc3a908a62a542b38a4d1342298467b8c1d141e1d4c54b4cf799b2219c0538453149a0ea454a8f8b074a2a5c3fb8c0f1af2377454c4cf1a02e2a5265fc5b51f22376c327486f8b7e2e3a1d4ccf907511bd642b851e87530ea443780530dea1a76456809f0eba172c23984bd0d3a3e424ead23911b11bd64ea8caf13aa21bc65f88b30eae0ea454b8cf10cea04fc19b92af15323f8420a8cf70d921bd479989cd22091bd636386c90fce1bd407481570b22158c1e84cf7997e21bc459875720dd33c64378cbf11661d5c4338cf717a927564378cbf11661d5c5498a9f1506437c8308a608ebf35d454c43a98752298465f8a9f0746463c4ea8a8321be2a4a1d4c75f07522db265fc13308a6336404f84071ef904ce2298cd90266027a437c6ef10de2a7c66c8cbe90df1bbc65f875726de29844378ffd152521be3ab886f10ce437c67b8a8299c706e479b4cbf9c92027a65ac7c50eb61e44295884e995b064c20483629943236c4878244993f14a43e54c999e2e1e2c5a9874d102e33c245ccf8d1171317e2e388ad17b53176075810f208d12b62118ea4894b078c10e43ab875650ec23784ad09491a7e4a387ca8a5b172c671803d20a904ce8c78cd90d3e14b4099805298af03ac1c144d78ec2135a624c7611f36135e03c8ba709ad30fe1979052985302442c64c17910e4c9c4cf4c15a5824482099c1330a59301636691ec93db2aa432a865719322a7239ecc050e7a27b2602ca570e662ae25fbc92711bd2f06044892306210dc60758371019126ae03893af059226aa2f8c75b073617c25dec0f30926388403b4bb791b23f7a5cfc30f148d2e6663c8a48972f1d647994b8b8b9a164a5bfca61209e29ca5bdc5b11555001639a800505631fdc593889a800b321c39a8b7b16ca06ac464894d11be1fdc62190cb10fe21f40bf82b109e2176c42b800509912dee3fb8bb7266d2dd63fb8bb7106502563c2809496d71b1c364804696bb1fc499692c4837b0cdc0de80188d7f08bc1cd86bf201d2d5e4d6880113612d568048ae2969b0aec2f9c17f0d810e069ac8fcf232105561c08155191e13843688f6522ae0a7495f82d3210d0e060aa802302c20c7e04b8337037b109420b415582c20554859833f084a40e20aac31f067e06fc0de85f302aa3d9218fc33f01320c7c0df85f31eca1394039816107ae1a9c0fe92051b5e06f42c88589169a0d641c04b4d8b9a408204ac095158105560b083d1207213646bd815500ed2cee152907a967303ac112822b073a4dc48234b298f5a1eac3e54b018bde17ac2b0860b11992bfe24d8d030f952bf645f88da95f70fbc6f64af99b1a2a2257ac9190f952b8646c87ca80ab0154570476580aa1d92575c0551c19118e02a9214807700ec02a8462931f01544c74adf807601548634a2b8076015462f4a27807601547fc499b80aa00ec4cd44c580aa00ec2624a2380aa473a105c0550076082a50fc05500764372294c055007614a250ec055007649ea50dc03b00aa4a62495c03b00aa24aa50cc05520cd285e02a901084af00ec02a825691c70154471445b80aa00ec22d4a1380aa2ca2507c03b00aa4f52505c0550076502a504c03b00aa4092503c03b00aa2bd2019c055007600ca00dc0550076006a501c03b00aa418a00ec0550039280602a803b2789086602a821893ff00ec97a49fb8076389a4fcc0551ce527de02a93a693eb00ec02a8b3893e700ec8fd40e180aa00ec07041378076015409b44b180aa00ec2584997807601544cb49d1807601544e849f180aa00ec76541ad807601540d649ef80aa00ec951497380aa00ec4b949eb80aa00ec7a149e7807641c24f1c03b00aa42ea4efc055007627d24edc03b00aa440a498c0551261275e02a803b1ae5274e01d80551c35158601d8560939f00ec738451f8076147a4e5c0551439271e02a9018937700ec782497d807639e24bcc0551d1d25b602a803b1c69258e01d8ebe92bb015401d8bc092b7015401d8e74888300ec02a84409297015401d8ee29293015401d8e328d83015436044598076015422c493980763e5245dc03b117522fe01d88be923300ec57d48df8076015456f48db8076015468448d980aa00ec46f48c98076015446448d78076015446c40898076015404448c780aa231a46ac05511b5018e02a8062919b015446b485780aa2bfa3e5c05518911dd602a8d0e8e5f015401d88d4899f311c77e43b9899e21f21ccd13b20b10a3e3b384b284e31b34367810c84df1ce455c413b808e4dc409d408183f6011c36382348083156c30285a90af500f6a0b85cd01e20ee201dc03d13be00ec2d88db70082279c244878b16a6397432a801904b6226c3f8872b14322bb201ec77513e600f44e5839501021cbc4e3408180822c144f3403f96f6)) (q (ReplayFast.packedGroup 6 0x294c093813f114e509c1368325064e32043ce82b1098e130445d89510a8e20c21d1c5d101822ed44c1876911523a6c66c8bb5074629ac2e880151572260c3ae84d115610e8e66c838d0ba22ed44c187690eba00541d18ab7155e29a499884d199661e6c9ec438d8ba22ed44c1876911520e321d1c5d1176a260c3ae83a30fea35e453243a38ba2260c3b48cd91c6e17444c187f50e5a4f643cd8c9c8183030442484d1074629147c5884887472aac06083a3109245745378a9111e201149ed9288909303047fe8b4f0746089c9ed8a91008a156c4244b4f8b7e03043b18bd514dd2126060876307464e54a1740c1874616fc0608aab1092089c61a40c18b7e2ff4060426d8d5e2182060c3a30ea60e8c0c68a6f04da2ad49688ac714b62a4406080450ab626f455e901f24fe2d0679f8a2908ba1dbc5074b3d9d1615d45074b3b92f621b446f491b84962cea482d02f18e514e648281d08747246c1d18ffd15550e8e59e8abd0b6a19cc48d8b3107461d8c66b8bd50a722d0467683370b6a1d8c5ea8b3100a6338c7a98de91a5a3db42c3810f287d2d061368ab50b6a19cc5988b3d157a296c399865523224e5c23c8f6d03452cf648d83a30e962bde8c7805315ed2cae4f187ca95ef16d45a78e3f17350ece5c283b2926b279c37443b391b20eca48dc9350b6a246c49a83a315b7014c1b6ce130f1633243a8836c920b235c482499ba60e024249ad18f04da2ad455e8e95202a172c74a892188f24c421d5c163196e2ea400c43a3a62a38bc1d18539066e0eaa29cd277115a491a1d5c3a50b9e284456c810b1ca214e41bf81bf01190e8e1d285cf04da0cbc078816f13ca089419a83ab249109b63ae8e7d0b7e09b445983a308e644c42c791d30d8e1b249878b34874709b43ae8b6d0746027a060c0c1044d09b63ae8b6d16de2aac67c839f148a29bc4908a9104da115c0e593db1f09072e3ae81cb01e909b649085bf0eba2dbc555826d1d42089c9338fbf113524862df875d195e2df47b5926717c923c6012913d027d21de669904683eb07d412e444b8d8e112c3814333866632423ecc7d92701219e33d84368fdf245c46f4773830e3eba3b7c0d301b62bd2284ce870a121fdc59e448b89163592348c78b091219bc348416b8c922c2c31b916d02d6264a2b6c473083e345a296c649161618dc14d8bcc86b70e3c83c42c98ece154c25e428380a20e9c7a6892085032354491426987e20d5481580cb0dd2115c775426385020b2414140dd8cae195474c8a82810b14b4041c045153a0e5420e8c531342340c04280830c42231c478885712822bbc21983e111aa10d4181889d0fe2227c0d4865513d621ec2b382631d7228dc956811f04d2099c2bb80dd0dda21842ab8acb152a2a5c3ac835b10a5098e2b68eb9023e28da041c045153a0e5420e8c531342340c4f5889f15de10cc1f08a730f2a1f2c48a8655086a2274041887d0ede216c42f897d1d7228dc956826704c607cc3b982908edf268446388f100c625bc42b894111aa20a42bd80dd21261dbc43040dd8caa217405a88dd01ba003c0f592ad04d211f4389849e8f2b2bdc3108a9910fa1ee49578a948a5b19cc206865513e231c424fcacb152d10360228a9d072a340c4d08cb9113e226c4368a7311b21034530849f00c22bdc54c8a091a4e2a5224fc9a1035a2bfc1f98a9510fe1eb46938a98881b340c61e899b15c90ea61f9878910fd075608585d30ece36fc9498adb03aa121400c40a78ece43ca022c52d152633f41d48a37014e011409f852d1526114c526937f0726371c54c849f08190ea641480a7008a14b4549845307522a549bf8dc71532127c54f9017181e333c54b440d953e0f8472940a787b2011422983a9014e10343ca887719760b3c49a40a7808a4dfc2968a9308a6293443380a71c4a0c3c51b839308611e56022842707b214b454984530752103492b832f073e21dc63a80d5059e279449a80231682138c7bb8795115a2eca3cac3a9152a2a7c2298a4d15361fbc71687af0f2a1e1464e4877873e01149bf852d1526114c5268c1910ee2a6c7298393146e03c45954877873e22b42688c5f175a39fa022c52d15263ff40228a9f07522a5443b8a6115ce2a6a43bc39f075214b45498877152a011454f8d050b8e21cc4568a9b202e2a5c684c6cb256534161d484530a5a2a4c43b8331008a2a7c5268a95030a0ffc68289e50da60a944d385bb0fe221cc43a88ad0e5a359c54d4d058752114c43b852d152606141ff8045153e2a54595902f23fa1b2c54b901719fb3ff454d4b2b8a5a2a4c2298bad115a06320c2c33106c60d8463a940702124c840c2801f0042011a43bc87714c20ea454a8a99008a4fc454f852d1526114c5268cfd152e134454d87851ab521de02283a915322a7c2968a9308a6293454a887715362cac2298a4d07522a5439984d1152d21de1d48a9508a63f8c52640458a5a2a4c43380a7008a3412296c67308a614b409f8d090ce914b6433852d014e2a7c1d48a951a1229841f8887718da2a6243bc52d153621dc541867319c7172c19b8de9109a3dbc7b68485272e043c3388097084a338a684c8670a5a029c43b8a830ce61a5a67ec453149a0ea48918a948a5b0ea454a852d153e405c54b882910ee2a0c3398df899ef1ff446f4c1f88a619d2296c45310ee) (ReplayFast.packedGroup 6 0x78417891bd236e094c82881bb06f2457c83e801906c6451c6c3841082ef2a4c3d28a8311e61ebc54d87b90f762a4c02287a515062a742d49143153221e49ed8661070a268444083d910061b648578a97250233045c483b3143a05dc34348038af21604065936b0add1e963308045153a0a0c1cb8a368db71abc6608a1c8507173414191f88cc32984022838b1539133665585f2894b1d845be421f879e0f5c2028fae843b0f6c19183b1008a2a741c5937f191632e45e1843308622bbc29482df11d6235c4af8661069e25747ae81cd039e3caa0f3ccb914e507860228a9d0e7e1cc452690af152d020e0228a9d146e082404183f115ca090c3cd87591c51020e36b87951a06268453081e105760f843e588d514e62424198821f043a12940f38115010a020c54c89e3113614843bf41e18dae20a41048045153a268443f879b057a3aac3e588d515d62a5c49f89090d6e087c10e8739001e07847d68713100611f223dc9a1057a1f2c4a386e30dc21b5c43c93f10db61e942b38a9b043225f42bc857d10c2404c05a8919109a2a5c266847b010913362238bf30a461332607c045153a0e141ca904d14991e563108bab0f2a29ca605c57d150519de1f08045153a26843a0830f072a220403685671f6e19dc5e686c08b170cf42c54c03987a2a424b4c7470d8641ba3f9c3e30fe60f521bcc3791d9911563a386c309120444087846712d211525fec7970f26479429b8e6497d71b249b34be58b12163423780e900ed161602c858509261c225adc6af17e2492c65049518fce15b62e6856c915323ec268487b89fa2baa2ebc5d70c26183c4ce88568baf2684541862110ad067e218819f086d13de27b860f0c46268459444f7933a22a454142ef8b7213da175c6c30bae2044177406d872a364c3a0830f005219dc5e682eb0862446c43d8857193a2d6c4a8806c85d70e541878bcd0e8219dc0148d9305d63e5c818885717ca254428d854697cb0e541878bcd05d6226a5e6c3f526750bae3a083950cee0c3c014841d05d520b65bb8a5e8cef1ed48024029805200b413942eb85d61ff446c8fb50f9513de244874d19260c169a69308848f2a8c2d791ad1479082e10586771575082e12f916309ee13fc3cd824710522ab410a83870c0626b44168abd179a2a248ba820b154622ac44b83d920560c12105c2150c36288c2bb820a979b22541ec902b06aa1ba406584570b2120b61c382150c0626b41f887bb069a40ac1aa8325064e1ba4065817d1406115c2c88a888cef2ab41238cd9157a2f249728a8907e208541c386031efe0d5227bc2470c062ab427b8215070e40ac8448ae51576336455e44f7955a0f641f88abd19b22aec84492171a01091e5568215070e097c4d68ab90e7a20b427b8677157649c49fe824702fe018c49e8bcd21123a9c42e86b305c211825e6c25f070e085427b927127fa091c573879b1f622af233bcab917922a8c33b8bcd1056226a5e6c67d061e0e1c12f89ad182605fc1f684351ab60bac20e8938905b2ae41878aad04be1cf441c87af105a2af2123d0fb048d20b61878215070e097c301883716b613fc3d9882c848f26b4609835521fa05d4123890f119920b63cd8895105a0f641758c1306aa1ff420e92b09793010c00a4bb58eb211cc2e28557176612f411680529767171489d8ace962b07c458a4bada2da3d5c9668b92971f130430685e696df1cc45b390e3166d2cfe021887906822cfc33a813f113e105419b88a7975e1634453858e96db0c9c0a54b3f808621e45984b17845a3cca453c50f0c9e062458b469d8b8e339c4ec8e4923261a722e8c2ad0f95010e7fe85d1114e2cfc093813f0b8e0d0472e8d69066e36dc9cb8de9003221147b78cb707c641646088042914f229c5a7c27915c92cfe8c785d0930710747f048f187e230f443f87531153185459448a798163df42e8475392f6401c46c45d1831a21e42e886d71ffa360a2e8c18d150e17443a9487394d2036451f48718d9e1b34023936890930c34a18476985460cb23aec0190cd2063a0e5c793222621520c6c567039617440c68753967e2ff404f418d83963ff43a9813f031a049c86281ca831b072c2b388790ba206343a98bc9027d06365c7818c8ea7072c7fe81cb0ba22ff42b3875310f2159c0e583a3004a0114307875c874717445c78ffd03190dae017802b0afd072e1d18879039621240228871073e0dac3b4865711361fc432b855b0c324e1443e83ad0bce1ab43cd8f4486d7457432b8cb9027e227c20a836b07b243b21b5c33724220daa438c1cb0c322124022887110e630f432b8cb9027e0cdc44d8115221121ce43881cb10920114439899514ca299c6818da70936215c32b8d1910162cea439d0df039521c60e590df0396186442480450cae331c7c58a3090930e8c2b38227004a457460f813e8ed3169c4a143a38ace0e8c1cf8b9110f206321d1c4530746072c30c88790ace027c3aecc3d22291bbe22b90ee89a302cc0b8814a88db0ecc34141cb88da072c2b3809f10f222cc377446d839621e485081cb074721e443841cb8ace1d8c2df8b6d23260e8c0e58227180612247d543a38ec62db41cf8a63090e01121c6cfd515bd005606088a90ba221cc1c289830ed21d74396801508da01143398cd9176a2fac1c687850746295c5238a5514a2)))) (q (q (q (ReplayFast.packedGroup 6 0x40c2152c2c7149a020c175838d152a3dcc24f8a970fee38f43cd8b470d360a9468d449f871a347c54a438d858e2934175808310520e3454b8d091532128c6bc438d858e29341758401065e020c3fb89c31ab611e43cd879d093e2d1c9eb8a99280e0424323869b00423dba175ca73008a2a741ca8083061e19cc9bf838d15de10d2163c1790ace079c163822f065e0e6c75c898517a10b1e0f08a97152a0b1c35e8082858f078454b86af058e011454e808308020bac992449f81061e6c3ce8b4715320a7432242eb841208ac57886450f362d1a163c1e1152e020c54f8cf103c22a5c0f385b90ec235b4152839b22950a960eb808303ce1b14152859a83c3079c56541d78106079c0228a9d0e6a127a050d21f010b218446d832b117d020e54d867301422a6404182ef152e1adc6388fe11aea330420e89f081072a6c36c872d008a2a7439c8a4d010a2a542668045153605e40f38a9d1d7228dc2d681d701061afc8648a6081432a6c0428a950f8a1b143b684cd02ee05e42b389a11a06028438f8a6107e230f4572862115d60af40ea8c1d06a902860228a9d1536021454a80a1152e293439c81d7066e31c433981e1082a107416387f1281a226c4f8811109da262a163c3371536021454a80a10f8a1b143c88bcb09ee09741c1810f022217220f0c045153a13340428a950d8a268400d8d1d14c1075e26681791a0605dc2b38a7326fe0f8416340a18f8a1b144088743215e1c8c1758555225e1e42042ca9b0db21abc0228a9d0e62078451b84cd03ae05e43ca8a9b02ee340c4d0849b15fe330463881ad11b2021444f80a1255907860f38eb883af075c5308045153605e40f38a9d0b4e16b451b908102160bbc11e85a31b9a2a5a0ebc04502f2079c54e81d70b5a3ae451b41d7899a0fc436b8a9b02ee011454e8179134230f443f86230c421eec0eb87cb03c238249fa87d392fa21841938a030ee741742be44cd899a2a7a2ebc5570b72063a266ca9b22ce257a16ec1110b490b1e219887f086222045b385d7139d0a9623c91c482f31dcc54b8a830ce6011454e817915361cd416e8a950d5e0b1c15284cd0c823a5c5398593912a402c8b644cd969a2a7a152ca95152e2a6c42185c5152e2a6c54a82c7099a44ec08d86f1112a1b4c74b8a73168e45b420282a5142a11bc4d38bfd0a6e164c1039171104a408411d840d23a9133603a8071202e2a7c7c38d9f1e32100c48442c7952a2a6c16384cd0faa210a266c2c7152a2a6c421913b0f3617143e9899f099a1bc68678be4899b13342c9845716491336410819101e6103c48442c7953617143f2864102360b1c5e287e8858f0b4c16384cd0d7b4dfc5b244cd9b7a0f3a16ec773152e011454e817915362a0c16e879b099a1f8c3e88a9f000a2a62266cbb315050b765d98473152e17140228a9d04c229341ca82dd099a1c2443186c90d8e1bc4987875f208d13362e28209046229847e18f31153e032c1f8835485bb0984526847322562a647e18f7b153d09863b08b1682f31dcc54b8a830b8a155c0bc8a950eb211cc25e82610f4a2934567805122762ed43ed8f3284c31d642398f751532155c2e2934b096505e60f38a831dce2a7c0bb8045153a20a43b98a970b8a19cc4d087310d5e2d34266887f11021eec3dc86030d8238640bc8bcd05ba330420e937f0832236c044893b12461c7435e821504c22984789939f0d291af613486e908c2003400788dd087d1336339804503ce2a0c7738a9f153a1dcc54b87310d5e2d344d083d907c20fd41f983f114e62984266887d0f361ee43e58063127a1af43748461001a003c473843e8d7b0cdc8298a370eda011454e81e71dce2a7c0bb87310d5e17144d0820906c24c941b38a4d00a603cc35e93fb08f22fcc389924b19820984504841d19a11af6232846f21c21af25a6c6d713422a641d68c2f18da32ac5a647739506079c3c5475f81ca02441d74695a19e30a227bc2a30d8a2c1a1ccc39d17764c8487841e78caa079c54d8cb9190e226c5398a990fee0cdc5888a96853f214434a8852843f1d7c54b41e783ce2a7c3348bf919aa195444d889f083a4dfc10f8a61187a2b9430183990b2e1034151829f153209e408789e31e4a13da206c3371fca1dcc1eb439983ce011454f8a6115ca1e6c66a8bf90caa227c9bf83370cd230848eb838306fa0ebc12d82f50b7a2a5c7f285a11aea2c249d58a98843f33545fc81e7153e195444d889f26fe0cdc20e86690ce646ac526821f07060df412d82f5152e3f9440583fd06b20e642068a82843f195444d889f26fe16642cb821f25661b447b7421f9532200436c41e783ce087c8b38a60843f087c0f3495f94c2087e10e8f0714e5079e32a81e715362fe466a8655066e257c1c1821f0546128c44d495f84b631ba484ca61043a29ca35ed38720ed031603984750b2201941f180c507a11a7e66089f089e30b9c4f844d38aae1d644274153913a0b8c278405785460a740a9801909a6393402b44f18ef21dec35e84f10a421a7c2644803952a1cc454b47a5808a2a7439c873f152e25a454a46d985de2a5a234c469185119861ae858c82ef05dc3308045153a0e5c6078a3682ef011454e8177072a29320bbc66102ee2a5411787a510f24f6c652932482ef19841c28879008a2a7436b81770e5a1cc48f18a97065e) (ReplayFast.packedGroup 6 0x243c46f892711b2232c06e838b007a29cc54a80270caa0fec44e8415066e4abc54c86b70a1228dc0e786290c8e314438b873508f2013c54d916527be30740924647848a07a40078c588c53097c39c83af12aa3142284c045153a042c8a98383149a08f439c8c5087f72a540da8a97007a29cc40092af1531009e0da8a97010200f4539889f113635d45f184150fe22a6454d833727421f1c362879320da015c1e8916d0a0636c43ad8026836b06d45828a36836b06d420d80dd00da2a4c0408a6120ca26840e78bd911be236c47a83fb1eaa0dc476f810087f702045308045153a01b4549906501ba06d420d81cf17b2236c47a83fb11b2255c20a803d14e621e410f8655194e3d8431443fb87de31948a8810086e33d544bc810107da454210fc3371a362c4436786cd0d4e043c8d98382836b0204530803d14e6227c32a8135146e1e2c0368a9301da2a0a09ac10b066e28442d2848f1a9239441c18d59026a0dc40ae8cda81db3d5407e8f0e81bb011454e806d152616bc51b80dd160a2a5a06ec0ed008a2a740368a930b522a0c2d78a37007a29cc06e83371846042c68d889f08f21ab420a910a81db01b45498045153a16bc51b85a915061e9452687bd1892200a040c06d1526020451b81cf008a2a741cb85af13424194076841b036a2a7c5ec83a9030b23640c2821d9a9e3d843e541b587f603b420a803d14e62eec1a08b7f0802020419881b5073608748788c751a46045410f421d88020cc49908e031b5e08721fdc0ed082a00f45398bbb06822dfc2008081066219540da839b07f6087487843fb949a0a1c0228a9d18ea348c08a8a970e720a9210ed3212586380a0dac36306fa4c840da8e0281db01b45499065010228dc01e889f113a2f0c10e80ed153d08760368a93039e011454e83970b5e268474f83f3086a0b7c0c2c9ef027704e46c740ed80da2a4c0e78045153a0e5c2d7834110f210d42198529056e24bc4a783fb00be05fc4178686810300f45398331073a04ec9ae8081153e03b482980f108ea0f64a20859081db011454e8081153e0e7401e8a7302764d7427586d7043a29341ca806d1526268454193db0b5223cc5c48b77082a340c4d18c53113e286c4f7923915d502061ce803d14e604ec9ae8075008a0874198806d08023dcc3f080ed06c622d45a3822901021f643a18e7a827708741ce803d14e60cc409d840120a6061209dc21d149a011454e806d15262a5439f839d022600f4539833106822a7c09d856701e2037463489e527422a6209dca9f00da04ea217c401264904ee9ed813b110100f60228a9d007a0e541cb8a4d146e087603691ac82ef0cbc6d68f2f27d100f60bb8a9f008a2a740368a93043a298421785a90b5e2a0c51b803d23f219246d69052885f191c0368a93043a29840bb8a9f08320ec44d0867715062e246458cb90fe2142434d8a37065e0e7484086b9039a1af4039807509d62624156843107b20f741b187cb16d6278c89f8a98855b10644e7842f11f6215c1568f588d7b0e741978dad1e5e45e235cc433086a1a1c1ec83dd07be14a41b187cb019613d42c0469b8fe210640368a931342073c64184350d0e0f741ef830305be150449c8a9b0fae1d644294509808a2a740368a930cee32e4645864717122a0c20c89a1152a14240e78c83086a1a1c1ee83df05be14a449c87cb123e117c09c83110e7e02ba284ca951972195420c8c8b043a29840bb8a9f146e0cbc08590810d360e742848a9704b227945ce80468a130e74036908102161fc43868fe10a1239ec2778a9903fa50a234dd081047a042c0228a9d236e2a5c5fd8d3e8cef191c0bb8a9f00da2a4c2b38b89197219dc54a80dd00da011454e8a931972195464584191342073c641843507ba0f7c29487cb192e39b233bc21d14c2101c7cd46478832227c0228a9d00da2a4c2e483df07ba180c20c89a10caa196c32c8679191610d416f852911be1f2c4bc84ff09f62a0c7cd8a9522b639b22e4c4191d3a32e20bbc41900da2a4c0bb84cd87c23a7c44f44b989261be4947447b8b663cc20ecc6c90d862dac9b8839d10ed03b6200833106ce03b45b58ba703b21c221d3c85b212d04ee0898045153a01b45498a830b52268480983f307ea21f43dc88cd11de04ec2bc92010b0104ee5308113008a2a74677806d152621f423d8a4d074e0fcc4d083f50f72018c4a987cb153616a422b845d019a01443b381c3099a077c2e0813b090212e2266c87d0f7225f48498a070af511ee1f989a107ea1ee40318953119a233c0228a9d02ee01b454985a90e7e1334106847a899b0334026842f04e5128e0789262871b1c64443838c893f22541c6cb83053a2c2a1a9c327117d0bae163865911bd0b1e397889a854b2a6435b806d1526196454c8801113a3ad43bf8b6924860b9c22184c9124e272a0f3c7110e2a1ae423e41e187ee1edc44241378ff204da0ebc5451d8105e636986d10f1e14d42998353280d05ae5d88b768107192c0b5406d83c22a5c2dc81d70106079c3fb8e67008a2a740f3808302f22f4475c8a370b5a21745b28045153a05e40368a610716159c07e810b146e3074824868e80db011454e8179058e293404185670ce60a9454f867700da29cc58e8a991a12011454e8179010629340eb89a1152e21243fb906b1a06227444d92390dea)) (q (ReplayFast.packedGroup 6 0x50dc060401583ba4c7400a80f500de1a5a11bc5d910de08dc2e58bd50ec64c740528025282108de0ee8a8b150e292c09f8cd90f0a35e454641dda63a0e7c5c88dd31f4504fe00a8025027e03049ed8baa836f2c0430385ea8283218c43840a5814a0e7c021c01508a6010a052c025027e005405281411d0e322a0a0c01519b216fc4a140a5802a009409f8419014a114c5278393263a298c1ed8431061e2a9c66c874b01822e6c0c68a84814b005451c9315002a010c00a8a39199e0292095d0a7086a2f0c4bd8538814b0054012813f014a33645e78e971545029600a8a390182063454283a51a7a050400a8a390ec63bfc5e780a50255050669e85cf002a00940a080f102de06dc8a48b868087009497b4015802a06340218025027e08dc0ee8a5e846f010c00a88790745010e7fe918f00861a742e38025027e08dc4f088750832227490c889f0fe219548888b351ada3d0424086271f221b4c89d863f044a0a6c5818792846f0e7c021c69d002a009409f93452666010c4f083851c6e352c5234043802a21e4021911482ab07dc9a9413d8fde0a32099c91d206903de54280e39d8a346204fccd9067501268848cea8073144c07b4025866e009404f8155007237a47b683aa807300e41d2839f013e01bc19b802510ca172c3908071257201243648f3102c62ebc21183808093027c03780c1007200941cf83a50b961c8403880492042163430183ac809300e41cf83a5004a172c04f872100e24ae48c9833710ca055436a81630ea240e4211836f00920324700858713f900e604f806f004a27642e588750ec61f9401c8334813f027c012833706da219407186cd161e00542da810f166a16848f4834a81c7027c060801506da04cc012833710ca038c66c918f0b9608dc06e807105aa1b5409e92b885ab100c3ea829d05aa305418e4133813e04cc060436d866e2c6c9b18025231e10340128337013e030404180e319b20054013858b0a6e195c1b6458b88ea306c11d80711b3d0db604f836c88eb1b4c2c5440d866e0804432436da74211d40604119866e37a46b4810e813f009419b809f02320db443c840d0d5222cc71785ab1bd216d47b78d6917b612149cb88a7084a19c22d5c5b50b7510361b68879013e04640138025081a4e742da8b310b56195c2ddc87911362cfc34b91088b57340413c8aa11546293c39985aa881b009404f8ce287870f0c064436d90f2027c0128dc510f2027c012875708e627648c98ec30aa632fa08cc36d02310fa66be812a86db1d2c0128d3d15ed04ae5728a628233009443c8df9013f009404f81190256460407d8846825725a40124119804a1a740128043013e171c5328aad18be2f549278ab10e5a463c5288c9d1f4609e207dcb0f04f1027e36b80250b8e21e419b8db71a361ab47fe80fb231e397404f884515b61cf207dc0250b8e36dc07d918f1cba014c024836d08462f2488a8cbb02320bd4206409f8f5e16aa012c6770182063401283a314be04ac5e440258cee03040c6802527b6027c61e8a5e813f19dc04f8453066e0fa48ae81151f45027e229867701820634012869b0b761a9c04f812b1b051a9e0c688ad21ce2f6c0218a5e8d3703040c68f99031a04ac72046778cee04ce07181328cef21e400a80e319b2114c01280270cee1e1468c85368cef16fc09580251a3635a43689397021e3dbc2428677012e10940ae8f368cef21e400a86708acb401c59d4537a58e2a9a095c75108a604aa284c1c7083a10ca260c02b005a0d5223accd924410fee09f8a7e85d7124c01e4291898e130457a41f38d9a06d6087838281bb2c2c37840818f2e1e4c29b8fe480db0e2c84d4059922a251c1468e450ef5011610a908906b60d340bd88e2807b164402c84750e023c62013c08114c2009c54f8c3d008a2a740408a610716009c54f81b51532037454a8ae7153600f4539806d11622a4c4d0861f0c3a27ac572849b20ca106c3cd87cb13de236444d880b0fe22a5c36590af00d6123418c874d10a106d60408a61004e2a7c0228a9d00da2a4c4d0812587e20e2c61e887f0c3e18743d689eb10ae419420d82ea81bb1b1401e8bfe804f011454e808114c20e2c01e8a7300da2a4c83281b5152e2e8c63888df122e009c35781250eda0fec9058bef0fe22a6c3e3844501ba0c9410781f322c20a42222c6d3130d03760228a9d010229841fd89a100da2a4c83281b5152e31c401386af1a7e00f4539833708f204943988ba311be03742228861064e22ec21c843b021e1ba45a18349181511164d08445117637a405843fb824a1db40228a9d036a2a5c013806d1526020453080dd10f22684284889f17c60fec39886af07160c9400b820f015a45847cf86e909fa27e2284c045153a06d454b80270e6201b4549808114c241946388ba311be0e2c284800b001e407c9fa85648a1301b45498045153a06d454b8027010229848328c711746236c48788df0716268415283fb15f622744ad824487f708f4040804500da2a4c0da8a9718e22e8c832803d14e6105419b8ca107060dec12f8d38854b1cc4357838b22c22dbc10b832711321ba445d843b17e504960228a9d036a2a5c013873100da2a4c0408a6120ca31c45d188df122e00f454c8d751a16314481a82a4804f011454e806d152602045309065036a2a5c6388ba311b6) (ReplayFast.packedGroup 6 0x19dc403891b07f60e8c32b87a90f4e0e7c0a1892f082a10744f188db0f96182c2f38337073e158468d81df03e6105a497cb8d074508e614d8385070e08e41d2491b98f20e8a484ccb907f5241606787d091df0e6c1978895264a0d8c656822104562c2c48248e99482073c55348e78c06222c58c48b586da0d2c3ce81f08fbb361454647db8d9e1b34197839d26e246640a0467d86da1e7c1a5467b84f2318a27ac4f5038e19f433d88df0bce249c93e46438fb6190c4a847db976a2ecc3ed8b968c4f0fcc42b42f18e061c243b089cc82831b0c0a0406f8e9a0cbc45a837f06f6457c15081bb0d861b3483e80190c4e0d8c21182f100de1f7492b48b58d9e096461d44098a3630344f842a7906613e441b406f873642bc03782f1228e01dc3f684090365094612882a6915f16e45fc911d00310bee84082fb16ed21165fc8eb890870a8c3c74671805e2d0202dc05d00b5193e457881e86cb0e6c1b241498e660522001c32500050b8642e82e0888b1bd442243759026210a02bc44500ad0a861b78374800b1e7c002428385420a0a0ecc6c703b117662ec864e8ca31764338464d8bb219422ffc5d90c99007e2ec801e8043176401044e98bb213a2273c5d909cd138e2ec84e282d317640b440278bfe009a2fcc5f9004d17f62fe802682bf057c013416382c6009a0acc159004d136e26d80268c6b18d401346398c72009a31ec63d004d056e0ad802682c3058401346378c6e009a31dc63b004d19be33780268ccf199c01346658cca009a331c663004d18ce31980268c6318c4013462f8c5e009a316c62d004d137e26f80268cdb19b401344e189c2009a26cc4d9004d22ce41481649163183c8be405b80b62862457c6cf1c0d0076260801c805300a44fb4149801e0522001c003142522b643c939a914f384450f48859bb20fea43bc02f141521d63fa8d7890e321e46bf486f8b6a37da422d2071f911a463488e5890871b1465a482f80e64552410c38b24e1200e2d692a48ff34e8c19a47ef9dda0cd23f2d09f066900c62e280308fc71d6c97f403d880e00f21bcc55b171d0dd61ba83788fc31cc459b476f80561dba35fc7590d7d1f561ce8e7a8b7f10042df40a7873a029a22dc02f08b51f460178a02843300b410c47b780ea373a3d2c02f13f51e665fc926c82ef0e740bb41d9a82e076219ec33d1235122e368848a878b0e6c1e247958d9a47323b2c02d0ec91e3e19b8fe48493025c12447858b663ada3c0c33926c11dee2dc8d6a896f1d1c25b476b8d92460a3b1d23306691926324900a81070cf404141738fa205ca3afc6cf22d11d5e8d3834a8ea33384196474b8d864eea39ed1e705351c8698b83a28e034c641fd46f99f1e07fa37ad08306691bc68c3836c8db31e0419a46bd937e0e7a35ccad106591aa6569829a8d3b385c1d24263903208e2028c0510eaa098a2fdc5fb004d18061c586008a03059c3aa919904c614046204601872e28c48d68e1686371804013426384a6059c61b826306363572255c7670ec2445217bc10b1d722f745fc824f23aa1a7417b82ff10c603ac227879880930e5c51880491d72195425540498d52012401346a9872e28c470b89b3235908e63a7825323e62fb443182388d4f29bc1c583348a7714ec732882705fe0e0a34ec10b07420dfa34dc1ff1aea0db20f9c8630d9e096c0f946978d8e1b2408746298e6a1c4200ac0150c5119de00a8f3a8c7f00543af45cf802a3f022e5c01513d9015600a80548b8f005464245bf802a435a2ddc01525f516d600a929e8b5700546f1458b802a489a29cc0151be9145600a85148a6f005469d44cf802a4962257c01524f1128e00a926488a7005481b440d802a49321f4c0152445023e00a808e879700545f043af802a0eba1d5c015115d0e9600a8a5887470054554439f802a26e21c0c01511690db600a8ac086970054562433b802a22c219ac01515910cb600a8a8e85370054536428d802a290a0ffc015157507c600a8ab2831b00543b54165802a2b32033c01500ce169c94f816514fe3b8465c4165802a2a3c033929f0b4e2b240b280151552009c32b889f082a2ddc86f8a6c82cb284432a935913024e8444f82a302c60cfc1964067802a2aa456480670caa195c01381650fe2503426792fa82cb00545548ac900ce00545548657004e19545648a8f0c3226e461e8bab110229b41fd83f306622c540f881ff21462acc6d389ef05ae059400c8efd02c2323c0c64067802a2a3c30c8cb907f6227c20a833713460c7414d84eb00ce0f6469d84af16ee349c013828d22710a6e00a829b13721f2c1f98880863b419443688d885ab29bc3048a6285370734340428d8f7235f211bc015235a4a7a113ca81156a277452d40a5814a47e2100c27907d10776680877914aa2abc8448a6880af1e4c02b8790837f23244ba418d837e06ec30083cb019105969ac8ba902ca1b440b1415d95562de4435413f8b5a15e42bd80d7140503d62c78367089a07ec08740c187fa0a54a0340a5a3ea143c2518ccb232e40248a4409f8aa64bfa037c25302ce1b0c61d40439a360cdc02180c902c6057400c842306fa0e0c8eb82f51fca23a400a86710b624ffc1d74043866e08048b88382804b101c449401580864c7400a886f073e2764113809f027d005698e80a5004a00540138237031a))) (q (q (ReplayFast.packedGroup 6 0x27b430d8c4486e70e8c86f833510be1e6c3e183e8859703040f8879b059619f41c0837306690b2e06081f11a3e0db40ff82cb1fc10f5e30c89ef198d0b2e33b81ff018207c41658231045205ac2da832d018a0e8c42f832106da1e6c20a841907f60f5c19a833b2452115c3ac86fb0e06154c3638d772012058c0aa43d7968e2eec0c48d1913650b2e06081f102d616d406283a310be0db43cd8eab0eb207fc196879b0e16115c91483351fc2105420c89a707f503160b5885f018207c41d1879b07ae19f43ad80c5065a16d486f8619053608bc385822d88ae15e2074c1ad1fc1031606081f107ae19f43ad879b085e0314117871f09721c2a062c0c103e20f5c33e842f10f205ac190836d0f360a6c1928327172e088c11680e9082601dc51681ff1fc210541e880c5111a030a074c39f02da2ca448c843901d2055c165442f87f60c8c2f8829a87af03040f8879b066a0f5c21783fb06460a6c1178407264a16148d48dac885f3bdc1c08b97045a2c2c2c943d781820cd41d1816b051a217c0f8879b065a0f5c14d8323071203641fd842f04121f0c67a889493f718f44d9442f85360cb414683a3085e45b444a87c38c06311237bc163019110be1d18c450c0618141f4875b0e161c1423585030d92058c01343d781820cd40f8879b0e9608bc33b842f0b7509d634b84ee82d705ac19680c103e21e6c2b685cd08e619f41c0841f066a3bdc37b8bb9081905ae06081f102d6169c03d867704e905ae19080c103e20e8c1b6816b0c0a348c0ff8fe1082a10648a983fb0216346c7b583830d8e097417a816307ad05ae060816b066a0c840f883a306da27ec3e182ab05661e8c1a589fd1fc2348c0ff49fd90ba0c841b68415083610748a9810b16ee0e0c14d823d1c2a0c941938d8b03fe19dc5d187170efe110c02a49fb90be13f42bc4989850e45b41e747c3866a07c41d1879b13f6262414d87c310520e041b9cf7306e60fea3e1c7c30b2e259a4c4c3a31312371c1a549fb866a0c840f883a3073e1e6c20a841922a60fec0858b7707060a6c4fd882907020fa4448840322da3854287863b0e12195c361892e93f7217c98289ec82d703041d18619187a07c41b6829b00f605ac0ff49f78f461e843e549ed80c625bc3e149e58a9219fa4f0d17716ed276619a8d170cf922360c480c103e20e8c19a85d90cfa28b42e547a78af2115c6ff45cb8cee346225fcd1f111a31720efc5a7159e16d20a2c4bf0bf1030e8348162818303040a281df06da1b5c45a85390f521e9c1d1879b018626242e549bfa35a0e1c1d2498986823f844c481fe8b97172c14d49b9913a20244d049b38c7601da2e5c1450dae14e43cd836d0f52077c06080c30b950556a038ae302a926868328bc311bd172e1908fe1113e172c0ff41f7812e055408440c386420fec36b836d082a26844d9829b168e10041ce904f177606241b0836318ea05540fb8177012e030c010863a9367107420d841506420e8c192832722a60e94477821500aa11745828e8b03fd268620e841b082a159c42f832107f61b5c1d1839f051a123c14d8c4512f2237c477c8071741123e200904f17764c841b18367073631d2060c6d70a7205141fd81df0ace0db43d487a7073e1e6c06081ff0cee123c20a833713420a342da828b0536100482788ef18ea269e1cc8e7e9343042c8a98383074a08f43998f12891f0304247499b91be249c3588b2318b2003c2218b690e2e1ccc650414b9aee0e8a060c14503be159c1b680c105120e8c302855b0cae1ea43d3839f0af63fdc0b888c711fe156c2f38ff70ee202cc95b814a81831b5c29c814507f61e6c060899b082a246a060cb4706624c1c432863d0c761b3403b81630f6e030483e89811e1d266e36b88b506da1ea43d383a313130a6c1cf889d1786165c3f88809038e1f2c11c91068b2f4194257c9e311390a2e06c838921a2331400b87cb0dc625f42be4289960a16d20a2c6d703be0db445a85390f521e9c35883a30b2e32e432a86570cb619644c4853508320a6c1b6839f028a0edc4cd83e51655051614d83b106da0e7c144828b11be215c06d83e5095e050c0a285fd0636015431d84391a6e08e41a7499b877e1dfc0a184bf063526261b6841906fe261e19785ca930319bc336801892eb044478749618f7a0a322cbc36d0b2e14d24afc61b0361165e191829b06520cac2cb45cb8caa219498385958d9a16522cbc419074632e4645906517861954404805508724c1c2cac10f1e1d0dce191829b074622446d6888f18f218ea0b4c1b902d1077e36b8539065a0db445a879b03be25541fd841906e60dfa29ac419091f0db41bfcfe103fd0dce31b88950b9606444ad89570b120dcc2fe904b0b6e16941f1848f13350dce29a866f103200642db85970b2a2ba412d8f5f12c20dcc1bf8ecf075d256e2fc92ed004d255e7488cfb26ae17f22e5c637112a16442c689570b9624224abce910a064bbc2fe8f191c16061c69549558c6e164a4a8c6cf0d9a03924a1c5cd178924f60e384329237346c10f86cf03e61b343368163037911362b088cc851f346c2d0810f089a379c147805283bf077c48d492f9aea07fa0e3c1cd038e2b8248dcd19074517ae8e58d1a83bf0e8c32b836d0f521e9c0ef889f0ee20e8c32b839f083a278c3e5860b0bd5077e1b687711012) (ReplayFast.packedGroup 6 0x30e2413c397171a28e240fd40d22b1205e44987e9936e0e023ecc32f1aba4664767875505411f0e078846f17151e7e646836c8f0f1fa43b8c077161616340c888948e6f16cc239847b0ec2129403c876b20de1f9c3638f3304c24c3c03b859f0aa60b2432a827721b5063e0c782ef03fd063e45588010aae3c1c1fd88a10caa16e46db8a11031d1c962328c0485b3231c4ac42d3911e224c16985f90bfa2c8416c472389be17e238fc75b26c91c26630859a89931df43bc8807099109f63b3827c8df7218c36986d10f0d1bb60ad86c917ea058a364c4e10da21e42252c4a5089d093643186d102c60f52111c223049a11d2345c7ff19ed1936365881b0c991a0e3c884d900ed19a637286ed0d6a0aec10c464d89be1e4230dc0770bff056c2fe45d789be19942fc45bf89b217e22acc15b004d142e2d98d4d23ea12243c58053096a142c29785588a734614643452b8e6e1cd41d244af8c5a301a1c7c341071e1a72227c9690b662fac23d876120de1b1c987922f0b3d0e4e8b683d086ff16e40c44097813e025c24286691b71099630190a90c61025e04b88b5013e0dfc1324373a6460dca1bfc34b06da12242dc81ff06fe1a5c860859e86ff3f8420c8d1b07f5099604b88b504ca1b0c9304265812e207c04b88b5013e16e42d086971a360fec20c826486e7391c1be42e5845e0e6c4c64265812e0db445a8f6706fd06263b083730b421a5c6b7810e812f027c2278643065a062433b879b013e025c172836d066a12bc0ff4087810e1adc292852116d21c5c3bf903503d20f8420c82450726099421844af8f561eb435b839f01d2340c645889d1136021c2908b29138e1dfc48a90350e2d125e0b185fc889f027c29c879b012e0b96455888e858322ac44b85b10a3a16240c882c10062155c24b9040858314740c885b1115616845ee82e51fb50a563a186c3126e1c8c16092a883130bbc04f4097813e0a54455809701320db404f82950c621904196855b0c8a180c32a8188852b027c04b854f0f3614e414a809b102e1b0c3a1932d10a626ac18c431383d6364438b429586da07fc19a87ab0f5a14e404f80970a2e0e7c32180e90659074e1ce935c813302642e1810b0bad025e04f80970d161a3432a879b17f219ac14a8645062621543f881d2852b0db429c88c3125d074e22788a107f5070678e89f2831317a42f381430ee2229420a841915ba0fea04bc09f012e14e42c98eb91156175a04bc09f0f36062404b82ef1156209c2694097813e16e404b8eb91156155c0c741898a560cb404f836d066a0a542c281890032230c16b8677073e226c32e865f11b2340c5944189813e1e6c29582950b0a0cd4301836d012e04440e081890c9a143c19a86770b760cdc28a838306fa22041ec85371b020e6c0fa8708831306641cf8188838304440cc852b013e0cd41b6839f0b7e06260b681d303122ca40e08415095d16fe3a186c3052a16143ec864c852b180c14a85938b7236da14ac3350032230c33b85bb066e145414a8ca5079d14ae295809e8b0b18bc31980768a57190404f86430a7113e60b086670bf9139633286a2889f3c1c04f4417889e3de21e9c6550bf90f2e318888e8767115c68342e5905e36b206ac0eb0c7e4d7a062c5b3184612046a940c1912a03542c8409f813e0314197829a813f030404f8d2303e108ce03d85b4818b027c06081f1018a34941fd41f98e0a1c0c4e682e50a1e222c2ff8071031208cc0fc83d485f30c6c2fe8505279d0316062800684eb31e41fd41df84a61c92062c0c103e2027c06284150d4103167ad81f0813f031419680c103e20e8c1b6879b03fe0f2c13a83b309ca0cd419d867d0c32077c18a8ca5013d077e1d1832d0cee0db40ff81f104ea139419a82f90c32227420a833722a6105c9908cd303bd0be60f8875b06e5027e3ad88591b86214417f82f907a60f3c0ad8863013d13962098381052e1d6c1b984b902b6058c363844b0e061f8c28785f889731d6c2fe831b0c7a18ec22584e51a6e01dc2958317275d09d613a836c879707fc062836d018207c41d1853507f635dc19b8d1b161a1b1c34b8c5d02c606f42fe866d130214548ef41bd961a346c3638163066e1a5c06480c306b20f2c6e540c3866e346c58680c315c606f44c0848522c9104e8b58891079718ec8b643b38cee16ea1b9c6c91a6904f6171813c84eb052c0ff416b8d861d2447040c586da031413a816b03fd09d6060896903e103160628335018207c41b68275053616fc20942cb89d6262475a427584ea0fec06081f1018a0cd43cd83a306da25a40ff8d7712a909d678483a2818b19f406081f10f3603142b6828c82d70f2c6ba40c58cfa03040f880c50f3605aa0efc537110105ae23d8d170196124c14d853707120d3a062c0c103e20db43cd816b051a0b2c062827506e6077c23d8407092627621b9c3a3039e07c425c8419083610741fd85bf06e60cd43cf81cf07661a1a25cc1f1085f3f8468f81fe88270fec20c8fe1082509d606081f10c06031413a82ca882725a40ff42759a3a124c79440c582d60b2c06280c103e219d41fd83af12d209d468d43738f3613ac27c84ff0f560cd48b688950c6e195c34142cb82d60a3406283a507260e8c0e780c1065a16d4165829b01b21e241b984ff09fa16021b9c37310520e8c86f885f073e)) (q (ReplayFast.packedGroup 6 0x1dbc1a843058fea4a2c419830d0d260b469fa80c0846b12242dc875f0eaa0c1200fc021003e4b1401084d683ef371c0aac02102531054102401f88020cc424f8d57003e43c41b0803d02523bca00fc49f1aae1004198815505a207dc03b93130aa214441568dbb003e1d5411a445188a21b5226bcc47040b0cc4102449f968e4f5c3468aca891f21846f7846f88ba03d2227c73b01564e340f280c084ff09fc5454399a09e46f463a839906c10e364a7838c88930ab42709422882f207440d83730032410c1d781111895103e46c840393ea238c41943e38cce00621e9c55b0742285c4ff84330c2205d42bd438d91c60e321d0c55b08be3f1a1c6c54713ea20e21b7c99f0d050d762118b0686a70cdc5468a41091e375453542ff92f60b363318631055a17f426c815b22da367a0dfc1bf101d077e3618749265a1a8417f81de858318440d842ad8cc618c42fc428f8a8e40c213fcd85150e297c3588af1042e083c0604255861e45ec44d865f054e40c491c8bb6840b2ddc24740e586f6042c1d740c587a245c43328c2d0bf503066438dc70fea2c9c0d582ac807b44649908da4804300f407280210f9a30cc3628d1707010086010803d12d219dc10285ba804300f40728021018a1f5c10284730ada2e5c060860309ae19d49df8a75194e28ca0a1ca7926523d7465c814307a5081601e80c50fae008468b856d172e218c23d8649189227343f940f5864a0d4a062c0c50042039401e838118663bdc22792c501ea049c53a889b1a3219549df82d281eb29ac5338e9714b903164b4803c80e30fbc471403d80e2039406283fb074610645c6803c818b00840728071007a03d441f8ebd0c02227c44d8cb920ca4b5c3f881090a5a29e480387311eda08143018ca7146646b40628b9924e6208a102cf6d0b6635342c68465019603547b7801704be046e23c8b5a82132d4c3c58489160a472c0888c95189a194408780531fe903d632a86570f163ea45508a7514c60a4c55186af10c217947ae403d81ea01c401e40ef909a299a01ec9810caa18dc6a684650b66163401e889f082a3dbc08d80ef1eda16648eb80d481eb18dc2d9858d004217f450883e281df2c4407580dd89c21c92038c0e500e20e8c324916d01ba1c6412a83810cae1f1c44f889b082a1fc424f40dd81ca01c41d1836d01ba195c6ba85eb03fd03762d980210c6e03bc07a407184fe042432b864922da16cc0728021171a226c20a87f100e20e34077840280e319248b685b300420cdc68d83cf040a0374038828f0daa4f1c95c428f95da2d4a084c27f02121954324916d0b66039444f889b082a0cdc68d83cf1b5e081432880dd090a14bc14e8c23051e3552084c0e50c9245b42d9827f0f160b0438c83810f8e1dc414e82cd281a20f442081090f0a0cfa166c29d0c924fe48ac86d123b6138a160caa115461cc47348aa48533003422189d284ff0394010863704aa03bc2d980f59a9a0d742c640ef8b9a250c2c6916d01de03d213dc15b07a1095631b871907021f1c44a813122d9062e68d86cf1a36087c3668423084a043c8dd85a482631364013811d8dda0584a0640e581ca1474320811d058203bc4db412f849e09fa08ec8ab0c8217140c540e5823a042c32085b10b122b6422480eb1b6e14c400c851d01ca095499e8423026104767e1851d0b6236dc89380210c8216240978e5d0236119400c811d0caa04c47ed810f00e209ec37e411d823a166a13dc4890ebe1b3c67f8c9482632d4c098859e831b0e5c953405187420142098c6550df904be32085c50b1211942378fc51f86046c8b6889506de139407780e50b0e103c3c3850b05320b44166854b0cca17e43518417026204bc25d827b03190dbe2c4846508de0dbc1f1840e8b0f254468d450b912a1c9c3c744e58e32250c60b916e8317155c81486ab03161632207d16d067e1e1c81d8894880716341b7c3e306de0644201902101b90dbe6cf840f00e203721aec3e300490c066e3836c858700942c842ad827a2cba149c41914e9076e0f28218837300042188433113e22745e18aef05be27c40e781cd055a28ca010c35d004105a620c8a7c807b13942c64021987e00f401081db110e05a201ec0211b3e03cc44a87c703b614741c04021987e008428e803d0c6e2c2c2d9858f08ca505c1b38225021e2d0c2cf80c9090a06e4328403d80423ca2012c0271d2217f2010c03d004a03cc324807722660a4c2c3805305860c04197863710ca008410342c38b660b0c0c68f8086033b3c64c42c38b6612242858ecf0eaa1c22149c03d01e603d2103c52d268103d644987e9112900f6079864900ee16cc32088b91a9a1a542328225282e0d84327803d053236dc72e801904aa0a4c10380f5112a0b34180836f079a167a14cc2991326042400f403d8c82192403b85b305861392012c025007a0e022c1c817168d13964ad89570b110b0e14c899302121e3c9c8801f0a9613920bcc85f0bd9020e19781090f1e05e440f40218b060cbc325863701060b0c048836108a2166c2d091e906de0084658452d8cae0f22274c50709d105a629686370c96010e19785b31bd23f2c7b7810f090a010c06481690b3d11a66bb81fe880f11a403b435d8c9236b2175cde91f960d9a07ac5b316a63b3c07a403d8fae101c78c803d05d62254039807506ba) (ReplayFast.packedGroup 6 0x45ec20e841b119225140f38ca1001e07b423e870e8a5b2a2455b89ad14ce28f42ad85ad01b215ec308860d190e48e451389f70f9619744a7830d1e69048655f8ab9024229aa28ec33722a6108c4224121951a156c12f8d7518e2289c4bd90070caa235c4658eb911ee013c3ab8a4101b22d241938101024113ae44d865d0cbe2d241928c5118e2328226bc663096b346c34b859e88df2254966870480271d84669822f270606444448ba700250b3636287cd0ec2358c5d642ad854e151a147c401270501861c48387051a0bdc1d2401f80c200841a5801f046a07fc3fb85bb03e208d40ff86af065a0d2c23782cd0ab60a3c14d88610d5e0c94156867119c90ab65f7832501a325ec80392391941018603080d1003e00841ca8397082e08d415687f709ae322c23fca4905ee28ca20bc18d05ee385a156c2ad14790ef6331859a86e73db40874235846a0dcc40e8bf8828712240d7406180c2007c068814325ae22745b287f1046a2ab20a1c5b90286322c44d865506e636449f64373846a0ef45e3414388de008491c85b90ce61fc43fb87fd046a29e45b88f492652050c4bd868b07a616b40958a3d061e0ab617b8a52828729e465c86550c620ab40a1859f09c20dcc79142358d9608d2030c01f059a11bc01080d10eda45ec4bd923911b6233c5a58417066e01845438aad249e2d940f38415047a08141bd838314ca03f40858a3b075e16b406c825f1b2d01865b8923922f625ec46c894f11b6243c46f867309d6226c44e8415040a14742ad847f0d5e01845f7447f8ab619545a5847f096914765b888db1696243c57c8a8914be18a44e180452036339403844eb96e245ec91c897b11b62d2c46f8927076219cc3fb8f4908fe156c275853100be18442f485e702e2132c22e857e89d7156c5b88655051e12d6533851d12c645d475c86dd1baa28f2147c205084a108c457406180c20a3c4304417803e1b2c6848337046a1fc46238416846b12247af84b481a303441c58395072e14b453540d19562007c23780d102d22f0c11a446f8b721cb40b284890d964c3211aca7d004216e43b68673197219545658ab9046a25ec57782ad0866167c2708c7b06e737ac08742358d5e22744068a8d136a21e456f88df0ab624a4711921f10c229ac190832b117611748ad86e916ce08243df84eb074236b4846875681a3007c01082cd046a034428b865d1136227c5e987f1082a2ae4582850b040a0cdc17fc3af06e508d60b282350b9d03460688021151a007c166855b1562226c32a865f113a105420d820511b629ac4878b4b15962ae43578bf31e26218480d878300e103465588021151a26d400f87f10b420bfc2f58ab9101a237c46d88d9120203443ab82f714ae37741ce8a6b06a7085459e40d196960bfc54682cd0ab62ac44da8673074211bc52b814906a61c6c308845d0af6034445f4353956226d41a98857022627240e8878888df233c54682cd0ab6097c17b804f14823c7c1a9cab10d5e2a344da93ef10ae2dbc20a820506a621842378a6a8bd7007c3f885a115621db43868d090a1606fc5358a57042a3a122d0c72d1b1205922ccc435211e10ca030c8d90aa201841c645918d961d54129816718750a3e038805f051d162e6ce85ce8b0f06340288e168adb267c1b780751e31152e1c483870a960a322a8c8df11b2215c471845f16490c1e20d83070ff6429c15389308a9701441d245318ffe1ff434588d911f60e3422f860d1ed213442bf452f873e407c8ba896322fe015228ec55b10c203d422e84470dd2176c9f3407183d60912022c8d9008a3284056807121f90b6e52583c727f9007e010801f05160b6a285c4891be212d65fc8aca85170a2c2dc84b50e5a05942e7934d09121d7c98444b58ce6031c285851d14f64b4c65c84b5243114763ce87f50a39142e53e850b191514b6520878114ad142e9628a7d197212d632a8aca891f257464542db812a16ea145cec7191629da082cc8b00a228ca00fc6730042007c0828d0102ca4b1416d80970fba31541c58b71091e12d45578ab7138611e412b8bdd147d095e3d887b30b5a095c145885f197912d65b8879d113622742859239155a107412f8711198227c446d8ca10ab62d2400780f4891f05949628d0115622ae42729379113a4fd4638825f1982107465042db8042007c08281651a020ec425a82db03e20a6c010832d06da07fc158839f258a19cc44e8c87247210744f888db0ab6123a28fc32519410b6e24f825f258a0594680827f0a3e2abc55b8a6915e2482c10782db0dca270c7e6845d08fa091448989448a3f4b140b28d010a5a2ab4418889b16ca2dd428f89170ef24ce481a87108a5b19cc962851d913a48e420e883118ce2e1422f8bb6896b0ec496281651a020d2c55f8a8d156229ac55c838b11364fd48ad8d0b0ef21ddc638892a820b16e41d88673091208d42e7849f012e1f7462a8e1709ca142c5578a550f661ec4187821527fa09cc11e804b020a1fc48188541096a115c37490750d6a1acc3b74105955e1ca4948872b0dd2041443988768a171fd43ce87a11b8e48e4349841d106e2e145db44e58b9e2afc5588a570f521ac410a93f522ea1ba43e880db10ed127e2e7858b060b0c141b681f110ea0e92182ce1704fe0c145578a6914aa212c4109089042a28a422e885d0d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x26c455792d314f61cec1e9889f0caa0b4c3018513015e01dc22f82ab142e24f20a3d0652472237c49387f5190e371c645865725ae128c09ece45190103e60638aa7157e05a453e85a920ca227c44e85970caa247c4048ab1136a2a9c244859b0b4a170407e8a4111d20e5c64184350b32048c1ef83dd0e7e099c4b64099803e0e0404c916b01f222448b6850f1a2903e600f8381013245ac30180210f362e9c2b1863d01f204f42d48147154d04f62ad8579027a48e40a386571346321c34084f50cfd051e6aa88b703be293a09ec55b27262a9a07cca852406346204cc3b1003e0e04010809901f21804095813d285a31542d4818f0c063b7c0a389a915622abc3d18c870f4248e4832909d0cae235c0e38d6111fe0fbc06d81510301051e2d481470f3a26c40e54147936a139412f8146831f007c1f48099803e00843cd8d57027a100419880990a2601dc8a6930710ca00f43668046827b0ec424f812b027a1ef42da413d876204f45588aaf190e371c32a8415043d04f6300813d031e208439d8e110336072e39d88212472419484e93f511be11044dd930483370b44552418f84be2a9c4da81478f7a265c520413d8e7a3c9c5358a6914c63c843738779213a371c832933903c604f2095ca8d0ea209fa07cc401112103968b584130c7a2e9a04cc01f0802160a00fc021003e026419680f90336459c0f8829b01ca0fec19183db13ba0e9417b8fed051903e604c836d031e007a05bc8611c1e1baa04cc01f0132051c05b81cb01ca0ab42d6819b22ce1f1c3b688ab105225ec1578c71200e237c48b812b071603e420c81ee81f32d642d68a7705521cc4357847f07b203e410a8265a2fe00ca095c67314ba4dcc20c84170aae1fc45b9812a828f007c04c81cb1e0e02dc0cd91670eda20a4156897b055e31c4803875311be245c132841903de105c0a341ef86460f6c7f98c4e828f245c5a2855b14ca32241d08b6f10c2285c0f787cb028e0eea132c55b22ce22ac53b8a5d11a6407c1d08264855f4ca453c8a6712e6227416f907e8533236c46f901f0e6201b41528b5b053203d20e5c01f06fe026205bc19b22ce1db40108a5f07162a1c0e58af91e0e29c420c832307b6313c7118cb91eba438c05b41cb8042066c543916714be072c85792cb14e1066e3e388ab055e0f2a05bc3b7069e083c05b85e502e2066a07cc0f910c10a4619387d10ee5026600f88ab05221f5c1e5847d1e0e0ae4296855b06021124396855709a62164a1282f300322fe404c4449991629ec53c8a5d1f063f845a48c51082a0c8411e84eb0706005608580148573007c148847d1e0e0084199429181ca112415c801f004214b419984f122c60b3414885ad0a4e1cc40ea8a3a8a4f075451e42918716156c6808e23168a29ec53b829114f113c62ad8d0109e2169c2d685270a6229a47118a7a8a6320045b48c8b08f22b64519452794ce388c53c44f18ab634044308b710a4e13c4534832314f513c64008fe126e613c496b4527956e1be4293452da2ce007a293cb71155a4ca41318a7885232004398855b10c24fd4685846f098a0c9c6288291122a40d459144f192f6131427889e3246113c651384c588de0e84246cd0b0f9511be2ad861126050996301864504ca15e4155845d0edd112607282b9003e22ac31883c90caa0b4a199cec526e90ae6177801e84c7156c4bd83a1243e2f0c44e86b11012278c43088db11be0cac45f8a1708ba10c438d8def05721f2a083c385031a385c8cc810704c50abe8b387c711563c1c3628b51111e0ccc6a182af0c890dfe3e388110d961e4c199c8ab11a6149c15443018fe2134a166d11f14c90abe16794050f2e4f4427142ad915618c446941cb8d9620443e388ab00d61234322889722da15548b9874f039509561ed895c81cb3c1c00fc021003e03941a582550d8a34741568d1b08190ab63e686c51a3a11243b082cd0665095623e81ff0fee16e404b825505361e7c1fd812106da025c3fb832d073e135c28e828d0602107420d82af0836107480382ad11b50abe1c490cb1886434466282af09890ab607a84c71885095604b87f7002604861d2852b1939039600f80e5024211f412a86c508923474999867328661cd43fb8b6522f64dcc0938a4908361d4c1879031129e0ab212ac01f08fa048407285b908de4ccc962933104aa1cd41bf889a88fb16e43a3934d01d6348a237c0e50b72007c1978d231ffe4b1412a873516ca226c969837f8caa3644674412181ca007c0108761002604843e686c508920cce5c9837f08de4d0c24084851a86138a090c1df02410c4e3318eb8824309547ff8735258a19cc5b2889b25a606ac32a86b71d7218a4660812109e1095696290be83db2a24533868f1479039600f92af03da007c2dc84d7066e348c18983370ce64b1419982550e6a2d9444d917b082a06ac23e823d01ca0e0a23ec1e7128a106c4644333a58a0cdc55f8a5715721ce45b4889d08f210545ee8014862707b400f85b909ae0cdc691867308020d041d88021258a0c4c12a8b651136105432a8b7717764c841998d1d212a167a12aca530e820952189d2c5157e2a3452b8ab90ab61ce444d86550cba197c5a48313100a2da404488c911ba251409641ed803e16e426b83371a460084147851d0243063412f8673258a0484296873516ca) (q (ReplayFast.packedGroup 6 0xa6c1a587f703fe0e8c32b8899027a0fec206807d9dae258201ac099000e0d2c3fb83e703fd001e00f8381013200d404587f10a1a1cb401093c10c021f34447860316a206541ec86c5000e01f42848d19191603949ba8a7d0e02266452e840b03020aac1629405224a209444282d712724292045c7cd111e2d440ca86c50f261e441628b2100ed01f67438c8b1a3629d201ac00702ca007c01080350c022dc4045814702d201f40918aad14ca226c32d86590b52060444e8c7102d6050a0c0c8d1260905ae30b85452149050e6b089f525d60fb4433412390f2008400f8007006a18040458165028e05a403e85a916e23abc0a185a916e2072c32d86590b52322c5b88a671912482c4e1805b060e1544464894520364e2c38d407d8c022dc45438a8914be3abc41089c308f2226c32a86590cb6169458980fd021628d40e78c65024627d49d6807c82d3022c0b28b71151a2ac455c8a6b1136052e35785a90e1e4fd444e8c71139626ec15293051c3e271a0a3c021003e001c01a8601011605945b88f491e4616a40a387f703962ab20a3c035003e001c79180211e920264300808b02ca2dc41c08ab11572275c0568cb914fa04f628c863d0c7645b46a340ad901a202c32d889927ea2bec5b78440811705945b88a85154e2a8c7438aa114c648e49fa86af24162d94660889b1e7e10744f8855101a2036c5074035800e026400f83810042031c01a808b1e923462045ceef0c0616a44d1813c806b007c00380211d0e322c44e812914e9001e04c801f0702001c3a3850c800f001c04c80ad006a322c0458a771a1229946458a770d96346419b810513020a8c40e835c820b04d40768a3a811700d400380ad0b52022c04c801f07021cec68c80c70c023abc05781050287228c3428dfb083a106c2a1840e820b196c32c86550e763abc30085a9113a106c46f81cb26e604d45188f1b1e1e03f408f8123019e035c03e896317d2435201ac007015a16a404580990d961c343b6801f07021fc43fe858b027a180401a89a914ca050c0a38105061a0fb421b81cf1e95051e3fe831c82871ffc32a865b11321a2c0768917147607bc09a8a76806b1ffc3fe85a9006a1ecc3d8882b19521a2c07c80af805e00ac0169075132900d63ff87fd0fe216a43658e11015e227c20e88d9039604149f08143006a291a057ce110b52196c44c868b039602bc1868d2f107102be7088979015e117c42b93e1173e429a09eceef018e180c8328c790cae0104095cff711522cea07cc1c712f21a1a063ceef0c7a18ec6d68d46815b022c00380990d96008405693751a32031c3cd806b0c9a26044ba8018818f22dc06340ad80422a1c04580ad0131031e9f08a4a815b1fc436593e10286292c11e839507ce0b6a045c00700422a3404c80ad0912022c40e881b1a32260416e8018815b001c0108a8d01321fc4045c6cb02862f9c244825b04b22c145208d45130216947a08111021e122c00c40078132007c1c080ad0f9a4f045a8850d111e298c3a4800714ea022c8b640ad803e2a9c0108a85134a026455080ad113a226c14986551a12298c0638257026a28e2063c6cb116e4f8452740ad8fe2007c5538aa101321cec36581431b3a08f45278395061e09ac10a83e714c5026600f838101320db404a80ad03fe03e406341059bf61f2c30b8f7081f3052c64580e507f5031e010801f013202b41a5832d06da0e8c04a81f103fe025c0b282b12432322c91c906507f623640aa88cb053621d4182804f235a0a342da81cf07123092056c0ad0132025404b834b03be0e9418788350a822c146918053096e03aa056c099003e0e8c04a80ad07f610644508b05051a3b5c4c3829a815b02641a5836d0042025c1d880ad03ee127a056c4890eaa1d7c9f082530d9a1ca40c5810f12ee108c9f14099815a007c04c92c50702008464580c701f2135407286fd14f629e432a873519d211e48b285a51a3a03f4085886e81f32afc55c8a7d1aee0392063c01f01324b1464580ad070200844d28aa5150a2a9c551872124d617d499c889d190e48e467486b71ee6105420e852513961804531833711b6245c1659035138e1dfc868844301e9030611b8a4e815b007c04c92c50042322c06380ad0182051c53d40c1803e0264962816500422dc406380ad191603042d48d1901f22abc90c81550c02072c53440f98b52321c99c90652472427446f88c9124e25e44a280f9155a33a49c5901b0af103e609e8c668183026401092a102aa04aa056d2c5191605945528aa1285a49ac99c80ad0181031e9628c8b02ca2dc46808aa7151a2afc558937914fa2ae46ba889d05ce275c6609065082a237c4cd8205122e07a453582a5206902660b480f90132007c01085f520ca48e484e88d9018e04143fa8c8b1332077c691929b1a3e0c841ca88b726e643444fb410581f2026400f838125a6041453d416981f2026400f8381154e05a453e8105971a227c32a82d30c7618f403b8ba702d63bec33a40f98042007c04c80f9020a007c2fa909d20ca48e446f89170702051c9698a7b03de2e345348891111e18ec6d64147a13a051a082c021003e026406380f9020a16a4149905682a31ef451d41058042007c04c80f9018e0e042fa8151072e0e5494d81050f7a1bc2082c7f50209054684e90652472237c6ab879b028e) (ReplayFast.packedGroup 6 0x29e433a93291702027a072c0350d5a346a01ac035002a001c00f804f002601541e48655013e19d45248a751f0629e432c89990cb6227439c84151f5a31c405bc8df11b6249c48789bb1dca03e204fc007002a1f5c3ad809f10c603ac381846b08961f8c31e85f8813f001c00a87d709721d6c02780551ed62194363869722ca309c0ac815f0a76214c18b8d2b00ee18ec44a40559ed60cdc68d86c70d2e058c02a84971302108c8ef405581ca222c0614013800e00540278055079a347434b8f6b0fae16942cf87590026125425f870b06ae08c44fd889480ab1004061404f9a46230c075866f02222e7201ac021003e005401a8a8906664a846ba84150caa346c7b586c70d2e38c40de8496806b00840038d8b0d86082468e8a5f189e34945384015803e00541d180350b96008400f83a3065a18142ad804f02460a6a027c01f0746008432b804e806b00541b6801f004200d40ff80550b6a0a5c45e4055802a00d40ff81f106da007c010832d0746027c2ae855f02520a6c0a593b31aea196432d80d90712005c02a409f802a00d40ff81f10b8e0db400f8021013e0cb41d18129016e0a6a0a5c28d052e3b4205bc8611aea196c32c93b3064a0c9c05b80548253005401a8677191622740aa83fa806b005400f803500fa0fec0c5866d0a2a246a03ec29b0746106403e8674806b001c01a81290cda19bc04688190e9a1224394404f9972227c1fd8415009d051e3d48c5b0dcd04ae0cd8d0b0d624fd4095413583ee04ce17d8980825725f443083270fa215f41a4921a820b1f2c49f814912f903fe35887a9020903b62bd809989a23fda00ac099003e005444d802112f632e40768aa1150e2abc30285a90ab6201c095857a81db026400f897b002a001c414802101da2a2c552855b0c0a275c4ed40ed803e21b444d8007105235d45138807129e03fc1bc813301da2a8a099c6050b522792076c0ff003e226c4368a27113e10543f88021134a0a4c07682050512131453140ff803e35d4003882900422a145448289017e073c74040bf90da289c4a7889b100e21aa04cc133002a400c00f8015026600846808e410792390c09a8ab712ca1cc44d885a91bf632e444f90651982055446b88db11be180453488ff11ee02649fa814f01fe110405f821722fe22fa09ac5a91bf60cdc6ba889f113621b483289ad082a201c4f188d711be23dc1028a67033602648b19153147904ce00a8cb9002a007c010889f113610543f88129038e260412d81f30f2a47bc62b4129865e00d443281f31301041610986e681330dc4663404f866e10041cc4015803e008402786570cba197c5528a851542156c04c8aa31e161cc45a4832124863f841038c71047a07ac20a8ca10706081400a4099809e195c00f8021154a195404c8c8b113a29d420a8205038d026632b865f0caa1fc444c89e315422a14076828901320e5441387bd149d03b6550873f149e02b612991a081330e842ad86b1134a098c0a38a750f9604d430881b11471013e0768d010132196c32c8655003e00840828601025216a40568aaf246e2ab4532889d18e2105496b80891192236c19b8911129a233c07c91630e72454c0278a3b1b92309207cc70f248611e432380150b4902b6010801f000e20a404c80ed020a180432c865b0252340405680f9136229a40998ab681f3322c44e841b01122324488891d129a077c20d88db082a16a44d6932914ce0cdc0c082cb02d2330a056c6011a02196c32c8b571132442405688011012278c07c89b882671cc40a540ad956e1cc4056412995162a1c5448ec50666297c90587310762227420d8d0b011204cc4cd410581da02640038829003e00840828195043e322c44e812914ed087e04c86590cb603b4010801f020a001c41481951a02227420a84190836081404488c914f229ec488891d129a077e905864713361bfc81a41958cb6196432a8b57246e2264197886503be2adc406873111be07dc378819516de25e20fbd081021608f48ec85a4832b16a40ca41df9a02200440489e311be03e41cb8395147a4ddc085833908a2169207cc91f0b5203e48b1873f235a40742cc41959192254c51f8d33192e0332082ca8b15123f8420a8419040a29c2076c0990caa007c0108195006a2a1c532865501da28ec08287bd23c1065632a801f0042065401a8c8b038f062c5828f0f01fa21ba0cdcc7d0919065638680990cb6196432a80071052007c0108899006a18040ca819b037e29a416f80ed20fe28fc09a8a7a833716a444c87f10cb6196432a880913c626e458286b11052000478780f902221cb46f2874500fd06560c58a7125e21ef49d2418f939602244cd8917124e244481a86ff0c8d05a603687a910be03d405bc45d016d03e64a78c7d028e152407c41478f52438c3734099803e2a94550809915461cc40a1cfe1083a106c4f8852516d1026600f8021150a261c3008a63013229d414982551915026632a818a806b4c1c197859510c9001e01a889b000e00d400f83a30132195432b8c8b07f604f40a1863d0bfd050e8b68099003e0e046a3413d8c7616fa045c41d0836154201ac035003e0e0404c80070536022c04c80070696007c3fb81ff0d961fc4010832d0746227c20a841907f60cdc09e86050ab6048e6228122827b4fe41b7840504f5048e582828c8117))) (q (q (ReplayFast.packedGroup 6 0x20e531808308323d742ee8cb881072a1430083a114c611bc2ad897b134a20a453a807b10da227c4268aa3200e159442b8299042e130c2bb8a2280f72a141d08a6308de156c80f897b134a195432e818b154631c43a988df054a1f2a039c04100e6007c1d1827500820084039832d0ab6007c1d18605065e10048484073803e0084039839500f608dc95e8a4a80f70104009876d000e20a400f802100f6020c042cc79009f181432b855b1712013a041c01f00e60e541cb8a4f235a28e203dc7c7013d01ce197801f004201cc2da8237073a042c58284ef10c901ce020800700261f1c3b68829003e00844bd809f0ab601ec0038013010601cc957801281070084020801f000e004c3e3809f168a156c4bd8aa10742020c53a8293113e322c90f8bc3016215e422e884d15461abc63880848163180c30885dd112a0f6421883bb0a521742041c0410ab60cbc00380130f8e10045a386030af6032c1b190f1073631d40418080813f0d045428657171a31e420a8a71168e180c653882d146901ee32b860513b631e4071404f81c6276a020c0070026013c08a80410d8a1f1c07586c909c220543cb934304062e4c41e8b5080e71d641e0404f8026001c027809f009e007c1d18007002601041fd841900e60a6c76b8ef1051901ce00380130f8e0f9c03d838501620cbc0398dad1e3221946f5863d0da201dc8998c5c80f7013c003801300820fec20c801f00f6227a058c04f000e004c04fc041121101ee1f3832f00820fec20c83a30f8e19540398dad1e3221946f5863d0da2043c03b859f0b4a309c89987d5051a073c25085e280e7195409e404f800e004c020801f0042013c20c829325ae106c20e8701133229c4039860114ba039453c801583021abc3988cc127ea005446d844101ea085c8bf4073808210645388701083201041f38a79083a106c20a807b1bf61abc398832f068201043e38cc111361fc4364809f1e3201cc03a84d90ada466c8ac86d305ea06d204fc6030c7a18ec4b880f880f70cbc20a8899241608f46f5886501ee0e0a027c007002601043b68829003e01ec027809f01621804063867519721a649e180351786097c4d088d9122e247c0f7859914ca19e45b780f8818f29dc52e899916de2bec39893f51786419463884408163027c03d804f000e004c058839701da0e141978013018e1c3400387c7113e195464587f10d92033c31e863b111601dc1b0822b16724db2076c04114ee28cc398813481630cbc1a0870d0b5201043e380ed1972322c34c803527862f0c32a87f111be033c36488fb0c0618f431d8077055603e44d48deb10ca043c05886ad0b4a309c0a6845908f20ca41df81e90e261cb48a0916281f3236447585a90d7a1cc4357894b0f964fbc64b920081db03b453b40f78da2043a076c5a916de1cc44cc889d1786419463887f111b2237c46d86c9026a25e447a8deb146602c40e78c97020210cc08f817b0f95027e03d80070026010400f809f0c0203945338a7907b6123c65c40e58f8e204436489ae813f013c003801300821f1c41483e714f2027c1ca839714a628f40bb8b810c761f1c067409f8eda32e46458bc30d3219540df80cf05be18ec6f58435039e28f40bb87d4809f01ec00380130082007c0108aa114ea013c2da82370cea04cc45e404f803e001c009804114ea013c55187c7113e322c04f860104aa298a04fcc8b0fe21b24075889f0caa031c067863d0c76222c03b809f070a0e541b0822b149d027e31d863d00ee222c6388731113e1abc5b7809f10c22b7c09a81a5034206a451c83bf086a047c1438303225215ba04fc32b0652027a067c13d1e31027e42f89a50c06239c09f839d147101ee003801300821f1c00f8021150a2a1c538804f15121cc44ce876d113e195432c865b18e2022446f891d03de04f452f8f19026a180c51a83971906325c50b404fa15e0f9c33a40418f8e0474020863b0261010665b833722da0f441ea8425053a006403b84df0c7a156201ac1cd07be10ca00ac6af0e622e8c9fa88611376237a009c01f0042005400983a306da010411981ff1aee00d2020c01306da007c1d1803508d2004c00f83a300420cb401a86050ab6001c00a87d7045a341a01ac013003e0e8c00a804f07f6106401a829b1dae0a348d68674806b0fec20c842f06d9004e00a801f0042004c02085a70b6a00d411b810b00f603dc2d48a4f1e162a8c39c889b0caa4fdc5b440418082004c00380150fae007c0108055013e18142ad85790766081a04fc01f008229d40098015040e17546454055950a31e453840418762004c02a809f019e010455b80e38c0a195c2b2897b11f602662ad80ec8083181432b889b10da201c4bd88df008223ec04c40cf813e01540098015003e2a947858aa30d6e007c4d2855b066e3f844bd900718e2105446d88df019e298c5a4846f059603d442b84c70eee0acc3bf40cf803e156c1d880070fae0d041478b4716ee293c3018a3916921ce42bd80cf1f5a239204fc01300aa156c00380150fae1d0c3618d0708ae15e430182e880ab004c00f8021150a038c0098657066e001c00a87d70e861b0c6838b8d113610543f8910f052900d654585a91549004e00f8035009e29ec969889f0026195404f8674809f015400a4035802a001c00f80350d5a1adc072804f1a3a) (ReplayFast.packedGroup 6 0x4e094801305360e1c09741298252004c196812b00060a6c19a8537069e15cc61e412b80260bbc0f8812902560a6c09e8003066a14dc43f413d83fe1ccc1d280970dc20bdc001832d066a4324146412b853604ac00181ff027a0cb42b88335166e0d14441413d80060c94193832d0aea0cd43dd86e30fa20fe41aa412b85360cb4095800310be0cb419a81230afd04ae00183350ae60d1c440412985de004c0ff832d053607c4094812b04da156c2dc8663142204ce1c4828c825707fc0958733025f0e941c4812e8257000c1a18327064a1abc19683350dd204ac3e887bb096104ae0018cdf066904a6095801305de07c41968129000607fc39983a5065a0a6c19a8537069e0364097c1d5051904ae001801303e20a6c19a90230006004c14d8327064a217c17781ff03e20cb40948733074a0cd466f87d103aa44d4146412983fe07c4094800305360cd48118003066a1abc499829b02560e7c136855f0aba23349fa88be82570fe471d4129800607c40ff86af066a0a6c42f811a8247180c30786631da2027a08dd3f510c2408c66f829080db05b46d083f915e6198c440811d00d9004e0098a8705de2a2452f80030e622a44339899d14022a2c0048a710b72046c1de80e51ad24dea08dc00315224a044ce9023216e3684076411187f2366c44041018bfa01360ad8af30239004e0268013020216b451d80030b722ad4085848701c904060018ab5135220a4080811300760c4a080c003156a337c4d4882914760364874809f0c06161443e83ad0b020aac3b6887a813f198c2dc85570d464e442fe401385de004c089809f22c61cc4293409f85de0134009809f07160bbc5b8902301d603dc089852714a5027e0018abd0d5e1cc41c593f5013e21842ad8312813f1abc66085d3013e042c4bd80e481634fd4080409f8096097c08d8b5e8097000c35789bd14b64b441324013809a0bbc2dc801301621cb48b18731147a16b406c800921d229e41de80e51b6e346c240848501fa043c00c809f03f60c54025812e816306345b89023016216b451e80f78d5e330485b89d08027000c4148a45000616b455e83910d5e1cc42dc8cc100261db407b80030b5a0e4439893f50d5e03644de886127de15f4193845d01ea22ec4b5890d1282406c5f8924b00e2422465182bf0f7d004e0018abd0e62068c561847900260ef2058d02319be4fd4080885b10ba1abc0519093016228f2080d02319be24cc3e987ca809b0bbc02640ed8ea61f2a026c0030b72299c1668c8914ca2654537804d02160394307887d0f7633044bd8d03143901362dc80ed009a03de2ad83bd01ca12041b9404d800628c42dc855714ce0b346448a6514de013412f84ab031a16b44308cc1250242dc40180f708ae12f4259804b08f22fc4a0d8ca1255a069c44f40f78dd2456c15e81da81db000c5328a6714de0b3494090b71912265413c9109075a1f8443f889d11361c3c31182bb138d01360018a310b5a322453782cd10c2299c6608a65216e16e44ca804d148e200c51287cb143a24fc0cc8aef029203b4a0680f7120a48ec3e840f7a2b615e43cd860f0d920dcc07240ed80060b346448a6f14ce3304532827922121b9480d870e81d71cfc10a93f52046337c85c91750f961f4449a40e58cc6167a070c00315220fc496740cf8bf2138424b40b18f96036400b897d0afa0b8405840c780062d3c55a40b190c2200c19283270fa102ae982812a813f0e4472740998baa3462041c2fb03ea420203dc98100a901ce5278a55190e3204633909d0cae2832036c6030bf9015e3ce8d0b05a1015639185fd02c20062027c7550d961a42026d2b50d39010639d8a691e4231540558833056a113a010c6631595007e6438c810caa0512009c46f168a04aa003c76f074e0d42001c021003e001c00987c7008201cc00183a3065a0a6c32b855b0c0a3114146884d235a07fc33a83a507f60e1c026804f03e10136399821518e2156c4bd90070a5e1592001c0730082001c00987c7003e00840018237109a19d43808337009a013e362875903f2013a026c5b5021608dc974916316e225ec02a8657171a16a468c886d082a297c5438a4b1512202c46d8383119e08f4026920c80ab2a145318aa1149e0d4c5514003804201cc00f8041000e004c3e3876d105221e400186c500da195c5c6889b082a1fc403d8057010a015202bc33700ae0e4a03dc6c5276d01b600988790042007c00387c7008201cc00186c5150a156c3d380130d8a01cc00387c7003e180c7ab806d1136227c3f8829320da1e4c8b6850305e101b6301801f00e6298c0208013000e17740278a7505263d72027cf570d8a4edc8b640038c0201ec32b889b10da2e343b6882912f631e40278a5f150e000c4d18ca70d022cec0df81cd085623ec47686af00da217c915834e80db17a45b68860800720a43b68c79009e2a1c52f899d0cae182c303808310be17842ef806d036e215c00191f11675020e303860b18f220a43b6804f14e22a1c52f899d12f6195c44d886d171a020c5448af9200e159443088ed10ae0c9c26183ed05320c248554083866e10543b688290e1a42bc03581bf14960f1c28b8bd90e7e0064216811109da09aa03dc9a5150a298c550897b0ab6407c23780831dbe15ec2bc87d101c211740368c4f117e3ea447e807b0131)) (q (ReplayFast.packedGroup 6 0x1a2c415818281f7000c02b8007155634643f8810881d71ed4694405780d6016400385c500ae1d5407d80eb02372b9c086c539155d03ee00180570eaa001c2e2806b0a722b0c075c6cb013b506424492f880af01ac02c917b00ae36848588ae70d261a2492a819f0c2648e46b0405780062ad4035805914b63f8c02b406b80d6001c02c80eb013a013c0018ac707e2494443f40f78c9a4a0a04ec09d004103ae035809d01d6001a077c00315024b5419183db191632e483f8f0d05be14a448f90e5062101ae001809d00b203bc563933307e22b94440879b04f2180c035807a81df036c00340eb8e9e32643c5848916a609c4128898081b7472c64c40c180062ad443f83f710fa187c30e89a911de0b1c39781531ac102fe6d390b9149d02be07086c0813b000c04e80bf156a02bc55086090cae329c0a840af815e2ac205fc0bf013a016400480c1015e42bc10040c1a04636844da8a7d07e22b944f5897b24b61e6c3dc8415083601ac42b88df04a60cdc28b8e47070502be0578006817f02740038003158e2c14057884d0f162de43b18aab1586195405f40af8e9e17142ab84830ebe0304285409d8006027455a80af108d02ce02e821106122f7c1aa8437064e07448a280de815f000c55880db1569027602c809d15ca02ba058c97b01d502be001809d158e1f944269206813b016404e8279015e21342e740af8f721eec0048da1015e235442b87cb1246240c47c83f113d630f44bd84150836182446f85170cba226c29180b114921c7419b81d102260bfa058c21519460d34268885f0bdd02760018059000e159c4de8ac70db2296c9688227076225ec059809d01de03440e680e10cae02c2059c05f09fa13fc27986e920ea216c35a86b3216a17b447e80b3117d02760018a5b0db21e6c15587a916ce027411d8ac3082a08f423a86cb102206bc82f845281a3000c4bd89bd01a203bc1f78e0919460d3437480b502e205d442f832502f210cc2f4843d0836197457e40ef800625ec4de89f90f9603ae4f19231144d034600189bd01a203860be817f06a9034616c862a81832d4c0868818816321b423640598006299453780590f5e33bc301887f02fe02c49a2801f161e29a2058c0030e7626545378613093648e44bd88570025028e67787af10fe05fc8bd8f510c26028c3e5923912f62362051c73b0616381441c4059800629944ca8a6f14d6016439f8a47215e094c8af8a691e4e09e41778a63093619ec1d68c6d1b4e29740bf83d90f96028c143878e81471de483289e280b3000c5358a65132a29bc24d805904be42bc5348f2704f20eb46178c6d195605fc3e58219128e003c0f281e310c213242ef877c80b329ac532870d000e159c051867514c6445c05880c1000629bc6d38995093621f430f88cd127621fc1ec8603066e291c3a68d5f041a01643658811221e0ddc6d7805480b3000c537849b1b4e265443e861f0f96215c8328a69109623bc4dc89e308360162060c00301f629ba058c00314c6419453782d50cae34645c689c5110221b40df842b1e59028e1778a6a8027237c3458b851fd5001e001800703e20cd4009804186960056573829a800f000c00980411b06000c009804102ca00540038ab5243a2a845328ab1155a16a40f08cdf20d6000c5588ab510fa26a442b813712822e245b2909d1ac20b9c0f340078026010400a80a30c02000c0588165000e16a485040a380260054058860100062aac2d48ac7137a072a020c0030082004c00a80a314ca000c55a921d15423a8c9048003156a2c3c1d640a3802a180400180c10026005405880a3000e1cec4f440a38b6a16a43de80a28183000c0098015016203041c783910f7a2912060c0030026005455585a9158e26f40e580b1800629bc53192c914d50056001801500832a445438a5f00262b9c54640158006004c00a89a9156a29945589255071601040b28aad1102188431189eb249e31c4424804b835a215c6608b851316243435d9031048901060018ab50012031c5878a76802b004c33980150006059488a838b16e20104573902301ee2ae2020c00302ca44541c58b7127ea3a545638abd1136482c44e86af18e2330420e89f1008a034412f804a802b005402084870041010600a800300260e2c37a8ac70082015e11a8ac28083323402b4015800629bc0098a6b0f5e1cf4631856b14ba2c3c0208a6a8027000c00a801307460cd414d80aba1be0cb2003d023000e02bc058400790ba001a00ac0130c02000c00a8a9100262a145438a5f133a03848118da71b46215c832801b083621344f788df17a62a2200ac003002603bc00a8ab5243a30f200ac01301de005400185a9134a2aac07580c0802b004c07780ab002a408c08d92e1000e02c439890df1545005600189bd157a2aac6389065002902ae00980ef01562b9406dc84d04f102ae001801301de26f455580ab01b6097c3de8997148902ae0018aab137a213458280ab148a1cfc4cb411b8006337c811885d10be0c94193811b0fa21cc49728578814726940758a4e800f216c35a86b30146001a06dc00325c22aac36c8a5b25a24fd41ad834d1d1233148a7917501b61acc70f89e700520adc3b740ab8006217c42e80af02362aac0558ac281df000c537899514c6299447986190b522e2413c87bb1102268c1fa8a1d01dd) (ReplayFast.packedGroup 6 0x1fba0bcc0031ff505de00186f482eb000c88a417180061faa0b6c0031b0505a600190a082bf000c2ce4159800649a20aac0032469054e001918882a3000c973414f8006491a0a6c00324cd052e00184ce827f000c222413d80064caa09bc00324a104be00192e48257000c96a41298006495a093c0030db104760018dca8237000c4de411780060eaa086c00315850426001833a8203000c19a40fb800629ba07ac003148903860018a9081bf000c56340c780062af2060c0031555026e001865280db000c208405d80061fb202ac0031569013e0018a5a808b000c540401780060a6c19a800907f5002e001800b156a29940278aad002e2ac40048a77216205944d480070ace493c002889b155e195402e8aa10d1248e457286030f6a01cc02286c100aa17f42708bcd01c2058c34982090da6092202ec00316ca2ad444d81ab216226a45d18da303ae358446682e71696079a022c62d0bf1005e0058a65018e000c003800b002e299455a800900d629da019c89b10fa176c3bb40178006002c55a8a651542005c3048c3c802f000c0058ab524aa013c5328aa100062ad444080170c0617240368a76802f000c55a9237155e09e444d865b0181002e0018033009e002c8509115002e2af455c80090f5e33bc7a88f4f10fe180c1ec801f156e01ec04d8842802f000c027800b02ca00cc5b891152142001c3578cc10152419446c88db121e005c92f8ac711363abc31484030caa01141f78e6b00e2392c79c4017a046368c50e400b8066013c0058a6700062af41f889ad1546369c440820b0c3e172400d8a5314f2408c83284150836091c19b9153198647c451e400b8066013c003873116e2000c39886af001629bc5318f1120ca37cc36d400b800620a407d8aab00161cc405486af1982419446c891f11be24a446d805d00be0fbc0e6871d042a32cc745834d0f7e03d421d8b6880171cc405486af1982419446f88ed0ace002c1f6821722c2130c81683271f4a1e22005c73101521abc660906511be23b42b388571956325c080800b01be005a080c003148a1cc405486af1982237c47688db0ace040442f922b06b6397c5ad410190ae218419380f5114e116c61184f308f2111a07dc82901f60fe444080af042a038207dc7310d5e3c4436d841d003503de31a87c9026103764c080bf89be0c6a036c07b009a32da02bc003157a330446d890f1192253456192671aee191c6284033800619cc02780070ace00cc12f805700da059488a8b71017e02bc35790230f5e33bc3838bbf10fe32ac107817f089a17ca036c0570066013c036873116e220a412f80ae81a313e402685fd004e195433284e1113e006419f8768815f1cc405490b70d5e3c440578aef083a38641408598815f1cc43578cc101521b6c04483f512463d1c440406d80ae013c53383f118da2adc0048a7900d6001a02cc05907d6440202cc0690e621abc66090b7143a252484540578006013c55e86af0e6229bc4de803304be19cc00380a91982015c02c8ac71d2a2d945f7889b0356147c0224059800629bc41480590c5a198c08080ee80b3000c3b686af0e6233040548a6f12f6022448e806b01f5015e00192670346226c23c865516f6166a019c03300b2013c811916316e2015c33980070ace01b405f9017015242dc52b8215187a01cc05740bf95ce2ae2036c04f2046458c5b88009000e02fc0688a4900da0fc478686da81a316c410a8268817f294c1058c3c80b3000c02b804f000e445402c806b14b901ce3a9910d0f9501ae00185b1066e36dc72e940d003232dc21182a3079e04646f48b09030e039427185f680b300cc0278c8922c6299c6609281148e28944ca80570eda0ec49a2937308323c3470c8a0880af00cc0278673000e159c02b82791a02458c84489911402295202bc279009e299c5348a472212482c44d81dd048208fc8ad89c910fe2cb444e83b5125500ce001804f157a1abc9688a5b14de26f48b18673000e159c3f28e8b0152330402c8057158e3a5480a8b6517de226c21d81ab0066011202bc0030eda2af452d92d11d1613f43578cc101521e6c53786730ace20a402b8a8100d625ec3168663023a17f2035c8c912de1efc1f683090f12130c059811704e5015e00189bd00ae3a344fc405980062af474584fd0d5e330405492671586226c44e86ff0f3a06ac06889f080af0f94754404f800e0164035812900ae0424027811a80af04a402b806b105201640038127216204bc03980bf154229dc6d1909d1542037419f918510da227c9d0841502c60f441ec888110fe18743cd8d61033203da05fc073025e016403581290b5642c4414812700ae1ebc05f8e1110fe0fe4466893b017e001c2b380dd1abe04ac8614073800604bc02c806b025216ac8588829000e159c92892c7075a35446d1861d119a24ec0868073042a357a097c129000e015c03580590ce618b40978829024e2b9c53b84f918d603da097c0030b5642c441480070ace494492d83ad1aa20fe42f9846309f620c44258ec68253001c02b806b02520424027800300d620a493b80570252001c06e812b8b66471a094c003156a20a4561844520b632046438dc705c6148423b81ab17ed042602b802081f7000c54092d503dd015e035805900ae03ec6d090b115ce03ac4d48aa110ae182432b8d191afa)))) (q (q (q (ReplayFast.packedGroup 6 0x5c03c8159018d01e630080790012038c53a41c38cc616142df861a836b195403e402980520c2c42b419d8842422a0c5d2f3116106267b38c2109121d1c64984550b4905f68588da3213a237c7dd885682cf45ec0758ae0829f1fc496284f70d8a2c1c08e829d0b0904ce858906b19be215a08ec4f90bae0062083c5b10949023e2d984a480c329dc9098a74802f005c030870d020e0a6c11c838707121fc440c83a5011e0a348e884250b75041e00b8061020e059c70b4061802e04cc0a7829b00c204720a7c133002e012620b838b009104ce00b814f053604cc0a7829b137e005a0a7c601002d05167dc86990db5008e3048a8480071d642d9847b08e63e6c0c984bd0aa6000a00dc4811b69005e00b801b004619ac5654139884a2f5a011c8c30029005e00a801700460a6c092d2af023b073408040d38d6e21f43bb85db1ae9010627e83f315d5008e00d8593002e0ec4011801b002a190c020899501f6299c52f80b38c1e156c440887d07e60fd4638900712f601cc46f84fd09e623ec96d4041803616e400a86430eb2155c00b8023008202cc06983af00a612ec2428481023a0062091c739145d04762568c5c81a7034c12f86430dae047407080f5021a156c2d680d90d6e32f4430860d064a0c9c2be8c71200e25ec3d28ca108761c5a08ec4870c86034c545899d023a0b5c478411d8b721d642ab801917f21d74242877b0312119c41d84e90a7d034e2dc87590aae1b143e28125281a46743c88853003214cc13b84ba8083006c00a864300460104059c0c7090e2a22020c015003616e400b8041066e042c2e1801908460e0c50882fd0caa13dc0be4041802a006c01181d50226190c3398487133a292c1f888810c2631c44bd80b300e5005e00b804101f604741ed832301a6006c00a864301c21a3c6e880f4823b008c091801a81a7005c00d80150c86008c08e811b01f6031c02280e102560f6c21984310ab60c8c1a780d31c46398435d88bb139d047608e8603268d04963ac819c81330264631411d803600543218023023a03eca1e8a5e823b006c2dc8023002a190c08e80090eb2155c063812b07b641fc219830303861a8c32a8d75021a1f14a06829e82470054321811d808a50f453841158caa366203ec87d0eee180c0a240238036005403e802281df3c344f8407d8b72135a011c0170046006c020807c81332d9c7f08aea80fb198c07d80e1008a0c8c1ed868f1d7203d2020c0230082297c52e801b02462eaa020c0230036045409193468047006c32180148037005400d80ef07460264077801b002a010403e802307f503be0778a630182047402084871509047607780c114c6006c00a80410012008c53a40ef8036005404c801b008203bc00a811d0cea008c022411d8036010400a80e300471d0c361811d118619bc01140ef8036010409c80fb1052097c07780150d86049209cc0150d86038c092ca211302062a071d34700f2186408a40b7965234a43e5402382c20c7c01182f8808300544b4801b808206d400d86750082005436b8829024a02dc5518a630182269453a8a4f07e21ce444086230c1e2b94638898f023a2a9205bc829002a1b5c020801b024a19d42d481390236053c063804f1746038c63890650e720474086814d0d6e3f846ba8fad082a195405b411d809a32dc06e811c827316a409c4125824a2a1200dc041003606d6080829b01560e8a00dc25f008220a408481db036a2a8c5318a85018226941f88c3d10fe1884311801b18e23c340ee8f0b154a390c35b8fb31652286c4e3890b0a421c5c3bf81e9048907760608a8514c630f43078015009a0dd408e41b59052005402081db0762097c36b8237024a04e408d80fb018e2e8c0718c7120ca237c04488c911ae249c488894511ee06d4086814d0d6e3f846ba8647082a1c5c19b901b22a64e2c2bc837101e906d61d880e30212005402683750762038c08ec337196e01ec00c811d084a0f4209cc0150dae20a430c88f3174a2e2444089a3057e437c5338d0318e2286c46c8aeb11d613f409c85790b02073c900412594be03844ce8a89036a2b946d18ba307e2049463890650c3a236457588eb07520af40e790ac83b7076c53180c1134a0a4c4f541db84be01e408a935501dd0456070800914e101ae1d187370cea0fec19b81d1022a172a020c06b008200520e8c3371a362c34363869701aa1bda020c4730eb216cc23d906f0082376c81086c701a9072e31c807680d70424035801480f3298c07d8a5d268a17249a3406b8eb611cc2d98f9b00f21f9c1308f3300ee0b2413b92fc808316dc20f8ddb0ad10056020800b02020d2c00a81f08083002c080829b00120fec020800715ca01ac04b4041801607c40e580410201072e00583a303960a6c080884d0399072e0058101053607c400381ff002e072c0e6c09715c9072e14d8101073e072c32a865701ee01342fe831b0c72138426f8077067e145481c41cba0ca2e8c4b288df2046369c6d188568007000c2ec41c780061a9a0dfc0031e2906f60018f4e80cf000c03341b780061d8a0aec00302b906d60018c028363000c5bd41a38006068a0d7c00320b5069e0019148834b000c9a741a180063a520cfc0031e71066e001923c8333000c5bc419580064b7a0c6c0030ff1060e001920682fb000c916417b8006) (ReplayFast.packedGroup 6 0x35dc04240a18d8a01a204cc007045e43fa043c26f14ad01e6003906f092611ea032c065002901a668e800680cb001c2398f9b08f601e463b8bbc80b32d945d5801718c63f8401acb6709fe2baa00bc4191c31005600a8055018e1cc4357801701c2011408d80352786330409581591916053402c915b08ba017c2ad819d0141017e1898087013e18cc5794059801601540638731191605347f08b650d5e33049e180e102362d9c055855b033a1d4c90f886111be23ac4b3832b11761efc22e805f074232ac87a4015802e00545568a7713524b5c5438b65175638643108098802b005c00a89ad14f24ca454483e11756386431080691972322c7868c9f0861005601a86730d5e1cc485b8b712502330400a805900ca09e406c86fd07c203ba06cc0590ce642dc03280ab8f36021e2dc8db7077a0394a06848509024c04087401580161abc3988cc125023c445b890b7006a19cc00b8a71002a01cc0d68d030626227c56f88cd11aa041451981c503522d2c43085ad023e052405a88dc80cb1cc43578f1110fa21fc8ad83eb0be611743e5856b038100d6005801700ca046c063804500aa030407093c30d322e8c46f812b006a2dbc4bc80f880cb005c043916316e2019404180070d5e0ee43dc87bb25023304055814500b20a4c09a83e10b6a06e2055c3b914ea04f438089ef1455021e00b825f00ca020c39883b901061ebc0328b71015d020e90e929480cb2a8c5b087de802f005c0329163010601540278045010e001c2d880c70d5e046c96e80a91982067446d80ab1972322c32a87f1029a166c2cf8af308f21c4c11f856110c20cac3ba8439021e1b4c75d80308157031c0d0892117e5020e00b808700ca458c5b8808322c62dc453c8a4914ee42dc9408a2500e5019600b8065018e001c02a87310d5e330402293c30b624b74047825f264a0f64095806d1e1a2d9421882ab1781023e003822b044244ec203408387c22eac6318419086210cc30a861316ce020a043c5b10c5a16343318db724ba17f2041c857139d01e631a900a802f005c08d80c7008a015406086af0e623304054869911be01e403580f51906285c6558c9680f3011434c825f0096015a00bc06522c601ac00b8b7114f229d453b8a33015242dc24d8ba320ca073c2d789ef11b20872035c007010605ba032c25f002e0052025c00707360cbc6f488651eda3f2c37d810f06ca03240c3806c802f001c1f085b31102180c2c68d4d18c611947e58278802b06f453c899914ee20a4057400b8682001e00b800700160a6c2a58015002e002c025840d1a4a001a025c029000d002e00380170b0e002a024d23902cd00a636193e08017001c0c4800a800f001c00b834b03fe1fdc0a5829b191604941fd4009a55e19f2003c029002e019400386d70012031c0d080e11136005c06f8b6502560cdc32a84150e6a19cc02480f5021616f41c1897f0b45012607d801701be071c5b2841b03561cd42d680d90092012c00e830d07da1f3c15e8354809716b40d58409054e20c421484fd04850126868846f10ba1a7a00ec1ab0236018c42b89c712de237c67487c1164d0026014804900ca002400b89950d52299c5358f2314be21245b2841b20d6340c025400980ca00a400e8009216201ac4d68a8914a627ac1f88f0d20d604cc1878741035a1a2c58f406ba16219cc3fb873516ca0fc461e8ae5098213fc03581ad1a062e14660903100f1002612f801d00ca001c36b8029001242c404389ad151229e41f8906b1a0614740f688cd147a0c94483821b2191021e858825f0ce61cd45b283f1187a2b9426084ff00d606b46818cc100f31d94815401d802e0fc40328a8d136a2ae400386d7005219cc00489eb1a06121c61e8ae514fa31c478684150626188419b8a41029e432400e889b057a242c48a88d9010e2baa032c029002e01940e380c701be06840058b650e6a226c09586550b624abc2cd84790329019600b806502ea29ac533800514d22d9420c92af14b901ae1f88f0d24721fdc39a807300d61b041878bcc80d701cc360811110ba0c943148cc1194101961c5800b00d60754032406b80520e2c0058017020d00a600b80290746052c080829b00d602aa014c0290c02005c04785b50002038c03c80fb0182066406f81a101c2419491c9031116e06043c4893880f3097c30080170b6a01e419b8001199a1ce40898a6314d6297c78d813b174621240d68b6482270ebc2da86010002073457290b10fee2d945f187b5082a0dec11e86290e2a21740889239138d038e2da8601002e038c07d80c1018e066406f80e101ea419491c8ba3184a23648d740e38c02005c2da8001199a038c3548a6314d63c8c52f8a311936075c91c83d681c716d43008001039a2b9485887350f6a038c5428a3919e6274442e8cc081c72d945f181ab247205f2047c601001600a404780659f3611ec0c9806520420352047c6010016005c0474029a35a044c300801703aa038c08d80fb0182031c06f81a101c2013c39a8b65113616a40b5841b083a196446f88d9030200a2071c01701c63c8c4e040e383b6180400b8ae5039a42c43da80e3134a3a1c54290311136146c4e840e39382005c07141db949e437c52541d5802e39ac32a81bf0016005c7cd8603113622041f88f22839b005c55390df1519038e86f8f4880f3)) (q (ReplayFast.packedGroup 6 0x9740fe84ef0101029600a813d014a01aa01ec6d30499002e0058668800f00f400341e79666001a021c043000d0786175800683bf1bec00341dda706001a0edc4bf000d076617d800683af230400341d5918a001a0e9cfcb000d073656a8006838f46d400341c59d66001a0e0cecf000d06f635f8006837717c400341b9a3d6001a0b9c173000d06ce249800681cf039c00340918122001a0d6d2dd000d06a6a038006834f1d2c003419d8016086201bc037000d064e63f800683234a340034187a36e001a0c0d1bd000d05f6840800682eb4024003416fa01e001a0b5d033000d059e005892482b3002c46e4155801623920a9cd11000d03ce0798006829f0d64003414586ce001a0a1c369000d05061b18006827b0cc4003413b87fa001a09ac3ff000d04ce1188006826308a40034125845e001a078c221000d03661cd800681a30e740034065800e042419886c5009a4214032808113021e3418d40ab94961ce454440a78b0a0342011c0150046001c0ec93b703a5008e09580070046036402a80a7024e20a400a8125018e02ac09a40d9802a0364003801501e2008c4f080c082072a244bd81028047008c095c01501cb001c1ce833121023944085813901c901ce3078613133a292c5438a89144a31c403940d9800e05bc61f82cf07fe0362074ccc101d104a6525873f150d049609480068047029c011812482070fd436d4023800e0054081802302531d343ed81288047008c003839d002a37741d64103800e0e740818014824b029c0038015073a04943969163028204a603f842521d50496003839d002a03c41988093075a21a4634921c817f2dc45258a87150a2a248328c71144a369c05f86da81e3001c07885cd23f2163c31c863508ca01dc946822502c61eda08ec007066200dc0268585004e047426c8b54820f198c2fc40a7800e029c8d640ad800e088419e4093802a013465b8093015902fe4f78d4e81674874398812e815b001c00a804d19621054212889f0032195405f4093800e00541ec9009110221c43e486030261014605989b4808f2a243988a86804b001c502887e802b041c0038015008e01440498385045e0cbc4c28025078a1b147188b5d188d01460038015008e009402891bd236e109c7bb80ac8127001c3128015008e00940498051872e067a023c02500a2001c46280070f0204940128165037a106444f8655008d04961418006820b1cd48d84047800e009400a8385065e394420a889d02aa07dc9274025800e0cbc0128015070a01bc9b68e5105f6109c6a0810b173a011a012c015020a00949b6806d800e0bec4224025800e041400a8025072e029c07a4025800e01b4082832f002a0e143c081250eb600949c1822f19a6434c17286970252054c0c8824f204e01dc38f8499050904960038015020a1e040888125000e04143c0806d025600541cb8a331bc228d2095c007002a1e04088805f0b721bc49a583bc824b1cc4089c397147501b600a8105070a01b2088c3971479023e00385c50d2a4b74125822100620c5c13e406d800e0cbc2d88db725ba023c1b0806d062e09f4125824f0f3104160828107800e00549b682fb16ee35047684105820a00541cb91ad01e904160828015235a0e5c5198a391cde28d2082c007065e005402580a50de20e5c51e8ef914650296052800681f719941f140e38eb235ba030c54d1026214a022c4890cde0b7200ac00700c2011400a8987197102ce5b18d508047183c0114047800e2ddc8408259011a011c94b4061802a062405980e300c203ea041c007065e0e6c3aa8d5d236e0a8483e91b910fd018604180b3002a08d403040fb8516127207cc00707361642041c0e3016600540108c0101060ee43d7815081c7038c00a4093800e0cbc1cd87550fb2357494e91b704a616440d984270de606ec28081a701261982077c3e7000d03ae2448b051fa1038e003832f2396219204ec5c501390366003913b0f8601da037c00704a60e6c03740b381660bbc00a40b38166042400a874d0912213424e83b90d862b5c3cd84a70e1102ce06d801480c330040308609154e2e54550403581c2156c5a44025a3fe001a00bc03b1469005600b812b002a031c7f080a10219005e00b8025006a26b453c89df157100d600b8025002a1b5c01a841916ca26d40714035933229f439a8b6501d6212420d8072802f009400a801714f203643218de11511005e0128035002e02ca072c5c3011902ce0598007006a009400a85f101ca005e20c801718c62eac8038fe1033a4f0c5b384ff1bad039601289991f0629ec52480d30e721eb43d5880500e500d64148025002a1b5c3b680e5016610641f0801721da318c5d5899d006902ce0128999016629c2072ce5b0029016654485ad1479009600a802514f24ca41f089ad01422adc43f80171652227478689e2804b009433980150142016439c8007014216e40728697078a29249bb8c8a80b3005436b83c902864b4c53d89b100b101963ac82ec804b03640328015014203bc396873901f200945258e6f149d0096003822f2706334c46281530e1604a40c893210136009207cc007027a2924943888081df005405080d900ca1b5c1e486551da20ee42da800101c629ec5388c711a06263a071c41900b1036653c9329099a2a8a03cc72d00f102ae07080c10b52) (ReplayFast.packedGroup 6 0xe5c006801f0042003a00fc0df0236031c0d086af17de33040cd823d00b6105404581c901ae047c07e8382801f002c00880e1004603d400680df247200542d680550182419484e88d91192251458780df0236031c0df81a113863abc201938b12bd0036005800d109a031a006c00b0022038401180f500aa16b4007801500260e842ad897b0eda0e5c1d886af0152330404488c911be21844888945129a007c027814902ce156c00680b5017202ec265857b023e17bc30185b90aae045200fc25f002a04f406c8d87015a01c409c8bf91a7e503400c84790a9e169429f84dd021d004e053813b0025003e41480150eda002c00880e1004603d41cb85ad018206640429065009a003c063801f082a33740ba813509b23bd200fc89d181225ca007c00b0022038401180f5018216b40cc8bd920ca1db4042839700aa046c00a80a911b2232446f8945001e013c0a489bb12be387c3e587891391005e0f1892a802704f402680bd014d004600b800b0022037c009810d026e06946e3817d02f1004e00980178022002c02a80c701be00541d881a124722d944e18bef113610544e5823d00b6245c81a81af027a04641c1401181b6004400b800b029a226c68c8655036236440d140178016031c0088183021a015400a83b1029a226c90580a9034633047f081ab031d00460098017001620a402a8023018e1abc0548cc10ea6253c06581b70182195c0ae400b802200cc028803d005a0eb4005860f007d002e0058033005a0eb4008801e809304f40624045827a2b8c07d85fc803f0084301815f02a2007c90e403f950e028c5464033806600b413c80110016008c08b887d24b6180c30a860900a20fcc01f85b120b216240d69029038212a404e403f80922a9a01ec00b002a04f406c81870302361c09c84150032124401f4033805a005413c800b185600ca016c00b00272c3c00a4011802609e4008887f1aa20eb40bf802d0c26183c1f98a8b006f02c43e5402d80160084016801304f2002c00883ad02be48746f78457002a1d34022848901d62064394891b0a9a0232019c069186207043668163058500b6037800a802f005401b80d480272134005401181b6002e00882791a02002c079925b10fa05fc5b88f110dca32ac42b87cb128e4b149109219002e11dc20e841b165a004c55f400b801600446808279006621f443f86e70c2618541f9802d0f96005e06e80b1156d002e00882790016020443e8d01007a32ac00b801104f2008c0394017802e2dc413c887f07e621f4680815f017e03a40974081804616d4039cc2b013d002e00a80111a0209e41d8856710fa21fc0bf8b7107e600f437286e71956233446a893b00160834230800d02b210fa01ecd0104f22ab45579237036a35d2012c62d013d0046011876d00e6067c008803d02da16b4012403d80e6005c011936d16e2004401e80cb01ed00f6011819f0b4e16bc05781688023008c039819f002a005c09e809302da16b45b8936d01ee070c331810b02760a7443e803d0c06020403d81070022033a049c073002e008c00a936d022e2dc404d80f70c5a16c404940f78046067c0b481cf20ca0ea45ec818518e248e455c409b822e008c0cf80150b4e16bc0b4862d0127198c82c86a509f2449a039c09b0eda005c5b8809300e621f444082bf01ee00940818a8681ef005c039888110fa0afc5b883f501e2037402cc02300b103c60119000812700540268093038604ec14e81a88127026c04940dd92f61b6a06ac13d01ee01340ba81a918ea0782065c5b1015f06b401180439eda010a04dc017002a00bc011813d1eda04646f480d500c703240ab8042805f04f407b804d02ea2b8c0d4807b053a072a012c55b0c1e00541d888810af20fd41f9802f21d221f427e8063118e253447f90b5087a062a00bc02504be005c13c8d01013620a409580f324b621f457883f507e618840ce81e50ad6218204dc01704f2009412f8023002a04f406c81391b0e006443f83d916e20eb405786030c1e26042fc85fd09b64c840b180f10285005e011801716e2067c012816d0b5a005409e80d90272361c00c85170136183c2ad90ed10fa3e8440182bf09fa25ec3e589d50209026e06c8d87027a04e400c80ad001e01ec0ad81630c06122c43e850f0216026a057c023015e28d200bc0dd1052009412f8023002a04f406c811d16e2005c05790e921da032c1ec8140815f2a1c0578a88823b005406c8d87027a04e401188af0b69037600a804d001f04f406c8139196e037400c400b90fa21fc0bf85671e22002c37388cd033a24ec007846081e72ac45568005155d009607980d11a02047401980d9004900ce6808aaf246e00ca012c015027a009208ec015027a036409c8d871302476c00c40af872e02ba047d13b011d03ce13c80d1802a029609e80d9015a346c08c86d103be0df40e983c2806f0054011813d023a00dc07b804d02ea01dc1e880f30c72065a011c0a5002a008c06880df027a394420a8b65160a031a0bec4150301028e0518a4a82572a240028a8a820b2ac455c87bb1439021e0828086809325ec02440a582560292085c13d0f3604dc0e1829d027600f404040a5960a02940118015027a034472884151bba4862052c1d5014a008c00a813d02da05a430c88ad11020f6443e879b01a205f408581d9235a))) (q (q (ReplayFast.packedGroup 6 0x540764007800600040f881ff001a0e946388a250022001c00785b1035a00040ff804306da006400b865f1ae900661d68002802f000c00286150c26215c46f865d1ae900360038013001900564968002802716e406c8db71b0e22ba008c0030002001c00681ff03e21abc331801306da025c33b807c800f00041d180110cae001c033800d001e04f408c8de91eda024403140118006000400883a503e207fc6388a250746003400a800103fe0db44c1800100060db40ff83ad0006001430f861d10ae237c32c8d74802300041d1800d0022195c00380a500cd0056017806680230004001800d074604f406c81391b0e00644c091db065a019c30c83ac801f00340728001235a01ac0338ef1000d00360008003002207fc00783a5001a0fec1f08017065a43b40008014802f000400181f107f600945d58005000631c451286150c2603b2008c06d0019003e000800f0022005600683fb00be002a008c00300020cb46f083fa801f00041fd800b001a16c40d68af30002155c3b38031062e214c3f885ba801b000400183fb00160e8c033804b074a01ac7de828c8017000429a400780021a6a002c001073d000e0808001802a008c001872d0002002c00680df02ee1d04361804f02d604940a980050a2206442338175001e05c4003400d8002007c000800b000601bc093400b8016007c000400b8016000c2e7800d04f2005c09488f310fe0eb400883d90c06183c00080030e5a005400d86cf0092058403f401b8002000c396801509f2011403f86cd02c500460088002802f002c00185cf01b60002008caa10e7e293a006c00b0006173c42680008017002c006400f802a049400081a702a614440c8813d038e000c396822301cd0036000800d04f2020a006c0f90001002e01480018002000c00a800b018e1cd439c80df037a013a005c0010006002c00680870d72003c87683d903b9003e00680010006021c00a800f002218bc00b4011802a004400bc17503b9004600a80030e5a11c40e6876b01321b1c0b18507004d003e0008003001a021c092800b0d72008c00a813d0e4216d430c888111e60f643cd81450dde0262006c00b00021b5c0018829001a02ac007855b0c1e004400d857b110200ac1fa80168037000c055802300b216b4091401180061cb400a86c502e61f149db80e3210a1c1418c817500ee04c403081570032109466e400f80220002006c001037a0052005c001000b01e40014001803a002c001800f000a011c45981650046006c0008279075a3484301809e8003008c0008003002a1db4009860f00763e848768d21001a13f436f82bf15d5006e0078003000a011c059801b07590076002800301e21cc402c401b8006003c002804722c60594059810910fa1e6c001872d002a04f406c81391b0e50348228018801f000c02a8731018d002e001802302261cc40884005800a000c8b181650b66000c3968015027a036409c8193011e361c00c81090a9a476c29e884f00720172002c00301a2458a001c035000a031c01180f50006038400586d7002a0ec4638801b01be06840df819b001e04340ca818d0d6e4ce429289cb122e249c81a8eb50efe0074221800d18b1006e00280c70016000c0708c71002a0ec4007810d0d6e31445b48fe11982107446488db128a006c2ad8b4903d604b40aa401b8016004600780330029000e0058969000a031c0058011021a000c01b8737002a04f45d9813b026605140d985b11b6e008403a8e5d09ce490400d863e8007002c2578005018e004408686b70006037c005801501822d9420e841b00ae097c0e84037800a35dc0604017806e005c5454037816202dc594835e800b001401ac00b003f349400a40178c1e43b469080411f41001600b80350016003c90c9221258a00dc01e8005136a007a01ec41b1a06002c0078015157e26c48358c9b138e346c356870e806b005c005800f006a04ac5464035802e002c00792210caa16cc01a4037956e2ae46ca8429266d00d600584b50029007e7498d030d6e3f84660841d0069005e00f800b001e005a01ac8d911be2ca443e887f0c42189a00bc82900160054019800b0dae183c2ad90ed1a420dac15f8d03002e16b47d084fd006e2baa00bc023147a005c51f4033827a346c58686c70d2e058c06481bd03b6053c061402d8f8a1b1484281d7009a004c032807b13020c6c2828174802f200400b402180ea04cc0b7401f8022002c00a800315123b1491f889b0e1e195423c91651a35000e005801503760744321802300a6000c005401798e2263c06940118016003e9578014801b156c2d682c08017002c02a8015076200340868e93001e037c0bd81a5027e06bc6408c872672005a007c829001e0bbc005801101c2008c07a800d021a3a4c02a8c7d030616b408d80150762031c0d1814d18a233046ba8fe1139606ac48b801f01fe3eb44e390351376035c4cd8b230bb615ea00fc00b002200340c180c7198204347498d751fc206ac04489110346272c4938c51029a01c401a8646801f002c00880e1004603d4006810d1d26015463e8183072e16b408d80c103324194477814711b2237c4a7897901990036005801101c2008c07a85ad00aa046c00680df2472003c339801f12f6156c8bd83a111b20b041c6401f802a04f4005802301ea015400880e10b5a) (ReplayFast.packedGroup 3 0x322c1fd80130241000e000800703fe1fdc00580050006000433e92af0b7500260068007000600040ff87f707460cb42dd88f3000a0004001800900150036003800103fe1fdc0058737074a14ac1878833000a000400184730f3619f40f381c50371002e00280010295001e00280010695001600382ef0009001e0018001000e019c04b832d11e60e8a003c0db000b0004001800b000a0cb400680971a41001600080070016001468c86430745001e00080070009002e002800b005a00ca005c00107f6002c006c0a10009001e72d8676800b00040ff81f1002200341d28007065a001400186af0e66183c4998c71144a)) (q (ReplayFast.packedGroup 1 0x62400280090006000404a8007074a311c0c04007800a0024003800b000207c404a8d7880170024000836c801303bc001c001000e07fc3fb80090006) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472388 : (runProg 6 (evenMask 217) (s2472388,get4 s2472388 0) p2472388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  intro h32 h58 h59 h61 h63 h64 h91 h96 h100 h105 h107 h122 h125 h127 h188 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472388 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z2817 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z834 65),Z3982,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z294 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1001,Z4088,Z1001,Z1001⟩,(R u107 (R u100 Z1774 100) 107),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3469,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1158,(R u70 Z1935 70),Z2586⟩,⟨⟨(R Z656 u142 142),Z3897,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2143 u58 58) u170 170),Z2729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2854 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z4006,Z873,Z873⟩,(R u63 Z1550 63),Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4140,Z1043,Z1043⟩,(R u100 Z1833 100),Z2482⟩,⟨⟨(R Z551 u140 140),Z3546,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1216,(R u7 Z1973 7),Z2639⟩,⟨⟨(R u7 Z695 7),Z3921,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1409 91),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2893,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z4028,Z905,Z905⟩,(R u1 Z1650 1),Z2367⟩,⟨⟨(R u65 Z396 65),Z3322,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1860,Z2511⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,Z1269,Z2011,Z2665⟩,⟨⟨Z735,Z3940,Z735,Z735⟩,Z1456,(R u107 (R u100 Z2258 100) 107),Z2778⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z4054,Z952,Z952⟩,(R Z1715 u36 36),(R Z2404 u43 43)⟩,⟨⟨Z448,Z3384,Z448,Z448⟩,(R u7 Z1122 7),Z1895,Z2554⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,(R Z1317 u122 122),(R u57 Z2081 57),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),Z2283,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z2821 63),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3988,Z845,Z845⟩,Z1526,Z2332⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3199,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4117,Z1019,Z1019⟩,(R u107 (R u100 Z1780 100) 107),Z2462⟩,⟨⟨(R u107 Z507 107),Z3495,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u32 Z1174 32),(R u70 Z1944 70),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3901,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1387 32),(R (R Z2164 u105 105) u122 122),Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z4010,Z880,Z880⟩,(R u32 Z1589 32),Z2354⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3302,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4144,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1837 100),Z2486⟩,⟨⟨Z556,Z3557,Z556,Z556⟩,(R u57 Z1234 57),(R u7 Z1978 7),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3925,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,Z2235,Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z4034,Z925,Z925⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨(R Z417 u105 105),Z3328,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z4165,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1874 u5 5),(R u121 Z2523 121)⟩,⟨⟨Z599,Z3663,Z599,Z599⟩,Z1277,(R Z2034 u36 36),Z2677⟩,⟨⟨(R u32 Z751 32),Z3944,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1462,Z2262,Z2782⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3095,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z970,Z4058,Z970,Z970⟩,Z1724,(R u107 Z2413 107)⟩,⟨⟨Z454,Z3390,Z454,Z454⟩,(R u7 Z1129 7),(R Z1903 u69 69),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z630 u69 69),Z3811,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1321 u122 122),Z2121,(R u100 Z2693 100)⟩,⟨⟨(R u1 Z804 1),Z3968,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R (R Z2299 u61 61) u173 173),Z2802⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3998,Z856,Z856⟩,(R Z1531 u96 96),Z2336⟩,⟨⟨(R u71 Z308 71),(R (R Z3206 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4121,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u107 Z1789 107),Z2466⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3505,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,Z1186,(R u70 Z1950 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R (R Z2168 u105 105) u122 122),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2880 u64 64) u184 184),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z4016,Z889,Z889⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2358⟩,⟨⟨Z368,(R (R Z3313 u96 96) u127 127),Z368,Z368⟩,⟨(R u6 Z1065 6),Z4149,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1845 100),(R u57 Z2493 57)⟩,⟨⟨Z565,Z3602,Z565,Z565⟩,(R u121 Z1249 121),(R u71 Z1994 71),Z2649⟩,⟨⟨(R u71 Z720 71),Z3929,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R u107 Z2250 107),Z2765⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2907,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z931,Z4041,Z931,Z931⟩,(R u65 Z1682 65),Z2380⟩,⟨⟨Z428,Z3359,Z428,Z428⟩,(R u70 Z1102 70),Z1880,(R u121 Z2531 121)⟩,⟨⟨(R Z606 u5 5),Z3690,(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R Z1293 u58 58) u154 154),(R u100 Z2048 100),(R u100 Z2681 100)⟩,⟨⟨Z761,Z3948,Z761,Z761⟩,(R Z1477 u125 125),(R u100 Z2266 100),Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3100 u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u148 148),Z4079,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u100 Z1731 100),(R Z2432 u127 127)⟩,⟨⟨Z463,Z3417,Z463,Z463⟩,(R u71 Z1144 71),(R u6 Z1914 6),Z2570⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1356 91),Z2128,Z2703⟩,⟨⟨(R u1 Z811 1),Z3972,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1494 32),Z2304,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4002,Z866,Z866⟩,(R u63 (R u32 Z1538 32) 63),Z2341⟩,⟨⟨(R u71 Z312 71),(R u63 Z3231 63),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4135,Z1035,Z1035⟩,(R u100 Z1829 100),Z2471⟩,⟨⟨Z540,Z3521,Z540,Z540⟩,(R Z1210 u96 96),(R u7 Z1965 7),Z2623⟩,⟨⟨Z686,Z3911,Z686,Z686⟩,Z1395,(R u107 Z2214 107),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z88,(R (R Z2885 u64 64) u184 184),Z88,Z88⟩,⟨Z896,Z4024,Z896,Z896⟩,Z1640,Z2362⟩,⟨⟨(R u1 Z382 1),Z3318,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4154,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1849 100),(R u57 Z2502 57)⟩,⟨⟨Z575,Z3633,Z575,Z575⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z2002 71),Z2656⟩,⟨⟨(R u71 Z727 71),Z3933,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1451 u61 61) u157 157),(R u107 (R u100 Z2254 100) 107),Z2770⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2911,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z939 91),Z4045,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1698,(R u63 Z2390 63)⟩,⟨⟨Z437,Z3376,Z437,Z437⟩,(R u7 Z1113 7),Z1886,Z2547⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,Z1307,Z2061,(R u100 Z2685 100)⟩,⟨⟨(R Z786 u96 96),Z3958,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1481,Z2276,Z2791⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3158,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z994,Z4084,Z994,Z994⟩,Z1746,Z2439⟩,⟨⟨Z472,Z3441,Z472,Z472⟩,(R u71 Z1152 71),(R u6 Z1921 6),Z2577⟩,⟨⟨(R u6 Z648 6),Z3866,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1365 91),(R (R Z2138 u58 58) u170 170),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u65 Z826 65),Z3976,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,(R (R Z2323 u105 105) u125 125),Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3983,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2329⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4114,Z1002,Z1002⟩,(R u100 Z1775 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u91 Z503 91),Z3470,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1163,(R u70 Z1938 70),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3898,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u91 Z1374 91) u123 123),Z2156,Z2730⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2856 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z4007,Z875,Z875⟩,(R u91 Z1571 91),Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4141,Z1045,Z1045⟩,(R u100 Z1834 100),Z2483⟩,⟨⟨(R Z552 u140 140),Z3550,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1223 57),(R u7 Z1974 7),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3922,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1410 91),(R (R u107 Z2221 107) u123 123),Z2757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2895,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z4029,Z911,Z911⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1863,(R u121 Z2516 121)⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,Z1271,Z2019,Z2674⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,Z1457,(R u107 Z2259 107),Z2779⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2943 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4055,Z957,Z957⟩,(R Z1716 u36 36),(R u107 Z2409 107)⟩,⟨⟨Z450,Z3385,Z450,Z450⟩,(R u7 Z1124 7),(R Z1900 u69 69),Z2560⟩,⟨⟨Z625,Z3757,Z625,Z625⟩,(R Z1318 u122 122),(R u57 Z2083 57),(R u100 Z2690 100)⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2287,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2823 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3993,Z847,Z847⟩,(R Z1528 u96 96),Z2333⟩,⟨⟨(R u71 Z301 71),Z3200,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4118,Z1022,Z1022⟩,(R u107 Z1783 107),Z2463⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3498,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1176,(R u70 Z1946 70),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1388 32),(R Z2165 u105 105),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2862,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4011,Z882,Z882⟩,(R u32 Z1590 32),Z2355⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3304,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4145,Z1057,Z1057⟩,(R u100 Z1839 100),Z2487⟩,⟨⟨Z561,Z3559,Z561,Z561⟩,(R u57 Z1235 57),(R u71 Z1988 71),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3926,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,Z2236,Z2761⟩⟩,⟨⟨⟨Z141,Z2902,Z141,Z141⟩,⟨(R u91 Z926 91),Z4037,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z421,Z3351,Z421,Z421⟩,(R u70 Z1097 70),(R Z1875 u5 5),(R u121 Z2525 121)⟩,⟨⟨(R Z601 u5 5),Z3668,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1286,(R u100 Z2042 100),Z2678⟩,⟨⟨Z752,Z3945,Z752,Z752⟩,Z1468,(R u100 Z2263 100),Z2783⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3096,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u148 148),Z4059,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1725,(R u107 Z2415 107)⟩,⟨⟨Z457,Z3412,Z457,Z457⟩,(R u7 Z1130 7),Z1905,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z631 u69 69),Z3813,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1351 91),Z2122,Z2695⟩,⟨⟨(R u1 Z806 1),Z3969,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R (R Z2300 u61 61) u173 173),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3999,Z858,Z858⟩,(R Z1533 u96 96),Z2337⟩,⟨⟨(R u71 Z309 71),(R (R Z3207 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,Z4132,Z1031,Z1031⟩,(R u100 Z1826 100),Z2467⟩,⟨⟨Z527,Z3506,Z527,Z527⟩,Z1193,(R u70 Z1951 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z3906,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1392 32),(R Z2169 u122 122),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2881 u64 64) u184 184),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z4018,Z892,Z892⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2359⟩,⟨⟨(R u1 Z373 1),(R (R Z3314 u96 96) u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4150,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1846 100),(R u57 Z2496 57)⟩,⟨⟨Z567,Z3603,Z567,Z567⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2651⟩,⟨⟨(R u71 Z721 71),Z3930,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1429,(R u107 (R u100 Z2251 100) 107),Z2766⟩⟩,⟨⟨⟨Z188,Z2908,Z188,Z188⟩,⟨(R u91 Z933 91),Z4042,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1685 65),Z2381⟩,⟨⟨Z431,Z3372,Z431,Z431⟩,(R u70 Z1103 70),Z1881,(R u121 Z2532 121)⟩,⟨⟨Z609,Z3696,Z609,Z609⟩,(R (R Z1294 u58 58) u154 154),(R u100 Z2049 100),Z2682⟩,⟨⟨Z769,Z3951,Z769,Z769⟩,(R Z1478 u125 125),(R u100 Z2267 100),Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3101 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u148 148),Z4081,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u100 Z1733 100),Z2435⟩,⟨⟨Z466,Z3422,Z466,Z466⟩,(R u71 Z1146 71),(R u6 Z1915 6),Z2571⟩,⟨⟨(R u6 Z642 6),Z3824,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1359 91),Z2130,Z2704⟩,⟨⟨(R Z814 u145 145),Z3973,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1496 32),Z2306,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2844,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4003,Z868,Z868⟩,(R u63 (R u32 Z1543 32) 63),Z2342⟩,⟨⟨(R u71 Z313 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4136,Z1037,Z1037⟩,(R u100 Z1830 100),Z2473⟩,⟨⟨(R Z548 u140 140),Z3522,(R Z548 u140 140),(R Z548 u140 140)⟩,(R Z1213 u96 96),(R u7 Z1967 7),Z2624⟩,⟨⟨(R u7 Z688 7),Z3912,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1403 91),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2887,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z4025,Z897,Z897⟩,(R u1 Z1644 1),Z2363⟩,⟨⟨(R u1 Z385 1),Z3319,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1850 100),(R u57 Z2503 57)⟩,⟨⟨Z576,Z3635,Z576,Z576⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z2003 71),Z2658⟩,⟨⟨(R u71 Z729 71),Z3934,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1452 u61 61) u157 157),(R u107 Z2255 107),Z2771⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z2926 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u91 Z942 91),Z4046,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1699,(R u63 Z2392 63)⟩,⟨⟨Z440,Z3378,Z440,Z440⟩,(R u7 Z1116 7),Z1889,Z2548⟩,⟨⟨Z616,Z3749,Z616,Z616⟩,Z1309,(R u57 Z2070 57),Z2686⟩,⟨⟨(R Z789 u96 96),Z3961,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1482 32),Z2278,Z2792⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3178,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z4085,Z998,Z998⟩,Z1758,Z2444⟩,⟨⟨Z473,Z3443,Z473,Z473⟩,(R u71 Z1153 71),(R u6 Z1923 6),Z2579⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2140 u58 58) u170 170),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u65 Z828 65),Z3979,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1506,(R Z2324 u105 105),Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2819,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z837 65),Z3984,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,Z2330⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z4115,Z1003,Z1003⟩,(R u107 (R u100 Z1777 100) 107),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u107 Z504 107),Z3472,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u32 Z1168 32),(R u70 Z1940 70),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3899,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,Z2158,Z2733⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2857 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z4008,Z876,Z876⟩,(R u91 Z1572 91),Z2351⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z4142,Z1048,Z1048⟩,(R u100 Z1835 100),Z2484⟩,⟨⟨(R Z553 u140 140),Z3553,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1225 57),(R u7 Z1976 7),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3923,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1411 91),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z919 u27 27),Z4030,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨(R u65 Z402 65),Z3325,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z4162,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1866,(R u121 Z2519 121)⟩,⟨⟨Z586,Z3651,Z586,Z586⟩,Z1274,Z2025,Z2675⟩,⟨⟨(R u32 Z745 32),Z3942,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1459,(R u100 Z2260 100),Z2780⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z4056,Z958,Z958⟩,(R u100 Z1721 100),Z2410⟩,⟨⟨Z451,Z3386,Z451,Z451⟩,(R u7 Z1126 7),(R Z1901 u69 69),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3773,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R Z2086 u43 43),Z2691⟩,⟨⟨(R u1 Z800 1),Z3966,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,Z2289,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z2824 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3994,Z849,Z849⟩,(R Z1529 u96 96),Z2334⟩,⟨⟨(R u71 Z302 71),Z3204,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4119,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,Z2464⟩,⟨⟨(R u107 Z513 107),Z3500,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u32 Z1178 32),(R u70 Z1947 70),Z2594⟩,⟨⟨(R u70 Z673 70),Z3903,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,(R (R Z2166 u105 105) u122 122),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2863,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z4012,Z884,Z884⟩,(R u32 Z1595 32),Z2356⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3307,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4147,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1841 100),Z2488⟩,⟨⟨Z563,Z3560,Z563,Z563⟩,(R Z1237 u27 27),(R u71 Z1991 71),Z2647⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,Z2239,Z2762⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2903,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z928,Z4039,Z928,Z928⟩,(R u65 Z1676 65),Z2377⟩,⟨⟨Z424,Z3352,Z424,Z424⟩,(R u70 Z1099 70),(R Z1876 u5 5),(R u121 Z2528 121)⟩,⟨⟨(R Z602 u5 5),Z3670,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R u100 Z2043 100),(R u100 Z2679 100)⟩,⟨⟨(R u32 Z755 32),Z3946,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1471,(R u100 Z2264 100),Z2784⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3097,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z974 u148 148),Z4060,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1727,(R u107 Z2419 107)⟩,⟨⟨Z459,Z3413,Z459,Z459⟩,(R u71 Z1139 71),(R u6 Z1909 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,(R u91 Z1353 91),Z2124,Z2700⟩,⟨⟨(R u1 Z808 1),Z3970,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1492 32),(R (R Z2301 u61 61) u173 173),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z4000,Z860,Z860⟩,Z1534,Z2339⟩,⟨⟨(R u71 Z310 71),(R (R Z3209 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4133,Z1032,Z1032⟩,(R u100 Z1827 100),Z2469⟩,⟨⟨Z537,Z3517,Z537,Z537⟩,Z1196,Z1952,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1393 32),(R u107 Z2201 107),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2883 u64 64) u184 184),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z4021,Z894,Z894⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2360⟩,⟨⟨(R u1 Z376 1),(R (R Z3315 u96 96) u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4151,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1847 100),(R u57 Z2497 57)⟩,⟨⟨Z569,Z3613,Z569,Z569⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2652⟩,⟨⟨(R u71 Z723 71),Z3931,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,(R u107 Z2252 107),Z2767⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2909,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z935 91),Z4043,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1687 u105 105),Z2382⟩,⟨⟨Z433,Z3373,Z433,Z433⟩,Z1105,Z1883,Z2537⟩,⟨⟨Z610,Z3699,Z610,Z610⟩,(R (R Z1295 u58 58) u154 154),Z2051,(R u100 Z2683 100)⟩,⟨⟨Z772,Z3952,Z772,Z772⟩,(R Z1479 u125 125),Z2268,Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3102 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4082,Z986,Z986⟩,Z1736,Z2436⟩,⟨⟨Z468,Z3425,Z468,Z468⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2573⟩,⟨⟨(R u6 Z644 6),Z3825,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1360 91),Z2132,Z2707⟩,⟨⟨(R u65 Z821 65),Z3974,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1497 32),Z2311,(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z4004,Z870,Z870⟩,(R u63 (R u32 Z1544 32) 63),Z2343⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4137,Z1039,Z1039⟩,(R u100 Z1831 100),Z2475⟩,⟨⟨(R Z549 u140 140),Z3524,(R Z549 u140 140),(R Z549 u140 140)⟩,(R Z1214 u96 96),(R u7 Z1968 7),Z2632⟩,⟨⟨(R u7 Z691 7),Z3917,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1404 91),(R u107 (R Z2218 u105 105) 107),Z2754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2890,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z4026,Z898,Z898⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨(R u1 Z386 1),Z3320,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4156,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1851 100),(R u57 Z2505 57)⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,(R u121 Z1260 121),(R u71 Z2004 71),Z2660⟩,⟨⟨(R u71 Z730 71),Z3935,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2256 107),Z2776⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2927 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z4049,Z947,Z947⟩,Z1701,(R u63 Z2396 63)⟩,⟨⟨Z442,Z3380,Z442,Z442⟩,(R u7 Z1118 7),Z1890,Z2551⟩,⟨⟨Z618,Z3752,Z618,Z618⟩,Z1312,(R u57 Z2072 57),(R u100 Z2687 100)⟩,⟨⟨(R Z790 u96 96),Z3962,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1483 32),Z2280,Z2793⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z4086,Z999,Z999⟩,(R (R Z1768 u36 36) u43 43),Z2450⟩,⟨⟨Z474,Z3445,Z474,Z474⟩,(R u71 Z1155 71),(R u6 Z1924 6),Z2580⟩,⟨⟨(R u6 Z651 6),Z3895,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2141 u58 58) u170 170),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,(R (R Z2325 u105 105) u125 125),(R u63 Z2814 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z2820 63),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z840,Z3987,Z840,Z840⟩,Z1525,Z2331⟩,⟨⟨(R u7 Z297 7),Z3198,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4116,Z1004,Z1004⟩,(R u100 Z1778 100),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u91 Z506 91),Z3491,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u32 Z1172 32),(R u70 Z1941 70),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3900,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1386 32),Z2161,Z2736⟩⟩,⟨⟨⟨Z35,(R Z2858 u127 127),Z35,Z35⟩,⟨Z878,Z4009,Z878,Z878⟩,(R (R Z1584 u96 96) u127 127),Z2353⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3301,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4143,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1836 100),Z2485⟩,⟨⟨Z554,Z3555,Z554,Z554⟩,(R u57 Z1226 57),(R u7 Z1977 7),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3924,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,Z2223,Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z924 u27 27),Z4032,(R Z924 u27 27),(R Z924 u27 27)⟩,(R Z1661 u161 161),Z2371⟩,⟨⟨(R u65 Z405 65),Z3327,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4163,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1869,(R u121 Z2522 121)⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,Z1275,(R Z2033 u36 36),(R u100 Z2676 100)⟩,⟨⟨(R u32 Z749 32),Z3943,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1460,Z2261,Z2781⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3052,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4057,Z963,Z963⟩,(R u100 Z1722 100),Z2412⟩,⟨⟨Z453,Z3388,Z453,Z453⟩,(R u7 Z1127 7),(R Z1902 u69 69),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z628 u69 69),Z3810,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),Z2117,(R u100 Z2692 100)⟩,⟨⟨(R u1 Z802 1),Z3967,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R (R Z2297 u61 61) u173 173),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3997,Z854,Z854⟩,(R Z1530 u96 96),Z2335⟩,⟨⟨(R u71 Z303 71),(R (R Z3205 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4120,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u107 Z1786 107),Z2465⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3501,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u32 Z1181 32),(R u70 Z1949 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,(R (R Z2167 u105 105) u122 122),Z2745⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2869,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z4015,Z886,Z886⟩,(R u32 Z1601 32),Z2357⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3312 u96 96) u127 127),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4148,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1842 100),(R u57 Z2490 57)⟩,⟨⟨Z564,Z3598,Z564,Z564⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z1993 71),Z2648⟩,⟨⟨(R u71 Z717 71),Z3928,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1427 u96 96),Z2242,Z2764⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2906,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u91 Z929 91),Z4040,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1679 65),Z2379⟩,⟨⟨Z425,Z3353,Z425,Z425⟩,(R u70 Z1100 70),Z1879,(R u121 Z2529 121)⟩,⟨⟨(R Z604 u5 5),Z3689,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1292 u58 58) u154 154),Z2045,Z2680⟩,⟨⟨(R u32 Z758 32),Z3947,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1476 u125 125),Z2265,Z2785⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3099 u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u148 148),Z4061,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u100 Z1730 100),(R u107 Z2421 107)⟩,⟨⟨Z460,Z3415,Z460,Z460⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2568⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1354 91),Z2126,Z2701⟩,⟨⟨(R u1 Z809 1),Z3971,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1493 32),(R (R Z2302 u61 61) u173 173),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2838,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z4001,Z863,Z863⟩,(R u32 Z1537 32),Z2340⟩,⟨⟨(R u71 Z311 71),(R Z3210 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4134,Z1034,Z1034⟩,(R u100 Z1828 100),Z2470⟩,⟨⟨Z538,Z3519,Z538,Z538⟩,Z1202,Z1958,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z682,Z3908,Z682,Z682⟩,(R u32 Z1394 32),(R u107 Z2203 107),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2884 u64 64) u184 184),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z4023,Z895,Z895⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2361⟩,⟨⟨(R u1 Z377 1),Z3317,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4153,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1848 100),(R u57 Z2499 57)⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2000 71),Z2654⟩,⟨⟨(R u71 Z726 71),Z3932,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1450 u61 61) u157 157),(R u107 Z2253 107),Z2768⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2910,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z4044,Z937,Z937⟩,Z1693,(R u63 Z2385 63)⟩,⟨⟨Z434,Z3375,Z434,Z434⟩,Z1110,Z1884,Z2541⟩,⟨⟨Z612,Z3742,Z612,Z612⟩,Z1306,(R u100 Z2054 100),Z2684⟩,⟨⟨Z778,Z3957,Z778,Z778⟩,(R Z1480 u125 125),(R u100 Z2269 100),Z2790⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3104 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,Z4083,Z989,Z989⟩,Z1744,Z2437⟩,⟨⟨Z469,Z3427,Z469,Z469⟩,(R u71 Z1150 71),(R u6 Z1920 6),Z2574⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1362 91),Z2135,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u65 Z824 65),Z3975,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2317,(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2853 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,Z4005,Z871,Z871⟩,(R u63 Z1549 63),Z2345⟩,⟨⟨Z315,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z315,Z315⟩,⟨Z1041,Z4138,Z1041,Z1041⟩,(R u100 Z1832 100),Z2477⟩,⟨⟨(R Z550 u140 140),Z3545,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1215 u96 96),(R u7 Z1971 7),Z2636⟩,⟨⟨(R u7 Z694 7),Z3918,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1405 91),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2892,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z4027,Z902,Z902⟩,(R u1 Z1649 1),Z2366⟩,⟨⟨(R Z391 u137 137),Z3321,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1077 6),Z4158,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,(R u57 Z2506 57)⟩,⟨⟨Z578,Z3642,Z578,Z578⟩,(R u121 Z1261 121),Z2005,Z2662⟩,⟨⟨(R u71 Z732 71),Z3936,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),(R u107 (R u100 Z2257 100) 107),Z2777⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2928 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4052,Z951,Z951⟩,Z1710,(R u63 Z2398 63)⟩,⟨⟨Z443,Z3382,Z443,Z443⟩,(R u7 Z1120 7),Z1892,Z2553⟩,⟨⟨Z619,Z3754,Z619,Z619⟩,Z1316,(R u57 Z2074 57),Z2688⟩,⟨⟨Z792,Z3963,Z792,Z792⟩,(R u32 Z1484 32),Z2281,Z2794⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,Z4087,Z1000,Z1000⟩,(R (R Z1771 u36 36) u43 43),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R (R Z499 u27 27) u43 43),Z3446,(R (R Z499 u27 27) u43 43),(R (R Z499 u27 27) u43 43)⟩,(R u71 Z1156 71),(R u6 Z1925 6),Z2583⟩,⟨⟨(R u6 Z653 6),Z3896,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2142 u58 58) u170 170),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u65 Z832 65),Z3981,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,(R (R Z2327 u105 105) u125 125),(R u63 Z2815 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472388 ok2472388)
