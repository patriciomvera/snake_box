import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (lf 58827831861283) (lf 58829979607107) (lf 59930162520133)) (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 15101206735) (lf 1925227)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 12765570287955625001034) (lf 16040943823)) (node (node (lf 15235113123) (lf 138550948364346) (lf 15235113123) (lf 15235113123)) (lf 5033730115) (lf 69825498701903) (lf 1153058410315055288))) (node (node (node (lf 1417373) (lf 3277077) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 1053962173398212802) (lf 1062977070778040516)) (node (node (lf 10201784466) (lf 3359063) (lf 10201784466) (lf 10201784466)) (lf 33538661834789) (lf 14295916691) (lf 131407411962059)) (node (node (lf 2214846487) (lf 3383707) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 999919527894007962) (lf 17248936173)) (node (node (lf 125905692565667) (lf 136353669906516) (lf 125905692565667) (lf 125905692565667)) (lf 55531042021443) (lf 1008928926708908190) (lf 140754468700348))) (node (node (node (lf 1812127763) (lf 3457321) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 14832771277) (lf 135805189808295)) (node (node (lf 7969822190145161576596) (lf 3490145) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 121510599237829) (lf 68726792429613)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 68725718556749) (lf 1071986469257216176)) (node (node (lf 6912548903) (lf 126459138850916) (lf 6912548903) (lf 6912548903)) (lf 6912794691) (lf 123709890961617) (lf 140203773386943))) (node (node (node (lf 29138736029715) (lf 3424567) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 14027448523) (lf 16712016103)) (node (node (lf 102815008776339) (lf 3178861) (lf 102815008776339) (lf 102815008776339)) (lf 3825541145) (lf 1540282755110715414) (lf 16980484269)) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 139103322218653) (lf 16712130791)) (node (lf 101716168335525) (lf 15638077637) (lf 7181459523) (lf 1157564759124410592)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 120410416455883) (lf 59930430971941)) (node (node (lf 954848893111279762) (lf 3244363) (lf 954848893111279762) (lf 954848893111279762)) (lf 417827) (lf 1728595) (lf 59930565173291)) (node (node (lf 10537361557) (lf 3506553) (lf 10537361557) (lf 10537361557)) (lf 32439015923739) (lf 12765570287405265141786) (lf 16040911023)) (node (node (lf 55528088969251) (lf 1835104) (lf 55528088969251) (lf 55528088969251)) (lf 6644392003) (lf 6376087583) (lf 68726792364093))) (node (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (lf 3288703013) (lf 6241755211) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 3539287) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782356) (lf 1744981) (lf 1071986469458690250)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 68725987057755) (lf 16040927409)) (node (node (lf 125906229469349) (lf 125358956118106) (lf 125906229469349) (lf 125906229469349)) (lf 13758931139) (lf 1843297) (lf 69826438225983))) (node (node (node (lf 82814444134824463330082835) (lf 3244331) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486564) (lf 15906611405) (lf 9076843046387410583718)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (lf 4228276263) (lf 990910679573217476) (lf 16980484331)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 123709890977997) (lf 811091)) (node (node (lf 127004935774371) (lf 139653278580836) (lf 127004935774371) (lf 127004935774371)) (lf 15503777987) (lf 9445746397716005191840) (lf 1153061708313116862))) (node (node (node (lf 46731190542357) (lf 3391803) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 13893198023) (lf 136904835915945)) (node (node (lf 837756402579759250) (lf 3211631) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 16711885013) (lf 1957999)) (node (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 8265136760400524181660) (lf 25233924200)) (node (lf 101716705222821) (lf 15637979273) (lf 15772459235) (lf 3219847)))) (node (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 129207314784459) (lf 13134550210374361710628)) (node (node (lf 1237015) (lf 3260753) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 5704933395) (lf 13355938164705535475786)) (node (node (lf 12684894365) (lf 3375485) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 121510733373595) (lf 131407411994831)) (node (node (lf 55528894308389) (lf 2031736) (lf 55528894308389) (lf 55528894308389)) (lf 15235326147) (lf 123710025195727) (lf 1711436585126035516))) (node (node (node (lf 1695903) (lf 3178785) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 6241755205) (lf 61029808365639)) (node (node (lf 101715094462601) (lf 3490139) (lf 101715094462601) (lf 101715094462601)) (lf 101716973740197) (lf 51132995510293) (lf 1071985919098699946)) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 51133398294557) (lf 15906709713)) (node (node (lf 1026919682362613922) (lf 138553095848026) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 125907840311491) (lf 1585320401457250336) (lf 1720444884026638398))) (node (node (node (lf 14161191059) (lf 3375413) (lf 14161191059) (lf 14161191059)) (lf 4228243499) (lf 6376005711) (lf 66527500755045)) (node (node (lf 10404224882845128286226) (lf 3539301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396149973103820822) (lf 990909030104334484) (lf 130307900350669)) (node (node (lf 1297089471455674396) (lf 126455112319016) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 139100905971885) (lf 139103053766869) (lf 2023651)) (node (node (lf 126455112851618) (lf 139653412798566) (lf 126455112851618) (lf 126455112851618)) (lf 14027382981) (lf 1859683) (lf 141304359002337))) (node (node (node (lf 10182981046451145187346) (lf 3277117) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 26941189365801) (lf 16040714439) (lf 15638241449)) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 15101272217) (lf 69826438324303)) (node (node (lf 11208532131) (lf 1523770) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 9298167940976408625308) (lf 206716307046456)) (node (lf 8560081976655523119240) (lf 972891882010476680) (lf 15504007363) (lf 3416479)))) (node (node (node (node (lf 11275534473) (lf 3391763) (lf 11275534473) (lf 11275534473)) (lf 837765199746654370) (lf 129207314768067) (lf 125909316706469)) (node (node (lf 204823) (lf 3424597) (lf 204823) (lf 204823)) (lf 12550824083) (lf 6107586627) (lf 13355938164155175485482)) (node (node (lf 14832607389) (lf 3473789) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 999920078253867210) (lf 140203773452495)) (node (node (lf 95119098552483) (lf 123159530176596) (lf 95119098552483) (lf 95119098552483)) (lf 14161633475) (lf 140202833862815) (lf 141304224653501))) (node (node (node (lf 1543675923) (lf 3522851) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 13758980293) (lf 13208337187768711561254)) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571364) (lf 1531274456545656852) (lf 59930565189677)) (node (node (lf 14966595743) (lf 126454038577176) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 68725987057749) (lf 17248886961)) (node (node (lf 2751782947) (lf 128657893703776) (lf 2751782947) (lf 2751782947)) (lf 15369674949) (lf 123710025179345) (lf 141304358756543))) (node (node (node (lf 12013756563) (lf 3506485) (lf 12013756563) (lf 12013756563)) (lf 7449600047) (lf 7449731147) (lf 15638257893)) (node (node (lf 120407194837147) (lf 3457383) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 188022797254726) (lf 16980484325)) (node (node (lf 88521290514584) (lf 139649252048936) (lf 88521290514584) (lf 88521290514584)) (lf 1135011022429913244) (lf 123709890928845) (lf 1859763)) (node (node (lf 89464347826477860678582308) (lf 138555109113976) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14564335815) (lf 6778806307) (lf 17249050873))) (node (node (node (lf 99516339626131) (lf 3178821) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 184723389923404) (lf 2040041)) (node (node (lf 6241361947) (lf 3506547) (lf 6241361947) (lf 6241361947)) (lf 136351858458776) (lf 1794139) (lf 13503516619794991923246)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 139650795946142) (lf 69825498701915) (lf 141303956185273)) (node (lf 1400875) (lf 1044953874766004360) (lf 8634112179769926238370) (lf 3547567))))) (node (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 59930162520101)) (node (node (lf 117110136316053) (lf 3227975) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 1712333) (lf 61030211084363)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 33539064487979) (lf 12765570287955625000986) (lf 16040943791)) (node (node (lf 8338730055520019054755) (lf 139650460008506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6644342851) (lf 69825498701855) (lf 1121531562716496056))) (node (node (node (lf 1679517) (lf 3326229) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 1679437) (lf 1062977070778040484)) (node (node (lf 10604445847) (lf 3408215) (lf 10604445847) (lf 10604445847)) (lf 33538661834773) (lf 14698569923) (lf 131407411962027)) (node (node (lf 4228128799) (lf 3408255) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 1810525) (lf 16040960209)) (node (node (lf 125906229436579) (lf 138552693194836) (lf 125906229436579) (lf 125906229436579)) (lf 55531042086981) (lf 1144037465621479582) (lf 139104060407996))) (node (node (node (lf 3422740499) (lf 3522857) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 15906513101) (lf 9076870068535266394310)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228325427) (lf 121510599237781) (lf 13429720636300764741676)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 11658617006051033448476) (lf 68725718556701) (lf 1153052362329948336)) (node (node (lf 6912532515) (lf 128658162139236) (lf 6912532515) (lf 6912532515)) (lf 6912860231) (lf 141302345474209) (lf 1153061708850118878))) (node (node (node (lf 46730922074131) (lf 3506487) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 14027448519) (lf 1908967)) (node (node (lf 120407194820755) (lf 3309933) (lf 120407194820755) (lf 120407194820755)) (lf 8120639529) (lf 15101272277) (lf 139104127590605)) (node (node (lf 2885984291) (lf 123157382692916) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 139103053717709) (lf 17114783975)) (node (lf 92919941079177) (lf 14027366537) (lf 7181459491) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 129206509478091) (lf 57731139018789)) (node (node (lf 954862087250813074) (lf 3260747) (lf 954862087250813074) (lf 954862087250813074)) (lf 417811) (lf 696403) (lf 59930564976683)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 94902964506261946789871642) (lf 122610379350219) (lf 17114718415)) (node (node (lf 55528894275619) (lf 1867876) (lf 55528894275619) (lf 55528894275619)) (lf 97322144410151951708749891) (lf 69825364451359) (lf 208915598770268))) (node (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (lf 4094042157) (lf 7315497035) (lf 1892455)) (node (node (lf 10330428900450345598996) (lf 3359067) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363446580124630417428) (lf 51132995625029) (lf 1071986469458690218)) (node (node (lf 6375596059) (lf 98966247473176) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 53332555816989) (lf 17248936145)) (node (node (lf 125906229502117) (lf 126458467762266) (lf 125906229502117) (lf 125906229502117)) (lf 14295802051) (lf 1585320401457348688) (lf 210015244632158))) (node (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 8707854109071898132676) (lf 9076870068535266164902)) (node (node (lf 50031738724379) (lf 3424613) (lf 50031738724379) (lf 50031738724379)) (lf 4228276247) (lf 8117540287063797563540) (lf 15906726093)) (node (node (lf 53328528793625) (lf 119858042454056) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 139103322218715) (lf 811059)) (node (node (lf 127005338443943) (lf 128658296356966) (lf 127005338443943) (lf 127005338443943)) (lf 15503843527) (lf 9445746397716005126304) (lf 1148553160883421374))) (node (node (node (lf 46732801155093) (lf 3440955) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 14966972619) (lf 15638257833)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 14564368537) (lf 69826438324327)) (node (node (lf 3422904355) (lf 136351522422836) (lf 3422904355) (lf 3422904355)) (lf 8523341871) (lf 9298167940976811344028) (lf 206716307046456)) (node (lf 97318121808009) (lf 15638143185) (lf 15369789635) (lf 3227907)))) (node (node (node (node (lf 17716936713) (lf 3260687) (lf 17716936713) (lf 17716936713)) (lf 129204361715875) (lf 120410416439491) (lf 13134568224772871192612)) (node (node (lf 1677910035) (lf 3342673) (lf 1677910035) (lf 1677910035)) (lf 12148170915) (lf 745555) (lf 13355938164705535475754)) (node (node (lf 14832378013) (lf 3391869) (lf 14832378013) (lf 14832378013)) (lf 105016045559987) (lf 122610245066955) (lf 131407411994799)) (node (node (lf 55528894341157) (lf 2064508) (lf 55528894341157) (lf 55528894341157)) (lf 13624729795) (lf 140202833862875) (lf 1711436585126035516))) (node (node (node (lf 1695919) (lf 3211553) (lf 1695919) (lf 1695919)) (lf 90673421238059478307651620) (lf 7315497029) (lf 61029808136231)) (node (node (lf 119309428007063) (lf 3178845) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447589) (lf 1531274456545771588) (lf 1941613)) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 68725718605901) (lf 15906709681)) (node (node (lf 1026919682631049378) (lf 139652607492186) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 125908377182403) (lf 1585320401323032608) (lf 1720444884026638398))) (node (node (node (lf 10403111059) (lf 3391797) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 7449747535) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 3359079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396146674166186006) (lf 990910679573102740) (lf 130307900350637)) (node (node (lf 123705863954589) (lf 128654135607336) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971869) (lf 121510733455517) (lf 2023635)) (node (node (lf 126455515512999) (lf 136355146301546) (lf 126455515512999) (lf 126455515512999)) (lf 14564253893) (lf 6913040483) (lf 17249067257))) (node (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (lf 167129056133164) (lf 16040845519) (lf 16712016101)) (node (node (lf 2214830107) (lf 3391859) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 136904298930329) (lf 69826438324271)) (node (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (lf 105015844126878) (lf 1826911) (lf 141303956299961)) (node (lf 8560118005452542083208) (lf 1044949476048404616) (lf 15504007331) (lf 3449251)))) (node (node (node (node (lf 368669) (lf 3178773) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 981897982156300482) (lf 130307766132933)) (node (node (lf 188435) (lf 3473749) (lf 188435) (lf 188435)) (lf 837768498751226002) (lf 6107586579) (lf 131407546245323)) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 999920078253867162) (lf 140203773452463)) (node (node (lf 99517145063587) (lf 125358553464916) (lf 99517145063587) (lf 99517145063587)) (lf 15235375299) (lf 140202699612367) (lf 141304224522429))) (node (node (node (lf 1812111379) (lf 3227941) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 14832738507) (lf 13208364209916567142438)) (node (node (lf 101715631349897) (lf 3375457) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163571348) (lf 119311307530389) (lf 68726792478797)) (node (node (lf 10671579287) (lf 128653061865496) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 53332555767837) (lf 17248690353)) (node (node (lf 56627600613411) (lf 136354475212896) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 141302345490649) (lf 140204310388959))) (node (node (node (lf 14161240211) (lf 3522869) (lf 14161240211) (lf 14161240211)) (lf 11879702699) (lf 6375989319) (lf 136904835916005)) (node (node (lf 102814874558611) (lf 3359083) (lf 102814874558611) (lf 102814874558611)) (lf 3825639465) (lf 188022797254678) (lf 15906676941)) (node (node (lf 123156108132508) (lf 102266661453876) (lf 123156108132508) (lf 123156108132508)) (lf 1135011022429847708) (lf 139103322218709) (lf 1728691)) (node (node (lf 89464347826474012186542088) (lf 139654620758136) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14027382921) (lf 7181492323) (lf 141304224751841))) (node (node (node (lf 117108525670547) (lf 3195205) (lf 117108525670547) (lf 117108525670547)) (lf 97318457409704) (lf 14027448525) (lf 16712016041)) (node (node (lf 2214830101) (lf 3539315) (lf 2214830101) (lf 2214830101)) (lf 136351858360472) (lf 52233044189211) (lf 13503584176538449985582)) (node (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (lf 1144019321196232862) (lf 6510338127) (lf 141303956054201)) (node (lf 58827831877675) (lf 1663051) (lf 1876069) (lf 3383707))))) (node (node (node (node (node (lf 548899) (lf 3244301) (lf 548899) (lf 548899)) (lf 10994736874783114616866) (lf 12175328513094859710530) (lf 55531981545509)) (node (node (lf 117110136348821) (lf 3342663) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 15101206733) (lf 61030211084331)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 33539064487963) (lf 12765570287955624935450) (lf 17114718439)) (node (node (lf 1351717) (lf 1736788) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 6376087631) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3375385) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 5436448843) (lf 1044961022799544484)) (node (node (lf 10604437650) (lf 3424599) (lf 10604437650) (lf 10604437650)) (lf 29140480991253) (lf 14698569875) (lf 131407411765419)) (node (node (lf 6375612447) (lf 3441023) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 53332555817045) (lf 16040960177)) (node (node (lf 99517413531813) (lf 139652204838996) (lf 99517413531813) (lf 99517413531813)) (lf 1459212463857246274) (lf 1144037465621381278) (lf 1153060608667254972))) (node (node (node (lf 3422773267) (lf 3162411) (lf 3422773267) (lf 3422773267)) (lf 15906218149) (lf 14832738501) (lf 9076870068535266394278)) (node (node (lf 7969822190145161576584) (lf 3260771) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825623063) (lf 119311307415701) (lf 13429788191944845393964)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 11658900734477227884572) (lf 105180088500219139439820828) (lf 1153052362061512880)) (node (node (lf 6912598055) (lf 136354743648356) (lf 6912598055) (lf 6912598055)) (lf 1468229558850871362) (lf 9445746397716005191888) (lf 1153061708850118846))) (node (node (node (lf 46732801122323) (lf 3522871) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 14966989007) (lf 15638257833)) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (lf 8120639513) (lf 136904298930389) (lf 139104127590573)) (node (node (lf 3422855203) (lf 125356405981236) (lf 3422855203) (lf 3422855203)) (lf 8523341883) (lf 139103053717661) (lf 139654621749478)) (node (lf 101716705222823) (lf 15638143173) (lf 106993846205060452603936802) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 120410282221763) (lf 13134568226422340206660)) (node (node (lf 954862087519248530) (lf 3178833) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959840803) (lf 6107603027) (lf 61030076801099)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051498) (lf 122610379350171) (lf 17114718383)) (node (node (lf 29140078370853) (lf 1884262) (lf 29140078370853) (lf 29140078370853)) (lf 13356277955) (lf 8523604047) (lf 208915598770236))) (node (node (node (lf 148439304618014) (lf 3244315) (lf 148439304618014) (lf 148439304618014)) (lf 4094009381) (lf 5436448837) (lf 57731273482311)) (node (node (lf 10330428896601853558792) (lf 3391835) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464594523139899412) (lf 51132995624981) (lf 1071986469458493610)) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 51133398294605) (lf 17248936113)) (node (node (lf 810742502202319010) (lf 128657491050586) (lf 810742502202319010) (lf 810742502202319010)) (lf 15369543875) (lf 1585320401457348640) (lf 210015244632126))) (node (node (node (lf 10403094675) (lf 3457325) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 5436465227) (lf 9076870067985174806694)) (node (node (lf 50031738740763) (lf 3457381) (lf 50031738740763) (lf 50031738740763)) (lf 3422871575) (lf 990910679573217428) (lf 15906726061)) (node (node (lf 53328528777241) (lf 123156577386536) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 123709890977949) (lf 679987)) (node (node (lf 127005338427555) (lf 136354877866086) (lf 127005338427555) (lf 127005338427555)) (lf 127007486173379) (lf 9445746397715736690848) (lf 141304359002361))) (node (node (node (lf 46732801187861) (lf 3522875) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 16040714443) (lf 16712016101)) (node (node (lf 981886983952629915) (lf 3309935) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973658265) (lf 136903762026649) (lf 61030076833871)) (node (node (lf 6644129827) (lf 138550545711156) (lf 6644129827) (lf 6644129827)) (lf 8523341855) (lf 9298167940976811278492) (lf 25233924152)) (node (lf 101716705222793) (lf 14564335753) (lf 15369789603) (lf 3326211)))) (node (node (node (node (lf 17717067785) (lf 3293455) (lf 17717067785) (lf 17717067785)) (lf 129205167055019) (lf 129206509461699) (lf 13134568226422339960868)) (node (node (lf 1677910035) (lf 3375445) (lf 1677910035) (lf 1677910035)) (lf 12148170899) (lf 680003) (lf 13355938164705535279146)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 122610245066907) (lf 140203773485263)) (node (node (lf 10773132750418941878306) (lf 2080894) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 14161600707) (lf 123710025195679) (lf 1711436585126035516))) (node (node (node (lf 13825851550) (lf 3277089) (lf 13825851550) (lf 13825851550)) (lf 11879686315) (lf 7315628109) (lf 13208364209916567371846)) (node (node (lf 119307817394325) (lf 3277149) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447573) (lf 1531274456545771540) (lf 68726792478821)) (node (node (lf 10805829783) (lf 123155503644696) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 68725718605853) (lf 17248919729)) (node (node (lf 1026919682631073957) (lf 125359358771296) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14295867589) (lf 123710025212113) (lf 141304358953183))) (node (node (node (lf 12013723795) (lf 3424565) (lf 12013723795) (lf 12013723795)) (lf 4228243495) (lf 5302214727) (lf 66527500754985)) (node (node (lf 87421711769747) (lf 3408231) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973103722518) (lf 5570617367) (lf 139104127639757)) (node (node (lf 123705863954585) (lf 136350717116456) (lf 123705863954585) (lf 123705863954585)) (lf 851282596235411612) (lf 139103053766861) (lf 2023603)) (node (node (lf 126455515504802) (lf 138554169589866) (lf 126455515504802) (lf 126455515504802)) (lf 15637995717) (lf 7181475939) (lf 141304358969569))) (node (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 1946378261) (lf 3424627) (lf 1946378261) (lf 1946378261)) (lf 101716906541208) (lf 16711884953) (lf 69826438291535)) (node (node (lf 12013838499) (lf 119859250413626) (lf 12013838499) (lf 12013838499)) (lf 139650796044462) (lf 6510338139) (lf 136905775456441)) (node (lf 8560118009301034123400) (lf 1044953874094915720) (lf 15772442819) (lf 3482023)))) (node (node (node (node (lf 630813) (lf 3195157) (lf 630813) (lf 630813)) (lf 1053944579064430763) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 253975) (lf 3490133) (lf 253975) (lf 253975)) (lf 1482805) (lf 14698586323) (lf 131407546245291)) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 999920078253801626) (lf 9372022478413690945710)) (node (node (lf 125905424130211) (lf 126458065109076) (lf 125905424130211) (lf 125905424130211)) (lf 8338874188302428700867) (lf 140202699612319) (lf 140754468831452))) (node (node (node (lf 3422724115) (lf 3309861) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 15906480331) (lf 135805726941383)) (node (node (lf 6789122479188201341064) (lf 3408225) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828761849185206420) (lf 121510330785941) (lf 68726792478765)) (node (node (lf 12819095707) (lf 136349643374616) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 68725987057741) (lf 1153052362330144976)) (node (node (lf 3154452519) (lf 138553498501216) (lf 3154452519) (lf 3154452519)) (lf 1026937276964839618) (lf 123710025179297) (lf 140204310388927))) (node (node (node (lf 7748434236364146507923) (lf 3359031) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 7449731143) (lf 15638257893)) (node (node (lf 120407060603027) (lf 3391851) (lf 120407060603027) (lf 120407060603027)) (lf 3825639449) (lf 188021991850006) (lf 15906676909)) (node (node (lf 123156108132504) (lf 1474612) (lf 123156108132504) (lf 123156108132504)) (lf 1135011022027194524) (lf 123709890928797) (lf 135255098540210)) (node (node (lf 89464347826477860678582280) (lf 139654889193596) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14564253833) (lf 6913024067) (lf 17249050849))) (node (node (node (lf 117110136283283) (lf 3227973) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 14027448525) (lf 1908905)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 51133398278171) (lf 16040943847)) (node (node (lf 15235080355) (lf 128655343566906) (lf 15235080355) (lf 15235080355)) (lf 1597507) (lf 8523620447) (lf 1153058410315186392)) (node (lf 58827026554915) (lf 58829979623499) (lf 57731139264581) (lf 3178761))))) (node (node (node (node (node (lf 141841429446674) (lf 3260685) (lf 141841429446674) (lf 141841429446674)) (lf 102816082665643) (lf 12175328519692063703115) (lf 59930430971973)) (node (node (lf 810733705035423890) (lf 3162443) (lf 810733705035423890) (lf 810733705035423890)) (lf 483379) (lf 1843409) (lf 59930565173323)) (node (node (lf 10805813403) (lf 3473785) (lf 10805813403) (lf 10805813403)) (lf 34638576115739) (lf 12765561280206010400794) (lf 16040911055)) (node (node (lf 29139809902627) (lf 1785946) (lf 29139809902627) (lf 29139809902627)) (lf 6644359235) (lf 8523604059) (lf 2072701))) (node (node (node (lf 13691617436) (lf 3490073) (lf 13691617436) (lf 13691617436)) (lf 7315234859) (lf 5167996997) (lf 1062975421309026468)) (node (node (lf 1253401) (lf 3490135) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 981901281160872082) (lf 129207851638955)) (node (node (lf 2080595991) (lf 3506559) (lf 2080595991) (lf 2080595991)) (lf 7010609527555859234970) (lf 53332555817037) (lf 17248936169)) (node (node (lf 125905692598437) (lf 123159932829786) (lf 125905692598437) (lf 125905692598437)) (lf 1459221259950268482) (lf 1144036915530023070) (lf 2089087))) (node (node (node (lf 5570256915) (lf 3195179) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 15906480325) (lf 8781695141208057757862)) (node (node (lf 7969822190145161560200) (lf 3375461) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228325399) (lf 121510330671253) (lf 15906726117)) (node (node (lf 8191210140627843104918) (lf 1376296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 123709890978005) (lf 1153051262549885104)) (node (node (lf 96218610196643) (lf 138553766936676) (lf 96218610196643) (lf 96218610196643)) (lf 13893165251) (lf 8302034753247350751392) (lf 1153061708849987774))) (node (node (node (lf 29139004497941) (lf 3359035) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 16040730831) (lf 16712016103)) (node (node (lf 120409073868947) (lf 3162479) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 123709622493337) (lf 9298226494919463764140)) (node (node (lf 6644080675) (lf 126455917625396) (lf 6644080675) (lf 6644080675)) (lf 69823216705583) (lf 9298167940976811344076) (lf 2039929)) (node (lf 101716168335497) (lf 14564237449) (lf 15504023779) (lf 3195139)))) (node (node (node (node (lf 13020446866) (lf 3211535) (lf 13020446866) (lf 13020446866)) (lf 129205167038635) (lf 129206375243971) (lf 13134568226422340206628)) (node (node (lf 954862087519273109) (lf 3211601) (lf 954862087519273109) (lf 954862087519273109)) (lf 3959840787) (lf 5704933443) (lf 61030076801067)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051482) (lf 121510733439179) (lf 140203773485287)) (node (node (lf 55528357437477) (lf 1917034) (lf 55528357437477) (lf 55528357437477)) (lf 13624713411) (lf 8523603999) (lf 208915598639164))) (node (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 7315529805) (lf 61029942616135)) (node (node (lf 101715094462613) (lf 3440987) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608667668) (lf 46734814781461) (lf 1062978719843958954)) (node (node (lf 6375596055) (lf 1245208) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 68725718605909) (lf 17248919785)) (node (node (lf 1026915284316102818) (lf 136354072559706) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 117111747289283) (lf 12986944728738600452128) (lf 210015244501054))) (node (node (node (lf 12013707411) (lf 3178801) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 5436465223) (lf 1908841)) (node (node (lf 50031738707987) (lf 3506533) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973103820838) (lf 972894631594852500) (lf 139104127639781)) (node (node (lf 1297054836638056472) (lf 125355600674856) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 139100906021021) (lf 121510733455565) (lf 203416228479026)) (node (node (lf 95668787273890) (lf 138553901154406) (lf 95668787273890) (lf 95668787273890)) (lf 126457663250626) (lf 9445746396616225063072) (lf 17249067261))) (node (node (node (lf 10182836931263069331474) (lf 3178813) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 8781505959783715651750) (lf 14966972615) (lf 1908965)) (node (node (lf 981886983818403986) (lf 3482023) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280873) (lf 16711950553) (lf 61030076833839)) (node (node (lf 87650737709102135901454371) (lf 139650057355316) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866543) (lf 9298154428528259072156) (lf 206716307046456)) (node (lf 8560118009301034123428) (lf 1044953874766020804) (lf 15772475619) (lf 3350935)))) (node (node (node (node (lf 11342651529) (lf 3326223) (lf 11342651529) (lf 11342651529)) (lf 129205167022243) (lf 129207314800843) (lf 128108474425541)) (node (node (lf 2080579607) (lf 3391829) (lf 2080579607) (lf 2080579607)) (lf 12550824099) (lf 679955) (lf 13355929156955920744490)) (node (node (lf 14832345237) (lf 3441021) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 122610245001371) (lf 140203773485231)) (node (node (lf 10773348923201055662114) (lf 119860995244116) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 15235342531) (lf 140202833862863) (lf 141304224653533))) (node (node (node (lf 1204243) (lf 3457315) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 14027432139) (lf 13208364209916567371814)) (node (node (lf 101715094446217) (lf 3342685) (lf 101715094446217) (lf 101715094446217)) (lf 103915996881045) (lf 1531270608053633044) (lf 59930565189709)) (node (node (lf 12819112095) (lf 125354526933016) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 53332555767885) (lf 17248886993)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 15369609413) (lf 141302345490653) (lf 141304358953151))) (node (node (node (lf 14161207443) (lf 3473717) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 6375989323) (lf 66527500738601)) (node (node (lf 102815008792731) (lf 3424615) (lf 102815008792731) (lf 102815008792731)) (lf 1396149972701069334) (lf 6375923735) (lf 139104127639725)) (node (node (lf 123705863938201) (lf 138549740404776) (lf 123705863938201) (lf 123705863938201)) (lf 1135011022429913260) (lf 139103053766813) (lf 1859795)) (node (node (lf 1384489) (lf 139653681234026) (lf 1384489) (lf 1384489)) (lf 13356277897) (lf 6778806339) (lf 17249067233))) (node (node (node (lf 117108257235091) (lf 3490115) (lf 117108257235091) (lf 117108257235091)) (lf 11879702697) (lf 1712209) (lf 15638241449)) (node (node (lf 4093878299) (lf 3473779) (lf 4093878299) (lf 4093878299)) (lf 136351858458792) (lf 1117015867454554264) (lf 69826438291503)) (node (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (lf 139650796044446) (lf 53332690034767) (lf 136905775325369)) (node (lf 8560118009301034107016) (lf 1044953874766020744) (lf 15772442787) (lf 3514795)))) (node (node (node (node (lf 147339658756124) (lf 3227925) (lf 147339658756124) (lf 147339658756124)) (lf 1053944578930204834) (lf 1053962173398221003) (lf 130307497435301)) (node (node (lf 87421443301523) (lf 3539285) (lf 87421443301523) (lf 87421443301523)) (lf 33538930286643) (lf 14295916739) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 990912328639266970) (lf 16040960233)) (node (node (lf 99517413499043) (lf 128657088397396) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 1144037465621479630) (lf 140754468831420))) (node (node (node (lf 5570207763) (lf 3408169) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 14027432133) (lf 131407143297191)) (node (node (lf 7969714099905612644488) (lf 3440993) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846776247694688404) (lf 117112149942421) (lf 68726792429645)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 68725987057693) (lf 1153052362330144944)) (node (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 141302345490641) (lf 140204310257855))) (node (node (node (lf 1220629) (lf 3408183) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 7449862223) (lf 128108608659625)) (node (node (lf 120409073885339) (lf 3457387) (lf 120409073885339) (lf 120409073885339)) (lf 8120639541) (lf 188022797156374) (lf 16980484301)) (node (node (lf 123156108116120) (lf 116560312827956) (lf 123156108116120) (lf 123156108116120)) (lf 1564735) (lf 139103322218701) (lf 17114800375)) (node (lf 97318121824421) (lf 14564335813) (lf 6913024035) (lf 17249018081))) (node (node (node (lf 99516339658901) (lf 3342661) (lf 99516339658901) (lf 99516339658901)) (lf 434227) (lf 1712335) (lf 16712016041)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 34638710399019) (lf 50033349713947) (lf 17114718443)) (node (node (lf 12013887651) (lf 136351925076026) (lf 12013887651) (lf 12013887651)) (lf 4765294659) (lf 6510338079) (lf 1153058410315186360)) (node (lf 58827831894059) (lf 58829979639883) (lf 57731139264549) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dd25e4c6590c412f1e3b187c2978b1b645b34bc3892615d45ba4bc1805a204c4758835029d2efe1b282870f5e2e5c1684bbd8cf61dfa460c8c311812eee00580e716d128e651c86929773124c5ba4bb78d66188a5dac3390f1d1eee3dd86a897672ca43c54b438ba62d0a5d8caef0f1d2ebe3c58aef0f552eb654888bc975703242814ba986be1f125d1c05f17452e9e03e82be974b0bdc04182fa97470e7c2674ba197161d725cfc19114952ba6574885c973b064430846a38d460cc25cdc6b30c192e662e98b58951f07043a78637151e23ca5cbc92510c324144304b95924a235e48288d69727249c3fb84b2972317bc3544b8f8db2188a431c8a71186218a5c6c8ff11e309fc3fdc7fb11e21d3a5c5c009001617e25c4c8a3122a23ca5c3c2d900be1db457b8b64970b0ccc3c74b81891601ac5c04b8395c223fa5c0cb7716c92dfe2458b7496ef2ddc44a4b7d8ff6228426d4b7996f20aa25bdc48b09652de6570885096ef1fec4508b758132136a5b9c3330f452dc6177877e8297052c2d84b07960e183a5b7ca290c1d2db62a587a096d70b943b64b69883a14825b3c7cf0f3d2d9624584b496c71f3c3ce4b618bf21d725afc41d0a3d2d762be87aa96b71fec4788b3c96b3070431b49e993d2232a5abc6510ed12d56327876896a71bac31b4b518cae0b8c3b74b4f8a4613425a6c4950fc52d2e04c80ac96931f743ce4b478a721e2a5a2c6b50f192d0e0e08638968327e41684b3f8cc21f643bf482590ba24844124b3d850e1d3a3f3c90f0fcd280e501802c96770efc26e4b3981320b4a420c06b10812cde33586429003200400f4b3585be1db2599c2eb0ed92cc645184dc965f122c596c06b09691f9614287e38fca1f8a595c9090fee12d2594c9170fe71fcc481876c964f01ac1544b25805a1be440a88b911d9221e486888686b30e3c21c83bc86af0d6401083569647127428d4b218f421e7c2b28ab6963f110c21f8620963b1c2458dc1cd0c892c66518841a962f112401385610dcd2c5622283bc96271c243a24b118bce1892505c55714152c3e23684610e892c3627885cc96170f2c3214b098cc61912583ca290ed12c1613b874496071d1c130873c960324043b44aff924a2abc3b44afd8d66188257dc3b909a52be61b28ac095ef225c4804af58486009a579c2f10efd2bc63c58aef94ea2442576c6ff14692bae48b878a923f1fec48f8ac095d324844634ae794c61362572c90511492b8e27a878495c324844504adf949e231a56ec75115b706a4338862295b31b841a8879e902f17a43ae4453835219c42f486c70c45114622884528fdf00b43f7881695af0ce41874ad58eb21aaa569c6f50f552b461a587a2959f039c19848438db6009a3fcc7f910852b3653a88c695972b1c3c74ac98772188255bc6df156d2b1e4f48854958b27a444c4ac38ba618e2560c57d0f5d2afe38c87c2957b09a401a4abb8a5216b255cc6610ef921be2c085b108a7114c3d5434590de0d12429c91510a5232648a88c8956f1b8401348279186209a55ac6790ef92ace2ac8ab1876a1322557c7f3120520a64868828955b19fc53e4aab828a0de2554c7af08be1eb2553c29106552a9601680d3101e20ae487882a9547136422e87aa95430d2c1954a9f856e189a54ec4810e85210624584b68feb1fd44204a9b875e132254cc6e5004d2a5e38287c4952b1e3c549c9011523245448947f1920214a43f889130f1d2a3e3f888d4951b15e43d74a5b94b6076a545c34b0f3d29a61678a6910b92a263748644950b12745424a8788321482542c5470a35216e3fc885a9507214c3f889010ed91fde3fb889c9503227453fc8c310b1225e48a889694fb0bbc3c14a7b919a215a53cc6d90f3d29de47f8a759242247a539c63514e3293c47f4a6f94521dba536c5290f1d29ae48f8a698ff623fc3b64a67861a219e3fd886694b7296c4204a658786136422f863494c722944828924910723f44414a618bb61d3a52fc4930b0a0f0c26c4a5d891212da52dc7f5120e1dba52cc7fb11fe1dba52bc76f144f289c4294a558fbe1df2529c28106720a9a528c27f05b60704155863910a2293e49088d2949b11140134a4b8ba6183a524c1190ada10ec22486ae946310ec5184a478c4a188c22386dd004d29162388a369487085c3584a41839219a43244a3f8dfa1ac251ec7610eb928ee2ea86b50d2128e648888db9242236a51bc26d006928d63af87d30f8528ce1088330946310f43ce4a2f8eb60c6c28d4a2d840e0cb2515c70b0f9e1f0a514c8c9144f24544804a25813a026c51148d991de2362511c1c3038a27b64f680069443017c25a4a1f80aa1d7250ec32b028a146a50dc0e70a3523363fa88cc943302641684a1783820b3a50ac4490d51284e1958a118eaa1f12507c7510d51283631386210cea06b24fec007032627f2505c555004d28261a786d4940f1aac3588247140b10f40134a03901e1fa600f87e910051f8e3f18006940317d420c86ae93ff001c4fec01f0fc6243440049fb859e27e647f89f7924221724fac80d121a223236ac6d70daa009a4f9c4170b3614624f8c3650f5927be209839c93db00b43f3890f101d27ae407802c93d31fcc48b49e787220e3c35449e58106133a4f1c1a90c4927864ef89e105c606a44a349e185b20ae44efc2df12b9) (ReplayFast.packedGroup 6 0x27ac40e806e99db124c26d486f8b5a21bc29b8a0299d732ac4928aaf19d31db4673c2e305be250a672cce50afa161c4d34ce5937e15d44d94ce3850e0b3a670c2090d59337e4dd8529135d3376232846f07ed336e10b8c3a99b3136c04c893a99af0f7c1f2874089bf026426f4cd585ca0b8c4944cd38ea6131c1c7851e99a326fc29489b2999f272432b8958999b0eec3134ccb84ce09ac0c14cc9839a1932663c97f1956276a662c21719021aaa661cc810d513306019846b0d6222e410c4cbf8cc6190a65ec143014532ee23783ce96a7176c5a94cb9995625c2659ccb3196f275c35a89c8996b04fc0744cb393ae32b44e44cb1971232be35a860c995b17543064cab86ca1eba5a1c9c912b22d0c4e84ca9805e1692653c5f70b470a4c3ae459f8b4600c42cf4ca58e4e1cbc3544ca3893e17d43ae4ca18286029264fc5f10c85290615d82c1052606ba499c099126522b64568a410f15318e610856d099130862678117099129ee14a84a10eb923ee2a788fa94831e3419c89630a522582490c2350d55245604180c091f3002414a88f8921f174c486c1c110ee18e4482c4d505a522c60b988b091fb064452948fb8a16154c45c802691f301f447bc2bd0576090c0d748ad915a1e2a47ac4e911df199c3c148eb88320e72462c4e9118719cc3c148b98d5208ec35848b1846e06b2456c9770a5225d2455c18f1495229e3298a7a90e71d84520401f90e6007a003c873000d208e4398822805b22e401645e591d61792403c8eb100d1fb647587ec912323ac448488b91d6222a3f5c8fd0fd520ee47e883a903f23f440f47ff91fa1ffa423c90f108d2076487881c908b24344224815920a205243bc9151841012648a804890eb24544564869922a21a2436c9211155202e43a880a909b21d4436438b91860e2a41cc8c3116120de46188a6846723bc119416f91de05ba3a7c8fb0e9d206647c874e902b23d43a7481391ee1d3a2f2c8c50bc90e2e43b838a84672134119416f906e05ba405c83902dd012640c8048805b20540164807902600b200fc80b003d2016402801e8fdb201c00f40078fda001a3f5c7eb000d290e2fb8a4290bb0b9442e4c2f8eda26ea5d0c05917412da62528b68977712945dd4c258ba63092571c2f315c52a5e3b18a96982719746174aa185222a825cfc653173d2c762f98b1c947f17bc51f4a418be6290259dc23718c5228621c8c1290bb02643b688ff1242217445082d505a206dc3a68b3b0c95327608c8571193700941ae4a61882e1462479c91511e6298264cc4170d51325e23984650e89325639f84670e8d240e3b48903120a324e4928ac099232494482890316ad323e20b8474991b0b7450c48df91de237a645cc870ed9078e0f183f299130dac3d64c83802e031a63acc830ed92156482885491bb245446e480f8ebe1f12401cc790de200b4407890f100631d435e86bb003d321e4898900990b04fc1954c83920624144928b5c99031b2c366802698ff083c1944c7d82061e3a406c80d005931ee11d821a98f314fc63bc3410f1d31d63c6878b06820cfc29e801e98e7096412b82ce98e30db4637c5830f5d019e033834105513126624862898db040c1544809803e22e44044c6b8b0e31a624984d898cf14a44cb486385a6218c26f47e78fce001a56acad5065121f647e887c98cb223c43dc90f10f52b8e33f8ae298c705cc0d94c61802e02f252cc47714b1317e0bd81790651317637483bf0c85316e294878a98b306dc0f74913922a244c3c64c5789ea1e0a62ac2370651314e0e185df0c6d314637587aa989f11e44fac9f500592f8e2bc8be2989b085c1944c4b85220ca2624c185054d311e1d6862094e329c43b44c458926265a621c4870e89310636586a8987f24943d54c3d876e188261dc3310652042c50348438dba210a5d0c05b17412206486888098730a1c1b2830e986f12742a887a1164630d628c82471867042c5188026986315d44b04c2f8bce0dde1e5864886eb0ddc017837497f3245c45f853f17f21e3a616c36d0b1e1eba615c5650ac6009a614c55f0ac2009a613c023004a0d52612c6510ed629c431c4c23857a0ae408a808896e319ec5b84c2191e61d3a60fc19d0c453076386836f0f89306e13b870d0e893066336862894f7064453d8b9e982f002c0068be4982b146c28e839908392e262e985d513952cf659e8b8916e92036486880c94f729ec1534c13871e1072608c115156d303e3a78b8909b1239e48688e6981b0a041534c0b8f9a1d7c3e14c098ebe1f4c3be4c078d6a1e2a602c6b30f15300e37e864298032b142594899920a22625ffc70f0f85232e48288ca97fb229c46189270f552fee3538520973b174c3298b9c97f303f42d64bf78bb61bac5ac4bf590c20b42432c87510c92da6005805316d12fce353833097e301640744bef8dd21aaa5f6c19105552fae3e78be98e0a2f1a52cc3bf07ed234e52c88d297cf29dc3d54be585361d725f1caff0f552ae63b08ab897c32e543d548a58f16245c48288a509b12f7e0e4864497bb2a4c3b54bdb86662a525ecc291102d2f5e3b48bd595ee12ca5e9c41b0d5d2f463378ac894ff179c0d4865f0c49227644e8a7f05512f3e1a58a78894f002400684a6979b17543074a2585a228941674811902200b2539ca730ed12f2e4928905114a)) (q (ReplayFast.packedGroup 6 0x1f9c3f589eb111220142028271031e08ca687c5d30baa259c38789689a0f12d42598039015203ec1d0892b00de13d440d877d11021f8c3278c5307892896292848b0ebe0a044458957181633dc43b8819181e217c45e87f70b56113c5124cf78ba617544a8870f12a5289624584b5096601ac1d0892909ea1e043be82d90cce28944a84cef89160d7c4de894d12c6302c0c8828114be217c45184d9110a2064409874f0fee20e4466885b096214041c28ccf85b60b3c0dc889e8963148c3ce87a10d660ccc30984b1055922162e985d519ed1fbe67287ef110a333c3d789251246249c44c8ae5155e23046838d0f1a2e124c26c84db1a22252467789a09a2321d429284b50a0212cc2d680fb00720e142138d109a2f2714677894e9a23344467d8943050221da687c94b135e33be677876c9a0f25344dd8cef185d1fbe672897712e6260c4bc895b12ea14943d787ef091a249444b887515ca2dec5b285030a020e8403680651a2522164c28ce5091622144d989a71352252c4b087af0322248c16d8b98910b122c44289b512ca272429282810f5e2494491889915ca205443a84b316ca13641c38501084e01946874885891622144b7894312c61ebc29289251246249c44c8ae510ea23042598b6509b2136c28085ad07460e8407d80391a21221644287af137e222c4ac48858502122c492892311322b9440a887509b2297c292850108aa221252fc9bd129a0644683430794be0c1c68ac75f0f8d0c1e672830712ee25cc4c1897912b625d4292848d0fde225c43a84b316ca140c28083a100da0194689883715c2249c45d87af0f5616b4091845904b233c667880d09a27136426d8cfb024e21dc068828319eb1fac41647ef92e625dc4ba848d0a4a228c45e892309b2136c2d585ad0f5e1eac227812104b21fbc4038893105e331c28188af113212cc1d18478998f048402080f301a108ce35c8232860f339467a896f12be250c4b1896512c214942468cc7112e21d425985030a020e8c1d080cd0196033c68884d9106e249c3d787ab06ce0c1c22c89eb10ee17643f34d119192115467d8877051a1fac6808889100a194c20286b9115533ee2e985d91a0133d64c2828119ca33ec4da89c9135214942498cc7112e21d443b84b316ca140c280838300d60194066842719ea1364687c4551a170e9c43c88810fc6177c1e24cf5906e2b8449388bb0f5e0d9c67a4d0394ea32aa67dc28119ca33ec2468d0b129a25642928cc7112e21dc25985d30c0a25445cc87611a05343643b89229a1706442468ce5111626fc4de8d07198d3426518839d088e11143ce4d078502225c42988770ba6175c2ec89b70ec2227c681c2d919f3199c3bf489f85020aac606806d00ca0ccc19a87eb0f4220142918a8e91171234292888b114622f426c84db0b5616b409082db089e06442468d030bae17644428895113e21b442d85030a02303406580cf084a33e2442c5d90bae174c5b280651109340e0c8848d0502205440c874f115e1fdc42d85030a022d9460680cb084a01ac19a814f0fda20d2445c525091a0a0444b887510ee12cc5b285030a02174c2eb85d90baa0e8c036806b00ca033468084d915c222ec2d585ad089a053c202888b1069340622a8885878a001c4424cfb99ca26cc4d3894b05b6122c0c88b99198f248c6554b998502225c4298877055630342eb85d900da019419a87e310022c0629b8a8f874612ca52fccc70f921ba452f89a112aa27144d7897f12d6123414087c70ec627342e98653151d297e66387c90dd233ec52f894512f2256c17486570eda1f1c483876311b22e644bd4a5f94be266c4a4899712be0ba424982810eda1f1c480876310ee174c4ce4a5f94be250c4b286570ed21f1c480890711fe1d8c46c89f719ce259c143890e94bf0a04580848d14be25344da82e90f8e1db43b189011a0226da52fc48d05021494681894f05d21f1c3b68763120223fc48489c1112e21d443b8ae11182177c2ed85dd16ca12cc2808a5f0b5601942168d05880a1fac4444d03850233cc3e3876319ce1db44a889011a03174c43b4cf385020ba432b81910eda2f5c48083a30742225c429887716ca0a9c2ec806d00ca33e2580c9a9129633cc32b8b0099f7331c67e8cfb12ee15d44ba4cfb99f633fe618896299f70a0467d890119d133f64cc8575132d33ee3e48cf3091a21dc67d8575136933ee2e985d50aea33de4db870f137133ce4d4848b0f8e21dc3b185d31355331e6728cf3134226ec4e289af12fe25ac292848d0502331c4928923124e226440a8875118233dc5b24cf3999e339467d897712e625144bc895b12ea195c292848d0ed22f8c48088ff1212225c43a8ae114ea23045b285030a02136c3d785ab00da01946794cfb999e33946754ccf99ca276c4e489bf12b2260c66789a5136625bc0c884930ed21494174828112022f5c44b885310ea21dc1d183a1096a0a9c28185d9007603d467cc33513fd33de2eb85d90a0616b401d80f500d61f8c0668831029d33d624685250b5616b42288807106a053c07980fb0a0612d444c88ae99e7049c068844d04b233c641589ea99df0ba44af896312ca258432b8525091a1da45f1890111fe242444b887515c229d446085030f5e03341b3895f12c62584292848d09b212d42d6850309b6117407d803b0152) (q (ReplayFast.packedGroup 6 0x195c52b8c0c9a0b15443d0879d048e12741aa8c350216045428f84d108d61b244504d038322185261bc16f132630dc4c24cff84a62a9261ac7a10f3a30d428d4b3580762cd267bc6d50f3d30de17e8c3699e711ac4504c378aa21e843ce8247093a30dc6798115004e28c428f804d196933ce24e855119df13a42664b2b96561db2675c39f096d14ee29d85370fd10cd61408334895f0aac3a484af0c21333e24784910fc52f9e5e3898b0cb626325d1c49b0fd526ae0c888c910a618445d182aa913f1bac4f8489b8bc221e624c8876904711dc3a1444d97ce1daa202c6250c4209140d64335866a06341534301910221e2066c49b093203344f641fd910e20020b7cce502de17ec18081fd134626c44de896d13ba14941408cab0613122c492892711322b94202881483fb17ec672882303fa276c4df8959134a26cc226896e83fb208c67281fd128625ac6558925155e0b8c3b641fd99ca208c44d8309129a26ec17481fd185d226e44d894a86130a042fd8cab09262494493889915ca2abc40a88c109b2227c3b682e90612252244fc9a1061314941844823932a17ec672866d1356227c4b4895f12c62584245852519562494491892711322b9443a88c1096a12cc26c84db0a02140c2d6803906fe0ff406580a9074e01bc411887e913f0a044d58ce5130e124c44f89b9132e26dc2f387610efe32ac492886115ca13641df8649036e0b641b28ce2913f0a044d58ce50926227c4cb8bc712a526ae2f486cf0f3a1e7c310844512eb04642b4489f99ca26ac2fd889f0ec2179c24984d9077e25d4324826b039e179c0b88b8e913f124c6558ae7050226742928cab124a249c44c881511820c22180c16f19ca227c18089b112da255c4ee84930cda32ac5e38925139e2b943b08b750efa13b449f4bc799560d9416d81c1178d0c064ca830112b92f1e5cb8ce286030c044c44b998cda188a180cce50602261a59ac0d300e2207c4164a5f86ca0b42180c301128d28965e58caa932f176c375887712461eaa180c3010ba2265a4d5c837124e32aa4cbc66d0db22b22180c493050212a460788770ff6206445188bd1246214441c84db0f5e0c040c286d9077230624bac5e70cb61d84321489f92ba2654672889f19d6255244fcce5113e32aa45dc6d90c41227e4928aaf110a264244dc9af11230ba4445c76d03fb340c47f416f9316167c17e81fd02dd22261b4836714052216174876c83fb33944c3898903fa257241ac925050e2052258c0cf13fd07f64a3830703fa0a0424984b110ee248c3f744b189621fbe3d78994896317642eb85d3092624944918ae510ea13642818501019e34020fec281092612a40fe87fb1032214441b84b109b507f629189930baa07f40c88ac1124a21543d0833305b63032258c1910502124c295852705b62dd404d8c0d055601c419a8387903e2012180c12d06ce1eac22e8807101a208441a83870a0616b40658300870f0a04295852710020cd41568c0d00720b9c038430786ca2652180c301029e0b9c60641fd93ae06e6364879c82df0c1c1af87ef02de25dc4b9894512f2256c4ba89810a4a12342ba81b912fe0ba432b876d17ae240447f83a1112e2b8425a806d00ca21d42818d130a0106e660581b912e625d424681fd046709fc43b41fd981606e44ba89770aea25cc2468525114622f426c84db0b5616b413f844f12e625d424689770a4a1fec40c8895107212cc28183a3198e20bc44884788373174c2ea897b0e1e25f20b7c16f19fa08cc0dc8cff03fa269c245838683fb12342ba81fc846726d42ba89a8837333fc140835f091608cc2ba894b136206440dc423385020d7c4de894d14be302c0c8885f110a1fec463889510a212c425983a1199d05be0b78233133627144a789b512ca26a4226c2e90502122c292876d120223fc484889710ee2b84202c8c109b20c2644485aa846708cc4a4899712be2684249828105d21db448088770ba60c245e3899c8467122c0fe8233128625ac4b086570ed2240447f8909112e2b8446084d91a22136a119c48b04660e1e4a589af03220ba43b68b99120108ce140848b1116255411987fb11fe2cd2119c88b0a4a174c67b8bc709162734679895083fb25344dd896305d20a043b6890110ee174c4428bc7136d05be119899b138e253c4da896513521494140848b02de225c43a8877096a12cc280838900ca109c0fe84d915c222ec2d5844d1135001e1d3800710fd07f629284b3084e12d4032838908aa226a0b7c48b0502149445188bd09b2136c2d585ad089e04841c387fb1032204c44a8839096a12cc280806506fe10b41d38879110e20343f18405037a061c0fe816e870f14942d5844f070e222444a886d0a06140406784251137226c2ef85db1a09226e5f589c091130e1c22784b5096601942168d0a84670d7c1198949132e257c4d184930502302c184887710be0b6c16781c117d62672184c5d30baa2674387899e84670d7c2458233129625844d88191050206e660583090ff61d3c463889510a212c425983a105b6227c0dc8865059d0c262e985d513561c3c4d6423389161d7c1af8cef144a250c4b68c0b0dd2343c1198271850e21da119c5250916228c45e88d509b2136c2d585ad089e0484683889511361fdc43685030a02032c0678385084a206414683050612) (ReplayFast.packedGroup 6 0xcd447e8185030e26d455289a705020ce417e88ad176a1acc21a8535100a33943d78493124a248c40a88690ba20c3c31180cf0cb61fac2ee89b69507269c4dd8a83154b244453a8ce50f5d2a0e19c8281176a1db448088ff10d229d418784fb0f5d299e2f38ac8923f049c1b2891f0c1200aa42bc113018d18262948579176a2bbc3d745e58bca256416d86088d0b2ca45da46098d0a17944d2849d12b20a0409383390c12276c42b891710aa0aa447e89c900be269427488b58772133a42bc9a512b2127430489db06722ed445a8857119a2694274852309920e7c6958ab913922e744e848b78ba6194c30848b58a460a04154884d80be33ba304cb29176a148c5418339134a341c4e482811a5d179634284f9024e18244a6836505b60a0419c85e5137622d448b891110aa219c53a82a9061e1eb43d78aa901ea00ec426812b154922d61408339176a1e3421a8a670a8a03e4081830f0552215443545e585020ce42f288b51222219c53a830f02561eba45ac28106722ed43c6843514ce1fcc2a2886b01f20c3a2a2c5450fda22d22f2cb290672341c1408bb50f1a1fcc43585e5020622ce54182a88bcb10d414083390a8a22cc45b88b51052007c19a82270d7a214442d83111216034c3b580010006011c32a85e50ff5182634284f90502049c19c8365176e252469d82d90afa1ebc492892310aa2abc5488869176a31e43c6830f061a148c29e80c903f2089c402881f107618244aa8cd305ba24a2669c49d09da1e0426684c90ea21d543b08cd300be01dc591851f001e344c156460985d61da41138d3d00e20ab40b186089a7b000401d82ad0c1318240cb4d3b85020ce4447857d0f5e24944918855152221a460682a9176a0c3c186822302c600ec29e880510121fb441d884b105e065c0698b45005208125dbc2db176d344e23581850b4a060c01781d2976f13e448f802b8056223e14083391a2500ae1408339176a1e3429e8a671a761ebc4928923124e215443488c1061e1fa45db888f0056047c2d8c4790b61344e63c8917122221544338d1280cf31e4563806699ff16042c18281067234ec48b891110aa219c53a82a9061e0c343d6806119fd34ee2c0858305020ce45da878d0a7a299c3f4880913d6238c69d87ad124a248c42a8869176e0c3a69dc28106721bcc129830d0d8621ac42a88fc94cf0a045334387870e01c269cc039092e136a69bc6eb139934d634482049a670ee43144d2f8552017c1dc84d09a570ee42644041892e010426d4c37876613225dbc281066a0aa43f6803b105e034a342c1270d0a26fc4ac82db176d30be09185ac976f14e45da8917155e215444c828106721db460688fd13b606144e4848b16f620541cf85d10ce61892342c281024e0ce41b28d2f0d0a00a4245858f1a561eba342c685129a13e461782db05020ce44268c370f59213614083390de61bdc12989b9136e0c342f7866110d6213442a891d181a23f43c68185176e26d2617c94d09f230ba695c925124620545488869176a1e3418685410a861a240b682271012212c1024c2f85b630ba00dc281122e244442a881510ce0c3c186816d0d1e081400d818d01a601941564c2f85020ce46178aa9186f24944918855152221a461b8335176a0c3c2a08d2b1a6320a44004c2f85020ce4403880d105e30bc5da878d0a82150c4008a67866a089c5338850985f0a0448b891110aa219c695830e8d0b2534140833913760ba468389b5185e240447f8a9110d229d43c6830d0f5a1acc34281f90dd22f9c35589b89a5f14e45da891f923e2442696c06d055934ae1408c37055201940694d298922019425a4aa391b2204a2c6c58d1545349e22e84d895cf16345738ad2978f16045e34127824e2572692c7a10f3e1b945054d238bb2175c3f34d218afa3462093c12713112f9e2f385e9136e2f2e37589b8824f049c4c94891891e12443f3486f97962b0242cc5e90c4514de0bc821882df20fc0ec4127912205bc0938994829b13d429b4127824e053442c8ce712a921660a681271a15093e127825703b1053609389470afa0532411c49100ca2caa29dcaaf10d5053641182810f5e0da41b389910eda24044848853118230dc19a886f0a76053c035814d10b20aa229dc8311066203429d8bc788a216aa0a6c06b0556061c0a64823924a2abc3b68990824f251c16d81270afa251c5e3882317ce24946554be790aa303442cc3331a3a1e82411c6e905fa1e7c3ce83330a46155c606835510b208fc46088230b5505363cf879d0666148c0a64b2d8cda262a0a6c06b055221643fb88c1165a12e42d685ab199e05342168800978f15f40c8898b0db206444c5818517ce2f1c31185e7131914de339877c824f15f44a387ab124a215419a8537024e30341998d20824f0da43d5819113161b644918869124a2184140879f06660c3c09382d08a6f0d9427c87ab124a248c4348855186e0a04690833305520c3c032806b01a620bc4148831029e249c46087ed0a6e16b2690c7a11a3a1e7a68fc4f5157134762ab8ab69a3717dc10686aa9a33122c26d4d17813224a2682c48b102930de140833700da0aa2448c16f186e34144ee857d1121344e15480f5061d22464ab889113b1343e2f386c71a1d34462f38d0f8cb2188a682cd051309342e17489909a0b0bf46824d078322)))) (q (q (ReplayFast.packedGroup 6 0x390e3aa832b0662046411c80269c830bbc17880189c7f00641f94e3d9072249a71dc4490232009a5d1c4991745201e43a85011aa61ebc22c8129007603d412c8807102227ac41787eb1a460344146887697c715e43b4890111fe24245f18bd710ea29d446083a31aa61ebc5e385ab0252096462745619c6e15846148ab71c730d343cf4cf18a12140409480f919e138de3d0879d069e2ada71ac6d506a61e82719c8cb10aa35ac3084e31890e138c2e24e2f8cca072c3224e2d9bde0a243f54e2b803e23943614d95893a36545914dc384fe370a1cac3f9072a0fd2045c051011538a608a80869c4f0b3c16881c1013224e26a1c37f1a85389608c810d0659388e2c387aa9c4313ac0434e1f89d602fa70ec4390835386e08580e89c3308dc10c4e17821a03aa508ca11057d295e16f827f14ad38562f787630c99384e15d82bf05de06ba708c57d0b5527f63e8879c880f0e8c1d089fc871729941e084070715383e26e845b09b522ae52588ab1c1d093e0df824f0c6d063e0c78e0f831227fa706c18b05060aaa705c099015538262778ab895ef2bdc25b488f911e294a703c5ef0e2636ba702c7cf0f89380e39185ca9c03124c2ba84d88b17162c3d74dfd892637f26ffc6eb0f5937f62c384da9bf7161c3d74df98f9e1f1a6fbc4930aea136a6fac5191be711cc35441258e2a166c3e54123824604943d74df18f961c9c3e34def8516124443b4ded86960afa6f5c52f0f1d37a6246852f0969379e3ef8ab89bcb0dbc1944de38a722ed26f0c6650c89377e22d86349bbb09b41bc4ddb842a0dbc1984dd98cd21e0a6ebc48d1655375633d82f4913b01ac44e8b2e96ef1234597858716ed374e29c8b7a9ba3019c3c64dcf8de22032097c36d05a204bc3d74dcd8d7e340c6e5c4310f15025e1b6809705a137263b68b8309b9182e40c874f10ee1fdc42d8901096e0aac305876e9b8f12742684dc58af21ebc281835f01920caa6e1c5d3181d37064fb8a188d0b0b7c3424dbf88b20e042014db9891a36e26dec7530f8530be2bf8c2e90e3027426d43438fda21c41a14dbb8b3a14626dcc06b150136de3fd88fe98df0da46374db5820a04045b24db38b261f1a6d8c36b18e61eb26d7c2150d551806548878b112e21dc30084b29b5b124c3fd4a5794ae0a9a5b7c65703222dbc3b54dab828a04fc1964da98c86369e3248709039d36962eb85d90fc5368e44e84b89b431f7c55a4b79891601ac5bc8b74956b13bc55a4d9f9a9a2cba09ac0c7018604d40ad4d9d8d921aa26cdc06d1b330e8c1d089fe9b2f1fec4884d9588d6147a2dec15f02b216f409b87c69b2702f409cc13902b52f360c98bcc8da31b4c36880269b230bc46c7c0830575363601180210dcd362e19982be9b1319e41fc4395872a118c1e74d8787820f0c4f64d8586a20d4c0134a4d8f3e1e741a8835314992bd63cf879d0c46046457a4d8390ee228a6c0c0df0a3d35fe363873c9afb121c1fb4d7b871a0f3a6bcc4870b9d35de4d98493102915ee2bd84de9aeb21dc42f4d73821a0cba6b8c32b04720cc26b7caa7065e099463d4d6d8352188a6b5c74b054d35a609c81589a8f351c3064d678bb20a0c40a49fd831627f2601c5ef1805359619f86c10f19358e2ec828310ed357e3f48d5e95030ce429782a9150212d26b0c5f10be6003a6afc45b026227aa6aec2d104aa0b4a6adc01707e9356632b876a9aaf1bf43224d5587762f226a9c48d0a05289e51382a88447058c111820482cf059c0cb4d518916136c5c1876c9a9f244443685009a9b1fdc40c4d499a9227aa6a5c49d0a8e13326a4cd230ff5351e466881295331b8c54c4d458ffa004a69ac01f1125061e0c3895c91df1d844774d2d8a7e2dce19e878e845308bc3c641dd86761e320edc1dd03b608a41394b358a462dca563c1c119c506ee2ef81bb0c6d299e32e8a668fff1ffc40248678cde188a304c48d096509360648310830f006c4ca416d849a0772095c49d0aa2133200dc01b1311049e0b68d34805713d4461401b928e049c19c828100560d9430489850a722ed4488886714ea0c3c3d78aa90f5a04ac140891110ce0c34129830f122e2154016880713d6212c417801b0922224406981871a59223e5638bb480cf2b1c154402b824e0ce414084a91a8a15e42c1836500ce0b6c447802b122e244442a886705522cd41874cff893a3392033c28105ce019c2bc8cfe9a8b0d9430487af12462a4416d802a9a87125426c4885976a2eb42d54127910a049c3ec89929a83122c26c4d3f89ea23ba47ac76111e934f62748d2a9a7711a420e4c6d98da1462697c6c70c412e3e11c86aa8d0b14e43424aa58cb2179c5c74885954a26444a38925155e2212689c5f70eb9341e43a850899a704fc02e4c6d827e147a633c109009a021a5dbc10909a12e760e089cc93f319540e0876b13f2338a19bc281066d2a9657c898895071b3c3d14337866e31b252fc1870555049e093895c93f70cec3c682270619252e36088aa923f0a1c52f45e580f6046a1b3c7af06ce0da43c7878b0b562f1c19d842f140513ee32a81c1066b27ec3b54127932a179409384fb05b60cd248ec53918cd0cd62f28127066a13ee4a6894b06ca182219ac5e50502049c19c891f134e0d9419a885110b6219c53a891d061e1ebc27d8bb4866b0d945418339181a) (ReplayFast.packedGroup 6 0x35a42e24f9796423e2c7ca4eaf89d23aba7cac79f0f3a158c6c24f93847208727c8c19d0c492f863758be116a53e3e0cd82b89f1b1e843ce8f8b8dbe36127c4c1a30c4d084e10980349f0f1d6c0cf8351057d33367c3835106a633327c3c75b057e3e0425e8a990f453e1639b85c89f070cbc09e80ea9f031d6c04282be9eff19745854f7d869e3dee1a680269ef30ff45014ccd8eae009c54c8ccc9eef1f3c7ba8b21069a30aa7bac7cf1c6d3dce15c8ba5057d15863ee8560947317545a286b514713dc63d68aa916493dbe0758027027a0d3410583289edb0c8c7974f6b85b20af46734f698e021c0c01a4f679ece17d42fb800e9ecf1aa435782671ecb1c0401a4f6380ee3ada7b0cf61129e19544e04f618ca2195c4a84f5f938e195c4ab4f5d84620d0a70bc32f065204f470b4f5b89163d666db876c8923123c2488a22832719440c98a4b04620a9a7abc6630e0e3d561e5856a9ea726c46fd89dc9ea3174c328860c9e9f1b243564f4d8aa6153c0134f4b8eb6127c25082bd0336003a0a7c083029d39de2ea8e769e9336143cf8f47848a0afa7a2c59b1e87167401a4f418eae111c22484d09b1f06a46b68625088e392a69cc7510ea63c92419ca6b1bf5053e6c782bd048604641ad40fb891612d42d68d3901f602a40a7806f103a20ca701c539180d321636a86aa91a31c8470147f9821a3b921a2c1451909093e16d81c10ca6174c0c88611118e234452789f70ff2216c74f8639059e0b4c12781d9054e0aac22e812d0456040440683449e7f1d543ac8649193e09ac0e74f3d89c6133279dc5590aba009a79cc54f0a3d3cde35786a904ce0862798c6a91e621ab279ac7510f7a1aa2799c6ff19861ab43e28f318bee3cbe13282189e5b15542ab8d8519ed38d671a879c9e57045c15d4f298db23c9e61e8af49e4b0ee469586210c4a30842248245004d37663b08dd899a71d643ab814319a53c8e006841504353c8620880270a9a036428d4f1f8ec219a43224f1d85323c6e14b800e9a431c6c3e54a638122348453189f097c71944292848d17c53b9609d8ee49e33043c0ac4f1781be0cba78ac65112cd3c4e3758968996319f46584f118b2e3c3e38587c29e1b09d43a14f0b91322dea784c14100b934d629c857d09162494491892711322b9454888c116f62d9426c878b0f1e38441d1810107861b0469a4ea39d463c1e0f6801885af0d9414382d69e0b027c0074f03846a09ea780c1c903e53bfe121832882d705ac1024845900221141014efd94ea21b43d787ab0a02096422c8b24995f17546574efb8cf213bc1f74ef9850e3bba77bc28712b53bd621d841c9de715d42d54ef189163bbe6cb878a9ddb25e40c889449dd705041b94ee98a42146408680e89dcf00842b84ee580a603a248ec91d133214bc4d34ee386b2148428c810d088a15c2716c11506b932c600b81f4979b09ac01a490f8ca6243a540c48d1501006e14e801a96f309fc5bc46b98d0232c2325c6b91799191e08480268ad7192c32345678ace008c2b54db98e9638b2540c2811501006e3d3801a9aab0a046dc4b6f85d22dba5bcc2dd16f1340636d8d5499f70e146804389871233ea660c4731981252e329894a9c5f1c247174d3f8ec234fa664c5f31991394e2fb8e529c2b1c3c70a4ee18ebe2652093c227024d14de13185369c3305cc70c4b0b961600d276fc07700b93b7654a87709db70a1c47944b980be12e276cc2970eb93b5e2bc85290b553b56004808695d7226457544a7894e1d72769c53917653b4619c8dd09d9f16045694ecd81060bb415e4ecb8666322a764c3390f193b1e3b1875c9d8b08b411581d89d8719643224ec182f6073a75fc17b0eb93af64828b749d7705c40e74bbd85e62ef275cc173035d3ade27584cc9d6b085c3554eb381060afa643cc870ed13ac617684eb0106320a2bdc3c30af53abe33c8c089d5b09fc1694b098ec61c1458442558dee1eb412a8e9e9d57013c3ae4c8d84fe3232754c00b010d3a9e5d887ac9d4b13b447748a58afa122c29c88a49d4736246bd83f69d4317545834e9f8ba618da74ec6b50baa2d143078333030a0ae274dc171035d3a664928ae51a313a5e36487a29d2b1ebc749c12d09b53a462458bd69d1f150c3c74e8d8a021e2c1fd86b30d513a2e30083a69a4f128c3ae445f88be349a2c6cae114ea163250dc4a514353a260d182be9d0f2494491889915222bf42594e85958a37a2741c18514953a0620c85189cff0e5c1e74e7d8fa21e8273dc769145218425a4c6c9169139e6073832e9cef1ad43074e7586720aa2739c6bf0f1531f62498232855f214c548834118fa0aba738ccbb07e52f765ee878a9a6b34d423c4e6f8a5e1e2a736c4f509d2023a735c391077939a6073851e9ccf07540f84e6590ee217c50c4e63997a017250fc4931a1a37ea02bc057143d398602f8b2a94bf0a0c52f4c37893e30da72fc39f0c412bf61cf8afd0f15192e3a8864a818f0314063804b0149397600f87e9112627ac09185b09cb7020c2664e5987ee35ec1fc4e578696312a482c74d120939564c18bf712f9394e10b86ae9c970af415c81151c95394614882b91c9f0d1c1a480269c9b0a4c2f682bd0572188c3128115088e392e12380269c9315f43d584d908ba0f12723c36f042a1c5c722c7cb0ea21aaa53ec66914f9)) (q (ReplayFast.packedGroup 6 0xb7c4b7506f899a417c7f0506d920e1da44c8506785da0aea82cc7ef1fc204f482f849d20813fe639c867d03620d5c12447efa0b20d648338ff90f3a1ee43f7904906f141ae4e489d70baa406a833cacd20b21fbc33c906706b241241af839f0c9e41ac8318034a0d70d6450d85190946003a3f7d05906b22b341af836f04ca097c821851f0a32039c18b80df0fde003a834c9df13211fbe1cf83a9004e09240c286790cc61fba82ccacd20b241a2833c3592092419a834c35920920dec1ac9067806a41962cd90430a31418e2b9859120621ebc4928923155e2a443b489a1138a274c4ec8e031375418670d87a2a0b30d64566904320b2146282fc04d208d417681489c4a0b3097c13683e10e861ee41ba50438946405e252800e996732cc4ee4b959cf62e527d2c023004a0d6a566cfa5159a416c01a904320ba416480b505d8bda187482b50178cf2410c5668fe1062e1e8c24e8fa51142146482d803506de0d7c331864f13260e7c2b990171329410e7d28acd20b6410c01a505b828a04f45915043a08641662fb904ea08700bc566849d0012410c7f04acd8cde2b3282bc29704d2414e1088182a09b0dbc69bc37100692b368268fa5001a0e7c1de8359004a0f5469b86630cf2051401a836f04222af414b8acd15a2414c0c1867d036941567cc876aa0a71d5c3d183170a3d2b3633e864f06be394c5668573052e1fbc0c281830eae147c18b89950f5e249455790290ed60b6415c4d379ca60a5c1af8ff90a3a146407283230eae1d4c01a8abd04da0dbc0c18cc9030a19e469b4b95929e27044e18dff172a2fda826c66f2099414627d8928a09f09b413286aaa09b3e941f0800d077a0d648248023209a0dd269bc64f17122b3473d8d36959b2b344ed47ef971215cc3278d370c22231c53a87ee9a6f34dc4e4504d801203a428e80352097097c13687b90e8541260a2813d0a39411e08480e8a08b008410e502593ba27545f089ce9f4b409424e8fa5006200246ca904381d20424820c3e509992b5e1408ad6a04b19bc8124af795ee1da281fc5db0c6d40f64cf85db133940ee2458972a0731da44e950259f4a00cc018800d00120ef41ac802301d240941bd4ffb9ff6266a812c59b0a393e960198297204a36541918fa50bda1874338865920053e9633c8fa4a06b2e24815c6110d7225a4811c19112a53e968128d95062e1e8c1af839f0c9e40ac7d2857308d6394c81890230cca2bfc5665023a04a365418b8fa508d6394c815859108ca11cc3d18033073e193c80a80250cc640d27d2d0251b2a0c5c3d1902b01be0c8c24e835f073e193c28c8409082e11b4230802707ca198c33e90390b8a3e940c2819f1712404c5668ce71712408a81cc027073e40d63d1835f0fc21d0c11e9031159a40d45669029120223fc4648a75207227546ff89cea0731eb481790378d72263a81ace5105b240d43b84acd93a627144e689d91bfe2b3435c503591fe40ce53a898f1bfe401c3d7503193b627743b48a291965408e3b5890111fe232453a8611205e1eb269bcb89204640bc73d8d3713a540be4e186eb138140ae6ca80df093a00c4006859b087e102423083e507d219f4815902d8fae1712815c02702b613345d280c718ce067c72850258cde4092814cce70ee140064ed89dd134a40044df50278ed22732812c00d06b210fc808501ba03625ba811c7ad124a232c557861120431da44e2501f8066400a809d01313b910fe2cd870b087d407673d89c8a03327344a890191381406e4ed8959139240660c88e7aa02f1ebc49288cb155e1da44e986b91389405613d87e10e85404e4ed8959139232dc5b7896ea02300cc0188378a01f07045f04f8f85de3e3a806c2ef0571402e4e389cf12ae25b4127c27f049d40264ee857d1379401e2be89b6a00b17cc51e500383a6060a5c4cb891386176c4e050018a722f5a7ffc57d13752bfe57f87ae9ffb1d943ae4ffb8a7226d27fcc51d062e1e8a7fbc27f059d3fd613f84fa9fe71e2c7f8c9851fdf14e44c44abf8ec62afa21fc519093a0ef421f83d508e93fb62178f5c9fd7009c2088cc29fd30a4435586cb19023c5e7278f169fcf09a41bc413b8276014c05248d38ca2234c74f4e8189463a027f2c36106c627aa7f1c1bf0dde18da6f6c2911bd93af6451885f1d793f8624e8d951fbf228428f48b389a2017c4594fdd8e861cf412d82350ce209ea780c19b1e012c362438b0c9fb719c46c74fd989c63f2a7ebc28f0ff53f5638787ca9fa73ebc3ae4fd1852a003a7e7c75905793f362f386430c9a197c0e744b18bce197c32240cb819612c27cbc7cf1f2d3dfe2f38f7e9f97179c32e8f249f9320a40684e058e1a38127e3c4cf1842021a2ddc5bb0b6e13227aac66b0e323d526f0c7051bc12a0603589711502264a7e2c25f0e8528de2398145146d3f0e3a2873d048209ea7e0c83b10093efe20c8f369f7b1c543e54fbb804e0eec2644fb99522316a7dbc4e71e761332790c5951e413ed63818fb384ee1d027d8c17b02ea07c27d7c2951f5b0a4c0074fab8d5a1aa40c082189b9f1bcc6e74fa980fe0aea7d3c34b15a20aec03f8ab69f4b009c7d1c7390e5e09227d0c48d0a4a2caa7cecf9d0a353e7e24e8b231f3b146406f8411004d3e6e3ab86b1117214da63fc34d18fd39f62ad8e7c9f330b944974d698b9e) (q (ReplayFast.packedGroup 6 0x19f44c990310eca26446ff8ea11cb6020c2918d590eb243426ffd055120e23fc46c8a751caa32e41b29007158237fc4dc502186260e7c32790210ea612746f88b150b262d8c33190a7132543160c8896ca04340845b190af8aa22c52810c3e507c241bc33e8313204141be2c987d70b8a41762a38b14a043198c32790c50b3a166c81090bb20b940864c9839f0eaa42bc810906ea15f264c1cf90a6a0bb264c1cf90af20de148c84e875d122e232c55790d1206a4172868ca7b1f5943164c9839f0c9e3b8c6f88755211a408629184c71ab32e2484e891711962abc81086b90c22274c4a981851ed63562846c519211a00c4450503991962abc35c9038a17717e40c0803502fa1c343e2873904dd14ee4bc89c512ca0a0485887690a760c42857cb15077a0d646dd851f004642ba853c98f215a428e4e2899b1ff63a4284ec98b212b301c4c750638b2211d2189c6790625407614890d28fdf099412f824886271fbc1d683129ecb0e441c784a30d5e413c4f383230a42051484a47ef86260eac3f74dc185be25925cace7b13151fbe1898391071e37043f78f6514162e547fac20f0d5d2e567b28dc10fde282c33e866307c20c4c1c6838f09460e7c394834d1fea193c1bc835f04ca097c124818513222e245ca901c9ecb198c6e08313071e0e341f08ff50722128c7b290630a412b7e56f8bf6a0c70c847fe4f659b820c4c1c7838d07c23fd43f78391073e0514831904f1eca279a831c14506be193c831909d00693fd61b78371006a166c3858474862719f41894fc586f21ca60a290a686271fbc86285511b821ca430e86590c2e151c7fa8f4d093a1f8485d83790eca00c407281450626428a394c7ef088a198c1f08ff5218a3d342a884c70a8e12746e087e11f8a43443b28379028203940a290a70e521d7418990d3852e06c2394c7590bee423a189c20f0eba1aac3948312a1a33d34867c2911c9e2b3411b819f065e4336073800e9feb43141dc8ff4a19725b4646893e9feb1fbc86285471b82154c1b8815b06de3d342a884c7088a0d7c1cf83e92196090c11b867d1fea0a4415d832f05f604ec70f50cb86e20dbc1af8acd1fe9323e2cd8715191d3fd617e864f0cc619f48058ff5041e1bfc864c6ad082e00d27fad05113221da448088c9206a27044a78ff512c92b361488acca18f0c8c29050c58fde430e3378b1486270c7c1898248a1831d9485f47c18a161f043544a95952a1da283bc4a320ed13ee17184faa17f1d746538fd0a0ef002c20c9076a17b153401350bb87c23f1285cc48b13450b9e4bf896b06720b9a84dc9a31d2227626d1c899155e426a173c9a112fe255449e896b00d60b9c1408da2a16f045c08c82be86f700c41bd50b3813224b2735c26d0f8537063378e6b0fde37042859089216542d67768e7aa16705141b94dc19b820dd2858c33912b9423e02e800e9b831fbc73583e107d20f942228523073e1bfc4f383bd093a131c2a88f4d1a361bfc51a86630cfa0d7c327908f06e63bac09b813d017e0bec007805d11f209f46e0905199ce26426e0c98d13221dac8288dc111fd423e33e86630dfe0d7c327826504be413c3a185d10eb217dc0078ff911f20b645638917211e26044e789d913f2255a847c78f06660afc0c2898b0c222334483876b13212b1e4308aaf0ed625fc4aa8ac713993f161368fc49d43061c4be8979130225fc77686b51d4139ae1ba8e6b07c2423a848c5d10c9a2e22735ce6b093a429c8488372a15f2e8407450ada0da233435c50ab952242a63c78992a0ef41dc29050a7806204f4851c8a10a4142463f78e6b07c2154c24e8033005e09b412f88a10a4203a48488663174142463db87429cd71fbc2228359162a39ac00584a320ee42442a58521028a428c2d2837b80660dea852c0330b49428e251800d00161ee43df879f214336145f2509f919e23343fb890721371da45bd89a0a1231fbc58a83e106b20d7c1cf864f2122426c0a2909d006a19e4831509d84be09b401981450b4a16dc3a1509b8fde0d6458a800b20ee128c2905099850e3d6a848c00b20ee128c290908f828a1ee43e0859b1f8a00d283bc10d027a03a2825c72904911fbe33787ee959b393c15f47efa11e416c82590990fde421456690768fdf42642b9908f093a412c3f78acd06be0e7c136836f04ca413c84890930ba21d640738411065e3d8c72786790c9e19f44c8905511fe29d43d7901aa1332b343f7904b14363a0400750978dfe1aaa847d04b0fde2b341ac90491cd2423c8489093212b11cc01a50938d521ab43ab83230a3d424613689e7001d423e28c851d0eae0c8c357504b8cde412a530c4a514c200d2845c13d001e129428d504ba0962b343f7908b20b60dec56687ef2116416c825849d13e600d2846c49d0a36417c820504b959a1fbc845905b093a0f941f084cd20be2c8c8258374a1170d648249089006a410c28c8cc108e639ac0128f30a11309b46708f30a10f286c8398518a10b00d42358e69894a39a25d3c295174d420e4ea89cf17ee255a72ac97b1caa25123f7c66f0fdd35366a68b7aa10340ec5ba892ca0ff23fc53a90589a1b176c6868dfea0fb176c7ad507b830e260a82cc98f1bfe26323f7c7ef20b22b347f0907981ce41de1d5800ea0eb1bac3d95073871e003a776ceed12b53c4e7898966a0e3) (ReplayFast.packedGroup 6 0x1224841cb89132226143b48901120e23fc7fc88c911b229d42c690830d7218344e586c1185a095450150ef81ca165428e5053a0a600d2519c753208637c42cd8515146600d2816c593205943b637f8feaa1d70a4421c83591c9e18741948aa7159a039c323820b20e532a60198ca8a1d312745f084cca1cf12745f08fe1114200c482f40598cf20162872c99d1f4b3e944e750e3857e0ae417880889b671d7c3ea8db2a1c33a444c250dfa1ba1e3a1b1c29506c543768588970a1b7026448f4aa392fe274c4aa89cd13420a1c5fb85db09162a8a86cc4e71cb5434628e90d101d1435e48088ff112e29d43d590d50dd6273c4ce8dd3136d43564ea89b91ba6267a869d0c9131d43462528518a1931bac4c649f193e225c2860c98112ee14e44b95001a17e40027ffcfff13b542fe24589a4a16b165428e81330b95429e01380811f6d37d620b8df49be7105c6f950a58afa25da846c4170b221462837c9851326374c4c4503b8a36147c2cd88a0861f04a4069430b96ea24e2128c28706150816188830f04a208127d6c95f1ba6258a6ddc59d00620c4c6f887531b76146c21c88a10dfe06224f6ccb5004d0d8e7d682f686c30c3c188836106c608044f65027850e303a810c0dd001d1eee3dd851880b319bc02c5003891626127fecfc103293fe657b810317ad3f566db8768999300d4664800e944f289c3b5404b8096003a7d5c2fb11ed3e9629c89b69def1aa413386ae9ddb1c5c6704e5592ca0b7c1544dff8332060a6acc15b1c3d32d638b82090d55323e3b18fd498731f2c0438518973b069415c46a19d92258a043c46d1141016602c8087215e2b1c33e86a0958f1d5c24e81b906b23292350c059010e42bc5b181b90f461c9c3ee86a1076a3614469c18712e11a8685783bd06b2009428c8c6d214a3eaa043c059073e193c043875709121d6c24e8b15077a0d6401286630cfa1aa43578ca51e6e1bfc380817304261a842ca8e548d431ba46ff90011f4a0afc15c805f05b21a844bf8af712e51a864f88365158e249229dc339062108762fb82130d55021e10e8059073e193c0438b15098e3d3482e867d07c2198c29d802f11a61ba45ce85110d421a946ff90bf174a1d54007805d11ee027c17d4ba58526067c8014b9d9686003c07185210ae6050c776829500b92d0e2fb820d0d5d234e3f08743046a08f411f86ab0eb20afc0c38993173a25fa29dc7e11ed21d0c11a82752191021e33e808685cf31b4208802f03122c8c0a1859500ba0b9c80a418981b2038c6474087843a016433183e907ca193c0c4853b0dd231b41ac86a1099a2e9404385730b2a430477640878a3604240268ee5026603143b290bf010d14ee0c480590cc60f841f2821d11a60ed429d84cc91a700bc1de8359004a14642ca9014831301647b48188913f0704469418980b2198c10e83e50626193c0c483b5099a2f8420b8d590bee1a9c44f803503a2009c13a826e8313264c1cf83bd06b2008c28c851f0d5232d42b980c917e217442fb8037168606240958cb9124a248c40a8c3920753bb60c3897f130632be673844c8a770e7c327853b0b2a32bc6ffc18712fe25e44a28eed12f6339c3b58a29116d356635582131966351e10480349967123c0134caf810a01f4647c2e7004d2f8628c8caf0a3d087602c821d07aa0f8464786ff162a3d344c98be10b3a142c670803497c3016418986630dfe2c547a6867d098e0e7c3278df10ea21d54355823704720afc4c88b9d99ce40a448088c910a62e744bc89451dda22dc4bd4b9d9316251c47e895c843b19f41f083e500b21bfc10e87510d521aac2088359099a14ec3da874304b63c0a29dc51b0c8e0134173cd1b001d08761f2831300b21bfc3e2821d0eb23294355835902fe1334027c04f001d087618980591be2167437f87c50cfa0f941f0906f13260fa4327875d0ba217dc44f8139173a0bdc063821d076a1334013905f1ff21a9c28f421d873e0d64356851f03f2032410e89bb134214e4173421da0a21db44808869025614ec10e90b4973b2d0c5cac4cd171701f40074b43877a0d640128fa50a3e06bc56fd05f057d227e01183bd099a123e03d800e843b0c448588992825709fc77b4059873e193c81080590eae1d6c24e84a5162a0ef41f08359004600941f286630cfa04ac3ce87dd043a14742b98995091e32e44928aaf204e1da40e08954843b03a4017800f043a26540e9848f0306061444f8b9d12a9227e5c48b94891f123c4e989bb139a15f45f0448f8ed2241c46c898f16a62632095c025004604ac2b9889e825714740748031005e04cc38e85c72029016656f90af1bfe0f9409583bd06b2147c0118cb50cc62e2c02c90211ff906264e4898313b627444ac89a5050e0704171876f1202241c47f88c910ee23644fb8611091e2d0c74f82cf03121f9c22e8fe482573f840958caf827e417a56fd021073e193c6ac85730cc619f444fccaf113e27144e9895513b2273456f86b8913f227c657cb891392260c4ed89dd196632dc4e88959050e231c0e082e31a8e293c4fb89050c71227e3b4890111fe232453a889f0f5e0d946574ea19392275c4ee8cb313d2301a72ac3e507c2171244fc981139e227c4ea4caf92f232bc4be4d599ab241746ffc519211a0d6261cc869216230e26acd021073e193c77183e50cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce4498461d80720e3c1c88a2f075a18725bfd0ad131d18761cf864f0c3a27644e989c50d6a41b44668cac8c3b0e7c3278769120223244c9898b210632b44c7431b80720ea418d461792be06444a4444d8f460ebc7bd431b80720e3c251851f01be0c6c7bd87a2863700e4251838f0a3e037c1c88a2f089a164c636859b006a0f84331861707220e7c3278b890756427c0c283a90e1a009c10382750e8609243da831b0eb9185e1d88027040e187438682750e8609243da831b0c2d2de67278328889b00e41c78391145e128c636851f16f2198c22648db930a2dfc497444d81be236c1d6844d0752393a226c64f073e0ccc2b9844c91b70c4c1cf864f075a36ec8188291065207e41d68b89073e193c6fa89d913a627344e286b90d6a1bac46388db0d2537d61488329075215cc1cf864f004e081c01a85910756435c3b44dbb8cfa0eb45c48573001a0e7c32781b120260ea41d580271f46081c01a85911ff1342e171894696f3198c01c838f0946147c63680df06262de414883a9004e393c1948207046a27a401a4b7980720e3c1c88a2f075a0e7c327867d1b7626424f4c46508e61d0a226c9e91a16277c869844c945f128c6368df51dee00d249dcb59129d185e30b875c85cf1d7c3e98c1c82fb2de449d40398cf219f47b3831300b205f45178fff0cde00e41f082e69fff394c28b8c5485cf0b9c5638bf38eb2145c5f942e7863a10e41ac8f7d1ffe0c7428b8ccb0662083c10a86a5004e045400782e721093d9e0be805906263d9c626c29718993d9e517817d007201641898f669fff317c0074f679ece145c665832a9ecf39a46368f669f5b045402e4ccb8532003a18ec51f063a1aba62ac29718a9317e2ce829901ce376c8424a2f8cfa317c0be805900723e74107851b01ca146420b8313145e0ca456a901d209528be50d8a2f0486003c2fb8cdb199600d2722c6ff1c89317e02c817d00723e7410786170d561874825817d00b200e428c84170a3603947ce820f0c2e1aac5e6861d143628bc046800e987f09ec3a1417d8cfa05f25bed0d30f55270e375898e92a7071c137417d987e270c331817d0cde10fc32787a30ae60e7c199906b12a225ac4e98955138a2df44e64951a05224044648b89195e262c7898611032225443758952987f19f461f49e99392275c4f489dc987f05f4337843f00b200e44e18cf30a3e037c63685730cc630fc14b8b8906260e7c32790131f5a0ca462f88b10416060482980270b220ed47fcd09f2146435c86290390ed2245c4e989bb1c0626827d6c39f1c670ccc4c58dbb13a627a44ec49c38cc6016461f82970cde00e417e843f06260e7c32788cf0cfa082c1948333069a270a6ddd029120223245c4898b2056431430849c39316402c4f4851482fb19f402c8039187e198c21f831307c2270c5b1903b01be0a5c7a2870d04220ca41ae827504de1d0c0be90f49387016414b8039062630e4467875104163bfc4e14d0b93a627644f489c4987f016401c908719e62b1e734800e9387016401c82970eba36ec4e1859b0f6a0f8485d49c3852e146446788a10416407a467c5190a3610e406f80268c9b0394198451593a6270c4b4906312a50fa623784730c9906d614b85f320a6073401a408d8416060a01cc679094a12742448059087e0e7c327866f077a0f841ac83d50046009421183e507d2198c28a879d0f460ccc5b18ac70cfa15843938b89036a003c0b08c3f0ed2240447f88c915c20234072851d0ae6262c4c2898d1cf618347fc8af709b2136c1178039078227fa046c49d187e1294046815b119d30fe5c4901b12aa27144b589cd13a63ffc5bec1911a161bac7198c3e919f2e2480d876911fe29d446789631e262d72467c49d0ed2241c46c8901112e23fc5c484892032233c23a8b7d012202fc4c5898514ae21040c88928919f1d6c3ab9053036e262c52b8b532045145624e866f06b2129402c85151ca6003a28ac31300b219bc331849d077a009421f867d036a0f9401183d506b20f84244839f0c9e405c28a8b892146427c8629035118e233c3fd87f721aa3eb415089e8a18b43144ab451586ba1452831c19114ad1456877875b0eae0cac62f851520a617143939062a02b23743494b7d8ae62df262ac217066110fe02c8313052210fc80a8445098e3d347278c55159940561f29014a1d7420c4c550c387762b3280ac43f093a133403e808500b20c4c1da9014a1071ad44c750158522393c01383290416003a21fd0c307ca19e421f4a338a72267a21fc6630cde01641f0831321d6193c841867d087e28ca4f4c6b913d22d12519cad1073e39a41de8423001e394c01290f31ca62b4451990f10eae14642d2847300664052878cad11ca628cc3f0839f214640c414890bb0066405423990f11dc542ee01a9053199609743a14a33806200bc38e9014887f19bc189805921d6193c1cf8ad11cd2420c0078e5317120f84148843f1b7628cc28c909f030a43dc3a890baa13f428c3088e7b213e26844ec8539137543de01a870d0522414c12e874321eb1ed43ae50a3a146271a841c66f077a108c02c8ad107c20c4c8758e69073e193c877867d205a3d9c4c5899521062612879cb89052206140d7817306520ccc4c589950c22231c4668a75123243c428c85730f56263c3758b45139d420e2459082a1e3) (ReplayFast.packedGroup 6 0x106445c509f852a43d2820c0df1ff2427c08885caa03310447294f9f86be0cc2784c29920323c2401a4f2b929610443574f17804e393c08b82c09cbb3cac0134cdb81be14824a5c2911e2e009a449c34704f2083c0d28248911309fc40a47e58bee0a5c66d461d853240620a5c01f0fd2224c4f58479029514fe29f89908b033d347cf453f8cde262c3f285811d3e14fc2a886c9037201643d190fd1b8e1f7408a8027069a234a29fc7e50b023a7c29f861d0d9a1cbc3988c811e9a252c4c6864f111132be4ad8b6f12892e6e7a6849d17de0214820494b89c6173c0878d4a8c3b263432787e50b023a7c29f861d1113251c4449029195e240447f89090dea1bdc4648a9114ea23044c4895d132631e46e68d651cb922263b4890111fe23245488a7515a61ebc1af899321f6372c4a58989111225c230ec059173514fe3f285810ae6187429f90069d3f1b2c2088483076a153c225453f8fca16042b9861d1d3e193c3b4864f120e23640df8901119224244608a910fca16042b9861d132626244a58dcb0a7d411e5918e811e6e371c0c49046950b3d3410791050d59187624e84e30a8e2a14718861d211a3a043978727020e04cc02c8159043a132c884c077001d16062c0898ca20f061c4bc51058a220cba881c6c90822120c2aa844a885f16b42d58123101a223423c83a3085e1832880c4110906112a87ecd850f451606337898b0b02251a444cd2d11111b164b690c5173e064c45b83a10d8943d602682be96e7150c5b9458185c6160432789850ed6174c47f8ae114ea43d287dce4f05222d26195832901be43fa2c0c7e51692160274fc57d12992d265a4889f8afa26222c0c581131916ce365805921f9160644f89468a7f16042c189eb101a1fa4446853f08f21e3c07e85b291d717d4475489f8c9e1da487d889f132506fe0df86f71d3d426e4d183a3213629c621a860c913f2614480864f1192252c53882e30c9e174c48388d911fe27dc44f50ff841e009a87ec6cb082215242254dcb9522232435f8dcb1ea129c62e989011192238c47f8a75120e236412a8a91112e1ea431a845b14e143ee337898a9693152c5a450f98822112a786c4330f153a3e1a08e8e8fcb1f944c74e738a7a39ca5cdc49d09c63c3201cc64f073e2e6c01c50f7846e3ae287ac7af1a320b2c7ad4a718b1e27ac52f87e8913f070444f4a5f8a8636d43c748e387461afc306489f8c72135c16a47e5931a1f944a382e3113d23864648a911d39227e375889e8fcb19bc4a7864f14e22fda362c2e90d8a2384471880900da297c3f282aaa1e704cc0838158a1e3007c6a1887f074943be2a38e308b63224c2d8501b91ba2a44603901b14754386206800e9e6f01f46e34a839e6e06ac5058a829e6f090c36785e9034636142088f36a1af148408686d093cb13ac4f250d580fe0b0285ec5dd0c69279624e89e4a03f04342904c058a4630125f7c49d010a407a435c86b124a0c343d681f917dd42ee19c8281061905b60df816ca15b085c007509f9f3a14743ad90858d3e0cba83ec07f05f541b67a68b22a0d7070416a5065883a39a2831c0df06b9418616f827f20f9414e8428a1a9d233a448324f0f8b363c3a825c32b0a1a37c281dc297066209bc81cc0e5006939e614c8e78a0632b440d58a0aa047393c1954af195e21eb280fcf4d09a12dfe14880e716fe286a80ec4a30a36146406f840d004d406e29183fb0a3140660738a1b1ae20cac2908f4d1ff2046421d85708b933fe41f5c5cb07d617224aac8b112aa06b27ffc75b066136be3818dae9ff3152485e4f85882e1c043544f0d8a8e1322773c33f0f1d3a866b88f4c84e7203442782729d23104c0074e33882600d26fac0251dcd2dfe290843b1c9e2de6553832f04ca086a551c5eb0bda003a516c58d14052736121835c92ab090c1964951894616d601a80e50a41016633180398cf200e402c8523073e193c8708990887f07044a440598cf201621f0cacd052208dc5bc43138dfe279a127c5db0c7101661d580390aa20ee47a6849d049e0c4c1cf864f00b210fc33e83e10b6a039c0078297041638cc19445b58a423dec6b8829920e50f867a6820f07c21d642fb90cd1ae10f867a686af0a223e12127c679049d0e461a68a2c849f0f8401c85b514163ffc1c88ff90a1a148c189824e87c300e42da8a0b0b3616743e783e1006a1c34786424f8ae60e7c32783ad0cc619f412789511546276a4a8c76911fe29d45be8e911349093e5c4878705fa0d34553901b12a2262c4e68955049e25aa2dac0391ffe16d41c88ff90a460e7c32783ad0cc6426c5bf90a28b6b00e4222854d004e16d42db8df51ffe0e44291839f0c9e09d43a186e92032164c2b9909b1d421eac4918a91213940661d68ff8a0271da4800c9011be72a446d1d09d13250e467fc8391001a00e42858445073e193c4f38a011be63bdc3748df5006a3ffc6d18f37004208e42b88ca50f3d368e2ce85730a46083c50590010f56368c4924fff87563fe601c831300b211147fc866f07793fe62868f4d1f0b3dec6658d709ef70a5c10583309ecf13b472d4df58b22165401a4a3385221d724e1ca33137100e633c80388637270c3d5403980720e3c251831b0a3136ee2ea89d495bf386c56f461d9f0a171a18dc039071e128c005831b0c3a147c63690609673)) (q (ReplayFast.packedGroup 6 0x1aac65a8419051e2e1c01a4a618a7e1ccc6fa851306ae1bfc68d81b1004a3e8c1048a851e8a3a046f8800f21162982542c6ff0ea21d4c3da8f851d02146c0c480348e671bfc2c987d7090e1f0c3a187511241144e29f86ff041e1aac3568417209a1d445f98df081f703ec2898c810d9a2e6a289c67d0a2516ce0108bee8a2703ec74f85131736009a289c53f01f6016474f86ff0a2616cc5c787330f863c3c5424b8f9d3e127437f84d113e63cdc8238be10b3a106488645b38ea22e3c2d947338a7e1bfc68d80590e6604946f88a858b3a28462858eed00691cce4f2853f0f7241dc00782fb11f116ce3a887550d5608dc7b945139a360a4487d8e4f22822a141b783711d2200d227bc755057503ee33e864f0a7e30fc2d986ff01f61cbc3b4890115221b2c3668c810e621ccc3598f2b1ed6284400683bd13261e341998513003213dc1f88cbb079e36f44f94513852601fc15f85f70526061474d8eb90d62105c797810b1e661f0c289875c9e671d4c28d859d0f7e09bc01a4f2f8ed224044648a4113260b647998ffb14962632508c769035e284400c84f71e5e128c20c8be10a3e042c8a54f2f877a003c1f884a513e60f3a508c07f20fa128c2fa84190d62147c797810b14213dae61f8523022e04647b58a40a0fb01fc47f8ae1001e129414a80dd00ba146c048857321253dae16c8f338ed62404548878b13253cae36586cd19020a441a4894b1d72392c83e82be9e2f43b478b8026970f16743e448eb894623aa07dc67d01f50d8e7fd89c681f714fc37f8b870d563cac07d80211f7e3ae41b18f3300120a4c17d8c229e67003c14a8f3286c703ec010853f0dfe2e1c3558eb91e563efc01183630c9e01fc84f8293221616740c4851b0ea63dac6f889f986be27e284fc07f2042410c007851b052a15cc02e80910ed223fc57090939a3226125c3cf2b01f600847df83630eae1d642fb867d170e003c799c0791f552e1e01081af0c9e01fc47b82bf001e0b6408587690a360174480890711fe15cc04888d913ee2b8468c84db133626744a4874d121d03ee795836300b214fc07d90ed004e1d4420890f90e6e3cca07dc53f01f60d8c849867d170d424e37f8d1b213d2e1e00c853f0dfe16cc79580590ea217d45c3835f19aa27e25c3c53f1be21f1465d8737170d03ee79583630a7e30fc07d909321da009c1ad87570eb210445f09066a1271bfc68d81a5228e3e1435586a9196a08e4849514785da17d47b68fce81f7261429f86ff00b20d8c88080271a36088479580fb213f3e1435586a9196a08e411b90938832003c252909f185f00d42ce851a851f1d4c3df91470a3503ee327853f0b6630fc3b48909118223fc570890711b2240444b829d09f21d443ac85f5001e01d447b82d913f2264c1af828f1be22624617857301f63462147c48b1ff63e9414790c093f327e44c64f2b86c614fc37f82911e56008c01080df21f6252c6ed83712126085c829914d8832003a796c0590dfe43b40138751082243e484987370f893cae1b180592202009c29f86ff1a36083c1a391411402003a1b1c53f06c630fe3e78f2c86c716cc6fa853f0dfe19f41b18c3f1e56045c08c914d0d563ae48a5c2fb05813cae6fa853f21da15c48a58f178ea210447994c3f8cfa37d429f8f2b187e452c01182fb1e2d452e39b867d003237d402c853f0dfe43b42b887510eae17dc2fa84110d5a17246f88cbb170f13dc1f843638cfa16cc29f8b8706c527e64b889f9128d0d8e6fa8fbf0dfe452c08b8119148245343558eb906c60afa8a6c7590bee06bc85b514b9bea3efc876835b0eb217dc0d782bf1edb01d40074b878a7e16cc33e8df51e562e1c61fc291216e37d437f90ed0ae21d442418c1d187d2e1e33e85b31bea3cac148853f0dfe42dc87685710ea21d5c2fb84110d5a08542e481251e8637c22e4c7b91eda14822d9c53f0dfe164c3eb85b31b7a2e1c64086cd0a9a17248a4c1070a352e1e3eb86ff0b261f0c3aa87511b7a1f2479a904f0d5610648a3851b170e26128a3c18906460dca5c3c5231ff208e411b82b9170e0afa8a2c0811d6d101e2e98a4b080e18328a1cc671fc145061078e78a27f13ac2644eb7893a3ada89ec4111ef944ee36a87a2a273102420683cea26f13c4176807f02ae320a796cf2d1c6922e645c8580832b20ec0ca5133842e060a72dc10f02220aea187c2810672294c154818b044600fc102830f21750e2e2758e5a851f174c43b828d051e232447185431002221c89987e30d720e2a7ebcccf1fae1f8a89ac6cb20313cae0d7817702e63caa899c3a1095621dc147828d0fc544c63d0872f0f4544be568872f1c6d44b6105819f1f4514fe29f8994811b0a5c046512b82c62112894cc812215449e14b832ea24b0994195512385021fea890c2451c95447e1038328a23b154459081b90f3a2adc608810b1fc2371a88dcc671b8d446624383eb0b8a04cc278815899c332043818ce0895f232442984af10ed1e967be87a4854b0a9457b51178d92016424e8551164614643d18e810f3a371c20887270c8e06241a6905ea22b08b43c645b3890a16ca29fc67d0a7d224e3668892a22712742645111868e069414882b883bb1b040ee510f9aca2002885c5f71f0a442a7dfc00d0bea3efa886c00f221700d4381821ca20b122c4af50f58bea) (q (ReplayFast.packedGroup 6 0x94c3a984a31d3a0afc6f8800f05f602dc05c912d209a01fc1f8802708d2112a129ca91180e148c5a288c90c9e39dc11681050d6a237417e901b0a320fec34b816304a621121b1c67d0a7e16f43e787d701f6193c4c78e471c8a0d8c29f80fb0b7a1f3c33e864f1c8e263c814890115221f5c51789929c8f263c81488ff13ee241c46c890119ce0bf45c4849d1c8e24364e0894f12ca09fc4864e479c8a40a447f89f7120e23644808ce71b46148c28c83fb2052240446e8a9111922e24815898d168a1ad473b901b0862041434b822d0dde44aa722d02911fe27dc48388d91202339c4c58a91180e368e4e7896d12ae09fc4874caf8c720b343fd4ca59386275262fc9011522301c4c94731892e288a2dec53f0e6216f407d867d223a2e246578c5f194932be88e8b8914162b64652cce702563d6c4c24c5f96c63e2c8984bef806200cc38583730f9116f639880fb0a7e193c5f783eb0a46404a1f5c4870b260fac81684f10b7a1d4c28d8107223116f678785bd0046041c60a4bef81f6193c61f8bef13252fee24b87e697df193c3b48c5f0ae6127407d8b89120224244648a9111ba230484e8bef0a460e2c4c58523093a193c01c8bfb09a20fec5f04c5f8a7e1cc407d864f0ed22e2448088c91522237484e85231316127428c83fb164600e4268905f027a1f243748a3b131d1cc607d853f0c9e1f3c3eb8731187f1da44808c2f952229844c947318a7e1f3c5aa89011522264c24e853f0e6215cc07d872f00b21f5c5c4864f213a148c5f78dc713ca2f843b483fb1202242446488dd1182262c5fdc971131e1ad435c8e77168a28ec34b8431045a0cf44c68989125e07fc376814a97df193c3b490eb0f751cc607d853f0f9e1f5c5c4873116aa240447f8a9114c22e1e4c089a316b7122c5ad4a61a13a3fec4e18a2f930a380c4c44731945e1cc429f87cf0e5e016407d864f0b662c8c5aa8f371b8e2404074808311922a4409e8df10cfa1d5417d8993131e3a744c54a2f8a4603ec29f87cf20022d52398c53f0f9e1cbc02c87d701f62d544808a9110a61cc45178993213a43047fd85130d6a25a44dc8de3133d28be4c9909d1b8e017c3d2812b11d31e248418e548e632a44147c5231b4503ee14786cd19021cc4397853f11d203ec2c9904081f714fc147872f11d2320406f8b870dfe1b3436480fb145e3d145304b879bb61d5460e4a619b7a1f0c7ce85210eaa32748424a2f851e320447480df0a7e1bfc366849d0aa616044f9851f0b3a317c20c803514230dbc3f2800e91d30a3c36486b301f6193c47449f993f2144c4c949f992f225ec2e98cae91d31da44c987bb92022a443d2c9710a2742c43c6430f8a36417c268428f861e23a488e85130a7e03ec18788e9051e28442ce85930b36016433e8035221606c41ab8739093a003c3d28a611e2d1e961ab86ff0f761fbc3e2428f8a7e23a43d286ff061e03ec32791170f861f243a8904f1e6a1aac4ef8419051e1dac2918a8491d314fc3e780fb11d20d5c3eb830f00b219f44fc859b0b3a442c0d88a110e7200d474f849d001e28bc0138a6181ba01ec265811b09d60572517c2091f4528462ce859b14223d324fcc30f1d3e23a424e80590a7e1bfc4fc8e810a36062482f8dc693f314fc3e780fb11d219f4291864f170d23a629f830f0dfe23a42cd859d0f7227e462f8739221927e67a6850d041e30ba474c6ff0b02391c10786ad1c8a105c69b4513861e127429f85131e9a3e7462f873913e61674886430f8cfa0c3a3d2c023004a3c5a2e4ca610b911ce62fa8419145d1cce529895c8d8b1d5c0738bfb1cf10c3e07d853f0e660c3c2e4ca0b16c50c3e07d864f0e66172467380590a7e1bfc3d29101004e30fc18789f90f890c3e327853f01f617243d2902912022a4439980592202009c61f8fbf10d21bfc3eb8739061e003c88585f70b3a1aac6f881f906be264c09590df218242c4186430f81e240a447f89f7120e23644808a9119ce1e9c01b84a501ba27cc28f851b0b3a1ee401a830f0d4e1d7413e899317de437a187cce720522404125890711b2214c464868109f21aac13785d1036e2e1c860898d0c6e18e422e86fb078223a441588470fce0a3418789c71346255c84d86c4861f4304434885315223fec858878d10ee3d6c360830f12bd30fe3a98c3f0b261f5c24391490b9530fe673902911fe27dc0958993120e23644808b8717df3fec4c685d31eb6243c4a447a58a4603ec327902912022a442e487a4970f40a4542c90115221e9686f89928b9303ec39980590a7e17243e7910314161e922e4c0fb0e6614fc37f85c91e5a037c5428bef170e166c5c7853f17de2e1c2ce859b0dfe1ee45cd8c2f8d561d641984befa2160dc462a4b9b842a00d2542c7510ea63e146d78c2e8b9314fc37f8ff9193a2a142e48f0f171f41343e245c98a7e2a1437f8b8f0046104480c90ed0d5a1d5c3ac85c920952e3e29f8a85004e037c5c78df1170e0dc48854b8f8f72142c5a4875919492e1e29f8df1209a105c8218520950b1bfc3a887551f0a1aa4826843b16911cce29f86ff0a261ccc3e78a611e1e1f0c3e2859d150a142c5b14a85a11200d2530c0210dfe1d44642823916cd1cce29f87330a261bfc68d81b106ae37d453087bb1e1e1f0c3e2859d0fde00d23ddc6ff004a1d443a987bb1f0a) (ReplayFast.packedGroup 6 0x9b41af8373027a2e843ab848909ea3bb2794cf2b0db22bd2776c12b1e522e24497895d1aea32325d0cf0f07e230d42908eed0aaa155c5d0841d156e00341cd90a116cd424e21e8620969b125c5a64e4d8346393282ec4f320b93a8672681f383ee07cc13b81d491bf13cc17887848117022c46f8fa31d423f4282ec2f30f09405e36e86209fa31f7c27784870efa1e142e685c50ea23a8c0ab8ff9148e210c11e87469d433e8c2778c088117264c045898c8b473bdc70c86ae811725c47d188df011641744c285a309ea0bc475087828b47022c7d188df130a168c750c75113122be629c899509163a1c57c45a39f46237c045905d130a262484985e90d8e188431183ad0346405c2f485a31d423f443ae5093925e122c4c789950bb615f459e505d81164174844c9772182260c86f857d122229d465c505d91be3e8c6004c5f9fde437a600c985131214e462f90930bd21b1c3a48621073e300262fc53918be424a015c2f10055300660090dea08b046c09b815c85630bcc015408b9f46302427a89710fa634543af88df1f461dfc51a870b0e1a2bb41b98137027a261404587d31a2a1d7c7d1877f146a1c2c3868aed16e2074c15887570eb61294251800f0346291c8228182856304f4394851b0a4210ec20e85eb0eba0ac4312408b86ae42c417a8eed0eae1294251808b001e067452386230c4a046c359839f0a461e4c48d87f7091212ca776c51b0a4210ec20e8f171dd92d563ef84ef0f0a41747514945877e11dc1f748df91be25145aa8fa3211241763ef8487161a171405d8d8907ee0e3482e50899f463024751c7df090e17342e281131ff20564018802f1d462d663a387450d9a1c725aac4ef11bd251646f87df1f4613bc3c2493985ba24ba48cc4f51271237e4c990890fa634543af8a351f461dfc16c835f0dd22bb446f82ef171224644bd899d138243944e586b509163be248ccb8914c2245c488886111ae2d5424587fb050e25145ac865312f1237e84487d31a2a28d438686e915da2e24530891702560dcc46f8815027a0fec244852091bf245c48c881511be122c51dc99b1476267a844c98921122632044c04d0212022284dc2f30f05288613e874d14420aea849c95d0502264c86f8d05122d42264b88985132626541b28ac120fb34d44c550478892411a825cc810ae2411e220874697432e8478bc00b094a3c5c29050418216044460a851d08c2172a816cd251e56361274dc7db0a962db43ce8d85087a110c85a8e9aa0571f6456c8a0b1f193e2e7c587a09c8f391c49f489d934a22744a045a38bda168a80fc49d0a8e1394264501981460172809c23d047e0afa7dfc2871de13e8e33c80389ed705c40074f3588d21fe2789cf1312dd3cce81789c89e5f267c37589a49e5b0a1c4b84f2b8dc615543ce47f98a321fe42904b4381320b84169450f9416143c36b8b429de314e47784f218dca06843134f1788da107254fca9f0f453bb600685eb17c929c62188a709d7325942e9896699331c5464c4b699ff23c8428c405380a62da4290843b0a353a867408df508323a0486b8fbe86b7281c11c835a942b104450a4e9d9caa1f2a74dc0230892434272ac03300620dca723c9a3165e25b201cc66f007139163e7911c9c730dbc01a4df186e2003c30ec4a50c3936fe36e884301be41b26dcc5e91f09368e099803498bf176c4c74c3f8812009a5adc43b0a412d564b9843f19c52ce64ce843f167128be5918dc7027a417a486ca0b0dc238e245cc2991089221e4648a9111ba221a39bc41707d6407c4f945c9882e22e22dec6c90b9114fe1328f4f0a1606e21f8c7cf0dfe1b242e487c287d732047c24039807226421b1cb5b1221094e1af87c881f70ba447e403993161cdc29f85bd00720d8c1f88a2f01f6193c1f5852318be1da201cc53f0b7a0d8c1f88a2f00720a4407d8b890c9e1da4480890711fe232454888dd11b22b8433e873704a615cc48689c1129e266c49d90a31fc6122c68c86ed1a8623cc04e8db9102124364868992945f2b64505912e921b166c27c904d110d094e39b853f06c60fc42de80fb171224344c5853f0c9e1da448089931522232432786b9180e10c412987531e1e41346f8490d9eea2b6450540398e6e0d8c88e85bd07e20a4407d8b890cfa262c327876912022324548803913ca0bec74e89928e6f03ec4c743f18a7e0d8c2de80fb0c9e19f439b83f107d6148c722898e87e316f439b83f101f6193c61f47378a7e1cbe7ba8a0b0dc20d345b343f18e6e15cc327867d205223fc57089f7120e23644808363223a12a407d83f10e5e271a1f8c64f01f619f425487370ae6263c4c5902911fe2b844808a9107e2301a39bc64f0cfa0d8c88e85bd01f6391a1b1c5bd01f62e2429f864f09f21f3c1b187b90e6e0a443b4890111922a4446e898f1326262c443cc070d722d1435a8e7708620ccc082822d065220040fc88870d2636fc34b48458a1a3a8239bc53f0f9e1f5c07d864f187e14fc1b185730f9e03ec5c4864f09522d54480890711fe23644fb8ae10cfa339c486872f931e39146738da307e32a444648b8920562d14218810515222d144648e77045a43c481543638b7a03ec5c4836316aa263c4c5853f12021f3c4c98a9111920a4433e853f0e5e016439b864f0d722d1473b8c0708620ccc0c285231436)))) (q (q (ReplayFast.packedGroup 6 0x6ac03f80268dc70a44816834b1a4a1bdc37187970aaa155c505903121c6394425280e71cf21de455082071f8a18a2371c34b15a22a6437186e501be252c5508d6f04220de40a2803118291bde2f486cf206210be31380590c4500de4c6842f0ece0d8c44486e91a0a00dc37b89bf0ebe0b9c3e98a351e1e3d0a37bc6e90cda1bac5f389b90d8e2c3c3118daf0d521aac01a823701ca42b47f584a5053242c41a281431f5900de3b38363085e222468289851326257484f86e9091617ec4ca857d0dee1bac596898f0bd21b1c58791011b5e1aa43558afd006a0e7c451811d215a374c26c8037112a18c46c382830ff522263b38363111224944c48b5d213e2652837cd71043522264c2848b085e22644ae8d0520de0e7c8808889131d42f61e090bca20319b460550f18b3a3cae1b887c69113176c4444d258f9a34947958f7c9bb70dc48784a1194220a640738ddaa1e3039462a802f0b3a439c6f850ed89ea426e33f909aa1cf10644a84a118e2e085450885f521cb1064358442f8ece0d8c217890d8fb2243471b4dc3882e1c046938a43001d34d614c83451ae238b402e442f92ba264c4c290e5132a262c4c6842f1311231e3d787ab06be1ba43f2442f8a7234d45ae8ac10afa122c57385d304fe370c40a87fb0c5e0dac45f88c7085d349e2fa8d2698af19e462b50e58ece0d8c84fc75f05ce1f4c7878f43213d336e20b8cdb07d543464d289bf217e277465b853904fe3bba858c02f01ca146c290843b193a37d42b8832f022e3c24856841d001a086a856c4192159427e3e982e71a6e345251bc4ef0ce61e124afc97112be28dc04585910cda3ae63ef84ef090e1e147208e58946f263485789850116164c51b495f811616442ca8967006a257c2ed8eb9216225a24afc08b0b2625bc2b9895f091620d257ec539112e2a4457e8dd29d4306a47504f8b8f9e2b645058d2f9f162d8a1b1c3631321302e2f48d2e95f313d449b4363931a25c41b18c0b213e257481589850ba6262c33685d113122be44c9509f8116166c2ce85db215e1744868898e86c725c4605836313093fbe44b8a9110ee2e14510436381160d8c51bc5730916265441ac83519550d8e1b1902b12b90d8e04586791326166c2ce87d30ebe0d8c85a803486c728dc1b9825f06c61acc39f436386c63fbc3c54c0b811e264229fc53f1c09023e84f808f181626342c885950bb642bc86b86c7131d435e0be8034a1631b1c0be50899dc21df2600c2f50f092c0e2778d7882fb1f7c33c84871605023e84f8c0b131a05f42e9829d011e25e4682908913011f0670c86aa811f05f42e9829d0f8234145c491070cf6023a3e0c29d030e19ec14e898b1802264a0bed0d70b3a166c2b987c112e21f4c3af85db0ba617440be814d215f174c4c547c18fa61d7c2e88d0517121bfc0dc86c90f821f120bec03513260a74858817d215e262a86bc59d0b36174c2e8903d1336434601a90af8ebe42bc85a50c1965e250285ac7d30e1a1f12605cc0b12e142be363904e9817427c4c28573215e0a044ca8c0b197142be84f8985181215cc497848b167934163ec866d1a092ef63ec8bbc981319e427a8c08880f34a42034c0f892a0f0460750a3876e009a850c06d0969427e0458990900f123440348ab8ca622aa401c6f31005356600b8d589edf00247b7508b8b52006a83bc7dd15b230a47c64361850e0d82784c0e71e112e963a88ba49edf3dbc07750358bf640d2573c3c315cd2de61488b789f4f0a447d34f49804a3d22820c65104a935be1488d6e8e6f166c39b4fe38f9e2fba0dfc653037d0f8601283e09f1f131c8734f63828a422a79fc5db1fc53ce60068f3e9da30a047684f238aa64512670c02119c1284638b8a108a770a0429d4f21a0ee3a02783c2931f1d37863b18de09df712847b14ec38bce3b0a776c6510edd3b7e2508ede9d7f127479c4d218ec6348274dc4871df533162fb8cc49c7717b47904e1d8aa2444a6dcc29d20d1365e0198f229a03179c6804c27871e38725fac2471c75216636788589743174c6db8b56838b1bbc0e2903e96db15f46284b0f8d8e36e2531c9df0ed9227601d820490d7365c86f47779eb62642287cb8910ed02c62a58e9b16d9022e5d0808b1f461f64587808f0bd23ca2047c6c90fb21e7c0dc8a0b0472280411f8c95079e1cfc3818243215e023c57184f503a61df43c283f50ea21d4c3aa80b1016e1abc0c18511211d023e3ec81b90d921e7c5058239140242bc815812b0a9608fc64a83cf0e7e1c0c3a382430666155c291808f12e20c1c28787510d5e14440c387550ea61d4439f86e90e8e280461382d90eee0fd40f38183001e0174048898510d6258c531896e90d722745fa886a984f1e141f681f68a1f1dfc3be82f507da07c40ea850f0bee3afa587c08b20561f64587854b16db2db43ce8c2720822ada587c08b20561f645d08b0f12e22b8c0c34b0f811640ac0958ba10fb23e8c4b88307161e341669286d91e521e743a88a0b0efa08fc121874707be3062587d02b0fb22c3c0c38d0513092c3e3ec879d186a1e8455b86df0ea6128c085877f077a147460a8b0f08d2118478383f29a0b2e24291855714162adc13c879f0e7e325419982430dd21c7413581ef05b2257444e87ad181734144924ba1811640ac1f88fa30ebe1f343be8c0b1a2a) (q (ReplayFast.packedGroup 6 0x3946b8832b066205cc611802302323052611c35d150e0bc4050815f028d2a1e62b8c2292a3243430e808b0cc21d84543800f0946403c5e6839312a2148438480df0c8a15c412e844908821d02807c5190a3603946d98ef18726003a543c61d1de2320400780df20862a1a5e6c90d1bea022c33087610c92190c0078709179a128c10d80e5201a327419649ef879a27ba806c29114793ffe14b90049c6700cc01884a31c6614627e8c27f12c93bc672e8e0700693a8e1e48f388c9b19140e681790c9a00d26d9c649179a190a5aac46d08d2190a587c51d182a10e4849408b806e023c2c9808b0ebe36cc3ea8f0f2099257e3ef867b20b91d9e23483ee83db0a5c81d8329066208fc831408f806e1d9c0f6808f12bd07b601b84ef0fbe19e42438785161e07b475c88df0b223a8a587cef10b2a04dc2e641ed961e00dc27786790fbe1df43aa87850ac2121c7e88b550b22165472c900f0cf207b401a87450e8e099c6c683b106513f4633c87df1fa216442ca90d70dba210c7fc80df160604441954b0f806e19e43ef84871ffe2c3c5aa85951de337747788378961f19e47e88595161d3ffe01b84ef0cf21f7c3be87850ac2121c7ff8b0f16aa164472c900d201f300405d8b030a921434721500d8cf207b401a87030e892c3e58786c721ad3c6e6528e791e353ffe2ca8e5c959f0a6456743179c9e0c5c5fa843d0a393fa63d78aef0f193eb63aa8751042a30ea7cec27b046a08fc1944f85848a06ca7b2c2d3013224ba7b1ced91ffe146a797c7531c86146a77ac23b07620cba778c25f0e893b6650d8211040e407400746d18bd2083c36886ae940b405c50286209d333fe47ce4e5d9be2039430e8c55001d37c6017803121cd34964e7895703824092689cf2f13392e5e5cb8cb8997b17b476c4ca5a24a0cba5f9c7470e7a098413d4be78f1e1e3465286b51ff52dfe13b81f49603263c4a5ce03131522ae14b8d128eeb247c4b8477384360cb2362c5211dea146a317c98d128e403c4c743eb8cfe1df21d8c24706b9019e033878e863b3a6462840758a42037c2b84037930a1d9c1b1909f07d60ec401b902b00ea1d9c1b18291131a264c2458b8913120c74178898b0a72420c778878b122e2444465889914ea374c5808b65074200f43178959128201a4455462f96da263a1f5c03708fa0fac4c2447d8ebe1f4c5b843eb931a00dc815807505de0ec43b383630522262418ec48b17120c7423e89930a723fbc3c58923122e232c44c8b6500be0af40c2860f07d6265223ec31d2106264a1f5c8a50c5e2d7218ec48b171226d44e489c71e6614e46928b5c813f0a2c3f540758ece0d8c01b809f213e01d204fc2910bee085c7b28fe90e0200d4072832f226a393a03ac0370ece0d8c148831d0ea2397404f8ca90ece0d8c01b829120560c743a880751cba0fac7b4809f01ce0de401a90531ae20cac2328bf504f619e43a043eb813e0a441a2814519a60ccc5f9805f2059027e07387570d8a2f9c2904075863a1d5c3a880370ece0d8c14888931cba039c03a8ca9042a1484208894a80eb1d9c1b1803705220ec4815831d0ea2397407382ef0cf617d403a8f6906f200d482990fb0c3a0cac2918b1517ea11f465d83330e82261404f8fcf00be3e120f9c09d1a31027e0f583f280eb1d9c1b18037052240ac18e87511cba039c177867b0f06224c3ab803100ea2dfc04f900d03e6394402f848307ce0ccc3658fad21f10c7601b902b07621d9c1b182911eca0c741f5800b094a039c65e8d050eba00c403a809f00f240c43b98df10eea4504553827b20963d8a818c2911eca32f401884a501ce01d404f805f1ca20ae42088333205b3eb4734431d8ece0d8c01b8f65052240ac177889307d612940738cbd006201d45bf809f201a394402f83330d96104418e8fad8a4626147c2cb651132245c8544cbd81ce0de401a905306562fd47c24b7f81ce1294148803100ea027c15b8e79068a2dfa04fc0e7094a017465e8f0880eb01d404f805c87d71d9c1b180371eca0a4472e800f0ea6400c1f54f658e0608547f443eb883200dc815876706c60a441f5803118da25442918573068a0ccc727844511d60efc26c90ab11450fae01a837907d6008c87d4e5d9a4e003a6f8c0e70522393c15a841100ba32f42904d05a1ee06bc1218e7897cf10447274b7f81ce12941488f9d0c3a148418a84111cb90ec63b38363213e0ec2596c59d1be11fbe36d8c3c8dc717a414881a322650ec63b38363006e1b8c1488be70cda2cb468283b10eae17ac2f68aa301ce2dfc6b886dd035637d41a38f630fde414a5bfc29116fe039c65e8b79056a01721d8c2911e860ec400681a3148e008c85b834901be252c553821106f200c420e904887633d0c1d88e3e9e8700840d58a469c7f393c01380df16f13416596803717ce19b43b383631c9a3d0c01283b10eae17ac68283b7090606a471f8cbb16fe003a7a1c2911c9e394415d81ab01122de21d8c6db07612cb63b38363006e2cb436d866d05e239341d88751005534967f789228763188421c83b09a0b394436d83b718312f9e3b38363006e1b8c14885e90cda2c3c88086c71b5e188c0d181ab17ce43ec72780271eca0de41a2800f094a01e47844be788220ec61d88445158d2cb61788778911319d41778d8e8ef30a447278e510576) (ReplayFast.packedGroup 6 0x61400882ab169624aa6facacf1be9452e72790aaa2930a444224f7b8a1a3d347bd88b89beb12742648dc709d6319c6fa4b1b8ec6358458d51479ac244aa8a2c39319754506218842d0b5544d64c0912312d944be4ea85d5138d44b62d589bca2570f241ce51258ba23b1c5c44be58ec62f9288dc023076a388288ccd611d8d132e03b84eb0995388624e84c91c42371a88bc66b03dd376e6ed8034a22715c42c051119d02146428d841101b232040c447c18d8e1f04311510d8bd2405a2e4c715082e290c2e45107893a446c28d4c0f8bba303a881c6ad046a1d0287cca110069439e1b98c38a1af09e40d281f6a1a33d34291909d0f1e3d0c0d585ed0bd60ccc5d3800e9e2f039c18b8f170a4211843a08235047e39e2860c9cb180e2702474d0010ed91e964298a910256264c6f988e90f4942c62f681a10c4542b606f8115194a3d12855c297006a08448268328a1530bb46c7509f92ce0ce44e74b6f938e25b45b78956a127038c36250839f321db2837c7630062403a30dc61b00b1419602c8fe11b1a03a2350c6a112ed418e3c789c720bb25b48628a5693df17c44f7803491730dbc45c800ea0a7179c1d98cbd19961d72825c51914363a463b18b550be63a4281dc9d3138a1ad44ec5031839612c2399c8550e6625c2816c3c907dd40ae7f084c89dcb1fe420e86c500463b92812c1cb0ad540561488acd068e08dc197500f8f9604f436285210726327a74ec7191d3940363af87d319f13af64b88993125e257428982dd1d793fbe3828a349c3b3fbc063461d893a38742648fc7108a18722e4c49d0b361c5420b85c90a4217d48664fef82b6043c08984cc9e7317a47924f0980ee133a75ec91715222b9475e84de955b13a45564e5b89da0bd2475c8eb1e6e003a704c2ef222137d6714832c87d713a41f547db852a28f2058c7db016136ee5aa83931b6534fe38986b0965b022c3b0814d1a7e1f4c878477381ca0dc42ce802f00622cb460a84a30522146c79c8df50ee534fe0a6808b0ec21f4c1738f0f0069336e1788d3e993b1c6c00783c9193d2f3672d815a97630dbc690414d8116053432685f10be617bc5d880e5028a2d6a5d8cbcd011619342f785f30eb205346b080e71761308e64d8c9d20c92f364a8808a976332a45afc37918292d6e017800f0532305251dcb1d006928e65d887aa921b43dc197464d829a15cc04587610cc2243469a8a3b001a0a5c58e80350b2a03940a2834506623154326833303f205cc0bc86e90c920efc5ad8489179a393c3f78b5f1316275c51c89dc979b2d7c4d289bf13ba407457e88a309b12d7e3d589231522264c5f3878d0d6634425adc08b201a327464d8b5e9477022c3b0814d0cc234d44869043201a28ec37e8c030ae20efc7f580df16b61654611800f08321aa43598995130a264c452898896b729145ad80349477022c821900d121a05346dd802f0b2a0394611800f14760e4c6368df5193a086c6d54a3b811605346dd802f01ca051448687610cc2410c8068c230b2a34d42b986430c922f3437481cf0a3e0fec6798cdb203a1eac4918a9111ba264c51d8b01960226226ddc7610cc234d401a85a50e122cc43ef85b90e8934d623784730c85308e0a181451a693056837833096b71c4c10a86b1159e4532598c26104ba19122dcc5b90b7e1df2133c26304ce1912587c965191a24da585c96f191a2502543d0c113490536045814d12a31f7c7044571841e1b34355414d811624340a687570be617bc6b080e714360c5c2908df500661024807431781ce2d6c50d414d811619843b08c23163a05340188b0a829b36ec04587610cc2308c58e8297121a25441af8a4501ca3c24244814d204a0efc5438571161e0c547278347062e120c13d8b310c7e1d02598c3330ec2191437481830566405469f89a5137e275c4ee89c9128214e42ea80991fde2cc2587c29700120cbc0b990e3004642dc60a45718fde2c3c0d18571022e2b32543c00905de066c5435025852e19843b086430c921ba40b88179065e0ccc1a48a47132a40563d6892315222f9c4c9414d98462544486829701161d843308a4501ca36ec58e835f1e720cbc0fc820b02e605e432286e9202a09ec0a6901d13121eb44918a9113262c044c2414d8cc22e64390814ca02b19843b086450dd2409480e898b0f5a263c4c989230d6a175480a50258cc21d84322864916222e641eb872503e13ce664e8c151937008c64d4dbb98460a5c486808b12a20d7c37e8217198a1aac06f86b3065e0ccc44fc9951326227c7f44c23811619843b0904318461c1c5aa86430a420f348664c23921a254404587610cc229140728c2306be403478487290a42146c13e82990a46003c1c986431e721924374898519b636ec80ec96f13ae27242ea90d09b771eb44c589251246122c40a86011b75336e3308761162218840f087210efd308e486808b0cc2308c8218cda9847022c3b08c231489403e2b8821b023239e25ddc20b065d2d6e5ad8bba829b1d843bf877d029a0bd443981c9033a0f740f84f09811640348584c2381ca37c400784a5184529166d98abd148a1912611c08b201a146c2908c9d087610642b8800f022e0a646528f0892a3243430e808b0cc21d846b08951006200cc585c70716152546486861d011619843b08951052e2c7432680350dfa))) (q (ReplayFast.packedGroup 6 0x1f1c88f872b07dd17e618b80e7018e1482265c0111d5e0f9402984eb0272154c2918e450995145607283711c861f2a265c4eb02b600d423f83f907de005c1df83cb09960bdc02f80a50181132e5c4899113be1db44808a9113163d8484a896d139e431452889568273127428c851b01ca00d4063c47f0ecd014e7578e4500220f9424e8033005e015429185531e9a031c09c800b00a61b1482f83ed17ca210c3148185034e41444c990df0e66245a1f6c15b09d61e9209cc0c700aa153c2a9802f0066004475783e5093a3ba420e839b140a3abc1f2870d006601542a7802f002212740638ee9083a154c074911f0272148c72281ed17ca081e2758d5a83db1efc4c841398ec6327a063c0551e9a09d42a9852300221c3475783e51c8a13e45d8836f040e1f2c13787510eaa06dc80b909f06662fd44e68741018e0be430e83ed03ee26448418f6112022a4483140c789d626444ef8515002e0fd44c583bf1395015688380119d5e00442cd859d006a132c3868cf300aa04e429183b91c8a031c5f24139876a3f8473490e901ba009c13a8fe519ad031e008805500fa0a547578e4509960ee42cd859d006a1c342b983e5093a0e2c2918f4d1ba209d47a3814f0e820b645d640559d5e132c0f68523077239145f281ed0aa604e472280110012166c2ce8035001622e47a682750996131c260852307721c342b98eaf07ca12746e385f90f4a01543ae87b50e8a11dc1f180c705b226446ac876c9b8f371c4c88ce711d1371e13a81cb16de15ac1228ca187a21d025b7c1cb110b005c0f843e58cc600e20f6c59b0b3a004401a84cb076a3f8406e802704ea07b47228cf30e1a15cc77d90e907be0f9466b87450d6608ec3dc826f036e3af23ddd0830f762dba265c011099619bc44282951e6e01f47a68f471c4122167578011099619bc2cd859d006a1c3400580090ae6391465085230aa63d3445c884304ea18a43a081a708ee22146748d599202242454888c121be44b2650c66f0e1a002c004849d03da371c03d8be110861074314802509063ecc0d644cb8022127426582951e6e01f44f2850d1cc522164dd896b12fe22144ec44cb8022132c2918e451d5e12747848be48997166c008859d006a07b4757849d0022132c7228d591b8d07b60058e4501ce39a414c836f0656326c20e40119e8a07b41da83ab077200442ce859b1c8a3abc386800f0526452c7c78e290a46154c7a682751e8e01643a0813919420f8c70f8be49c53166c2ce83b50756003c8a58f8f05263abc24e8fe10716386c56f82bb03360bea0f6c59d0b3607b401a4e21835618a26fac7050cc615aa0f6c0110b6607b4551884317a107b600889e51d5e39140f68df38a462f925d6c4771be61db44dd89d90b562eb484e4df39202242454888c1213a44b26e8c36f229107b60088dc713ca3abc722849d09f207b46accbe106070fec17fc98b1322420c7cc890111fe2a4446e89f7131e264c4b886b50baa2d1434b892f06060bfc50c41ed86de0a4489291191322420c480898b131e264c44380678ca22632008cf4500220ee47578e4500ce148c2a984c7027207b45f2cdf312020d76841899080cf00441d5800f0e1a0ee41cf8eaf1c8a1674033835d20ca2c6c5a5c9911326420c48088c9131a262c1edc651206d0d767f08c670e1a16742cd8e45093a42ac06f83b106ba09d4108ccd70999019e0088fe10756003c67984eb00ce43a20f6c4eb1942030470f801705ed019e275870d0b3a166c7228eaf06de42ac06f821107620d7409c81ed00b209d40e3874105ee0f8c06340119e8a166c24e80670cde2a8c7928ac90c4a1fbc80b84eb0d66210c7a68dc718ce38a428f841d001a06b47a68dc71d5e391400889911326277c062d0dd1915004613b8c6700be3abc1b790ad065a0be413e826300222642033c49d17ca142c0628eaf00723d342a98e450b3604e40338991018a09d4386852307b6400484147bf9ec2400481447a59ab20bdc06043db93be13ac267805f13161e9400b83f5077e32ec73f83db001a06dc14d81f10eba2cec3df826e87b7272c6128b4a818b35846fa406797ca3d3413a850b0a1a148c3868e451d5e12741b78207108a3dec650832d04de1d6413e9147073a0ccc5fa81b700720efc3a083d907b63f1c26780c500be0b6403389cb12d6276481d8dd080cf259403389c6939730944e589cf0d6a388282ec1ef167609ba3d2c7a51ec2240481445159ec240a44808b890a2a262c443905c9c43322c4e74df5a2562c240e6800e97cb166c2b98eaf093a1324710911b1b8e13ac02f8e290212147c20e800d07360e4c6fa8be517f726444c68bfb212319444c54df5893a147c1fd84c909d61c347578e4506de32946fa875503f2098c84889912106240446e898b1326263c35a86969fcb091c1228ba69993005c72c43d58b3a166c3b1870f19923d1400783d516353d1e5fa8f469bb717246ed4f0989d63c227c8c2f903dd39d633b8f9085cb0b7c172892a991b04ac4ef895d12e239d44c94bfb932226343b488ff15c227dc480885313be262c4b8895d1c1a24bc26f83c3191a2dd41e08bfb1fc9453e3b18c390e520dca8a6c65d0bce405a88fc46907261b12883c49d227e441a84fc36f223d379676c8de49697427c4bd4011a1062424413890110a6277c33b81ef03ea) (q (ReplayFast.packedGroup 6 0x18440c28b85174d01de1ab8249030a06c406384eb00ee3b7c641809105b203743b6896b12fe223c4ec40dd82562d02063c9910146420c02e890100be214c646407b81d201ec757849d00aa146c0088e810dfe0f940438a1107720e7c017905f1d3e12740ca84cd2106031c48080dd1192003c4c5910b0d663d444c64087805e00cc3b18c8f0bde291203dc011142200bc24e830f00ab16742cd8035002201ec00880551d5e0f9474f86ff1c8a12741c580870406008404285b3099a0ee41ef873d18361acc17d8a4113260ccc4c88cd51915021e24e805507163abc00883e51d3e1bfc3da8ca7010e0eac007829500fa133406380dd1cc5031e640802704ea335a043c49d194e28442688f3711d62f8464e914480ab00447a2805500f73d342858ce080ab3abc1f280111d3e1bfc04382031e46004437f8e9f1d5e0f9404382031c8a01541ab807b07560ee42ce815d05f2031c1ea800f22161acc4c5898d0ba6081c60d8277038e0f8c0fa42078f762642101cc81004e09d439f41ed990227b20d0c73504b61aaa043c08701d33abc4c840878b3a004403d83ab032a0574722805506ae021c3dc83b91d5e0f9437f81a1018e0f5400785f701d10686008807b1c8a01541ab83b9073e3a7c6408027041232d412485d10bde06144c5898d0ca239ea0cacefb1e4644a400740879d3e1cd413a910b004e003c791815d018d01ee008807b1e9a142c6708f4480f716742cd803500aa15cc0088e9f1d5e1274043807b1902009c65a85ef0bd2134402f8bfa81d30be41ab81a112022a444298c8d00be046c28b86b11dee098c359905d13f1031e06e85e480f7004404380550ae63abc1f286ff093a302c268805f17c201ec20c800f16362fea043c49d227d01562ce859b21f20042029c00b040d004602a80c71d5e39141dc852317ca004402980551e9a153c06383ab098e433c7578e45077213041f2849d01d21c14043870d0e1614843fc8da3122a3ac416c899321a2245c557899102733d843b540e98022014c02a8f4d0a9e031c1d584c7219e3abc1f280e908fe39543e587551e8e404c3a040e98022014c02a8f4d0a9e031c1d584c7219e3abc1f2849d0d8a03a4017872920de038c099800f0f963ac4149819f174a3e4c15f40e9893a0eac77286c5098e3d342a9815b17e200d470f8f4704ea0f8c3a040c780aa3d342a980531d5e0f9406388431c41031e7578e4500a627946f9805580a6004475783e5093a146428d838b00aa22840188033018e3e3c26683e70272439c7c788a100620ed41dc8eaf0eaa03a417d84f711f2386a074c8a1006600c407480dd20e6066c56f40e9804e03a40d282790012399a09cc49d0a322284019914e818f3abc24e80530022146402a88a108fe39141dc8087076a0fec14e83e505fa0a4484388cf1c9e412c8928161033e088415c8f7305b2075c13c80c70e81015624e80530716004428d85191d5e0f947228f370b660154386870b207204e4181405580a612742d980110a320fec1c58eaf07ca391402a8a2f0f961d4450282fe80ab014c2d98f37093a004428c8eaf07ca015409ccaa314090156008805305220bf424e85b31e6e0e2c28c83fb053a3abc1f28e45224a015423f8e330812412c234800f07e6009c7278161033e082c00c8221173a09e412481d705b2031e35989910eda240446488dd1326263c4c5898d20361a5c32886ef040639dc0ca884880ab127428d80e51c72127428d80e505223cdc1c585190f961d8c01a8de500aa393c00c848322720fca02ac2911db2379413b895321c2393a029c053077200447228eaf093a01547c780c70e0a021c386870b0a3214843fc8da30a4607b409c80171c3d031e02983b9018e148c09c8053018e154c02a8f8f07560044757849d04221f2c394849d1caa3b941f6421180a613042a9852300aa3e3c1d583b900223abc1f28e45093a1d8c0f68017042200c423f83ed1e6a0fda108c49d0d8a3b941f681331c3d031e0638eaf002212740298519114201541dc839f1c8a395461c87631695031e02980551f1e3ada02ac0530022127402a80870e1a1c2c2da405580a60ed4757801107ca01542a98f4d098e145406383ed1d5e148c1dc8e4517c9031e722849d0276029414c8ef51e2d015600882fd00a60ee41cf8eaf1c8a0f9424e85190a36286c45084691d2211fc02a8c67018e0d7c4c89083120223fc46489f7161e432c1ed898c818f1274467908704160a5c1948247047e084202ac4eb07ee005c805899113be3d843b58901119240d44c5405380a6004475783e5093a01542a98f4d018e210c85890170c5217ac11e800f040e1c2c23f8740840f424c01a40c7818e01542918138834326340d08b5712c904e67228eaf17c9031e02a8f4d0aa63abc1f2849d018e210c85890171e1217ac00740c780aa148c75783e51c8a031c382870b040d031e02a85230272014c0088eaf07ca391424e80c7006241bc103c1ed040e005c2fc461da23e14822fcc0551e9a3abc722852303da09e402983e5079e00340ea81f50997264416c88e8818f13ac24e8035018e3c2477441a196ae2ccc49b4139802204e475783e5093a36fc883862915923d342a781a10bd63c5c00741399d5e015409c8e451be504e602980111d5e0f9424e84eb0272153c2fc84cb01ca0dc428a85211c86) (ReplayFast.packedGroup 6 0x26244c9898f0bb614e40d882d913be3e646858e4d052242a43b980350ef21d443ab8409060506c63b68777120209fc44b8a910f1e1e2c6da81b0861f26344c48993131e262c7018a9316ad037606f8c3e818f004403b807500aa1d8c06e8e9d0e0a1f2c1b9898513260c3c48080c70cb2179c57e8988861f1d8c3b687690c9e403c3ab90430c8a072468540dd8ec6015438287cb06e201dc03a8087061e3dfc03a87050ec601543e58371006a03744c780750e0a1d8c02a87cb06e2193c01a835f1312262c42e8e030cae24bc48b8947002e22641e5847f07e60e7c6e940dd8c9e1d8c02a87050f960d7c0088f5f10ba037449f9043002e0f2c23f8ee307e50c3e03b898f010e1da4480889711fe27dc548876300aa1c143e5835f05fa26244c985391c061e3c5b2878b1316040435d8ec31eba06dc6dc8ff686071d74181852084e308dc10d407780ee0044138872f06c50c0e0738aa284e3263c03b872f04e10bfe4ef82fe84e3021c4c682710bb63e2c17fc12b1eb509c67c589de84c709fc7ad41c7901a1f8c04d8e0e81d3017c6f640dd8be607241bb4075802201d4045871b00aa28d2054cfbf132501d64c880dd002202a403a8fa3038e2614245898d132626244b880e91202225c1088dd304971b1c2f48e5e81d317ec3b4876d0caa03a44ef4249802e3a82074c0e90ed9084676d898e838f037403a80a9010e26344c9909109161da448081c70a72262c4b882870c01081e063898d04072d5c4c541c792ee26d42e9827080eb037400880a900660154508836f010e1c3401c87cb0ea21d4c0e38203040e1884450844500e9081e42186db01be3cba101c0331ec6146406f88a11409071e0e381eda12226320e3ca11131e1da44808a911312252c4c941b18d763d720c4ca47034e009a0a7c57f10e1037600880a900aa1d8c6908bb10e3609a412f8ec3029e031c06e89bb134225fc4e989c513b240ec24585d50a723be20a7cd2104d217bc58440dd8eda420c16c8cb11a1502a602a80770e1a00e43e780a91b7a097c39f8d1d186902a638687cf0f9101de5f580559e8a015403b875f216a004404585ef0ebe16742cd8667148901ee29c890111fe2424557889715c223045fc8b651a8234642d585ad089e02a203bc01101ba01dc2b9805514220d8c01c89850496122c4c489711326263414386850a722574607814f120223fc557818910ee18045708bf9078618b403d84da829f1da45ab876d0caa03a616c81b080ef01542de807681bb264402a80dd077e1d8c2f78e2f0ae6021c0c48d0b0ed903762f787630e2e32fa03bc7170f9e14fa02ac0110e1a0154045875f216a1f4c330826904be2ae42b583d91625015603b801100aa0d8c01c857301ba03a44c2814f0eda1da416c898d16ae19540d8c98b128e09dc0d481f7002e420a0a7c90111fe2424557818915c223044c68d19131e0f0c44b824b0bb626245c385390b5a2fe45b280a9824202a45e040e98022037403b805506c626142458a63120223fc548898d01d226e44be89691bc62752074c5db226a03a429c90de81bb01dc008805506c63e2c4ef876d131e004403b803900aa1f3c7c58985091623fc06e85db12e2448c4ae40e992c6448c4bb40dd91fe24044b3897b0502448c28785d11e5101564c8801100aa0dbc03b80390b3a13e4074829101ba06c40a7876d0ed20b647b082772106029400b8cb121ae07dc13181c71c7e0ca401182b71b25053e1b7829103da2e244808a911326080c4c7814f1315080e7d290c083db267c81e899d1346266c5ab814f120106c606e859d0b362a8c3f78f43229638fa0a7c651110d03a653180110ae62614125890111fe242444b8ae11182350468c898901d214e46e985ab0b5a45042278479024227d2074c0551325021e008898480ab0dbc02a8f7480ef0044386859d0b3615cc3b180870cb2179c7178db3077e01dc4c2818919d22642043c763002215cc0438f8b07ca2c7464e80dd131626144c887630e1a053c074418991fe2b846a040e981d20efc65f85d10312298448b8aaf0ed2065632b894683133d7c3b48b8711fd053e02e83bf01d3350461788a281bb1c341b780e7159e2a9c12d8e4f09061d045fa843d1cd1031e48088ff152229848978b86810f1d8c2cd801107ca2c7464e8087018e2614095898b1322263c67385d51eb5031e3b18b1d04ee072c0638b6f05f2445a063c70d167606cc13782450f721cfa043c00b00220dbc07382991c0a308c652407b8ed2242446088ff15c22dd404e809b13d6207443d806f15ee45041d340778bce3b0c32e81cd1b66410c1e48fd280bb19ac8124055941614341c840118022164c3eb90ee802301ec7a680110dfe154c6408d1b21ea01dc02a8e9f1c8a127404380dd018e003c0c4829500fa01740a087cb0ea20d6c3558e19174d037600880771c8a376a043c07b0022148c02a8eaf1c8a021c4c889df150a1db2063c0111d5e0f9403b807b0dfe3d342a98c81006a11fc20b9102810f1bfc2e491130ea241343e5407b893a00444f9807700aa1bfc888803480ef015475783e500223a7c37f8e45093a00bc508808700f6148c2a98f4d1902056c0f690f519c2082413a910b0ba21d443ac85e90a22003c3e5835f00ee01f402e80a313ca3ac40a7839f13260b644c8876d1ec224044648a911316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c4c489930a722ab44c247b18a461ed44c985230f621f0432585290fb51fe6321872b07ed1f6e3308761130e127426684c90fb601f400787bf8be21efa3edc49d05264012325c6610c951f0627487b08f7f0e346d447bb93261ee629489868f6325443d887728f6b1f647c647b18a4600443e98d2f0b911dce3b9877799b624ba3b9c773165a01d43bd895119ca0a740538777132626544c388db0f4b2b9449286008ef70a443ec8e3706961e7c55b90b7021a24323b9d00319b61ddc3b9892e8eef25444c447738c9a26542be886e8ecf161c6a04737a17e0044366466b8cd625c2399c6b30f190c3e497830f13151cbe1978329027a377238dc35f06521932335c48b072119361838970864f338c85982d482f332dc4ee415d935226c435a89ac80eb19843b0815d034634440bc80e70e421df4277876102f2039c382866102ba39342f381a31a221c843be86d90dd21b6c35982f1052618944c4832700ea15f434287aa864f13144ca82bf159a27c4199864c82f30efc19387df02f10c9e2f3866102ba068c312876107a61df20bcc15d0346344436d86d90d66198472682f105b2179c52382930ec22c743e9877b0e423b0c0db8179216e0c9c0428995099a0afc5668cff066632e4326c92315221e344c943278bce18943b08f7f00ea2624335864d01ae3394193835f0f5e1a164928ae511b519ae4c28685060e338c42f8861152224945a39009197101d61cf89dd137e269485f853900e905763b086610cd60572366c48b188919ae1d683c914fe19aa361c9930a5e26120aec5e70cc21d840078295111205743be866b09d213bc1e988bb0ec219842f3800f052a22240ae866b0efe1df47a187ef004e0f4c1e583d922022c4415986cd006a073c06a8b090fb612242528b7919ca172436146cd96622c4a335c5e70cd505762f386611e8605744218c3d004d057633085e70ec2003c14a888902ba19ae6d380e682bb1f7c3ec86610bce1d840078a7b052a1d7425285670fa6016c02884890cd6336c0ae811b0692172467285e70d8726144ca89931d0e32e2335c5e70ec2003c53d82950eba129402d8051111200bc0e7866a8d0b25cc45289808cd71f7c3b087d90b92159c3e98ce50bce198432287211a2218841cf83d30c9623bc159811b029226142d68f0b117d0c9e1a483268c971d843be87df131118b676889708c2335c4716832a8c03245c4578cab0a52124c28185010bf31e2c3c7842b01ee3d722f2c2971775172648e89b1137a14944d145bd9b4a178436145b59ac60a0c36185b38bc621da2d2cbf51f2916861c9859d96aa10722cdc1430b2515fe48089230f62276c838876c87e70f241d683f28a7f120c2bf87070a7d0e763ac875b073911ee2e98b0687530ea401a83c708f5164e2d080110b4915fe1e5847b88f60fca29fc4470e81029600580a48a2f232473b818b0c962a442ea8c07168a29c4150834110ee20145d185448a2b179c5e4446788ce11cc2e6450f8ce613a469c450d84f6096c12f8328889f1d8459f43db96421c843d140dd99722bbc86f405599223142008c01101ba022c02a85931fdd0e464c5892f050e0c3a06ec0dd072201542c983e5089e3e8c37f87c31b7a1f243a8846916d20f6c1b944698d9a248439f444f80aa164c37f87c31b7a1d442b88e9887db06ac31143e58ec62ffa101c65f1ad903764c880dd00aa164c1c88bef131e03741f683e50722080a17fc1a7148d080e00880550b263e8c22787550ea225c44c2898d050e122c2ed8f5b11e60bfc16c8d0b1202363c101444f930a1f1c01a8971131a04dc14385db1eb62c347cc43ed87220fb21f8cf991dd903761f2839107da01542c9803907e200d42408f0f0e161d1439e875304823fe428c80dd0a350fc602a859306e203948788f2f0ea6152428d43ed80aa164c5f443e580aa164c1c883d51f461c343e483db84be310a1eac7630e361f0a1e1c5e71fa50e463eb805480eb261457584b280ab004403a808b00aa3fba1b1d0b721c50c3e4c78a190baa35d2181c0e50d89049636e874081cf179c32c864280ef07246f04075932201d403b80e71caa04943a887530e6d098e0698163062101d603b830f0bd2004413180e700aa261403a8fa3131a0d8c181835f132626244b882870d0a13ec4ae89470d8e35b21b1c0111f4626142f487551326262457e89010eda420c4ef90a91a1501d603b80e7061e17a403a870f0cb21f02187c01101ce0c3c1adc98d130a122c4c58971050e2e82187c01104c6039c03b807500aa1d8c647870f0bde00d41af8f211dd604dc4c2848b0cc619140db830f1312264c4c589710a720a1c42e8601125e217c16782d91a1607241abcf6d18c10c3e09589df14d1039e03b8055061e039c3a887530f7a0d5c20b90c70d61039e03b805506ae1c5420b8a4320861cdc290875901ce370a1abd04d061f01dc18787510ea61d541ab8715193227cc5fa8a1516910d5e131805500ee01d472e8034861f015403b83038dfe1f2a131c07700aa0fc2103c17103a9071e2ea80c785be098a054c80510021fac0e3809b1ab901de03b8990810f17cc47b4077802201dc0638039010e263c4c2848b040e26344c985db131225c429c80a9050e1acc3bb8d4d10d6342c1cf81b1835218a2043c01100ee031c01c8087061e0bf403a8055131a) (ReplayFast.packedGroup 6 0x30640f48bf2963f1b6433687d91e4d247648e879c95eb1b6433687d90e8e2bd436c866d0fb21d1c3a8877d0f3a1e7c8238119004e0f7c1218c1895eb2c7c57a425d84d6097439f47ef8cde1fba5c3c3b30c4d2e1617690d4970330c42be801112dd215e03f885696d338f42804b638bce06a41018a990f3243524bac79d12ea1e7a5aac27b0e811b96372835106a62a645aa46e58fa21b925aacc2913f91b963cf87a10dca30a203cc079001d2d1e2cb8b4688e711cc2c947d58ebe1f543be4b4b85e23ea25a4c5e90d8e2e625a3c599006905fe78d8ca502fe332a5a0c2f31d492cfe26488a10a392cee2748f38853317a44558817080a0a641d9800e95d3414c20247b98cf21e0a3cacd4f0f151c063b08cf88acf27244e8895905b6159a05cc6c90172264a2b3c27f173e2ba450b43e785220cba05cc0b90dfe265205cc6ff0dfa1b2464086c70d361c0c38080350f2a04dc0a2813d0e4a1c8438f869d0dd21acc1af898d06ea29a419781d50eb61d5414882990a423e1400780b90efe1eb457889250a462abc08d88d10b92337c4c5808107e102e63aa87b90efa0f7417a84f309da02e42b3811a87bb07c41ee83e707391ee617b82f915e207c429180b702351e5609b81450dd21acc5fa904911a20ccc3dc87949637245c488886114ea1ecc58547b986920dd23cac35f1312264c3dc8ea70f2a27244b789d1122e174c13f8d76961f1aac358843d083524ce26c84dd0aea24ca577c445099d2bae040811909992b7e43a8a751b8909b659685670fb209b2567c32f065204f41bc426d930a09b45718523165a159c1b1884992ba2e0449744079192225c203426d8ae62cb42b388490ebe1f0c3e3826d06e228ac01a4aa38af22eba542ccb9132929ee4a4899b133a174c329860e94f33a147374a69842e449a531c5291a9e316a43cc5dd10f129663eb87531e212946250849f001e1d5c47bc3b91ce91c4e0cc88f71bfd084e1e483ab07dd073601a81cd04261c4c1374a419e763eea51ec6230c4206ac1dd8026946f0214517c55d099906be12281ae94531d5415c4a258392060a50dca7515c21ebc1b29080935f17c4895493d93b624f44d7897f0b0e124c5124a19920223fc5488a750f163d4a50ac0d90a3d284659d81f0940b13cc6f349f98e121c1c01a49f5890e172a4f9c3cb197d27b62f78d5693a71e9c6728685197127362f78cc2910b22147c849cb810a009a4ddc98d135b19544a348cf89e2005c46749a9891a3bba1c3c18b000238341538101070d26864ca897b8022261a4a9c2ed002e19dc0d490a91c9a3a845888295075a003a343c6870a01252e3d582590f5d248644c89171bd524762228af48eeb02443ba4915a15e2052486ce550f8a11cc3e344bd985612f47c340ed806203b480c43638fb20d8a454c4c9099a111c323436386961e844548363002215440a648a986961e7c3d08449179e0a44004877b19ee009c6b7804d1e911dee01081171c250d8e1a5879f0f4211245e782911c2e08ec615802706c6045c0b98e128c770a441a58f831cad18de177894705b218dc1a5877b0fb229e231bc8db11522194497809912e20a1c48f8a1905a626541af81c10ebe1f343e287051319116e35d878a85c72b4c37a845b0c7506ee2718d7c82db0d2c5e2412d91fe27dc0e082e3120e236432a86370e960b4c167812d0bba18ec0dd87f50132026c6c387e31a8a05b247cc65f0bce192247bc23503e123d65e388eb978216b2474c76f11cb176c6db48cf890e19f41fb48c59bfa161c5fe48bb8cf243b43b081f6914b13bc45248b98a1e2312452c6791af9222636c8b62910f12542f088768e77113c3b942078cf61e0a0fbc4ed002e426c57182f30ea63874018802f1cb21cec658820703ed21ee08c856e90e3269429c89dc900f201c3d5486f866637aa227c2ef089d217600c83f88ff30c9c4308c928fb724943d947b18eaa408a3d2ce59006233742e285cd022605623bbc76109de19cc24387df1d7228dc0198e411f8611c41fb45bd87fe1bb434845b5893e0ecc2688bf50c4d01be32b876f145239da01eca91112e12346f5878b096608c4080843310021fb400f882110fe239401e806f054616d42de8876807b000c01e8e8a8b6b225c25984331a5216d43f1464b888a15b20aec4e51a9501d64a889890c9601d42b98fef132901d63bb864b0f6201d43308761132a00443e98705013205744c38df70b56228c23b8a910e7a1acc62d415d917a2a4445f8ae50f0e137c5e183bf0f16300c0bc801102b9192e03a864b0afa262c3d3844f0c960bbc3c3877309d2390417882d90f6219843b0885d0f1e301c199886f124a21844c785ef0dfa19140db87a50c9a0c9a3d2c4e91572113c72082ef12a201d433087610f4a0a44004807d09421f6c26784cd1c261114010856c8f4b0a446b086450ff20f247b582bf010a1e944c7486f8f5e1eac65c898f06be1ba414885ef0fca21ae6518a7b001d217648b891b15ca23044978e1114b2137a325c44f05de1e9c3b984e90c951f6e6828ba6889f40344a8844f0fb62622424cb2d19c9113e66d844e8f4b300c37e8cc51de2330a227c44f11ea40344a8829d1312265446d87a5130e2b94596892519711f6e2be89948f4b124c4c9892f0f4a2dd23e0c49d14791ed666889dc8f631d844a887b105de)) (q (ReplayFast.packedGroup 6 0x245a2dcc00f093a3aac2674567879615ac0f3831788fe0fda136c26d006909be0a686691bb20b6426b8b41093a00dc00880330396017478f87591ac216e44c98ca904ee0c5c1ba856704de0f5c50845b9893a057480f854718ce3f7a2b3c4cf00be319c308898b131e257435a862c84db35842f98759006e00444c984d7093a038c2528573028a09b460a8f8f0992148c06e89948abf057480f854722850536008814d0116157c2b3844f006e00442dc456785e6159a2dcd01d0c9a262461789231581159e2798dd88abf157c008814d12ba19344c289390cd51296252800b0062424a2afc44f0115135e3b08a7c87ab345455f83d51a6d129e1978ca504350fae13481d287b31f7c3be8dd50f010e464c2892f12ba2a044c3430f8e2a1c5c01a430b81ae0cc214ac93912b909764c98c5f130907ae1ff8f7882f70514486859282b7161c4c340ed9e6624ea01bc679006d014e2498986806f00dc3ec80ed1f1a014c12e408f95822532029c053156e1f6407687a1022230447c68e370d922bd43a98cef02561d845c4875f0c9a023a01bc053156e1f6407687a1022230447c68e370d922bd409580370ebe1d843268b890162023e04786cd102a24944ca8b0303d502c63a98cee806f1f641f580b102f612240298ab70fb203b43d08e3702b61b245de8f8d02161b7c01b83d884db334c6b04037806e147c28d846b083a17c460b40b182f61f643be80ed1c6e014c36484e50d9a02c42ca808b0b2216e44fc8b05006905ee02987d901da38dc0ad86c90efe0b645de8af50c9a05ea0adc7d90efe0b645de80ed1f1a38dc0298ab70f420444364826d1d5e056a136c26d11a228d2136cb470b72306a0adc7a70e6e00443ec890d02562bd41f184a70e0a2e2440c883702b60d7c4978df90ae62dd20bdc39112e1056e095874f1312206441b886512660b4426b88da81db014c37086c915ea1f6458b8c2b01da1c940ad875f0f8a1f0c253825f0b2609ec136890c82b7014c55b81170dc230ac5058af50d922c5c5fa815b04da05ec5de83d882f709b432686cd15ea1d543b080b5171204ac40a892503d626520adcaf500a61b243708b171416339461580ed156e045c5fa86b30fb20a540bd815b0eaa0c2a0bdcce50d9a148c18785670efa157c0bd456797121b342e0856712dd17065c486cd10ee23542b3896512d2250c4b3865317ed159e2b3899b1b3e2be22b3c813119a159c30b8a7a8acf20643fb8813119a2cbc2b38b9f1231159e27a89288abf1d54286430f84fa1434095429595ea014c36486e1162e30ac0768ab70ee609ec12f825b1c4a234a076c0530dc230ac5058af50d922c5c0768295177a09b418783d993a62652187c0530d921b846158af5162e0a5413680ed02b61f643bf812b177a0b643d383d90e6e0f8c2538705171221dc45188db0ae634541af830e894f1f140a287c287c700d42c9870d14690f6664b8a2a852b03b40ad87d904bb1df43bf84f505e905de0a287c482b71f643bf82d900a61b846158a0b15ea1b2458b8bf50a462adc36f836316e22bcc0ad87a7121a1cdc0bb841f0eb21d6c1498295001e09743df912a84bb2e2413e874f103221943fb883713122ce45bd8933073e0efc1ce415b8ee62e2467286cd02ee09f40ad4177a16e1dec0bb84a681db014c55b81170dc230ac5058af50d922c5c5fa87550ebe339418580530dc230ac5058af50d922c5c3af87610eaa2adc08b810d17ea1acc12e86cd19ca2bd45c487d901d90c2e5a5863705750976366875f19ca1d843aa817b06560cbc1af81f904ba159c4b7425d8ec22e243af81eb124a248c40a88dd04fe25a4789869283d71d7c672876121a61eca0bdcb890256056e40a8925150903b61368ae3132a02d409588151032249441b908106160d9483a8cd8816b0bbc15d40538fb21e743cf81191732014c3af8761016a293422280271efa08e4121823f0c9a1d1c39f8c950dd203b488e84c10ab6131c6728c2704ba1e1435782d91dc20f8c38e87b303e200bc49282f502b621843ba8e1e81db111404784870ad102d602987610ebe1d545cc87d90f3a1e7c08c817b004a28c4823855f0ac6110439e826107b20d8c5f982ef0f0a26540768bcd02be00c405a871d0b460af2076c75f0ec21d543a983630fb21e742aa855f19ca193437487b3124a2b9444c82ef06c61e742b185550d9a157c6728a310f3e046429184db09b202441df8d0901da017c5b2898481db098415e85a3033607ac38e800f017a03b21ecc7d902322fcc136835482f7014c3ec879d0f3e046419980271b0a3df411f8747090e05ea14dc12b122a263212ec25d03aa1c740068bd282f71f6439f86e902561d7c326875302f615a467284e90f0a133c16c8ee100be1ecc4928855055225720bdc7610fb2447401b405397321f643ce879f02321dfc3be8b1f05b2009c6c28f7d047e1d1c39f8c950b821ba427a84e907b225d401b8c030e121924029817b0eba410c43982f482f705ec14d4053836e004425280530c9a15cc4ca87b3124a2e76430832697331f643ce879f02321d443ab877d163e009c6c2823f0e8e1cfc64a85c109d239b41ec8975006e300c4fc87091ac2334c0294b1f8fb20464012855f0ac611045f9826d16e20d5257ac7d90cda1b6457a8b1f0ea21dfc3ce879f023208fc01384450882) (q (ReplayFast.packedGroup 6 0x3f0c4ca86e905351f6e012844917e51e9674d87df090e13bc33c8785090a362405d85cd08de15cc2e7877711be1f546f38ab5011632ec73f87551dc21b342d3800d005e051409f84051f861ba438e829b14221b2c721429b8c9a0a6c3ed4777890a13bc33c87df0f0a121c55a87530eee133c05b8d888eef1f7c55a87530ea219e4439848509de1e1424387d507560ed43bb88a5016e02ec0ae8fb70b9a1e9450ec033005e169a3d2cfc308ce106c5ac871d0e4a08d435747779af600cc2388fc2890b121c3ef867909de006445283f9071a12143bb83bd10e61e923bbc7df0cf213bc41f87771801284624387df02fa3e743a349e58ec227947614a0b806600bc2c98bb093cb13a47e583b901b605c458849a18eb217cc2f88b8b010d23a644a8ae11bf9232e2f885f3171522de37e86aa913b01e484747c18f82329428d851f08d600d23e0c0e5143908a619f82291ad518ee3ad84c88b6b195447442c1857a16d416045898aea15f44d0458589263f5216bc071000222720f7c5850b12204205ac7c11659016605a8059124902d600889951422022a02cc011132a022c4c6886115ca016480f89890afa29344f28f4d125e026426f8b75016a2ab4177867f034a38245148971047e316416b40b5928e0b840e0890480b3232c4c68011132a022c1cf80590a46131c2a385511312264c2be83b90756262c7d78a1112462a443c78333016a0afc4a38185116d01664c6808b093a3d9c52a8861093a00444ca892f01320ed427483ab004e13347d78b8b0c76067c4b88a0b21b60b5c15c8e4b05c206dc11f805903dd295624e80850aa633ba31dc291093a00441da8e4f14aa037c31d832a94ab0a4472780271b223c1c105892f128e0b8438d809920d5293624e8a4589d21322508c49d16fa32e43d788c706be43ec20886cb0a9e147c39c90cc94170b6417890db125d16d63ac85b51f5d280e505835198560d445014a0b8fee282c54c808506a6134430f83b31025282e5088a0b153e17062f685c094231fdc2688a0b877643f2501c56518562a640d58a03057e1d645c38fae940730ac0d585651532131c3138e3b0b8127be2948ee693a72d1c7958034939b045419649b184760cb24d5c5351009014e00880528fab13bc33c87d48d1b14a42498a630d1a3bba4bac7df09ca1e1209ac2ed026925a631c82570c6912160118485088a35a24a1c059203d0c1613f8191037e21dc24481d882430b2443b40fd8aea14a448088ff12122a4457088c10f1e08c443a849309b603f42d688770a0604840218801060a3f2249dcf3b1c61119629a8c7687ab1f4c3b083d508ca2e3a49cc7d7183a2d1c3e1493388fe00d2494c76d14ee388a490c9f9157a15aa48ccb150b891b16596849d0d892456297803c8b670a242d948eb93f21d0246dc58f1d291f265a387c891ab198c23f873c8deb2b4c37a8dde82a3048c0a848d38cbe00e2468c76915263a3a097c2df04fe04ba466cb65096634a46cd48bb994e2e2a439c4e51bcd21c62768ea890ab13a455c41ad82e206b241fc66d14a917062f58b8a8b4b17042d28e34906f13b43c144af831612bc6b148198cfa306a409cfaf057d1fe61d38c6508f11fde66681a301b51f662a1806980d22caa3dfc76d12022a442a08f0d0c6d1ece6e590411405160e2c181230b5900f644b803d1bd11e461428065055512be3a4874d095d1e0606d875c8c0315f4300477d92be22ea2dec00d0f7d09862ed85bc834309840d0477b81c22d6a387d043210d128e37e89cc8943128c4f740ef8e1e2e4206dc49f01dd003e06d800e81ab035400740e181c2003a039c073001d016e02d800e80a3014400740ef8942003a026c04d001d002e00580ee81d7002c07540a180160282004c00901d51dd636189868ee702042ae8afa83e716240f9472d936215d44de472b9e3a205a38bc67514a22cea083c111020e29a2386d0dd0f21015e02b80a085c324bc17089468dbf044408782be8cd721c44df46499c9a01e415d463f8916163231dc011194a29a47e2463789162f543b6429f8a5e1d345958de9053e2482255c3ad205901f608b8c2b0aa201f411b863a85c71d243c584ab0c1901ee47f807b14ea252a07ec0fd020a16b2139c5291545076613f85d305b6194c4d541bf8ca6070441f885f11aa248c0ec812f037e0b8c139462d805e2b3a30bc5c1069a2824615879c8b831e842b28cf68b7315f444a8897113229d42c688bd17f230b44a588ea8acf2b2c153455f828a2912289c49d1e9a13242668fe1076a191a09ac0830269135e27487b885e7135c4db414d8cf6053427287df0f0a053417982ef0abd135e5e589be894b43241fbc14d09d2038a137c9f90ad509b613f895c81c70534071826f0e121c1c136426f81c619a43b0877d1bb21cac13781e70c7e0fda137c669029a038c3b0877d0e56084c39689f91682135c324826f093a1d74252800f1f8e0f5c7d8426f8cd2053407187610efa00dc008872b042627e45a089930dd2135c24e8573028a04fc13785230a263ffc5ad45138c9a2c6c86f426f893a40aa071c14d1bb20b6426b86690ec22d0424e826f0ace00d413686450c8606dc0e481e50792003c07185130a8e165459f4513801e004401b89930b720f443a086b31b1a0ec463d8e790c9a170435085130ff2260a2e0c64d173a) (ReplayFast.packedGroup 6 0x133a0b1c5e907d903ee107832e81a717d420c87391fea3fe2030cf4d1429014e27187531565011e0138f3b156100fe2678aeb0c9500a620c8f1c8003014c4ca8001008e2a4419c878f10a60a748458ce70036018407d400195220ce4126878f10a6075c0008db9066d00065488ec906721e3c21a803f045e21a414087ed02ce20bc43b80d306d207e4014800104c5034e54883390f1e00fc43490bb15ae058c27e8028808f09344c84029807e2a44764822f06721e3c21a88091096201441d87ed105e21a41408197168a081402380d3005204a410e40fb866e0a0401f8a9106721e3c764843502ce21dc11785a910a60aa425681f90a89018601f8a911d9208bc19c878f086a21a4429828101f60d941748ad705520cdc7158253095a01820fcc03f15223b2411783390f1e10d40fc89aa824f428c314406189fa151201fc85305020ce41568c0d10d22a44764878f086a040c03085fb007e049c3f68e2b105e208411382eb10ee1a241868311025200ec11180d2844f2a4419c878f1d9210d44298281055a01842fd8103024e38ac01f8053049a21a411389da84a72a4476488690502089e43b83650d1242ea093c8530672303416f8a91049a0a0443489fb00a60d944ed403f90a60a0419c82ad15221e3c0818ec9181a21a4256803f024e089c4fd8311025213f4069882d103e094a093c03f095a040c21a87ed1042094a030c85305020ce41568a910f1e040c6068061095a00fc093825385ba01c2093ca9106721e3c764843500a621a4140881b104220a43f68d65044e27ec4e4831106d213f4069406190a60a0419c82ad15221e3c0818ec9086a30341268877024e0bac03089c51b4a443a093c28115223b24875868110a60ce41568c0d049a0a740938dc11389088e6f58070824f2a4419c878f02063b2421a8869050235946b187ed101220bc410884b05ae08142978a911d1e0ce43c78ec910d20a04256806510ee034c09490bb15ae109c09341f995220ce43c785351d9210d443482810a7607e210ec223217507e60b3887680a7014c54883390f1e3b2421a86b308aa1f5c00888690502261c43b85d1116613cc4c786ab03f20874129830c843b0a0419c886908aa1f5c5488ec90d66014c126899111661e3c21a8011130e21dc279898f0abe1e1c3ba85230b2e166410e8c2701b6180a279c5e30d7a13ca459c6ff0e0a263c479898c909b14bc4cd483d8bd2425a3dac3b914a21342279c86911361a24279453b89fa2e8c0b1853a88ab004454883390f0e11544d387bb0f1d180e6dc88b28abf1ab435481f90ea22ea418644f381960c4222aca91067229b44c4425d892623ca126c24d04ba2a4476490eb10d21acc22a4167845e3f040b344558ebe1f543e98aed0dfe1f141af8145217607e4356846b07c5097612e8011049b09344ca43899a6a157a12ec339049a09741c487d50f0e115427485c888ab2a445da43899522225c3c389b30f6a139427989a50a5e2a1a12ec24d10a62a4419c87870502097433690890f060b64764878f14a60aa43598523030a017c31187570bce133404587df0b910976770824d84ba0934272885306720a043ef8389131619b43c282d914a60aa40c2805f08a90e26126825d10e6263442983390502174c43b86030712251a301c4e5053a257c14a82a90926017c6a5898688ab1394336883f0ea21d4c5178a46849b262412e886915220ce43c3828118f23b243c786b3086a148c22a85fb0c0606141178c191692202441e801b03ae065c3dd8163049a3f82301c455067209744298c0d05b222e222aca9106721e3c764843518f221a414090eb0d021154715836513f51156548833914da261c5488ec921d60ce43c7852304ba214c140849d08aa2134156445595223b2419c878f0a46097424e8d650d0210d463c8a6d10d20a040c5860310121fb4425882f040a032428d857306ca20d485d804708a91c0616e8bbe88ab088c213c02901a509762138a910f0e0a7417e825d130a022c429833905021f7c3808a0505b22c9c497442795221e1c3ba8bb4874f17bc45b438985b623f20b3c60302cd0e0e29a8edc86030e0c2808d41084e0e2422a83a706020f1225cc39f0971293678e832e85ff3d342a982fe8e1f410c3878cf30a3d28765488e8e942b31b42c985189423197401c4a078bb20a3614687fa8f6b1ed43c789dc928b410c08c8115142a106484748df8a8e03942ca8b2290f7442426747b9801a17dc13447a5848604540134777a086433428f913d0f81056e0ad87aa876f1b1c2f48623076e1882367ce190066309a1dbc8b1076e0eb413445cd96f60e7c2d589451a81168e2f488590d9e168c3108c27076e0eb40198e1904d1127e78e875c890b3a8c7d7446d89ea0bc43dc444d893e133426480810daa11320b7c1c105b606440ec816e88cf4424266429b852221ac10b8a0714d109a635586af08da106a0bec3290e5e2b3c1348644817719e43ef84870f4a02ec012844717e502ee3d28777090a13bc33c87df0f0a121c14d8b030b8a02ec0aa815719ba229401a838d02fa210c1de429b8f4a1ddc27786790fbe121446f8487006e1f546f38ab501161d443aa887b0ade00840ab8bf30b9a0a6c3638a1d1f86119c38e429b80422fcc1de8d8d053600346608033192e40447ce429b8ae61b342d3802f068a)))) (q (q (ReplayFast.packedGroup 6 0x30405f81e705ed060607282d31646154483680111e3a35c40c0820f0c5a0ccc46f835f0a4626544c983038f1e244453a881f0f5d0b4e0c08f1d093a05140a1884508aa31b20c0cf1d01ca00c424e8303028a0cc43bd818105a602c43ae42d3893a3c740188303028a2114636841d004603943bd8fe1068a134426482d3066600e40728aa10106264c875878d122e2abc1ae42d389d63b5201cc0e500621274169803906123c7421a8d7106621d447a6906d18da050c22a841d0ef610f40b9842e88ab03941958d71082231544a2802686130c243638a010e72083c7a64309876617ac00682d3007203940178c1505220c24185906c8613405c469830886170034017849d1e9a086c63684d11b5610347be8e2c85a70394017849d016232f41698f4d20da31b40a2830b09a210d42068419004e086c08a8daa886b32f4395877a861712741d9872b1fc10b4e05880e5093a0b4c1d98f1d0e561ca46b842d3893a02c465e80e505a635c43ac8291202e19d4184c9550c4e091c4d842d3893a051433682d2807303940a2906d093a0c2418582d300720514072906d06124534185c0e5028a41b40a0849d0c361ca41d986c71e3a42c4847430981ca0514591906d093a131c50882d38062405c88685eb06050aa635e86bb100108ae2848505174614ac40241d9893a1f020aeccaf09b905363aa8add0352210c85b86df0b9500fe01b8993029a262415480a7029a1d7c01b80b119ca26543b08987131a1eec249803f130a16e41698de912ba057402f82f115ca13dc199878f09ea19e448d816f9182173201fc0b1006e1eec3b0898d05521d7c4ca875309da00fc4ae827f0a1e1df44c5894703220b6c329816f03b206fc1158566807f0aa42768037029a02c43aa8753007d0aa60a6875f006e264c0588ce5132a1d84497898706122624294898d05522572184c29d029a1d7c05889950132261c4c48df715ca249430042ef892602646fb8ae502b900fe6c88083007e3d9a154c27f0926265c5e182a91146174c548887508a90ba645f859885a70ba42498ae704fe303c15485df0ba60c243f58c2d12962042154c493143e21dc40a836d114622f44918bc30b31082e249896082bb22bc48b89250a06140465585f8829b05744c2814d02ba02c43af8995006e1dd4105895d16ee1fb4497420b89de1f7c33c80bb05de1e120aec50f02ba02ec0fbc67b05de25d20aec7ed0ec22634857829502ba3cec291875f132a1d540a6895d125e161c249827f1cca20541af864d115e2eac6b8415d8fda1d842728753099a017c0a6849318ce26344ae898b052a24bc13f85d301321d3c13f875f132a1d5442d886505520b4448f833306be0cac4b8414d930e02c63b0808b0ebe1d543a9875101621a240ae901f09ca07dc7f08f8f01ca082c4548247048a08ec194814d186e01347f38182829b407c0a683eb011a41e2105c761011602c480f868903ee3f84272815d1286082c0a680ba841704243a98c37148242c402641f781621d840fb895f086907de3f687610116407c3448753211a35ec00c88a481631d840588059903e0162058c7610ebe022c287830b12ba09fc33f820b132a07dc14a898b13122634497881f0ba602643808c0f12e202c43748f6916ba0474492886115ca205416985138af61cc2185c7610116144c7a6820b0ebe15440c38971041e148c4ca87550ea215c418586e91ed21cbc28583331cba0d7c75389928a271d4c3b0808b09d21334105875f0eaa00dc0c3897101623da4072905b0c21082e3b0880f0116143c40d875f132a082c291882c84171d8404584e90a2600943a984c9099a3f841d58f8f009a393c105819f0ffd203e3b0808b0a1e206c33c84e90a261d7c4ca8753101e07dc0c38971105e20b42918813099120b6875882d0f1520be33c8761011613a43af87550ea200cc23f901103a63e746b8882f07de0eac866820b1dfe0232417c47f078e11c48668741048a0232407c7610116143c40d90eb09d21d7c4ca880f105b2444414ca7510432df440fc5891311203e3aa87530f161e34291833321ba203c266481b806e264a409c8a1142902c63b0808b0eaa1d4c3a891130ae223ec7f580df0f820454058480f98ce1f02225c3b508950c2e3aa87510d5e1ac464080b906163da23ffc75f0eaa1d44567905718951fb64af80ba8def223c4ae46898a8e022a325ce5308761ee2324cf3b13963cf2312c80f066204fc23946038cfa0fba2d1c6b108d62c3a2ccc94b17f223d22afcdb51eb9059e7d7875b09d6020c0b3453b9bfa0b1c6fd44f39f5e1922256c4870cde35fa03cc6250c521d642f685eb108601e415f44558a52316c3c785010a0608c421580f71c5510d63ef808b0a8e057427284871606043c6b440a581063ac4113801705da05547d780a50185109e2f685eb10f5027e144809e87db198c589825f152d0b2e5708d19013629d431f87af12960b2c6a443399702258a19bc217041e038406b840f004d0ba6694809b11d10b762a08a8e85ab026416982d50e9a04c45ba40158ffe005216bc76304c50ab61a884d107760ecc6c2881284c71f5c49c8c1d0e16274a129ca511a5508be0078026844f089c766819b01b5089e0418ecd034a3eda111c3ab0991087632e885513ca1c8453341f98d8e0e9a0cbc8590b461bdc54141678756) (q (ReplayFast.packedGroup 6 0x1ab2157c6c90ea21aac14cc3150f3d09ae08e8fce84a719bc1dc84e3090e09341fc81a70031093633783b909c6121c79d825310b9025e59982eb120224246458c7515220abc460833f0de61bc404b814a83a701fc08e8a4683a30ff42968500837f242446088ff14ea160a05bc8c716f9025e29e845a803705dc00e898509d23abc4c68995131216240df8971007e135c16c8679053a09fc04b894705ea02dc18d88c701b60a6400d8653131502de00e898509d22634492892310c2235c548890f131602dc6028426812f09fc2c4803f21da24bc04c8c0f03a224944308ae5012e3ab42898b7483a300744c2803f21da24bc2c48ad312961eac18d8c71101a1c5c4c581d1152231e4739910e83a3026442f88a31d5a18cc26f41bf932a0bf412689231971006e0bb898d132a006c4b88947003a261414e81d103a6262c231833f037d074e01f866d053107464ca8177103e18ba0dfc2db0ba60c120bbc7d5132a263409484e502ee251c16d835d1316174c231833f0609064610b8c4d19361ee20bbc12909ca0a744af80d0825300744c240878be617c47b6808681eb08547cf40dd8d563c0c3a140d1807e0f6200ec01d011700fc6d0406583a2074c1f5826b0fc901161fd8e52803b0194022801d007e1f4c23e8c090cf200640688291085e30740458345028a393c1a387c50c4a120c5f986ff0436111c0068e7081a3007440f8c09008a00444c3848d12e2034457686ff0fa600fc486817707c50346497898f167a176c4c6408b807e1f4c60e842f0cf20f8c239847f1f85019630d8c09003901164c48539008a207c03a8848808b00743e98d1e805700ec07a80d0803b26244ca84a900ca022c4c3857900560074655907d13190076015898900ca2654254808b130e15e4246853912e2037448b8911123629d443688c10f561ebc4a5898b0a02140c4c684590252174c4f5881510560114068801d01e615ec2d740dd80560bbc03284a90116261c2468deb0322265401f898b131a0374236895c832312a4032808b130e26244ca8deb066600ac29c909d0af218740c8895d0f5e231c148835f0e360cac10780891c2505be03589148057262417780650cf22654254808b130e15e429c802b0c3a25740b7819119721eac3d78b7d05221ba41af91010d8e17a40b18c3b19ae085413d419189521a120b7c4a90cf2265404589870af200fc461816f007e32e43d78b7d118e0a441af91011692205c1d682b300b60caa015c679132a12a404589870af214e401f84f5005605bc1db8b7c81bb174c19f894704fe0b6c0c88877037d01963338989132a12a429c803f00ca179c39d881f01ba122c57e8b2d1d0e228c4c387ab18ba1d9a032c6671312207c3158995095214e401f873b131603742458b2d130e17e43b383bf180643ac84e8a6312ba29e448b80651ace33ea177c2ef007e43b430e42ef89520bbc045873b12b90bbe4c48995130e15e401f90ed0a720bbc497461d853a186e4c48539103e2122300c10f02bd02b61688825015917e64518ae5112e24945bd84b50742201a0b7c92502de249a2e6c0e106550e8e1d1852d16f516e64918875124a226429884b501ea140a2cccdcf100115ee2288c4e816f13a405b43cd801a0f343b18fcc8acf00bc1b88c1485270a4c744452b9ffe00fc2f3865b15d101b6032806d13fd10be01f87c70f860dc4385842e83b307146c34029893a154489d80df1b0200a40ec450f8ac630ac2a88f7d1ede1792213c3b917a21d5c21344ef8ac630ac2a8820d0f7113763ab84cc826b005c176885702690c5e1e583168997148c31b44bd8cc61c141f68fc2894b3eb43e44463832209fc16d82a7114e214c36081be82df2264572816e88ab0e7478e4353806600bc2c941fb822e0d4c15d415d8e9a293c570815c817f055478280be83d707fc0fd81ea87eb220c408439587720fd41fc84631cfe0e5479240b7877222e469e8673072a134c52880b6887b12f406d44359e0a423a1bbc0330eba3b041bb442f807e164c01a8e6b1a290e6e04182ed1e960e2a160c08305da06a416040ed877603b21aec03f09ca20fa05bc0b700310c260108125047a291a147c7571f12036a103c66f1a650636040811a830313ac269411d8bd617b47b640ed8db618a2071c18d067e295a059ce4f194902c60828544815f03b44e04039893a00bc07280390302003408e80af052230540a28b2320da14842918551068e0e6c1f3875d046e00fc2658a28815f04740c0800d01ca1274057855118da2c8c387840d06163df437087a2815f04740c0800d00720394017849d016602bc2b98145182a1d6410380b112462a44147870f099102c600889950162263c5be87ab094a038a103c4e90165038e0e78661151102be072811d016600444ca80b111be00e40c0800d0062127459185210c3a148c2a988a1073602bc4c990eb213a244407184ed02be051c1af8af120661ba43308c9e81c742744888a75103e00444ca80b116fa038c3308da8815f265405084ed015e20dc103864f11de20b48048d24816702cc08ec181093a37c420c85f518da3d341078ff5048e36aa059c01111be00e44c8906901ca0474059857320122c8c29182f796524272059c993132241a4535899520d21eac4c7895d0eda24045488803131102be05980af099d0b4e7b08bdc83cf) (ReplayFast.packedGroup 6 0x85c5fa864a81e700dc01f83cf19460c7c2fa80f30d6202e435740f3932600fc1e78ca3063e17d406d817f0052261c1af840f071e1054826899501e618ec631852307f6261c0f1820b0b0e2da46fd41e390e605da079c99513260bf427284ed103e078c21386b313121aac294895d0dd227bc07943cf806e0f3a212c0a3211d0fbe3e68616879f00fc06d849f0bde05fc4c9801b12b90ec627287ed01a10a6e06d80a309da2bbc212417f86c6264c01f829119460d7c0bf875701b629a41998e4f06920a6c374830300620dc44ca87ad12462a441878e53087210dc03a83cf09d219e41f7430f8e66264a0bfc03f0522328c4558a3317b222ec847814102fe0c0c187820f062a384a187c3e70d5a3d047274303861e37720bfc6a707ce393c21d843909a100a6008803906f200a413283e71c9e104475f4029807e1274455803900220d7c80883791bba00a4591851f083210940bf84e501a105fe01c8592805300444ca803f093a22ac01489930a46151c7a690f502fe0ccc181419187620642212c0db09da119a079c5790926388c49388390a02140c46088c50b5a16ac0798cc7084a34c2028c5f700a110a648b8ae51bf9109e62d89888817132443884d0855b134415683bb0c3e43f2202c6c70bd22f42201c5f71d690ac66c3828505610ff62e0861921850f8e3a4860515ed0f66041906680ef17cc03b43c3a2820e92177c5e70ec62fac1778336869f1f145188a0e85331bfc3e786c916ce0a643e28f7d069e1d445188cc287370a143f54391920223fc5488a7510061eaa19ac1b70c9e0cd21bdc5650a1d0d766268c55027e042c00443378f9e2a5a111c0db04460f8a185c4870fae12f217fc0db04460f62172c2150bd230ea168c73f0b7e1d02158c49710ed09a687f8268849309fc6d8422f842a083c19b80350816365c11741fd8d261a542f0842908ae07f4201421f81b62a6c1ec41e78ba61bd43d9413589d604d41cd41ad835209ac4a941759e862fca084c2ed0cee0922078c101068502f61d08605013e1fea056c09d05a204c46a840978eda23fc2c6880d0f7e2002030c27f0eda23fc4fb8a751b6224044298a9110ee08a474782d10f7e37246af8d5080a30a5c899404f8e0a179c32e8763071200443d3835f002a12c432190311efe1cdc0db81c90792050409b8371009e1d6c0288dbd015a01841588017012d02b600a865d0bce278c0d48d6d12a6363c1cf83d107a60afc16c879917ea26142e385c9096622544fb8326809f1d8c32e85e70c860f241e18763096219742f3864320623dfc0a08137002a018400b876305620f240e4865d0bce1d740278097817a079c0f083d3162101863b1838917d60dc400882950721005632e85e715921b1c0ba83fd077229fc32e85e7035a3c9427584e91fb22c440c2914d15921acc36c8843080a01843aa876306ba005467280f10656025c056837a81e3043408487b4815b087c49e82e5085d005632e85e715921b640308763035a3f6479284e90eaa05d4421840501e20ee453f83fd03ae13ac5888185229a1acc17f91070f6a15cc654805f091e086c250830b012e0dec38d812b03c61e343c58ec90d420cec29e896b12560054172809901590dee4b6893f13ba0264380435d8cba179c56486d900c21d8c3aa88431a0205d41fe83b914fe06b479284eb09d23f648a68b110d660d7c1ae87b5091e0f24895837b1242107c0a2910686f70dec6cb845a86bb148c2a98ce514320d743c581e3922e24444308a750f5e2c2a030c65d0bce2b240ba8843035a3c9427483b914fe1b6468083fd09d63f648a68b110d661d7471781e304fa109c1df83cb0792168402b848f01aa3c7403087b50a46044c23187050b3e24f40a382e50eda0d7c50c4463830a3b0c0db846d06be41a423182ce88db051c2b9906910c642cc37b899288c7217c4328a9112161c341ae41e382ea19741dc8b110bce2b2407388f90e46078a213c9f91efd101608a8bf50f6905d632e85e7035a3c9427584e91fb20ee4588818515921acc36c8d0110861b1c20281a302e605c40ba8b09084e116e22d84d117ea35ca22dcc670f4a0cba22cc57319ca3d348834427830e41ec8528096880b19742f38ac9108606b479284eb09d20ee42028485010a13445fa82fb057508764fc8ec2835b11643a98a510772453432e8b11084e06b476186e9182622c406d875b030a179c56486b30db21bf4421821d161228ec22d84d309c613ac67f8187012e035c197833106660d7c4c989130afd025e4bf898312b626044be892d012e25da22dc75b0d66148c79d8bf5021a33fc0c3832f13062ebc4c0442f885e337c4b5888f12fd11663a98a510772453432e8b11084e06b476185e7159212ec1dc88430e46020442e442f8eda322c480833315220ca445644278772036c0d18b1087fb17b447b43eb8dfa1d021f1c0db099213341da8cb287b3036c5ca41f1802e07c45b781c9006a442405f43b780721ce478e90cd066236545cd40298c2e15440148f1d0eed0ba655781bf05d103f64808875152214a462d868701f90dbe3b18ec28053154401487990e710d9e45f8917124a2fe42d5878b0f1e0d9c7f6435d93b22dac49f43458e921744182ca9110ea3a3217ac4eb084d0bbe32c8388855f27a47f1429986e20dbc01a870b0d920abc515846b0532))) (q (ReplayFast.packedGroup 6 0x1663ac8086807300dc03a401d8002248a00dc00912e20a1c7138d17123d002600480390036206a004c0590012206c00e898503ee257202cc0bb001300e44ae805912ba261c01b8993003a26144c48039131a00244c7803f1d5e19e4274899509ae1bac1398e41072a43aa040c17304e100e604d8039001243ac40d403981a2261c02b80b512a200e424e8661007e02042f885bd1b7644aa040c0b500ae00e401f80090cc2020424e8fff01ae00d48668ca90d89035e01983770eb217c48668b5e81a302044ca89511312034401b899304e615e4004895d131e09fc34640d38a522622068c36300eb01d44c940b9978624ba05ac44f00ae21cc02b8009007e02e424e803907ee414c2f38e2f016a128478e40b980ae2d0401b89930012261c04d90eb084e245c57280b912c62f0c49540b980ae2d0401b89930012261c8758427017206dc4888a75122e207c334803f04fe124c40a85d10c8a1ba43d58081132902e60048993130e43ac213891710c20a541368f648137005402b4081807e19843828fef0fa60b9c5c783d51f8640343a2846f03ca15aa02bc1291035011635983fb0f29002601b8993003a00244c24029930a14944c44009805202e43748057091212744c380db189a315408580c9013600241f786d5132a33fc729815b07f6341c49140098052015c06d849d0102026c40f8057093a261c01480db18aa3134064833306ba122405c86e9007e00243e389950f56248c5488875061e011428440098052015c06d8c4d18aa042c64084e90052015c06d8c55093a394c626810b001200c4613820b017200fc26982b50645026e014805701b6315424e8c4d02160024099820b06ba139401b85c70102393c22184371ca5020662a8c4d0216064202bc0b9007e22ac02b808101c23da2040c057005200fc65185f5064a026c357838f010238945db408180ae00fc65183250bea026c357838f081e0fec45580d305220324040840b130e02e437485230ada0fbc4ca8ce50a0a38f43d5408180ae00fc65183250bea026c357838f05221394267805f01023aa204dcc810172015c06b8f6880af00fc45580b90052078c651829100ae1a7434d832d048e2fd404d83af0766009c0d98115147e1c0c39087250e3e13340ea877f07ba396a04dc4d1099204544384057807e00a405c81e31946015c04d817f075e03cc013409b807e22ac01480b903c6034c4c3805719460a4413e85f506fa017c75484ed0102034440f810f041e1a940138423075e11542648a0d0a461bfc1df86e9132a124c4c987ab124a248c5d78a3915ca205443a82311316138428185d9013603dc4ff410f8bea0cb43578a49071e1322069c13d1401034630b844d0f3630ac107832c810300fc65180b90dd2034c4c387d5132a161c040885114ea1eaa040c81b052209f44ae8177168214ac4a3898b05b62fb202bc03f005202e40f18ca3052217d44558149022e020408783b700ae0a6c26280d107390a6e2748c20829300fc01480b903c605241c786a51c4a13420a4c0b90dfe00fc01480b903c617d414d84ed00ae139445586af027a261c65183191dee1ba44ca859f19ca0ec43d1811b132605243d58321124d0ec6260811308aa051c2388034853700fc45580290172078c2fa86af027a00842668f3b02260a6c1cec6ff0b3e051c7b4429b930e02e404886ff0dd20a6a191c7270f050a6e462899483c73c74351849e81e71d6478e838f1fe902e607980b9064a0c6478e8759007e00a43f2813d042a083c06d81e30d52279c2078415004e00d461084e509da015c14d859f028e044c08784d083c700dc05c8f1d06460e3401487e501b6291405c8f1d06460e340798759007e00a43f2813d041e036c79d84e903c50c8e079869f01723c741d5839c8643230455d898885371f4c50942239dae26220f1c4c918c6112421d86a8817300a43f280f3041e02e42748222817300a405c832b066600fc3f280db194603cc09e8987041e148c6158f3b1326078c14d908f0122166c3e5899508521e3a181c4931b06136a14dc0f3007e00a43f2820f185602e406d8ca30535078e01f80290fca03cc1078c2b01720cac08c802701b6328c01881e3053722ec30841e381b60a6c84740b981e600fc01487e501b6328c107800f009a009c05c844502ff13a426740b9807e00a43f287811946013405c413d842a083c01c85811e9a00d42358d95158e0c9469340f380521f9401f80f3027a1d648728f1c827b328c866833081e700a43f2803f01e604f4651804d066104f609e80f300521f9406d875905223c74358838f099213b47548c67139904f607980291c4a05fc013813d048e1b5419489930ada0a440f1895c827b1f9456a86ab1c9e3df43ac85f5009a1842079c13d01e605fe224843b0d5903ce014813d1c4a03ca09ec0290fca036c67740f3804e15c4014802707c21d6463f80b9076215b205cc4e909b900a60148323007e0c8465180b901b64334026800f027a0c0c64086ad01e6106c613843b09a103ce808846b146902e60148323007e22ac24e8321194617dc09e8303161e168c5769010805300a40bf80f3042e29a405c87b9006e326a05cc0f314d228243598333042e17dc006802906be02e444f904d0e2a168c57643cf9fd2265205cc0f30052085c2fb800d0faa404405c8b0e8417) (q (ReplayFast.packedGroup 6 0x13f400d408790ea21a4188868b0402021a126c35305bd006e34c85010402126400d421d8fae1f22099c21d0266210c17a421d84a6093436e8206807714bc2468304800f178c2f0889710ea2d945bd817f1aa600ec00340fd8926240407e86bb1f7107c655e821c80b3179c02c4199919e0f2c00b8487042609e40f8824503321d0488480bf13f10c7e0ab82650b8d0c660ab8ab70f390c5e4c2848b1fa902d63a480b4862b0a0c1c3415d8e96057203dc57d00f5015e2018056835b1fdc0d641738e3205ca052c0a50269008601086d0862713e42d3430f89f215a2005c4f9001503ae27c80ea85f713e420f42f989f2106a178c4f908410b9e27c859e85c3147c4c342df8a36261a16dd0cd130d0ad68108986855f142c4c342ad8826261a151c54f130d0a7e2a989868537155c4c342998a22261a06cc0d9130d037e06f898681cb03944c342978aa2261a14ac40d130d09ce2aa898684e316544c342698b22261a132c54d130d09262a58986847315244c3422f8a8e261a115c417130d082e2048986840710644c341f78822261a0f5d043130d078e24e8986816b1d2c05a41d585be09220e8c78717cd06ce24685b8808f138c02341898ce206220d6c3510559064621687f882ff12340e841778ca211ea0b9c0330799029627880a482c711043ed415b85da2d8a0acc6630a7d05260129014828b198c18b41438e0e235209ec5e7134104ce27587728253197425541198e0e27ca08bc65d07e5045617681ac82271c141b7410f852e0dea085c6d302c5041e008899481ef179c101403f9ebe00fa079c519130d03be28e898681bb14844c34009801241a206bc0091f55032e0048884817700247b9408b80120bea039c00905f1011600487e0807f00244ec403d80121d9200ec3c100e642f2008c009002200744c840118d922d9c3e781b9007a1b2414c86ff002204641aa823f04720abc64285f516323d3a01ec6c90f9e0a6437f8ad90f3e38d46c2834f08763cc200ec03d00221a04065898b13261eec05d801d131a002432885d30022261c3d38db904fe3b745ee876b06820cfc35f8901120e23fc400880510ee23644fb88e71746070c6298ac308ba31cc37d401d803a207c008898709261bfc01f85ef0ae2035c05d829d0022032c3dd801d1326261c02280db0ec627cc65f8a0b209a00d41e487cb01c2050c0458f1d1c5a423a06bc0bb0022032c3dd801d132600f44c589870d9a261406e898d103e1d8c2f780d681bb174c3288fd5152a0a8c14f40d78196261400886cd01761eec4c9803d13161bfc4c380d70d661b0407783fb0a0222bc44c8d67119902ee00880cb0f7600744c9803d131600fc17e86ff130e257414880bb131a1d8c2f7881f09260114435898501ae1acc35f80ef07f6140445788391132246c2af878e81af264c7dc88a31c020efc65f40459486011420140bb8022261c17e89930f76194440f8a9516ae24045578fb917f202ea065c01d131102ee35f8f5c807f02ec01e801d007e26342f78763002226243dd897113261bfc4c3864f0c860efc40f84931c02409c1a288a2817700f400e803f131a00444c489711326261c3b48901152229b44c9833b002200744c487bb007a262c4c3890111fe2a4462d86b30d7e03bc1fd828701761d242c240bb90ea281c28388770bae032a039c9690df500fe00889871316174c3288971050e161200ec009007a1bfc00889870fae007401f87c9152e26344c8897113160a1c2e9849310ee240424388191a163bb200ec01d00e60b5c4c64073803a1f5c37f8e5500e6263205ac5d70bb202a2039c0110bde0f940a28b47157a099470a8d3f07262c3a00ec009132201cc8268971007a0d7c0398011130e124c243862b050e262c2e9887710be240400e84f1016a342c50b8946816b19f466440a38cfa005c2788e58812300247cc899080e71bfc3eb859714b212045f787c30eaa01cc2e285cb006213c4051815921e63c64083908f082a0f1c23a40738dfe1f5c2cb8bef0f861d442b887550ac2120452c80311e7601cc08b8113021a0464534809108ea2c341e38424812312042cb87d717de158437f87c30ea215c479d8073021a1d5408c832f00661a7c39e867d01b901ce37f80110ade10ec661403d807a1f5c37f84ac807b035c07980a7053202ec10a86ff0d8e100c06885e90d520fec008898700e60dc418a831f13c200d420a84611fba1edc24f848901b617243b6890110ea1404396803d19f901ce039866f181501ce06b80f3053202ec37f86c7080617a4354822f01a200444c38313184e10e478e826908d63ef43d8832b00e61d4c199908f13be1db4048890111fe2a4457080b50f1e37dc4de40b581ae03cc14c8011016a1722079c0d7053203442f486ff0d8e1aa41fd8011130e1e9c20287370b92420c4808875103e140206bc5e90dfe1b1c35480bb002219bc31186cf18150346004899081771b1c41e40b58d8e0bd204dd0eb084d022e78e85cc80af1aac11786a8807f1f5c2528262807300244ec900909b22e0c5ab4037924a2abc09c401d80120fc44c8401b8196021a004c037132600e44ca801b011600244b8881f12ba007465540399d5e015a00dc0570072026c01f8aad1d5e022c40f8995001219341708b970035026e178803f18ad021e11585270a0901d634981eb0d21) (ReplayFast.packedGroup 6 0xac6a942f580aa05fe15881b90016240447f890910ea29d4460894b130a26244c7802902fe16ac0df857a80ab0ac417a898f131601544c642f59316263c2ea800b130a0ac418c8b5121061db4331894705b2002400b90d71e02122c17a883512e10c660dc89890016261447f810194ea31c408042f59f4e0d2c1488b7904e6191c15d42cb84fe3d62090c49102410ac62be829783722622130c27306c509262468531214106e60dc80d084873c544b241b9848641dc004876d0ac2265432688ff14ea37ec3ee8249037101a6095800911fe29d44fb89f1155201a44c24243856209842b0800b052e26944eb89d10bb6090a158d07700110a5e13085610c9a0a0e83f876c84c3064c36c87dd0cb2179c48e8514848742644c14207933e17544cd41c7a1e60b7a0e2c0e504e20b7a0c9c00b20ee05ee4c2898f1316071c4ae410189160b2a074c271006902762c7809d1aa1033636a839280d302b46398b24805b14c40344023835603a200dc1eb06a5002e068801b001622245e286d91856090c103400b804626244ca800b12ba006c36c802d131a2f4417a85e9125e263c59988ff14ea2db2043c283073500b600a801b81a2262c016801102f626340058023001200b44ae8101025619443b589011192214c0c9890711b225c42e9887712f621e446e8869121626244c78087038a1f3c5908333019a15dc37682610d6e006a066c49b019a0d820bdc02d004604040b0c7630f9e2a5c0bd8bea82033ddc01640a1831639ea016c99501a2002c01180090eda00b4038c8ff14ea0282021c20301e500b64ca802d004633fc17e800b01a2078c06d8161091200243b6890111fe21d453a8ae10b1a252c3d787ab11b631ac67689eb1022000c3f3888300860f143188876805b26540688071004600b44c4400380060e14678402d801600243b688ff14ea37ec71182590f522b84480887505fa25744c5849318d604c46b1858d005a23b40808681052e1be2080c31b131e124c1aa800302010a5e2e982b082031004678407180460a5c18c834f001600243b688ff15c229d448088530952252c3d5831b131e262c2ea86f104fe30b443b888713d6204424b881d11061f9c1e28e0d0316137c0388101054d0a5e14b86c9069a1e8a1a7c00b12b90d360b88f7c86330a5c005857305be037c1f2834d1efa0ed422c41ad8af226220b8c1f705c204461ce80e51ed1035e33281c90ad5008e2ad80231cfa27f43e88ab70222138c6bc40238ab6008c27387dd090e0c642e740b98dd229ac4f840238ab61f742b080d10c9a002c004876d11fe29d44fb8b0b0f5e15cc6fd81e30045028640f8cb880173e5c005403793121db45c180b88017002c1a5864d01a20edc83b876d11fe29d44c48ac11329002e7cb800b02ce0f6401b8083035a0afc87b85a501a20edc0b8834f052e1e5c1d38f6107a9002e01b834f06a230ac05080d71f5e3e5c00540a19f2e00dc050834f9d2e00da17dca6f0c2900de7cb803680fb1d6c1e880da806f03441db807d02ce0f647598a0321ee00dc14b8171106626520b8c35f1cae193201bc07d02ce3acc0418a0307b243dc27580d1076e0e2c26e82ff0ea6078c0b889950e360f6c8988dfb0c8a00da03ec2fb00fa0a5c06883b706de1db432683c685f701f450183e507b644c417d84cd09a20eac1e98faf057e0aec045819b03c215ac01e8b6085f71d6c06d83cd1f01057e1708cf305bd043e2498dfb0b0e0d7c1a7407d81a2420c47f8a7507de0a5c03e864d02bd01f683b83ef052e130c263843d0ac6148c148810f00fa2e2c05d867d05f600f43ae83970c0611dc1ee43ef810a0f9655b87a287bb24244608ef313110bee10980f308fe0bea1eac771078f23fc173ca7502bf37ec4ca40a198561b5c2778b8b0017156c14b82e7185615941ea815f06a20f1c05083750016051a1eac5f51ed2330c64284151a8d0dc61b880ea81af0afc0cf80d686df0d442b18c2b021e0dba06bc0d7057d0dbe1488acd01af069406b42ad855a0dba179c64d151a0bcc4f841818106060210fc21f004d0f4615f83cd8576066c04543c78d9213bc2d2879b18560a4444980bb00fa035a0c0c3b503010ede04880a50767342c068413182623a4a079c3ab135d008e3ce87a1048e03cc61982de801b00346628a4300460be20d8c67103610ec60fb86ae875f14bc4d4439d81be0dec66282da86f7080c2fa86a8845717cc5ef419d8eb217d416d832e80a306740e48050804308ac0108e5306f50df62f7871106f90e4e1c986a8872b1aa42b8839383ee009a1c7ca750c7e30b44f543878c1a18542ec822d1ff9036606c82de86fb08ac354437b84ea07ac1bbc22b06df09a407942e991fe29d42bc852905d10d8e0fb80f286bb037c17043558926388c4a588db1c92117c1fa435385b60b7a0bacadb090e19bc0ba428d851a3f5a1a7c50301922a9a13ac23904ca009a11ac23504ea2b3a1a2c3931a750cc62b982de84cf0aec15f81a90115073e07b85e70ec6196468881130e0a18840d181cf01ce2cc465042019e3a00d451d826704010c9632f85e70e12072c13b856b0e820f44310412584f20492191c1c116850c862f68c1e860b19c40d48adb07fa18a2129c2bb057202240e1420185b60cc20e1c3e7194a0202043c5d50402062c0e1880a803721d446e808709fe))))) (q (q (q (ReplayFast.packedGroup 6 0x29d45708a5f11b61ecc360911502ed00fe0688061007e1f5c38280110cc613c424383ed0e8a1cf45a38241162e171201fc98512ba002401f80ad13921efc063809d0eda240447f88971522214c53a89f70c7e297c114812a815b00fc4ae80090eda240447f8897152227dc5708d651d1e043c39b82dd04fe031c05680b482b72b844fb8a7509161efc31f88db02571fa40ea89ea807f002c85c800b02f6257400489dd0dfa17bc03080a70cc613c4243803f002e233c1fc83c906b231041de403f801609fc4e3803f12ae43143b7890111fe214c43b87911b4a348c3fe801314b606f41c740938eda01ae48a890080c30344030898512f6123416b801112ba01ac004812b125e12346aa897912fa1754049406b8016271c897893f13020bac03582810c150186068898500162574004815b138e01844e4415b82f6041c4ae8009019e043e3b6890111fe2a444fb8ae11d1e35943df809d016a031a067c00b1325018649b848b01320182066ccfb0d2d02be04c8dfc812701ac3054081971202ba03ac74500ba24ca036c9b711e626e2031c4e307f101561a2835c80932ee449a404383c6010a014c7551e3a0f2459b4023850e1234067809300c60122005c0d100aa008c014895d12f6002c004806d00222f1444486d90666148c4c2898d131e09fc24685db0b6a35343a78947073e216c3388c4880db0154177802280ab0344011801100a9016e03682ab0bfe0f8a02ac02300161e9c014895d00aa1cdc004876d12022e24119405580aa008c0b08023005200243b1805b0ba21d2c19b8beb06be41341c4833507d1016e00580230f4e1cdc01480090596257202ac0d1004600440c9402b8522022c129402981a2008c008802b004625ec0ae848d00521b9402a898f12e2207c4c685db050e2cf47ad892f02120eca02ac02902da008a015c02302ba00a4372805502c2008c4bd834b052200ac4f0805f1f41015601180290dca2622015c5e70dca0d2c1488a0b1d8e37b414981c30102016c0158e568097176c03a402b82e64132014c0230022262c01187cf0052263c83b802312f617540ae848d12e20a1c7ea816100cd00a67c6834b05222a2c55b90b7021a070a011c0d1132a0154004804b00461a040dc800b130a2624014895d091a15e4411876d04fe222c48088ff037e21dc0158efd0bbe177467a405581a2265402a804b0372002c0668985131200a44b8848d02b60d2c148890115be23fa066c04b004601540dc82fd060e065c32781ad15fd015602580230372002c066805501a20c1c4ca8985091a26244c5857903622bfc2fe8834819b03444ca80090d0206b4034c76d11fe26144c58989091a2f8c29281bf1df901560688971132a0a4401186c915a2012c0dc800b00aa0b640fd830f0876128c034405580461b245688523069601540254069930a262c4c48be3131901563b68a6b120221d4087404b81a2008c0258055019a17a436481b9001225c40c386710642216431081eb0fde069c1d68189056a01a42b9888b1329033633781968097012c068405580461b2406680230d9204447be8a6903d605fc02a8aab042a067482740559efa0cb410780550f4505fe36481111efa01a406e820f04062932066c27303ee05c472981ea80d3098416f80558536009a025c9950372002c02580090eda23fc53a89f700aa01a4326812b130a26244c5895d12e226342e982cf224631bc767849080d3015400581b9009600243b688ff14ea008c4c28989131625744c6827f00d20dac1b685d30ca21db447f8a7512023b3c2578fd5112227aa034c6c90f5a1ebc374857306f6100c00d829b04e6009c1ca8f7d041e067202ac00b009600243b680230d0218ac02a864d00d1015601186c90dfa17bc35481f706f604447038403072a3c747be832b15560a6c00d404b804606e402580550c9a26244c5898d0ca2240a02ac6c902220d2c56883e7053609cc87f404b80461b240dc86fd0bde0df46ce837b0d5607dc7d78d8521fa0a6c1578299019a0e54106823704120dd415f80351eda012c30081468047008c068402b891a225c01540238046015436c81b9001605fc4ca864d0bf626140d982f31246249c43a88c1131e12344c485790a4a06440d841b38a2a0e7c4c481b1891a2a342928b9282ff2654011805502fe056e36c876d21060b6400483b31f4e1de422281b08047263c4ca81b30bb617440ae80550db2263432c8515073e247401181d90eda420c004815b07650766326874b0e921b640dc890111fe225c4348a75096627c465c85230d1e42943d183330619008e3a486d9004600243b68901112e214c4ae87490db22a9428a8185073e35ac59a84b280470a441a58ad113c2148c14d82731656008c01341b3932a05740dc81b3103e26345be848b063a24944918877058a1fca0d9c15d00aa06cc063895c83670a5c36c8515073e03dc1d9876d11fe29d42be8cb909962b420aec00b1309047e7d78f6d057901560688055132901d64808877120e236447f815d1bde16cc0ec40558372002c158805505ea26144c4898f131600a424687690baa1db416c800905862a344928923124e06cc44c881510ea237446084b3074628846a985010b5616b4303834b07fe11e408f8971111a373c03a42c38eda0b1c1618302832314042d5838107fe0642015c875096a) (ReplayFast.packedGroup 6 0x179c08c815a819713c42438659119e005c1e583f9006a072c19282770c3e032a0adc6590bce07c410040e38eda23fc4fb90da804303444ca895d02de00844c6898520c2263a010c98d01ea00040bc816f019e2614010876d12022a4474788ff128e056c32a80e2804319bc363802101461db44808897125e092c42040a3890e028a0bcc0d100871db44ae8043019d05be07a816d8266000207ac0d101ea26220b0c6fd02fd03d64ca80f5019e25743b68901152231e447f89850a723b9c0ad414b85522004299878a828714bc246805b8eda016c59541318a52242446088ff14ea2abc2bc87ab129606fc5e38b2507220d9a091c1f91162343a07ac001002a03444ca898901ea2614067807b0ed903d6068899500021db447f8a75080a2082000c00101a102d66e78c891019002e005866a8143002c361409b8016391a043c00b1b1901ce00589d4808b002c02240618016268a01fc00b139d00e600589bc8053002c373401f8016255a000c0011315007600589c718b626d2000c00b0052000400e897b003e273c4db852900220bda00fc01d12f6026c4ae401d8016000401f803900e619442e9876b1202232454880c5003e02844df8c79016a200400e81790c1e1e340c5816c803b202447688050ca21dac47f8ae1120e236448085d309521a04030887714ca007404340b58d7e14f45ee40ad85461b2c0b840a18ca21dac48388d911fe29d448085d311922a4406289f704fe028405a401f807201cc32880010ed6240448488c111fe29d448388d9155e25bc32885d30dea372c4b188c91522031419c8bf903ce007c09185b080e700e401489d1007e12a4014800112ce26dc803876d120223fc4848aaf11922a444298a7511822fe47398d6512962014400887d00e61d243a68495169a062c18a82a702960e945e387890c2501ce5708a7511b628b201cc00b000200a44b689cf00162774328876b120e236447f8a7504aa174c37a8ae113ee240401c8495092e30b45118905184900e62e988771ac60a1400589dd0072236c6c34001800200a44ae898d0ba63bb4039897a8003033c01f8131132a19443b588ff14ea24042d484a9015a078c117895d0002145c4b8898f038a031c16f82e10ae609a410187af006a3c7407a40ad8ca21dac47f8a75120e23642e986f51202232454880c513ee02b44ae413180522632097c15d11fd026e77688ff0ba6026a056c46501590316360878d045a183a054c6510ed623fc53a890711b22404054833d070502a654881dd0ca2174c37a87b306ca162a04dc49311e1015e14582891b0d00a60548057013600a202bc0290152004416b805681372ca44bd8011013502a6005802912ba25ec008912f09260b2a039cc7d1201000e54685790926000c7004057a1d60312014c9951316002c054813112ba00fc0678073008a00a2021c901000225c2014c1e309521db448088ff000229d409781610bde1bf401480430d663204645829f06ba037c19990848087010c37e85ef03c6050c1ca805708060a7c16f848f0b36423a0b0c76d12022a446b28909118223fc57088c921d6427464583411312263c0b08e730baa32b4309816f100104be8528cb880e7062401f81e3045e07144fc8665025e138c243817b04d200d40e5827700ba2c4c03981f507ae16ea0c4c03f21ba199409784e3090e19340bd857304e209a47f480350d663ed4875417b845e078c0e385c68153262c005803f0262257431584a902f6011406780a9030f1acc87585ef0dfa198c0bfc6ab08d21cfc12d827a82f716a44ae803f0952033c0bb81950ed62f7448088c9152235943c689471b9a02c20bbc6b321d605ce2f786fd0d56198c24381110e82068478140a98eda2404548878d0f1604146b28909118223fc5708a75119202a432b894d02c239cc400888102de184c3a485d71c9105be0c585ff02db0a845a6887681531db44808a910f1a1e2c0828d651212230447f8ae113ee29d4464816105f6340c306818b054225343a485d71ce6236c0544161820a10c405888050afa21f46a183c28263262c4ca876d019e257448088ff152235942328ae114ea05b43c5853302c2124c7118dfb026216620b6c6b502c318ac0aecae114ea124c2c38e230b1a236c4a58b248007000c1aa40638cc6121c031412f89c6121c0f18665002e06641fc83b5214d04ae082860f14e208b42a24111890e198c39e405b82de240201fc0d100122614005803f12ba016c4e38ffb0eda24045488a1d0f1e42743c5833f0d021efc715405b801600fc4ae876d12022a4402d897b0022123404d912f0465016e4ae876d1202225c548885304da04446b28f5b0e92176402d4111807e002c4de89dd0eda23fc804810080b7175c16e805a821f3b4c4a6403f81a200fc4c24061892a125c03040a186823b740818a2680c3007c400887f0fc60e94050403f801600fc030897b00222e2408789c721d63f441d7410f807e019c0308011019e43ac01f895d12f614bc4c680090ede240444b8249080d031e06f8c8102210186030898a816b174c37a80ad825e1eca030c061001200fc06780670ed62404257898d0ba61da44808a911aca232446888e31002333c7ea82851b320a9473d4061807e25944b7824300c2259a035c06b0ed10186005896d220a1da45738901120e23fc44b8a9111b2)) (q (ReplayFast.packedGroup 6 0x21c08180190116018c1da91210051040e0008103048a091c759410380023cec0c0802680fb0004003807101ae03f400a90eb090e198c27182131f5e193407880190116018c0dd813d076a040c3a0863d0eba12fc765807c82070004243866309c6084c7d781030002198c79d81190c9103c600084870cc6138c1098faf02461d0437489f902aa04fc093852301e1049e00084e301ce171c0cf8573024e3aca09fc00102aa138c79d81810b8e009c2b9813f031a049e19983ce8247000404184870cc6138c1098faf20263cec7db811984f6039c3a98b1c81ff0004243866309c6084c7d781e3045e28dc07390d90992011c0cf808b02f60ed405d8e4b04e208fc47540fd81fa03fc0b94103847e08f405d40ff80021bf42f784870cc6138c10986cb190228dc3a989ed02320be47cd40fd8002138c0f18a37190205ca06bc001000e01c4243866309c6084c7d78a6b01fa1ba40298f3b034a09e43a0823b1e8e232c5128b8a80a70004243866309c6084c7d780e70be6072406b822b0ea6014c264864907ae1c4a07ec9f1132903e64fc8fb3006901b600084870cc6138c1098faf044e078c117817b099a28dc0738271119601b402381c913f2060c13c823b05a103d600084870cc6138c1098faf0dfa03d40738b8b1e76404c7a383ea81eb00042f78faf039208ac0cd875300a6060c10686488013322c082876d120223fc53a88dd12e20cec4c280090916025c4a586f303fe07f2078caf1132902e627184871c6235a42e78153062501c6000800700e225ec00880b901c61acc0e790ea817301c4008897b000e005487580b881c71db4069ca9300a102e6594842680e32654038876c816300041dc808309d622d426980db051e2fd41494007800e033a010c06100421dba011c00105da1f5c243867d09e2233c00b881907f20e3486b8b4712762462010c48d11c9001e0108023017202c409985fb002225ec3b6849312e2263c050892f000e261205cc023004200dc4bd4023804602c44c68001022a26b2025cfdb0001008e05880210022008c099898d004225ec249876f009608444804023804200444bd876b1202241c47f8a9110ea2364570898d131214a462d84930aea37dc4c788f30a020b34341903e800f0264143890111fe16cc43b8023113627dc00387eb1aba07ba025c493009502c60f6898d0042004487580b1004225ec0508bdc81631dbc00080b10172022c480802100222e244bd849310ee09f44c788e1131502e63b780011202008400880b1171225ec0b3849310ee0a1c0008a91119243ac4bc897d14962d140c28333017502c6010801121d602c43eb848710322d1c718852317b902c6010897b03da43ac0698bdc809723fc570897d12e607cc02540ab936e14a45ee40a9818a0d0a010c995131a19340548021015600044b88985050e123427d8d0d128e114c4c740ab800219340108971050e13ec4a382c101c624ba054c9950c9a0a0c01e80210172000436385e906f63ebc3ae81eb0346219a04ac08905bd00860678995131626342e986510ed6240448388ff11922a4446c8a75018a00844b8800903ce2dcc4c24021800219443b588ff14ea174c48388d90dea410448088c91522031448488271b9621a44b880a90042078c05886b5001227ac0f38847067a3b74291810301f203fc4c490d9125e02ac04a80f10e9a1354102831102d22b0a078cae110d2174c43b8a0702d6361c12886350f521362073c00109c60bfa065c05b1bd603c46f440b18ca21dac48088c90ba62a4406288ff17ba1e347a8833d01620e8440082e3051901b600081a503363cec10f405b853a0002028cc5b1cde2662027c20f04e9010e0e28377006900262c783690f5d0006004800080432a446968c6f03cd0006068804300a200843eb8705009e000202ac7050fae013e1858487009e0fb43e4405180422574008805500a21db202ac02112ba00444bd80550926016c3b6903d171901560b680438042257400080430e0a1d8c08980e7036e0efc3b688ff15c227dc4bd827f059e0d7c3e5857318d1010e010895d002200043b6804300a325ec0398055007d010e3b68901152225ec2fd8051084e119435e814b04fe032c24d804300d9032e13f889b0fc6124c2d9409b8a522662049c843024d016e297805a80ab240413f825c80a326e4294857509261db44808aaf152221d47dc8bf913de14042158e2a808715d407e4031814e024c4c2402181a2008407a800112ba033c0998143130900860688001004203d402180cb00aa039413880310002121c00a876d1202225c54880510a4608e4132827501361e3c42183330bca07ac06e8123003205cc08b841c8247196413c81a707d62284314405181ca09c432c85e7038a03bc3a981eb07321fbc2ce86c700a205ca02ac0cb00a901760e58b7e80ab27e432c85e7090e01740bc805480bb1d4c08c818880ab121c4fc86590bce015400c81170fde048c184802701be0d740b782de80ab27e40c58035064a017436388430db601520c5cf5704d20ab40e4801a8197032c0aa80e504e200c432c848709e204a418f85c71e3a210c11c827502b60fac20e80dd216207aa0c4c753147607aa0bcc30904e9056e11f8234819727e432c85e7090e13c409480cb02b61d4c3f78309024609d4013831f06ba05be134841c82b7) (q (ReplayFast.packedGroup 6 0x39c2c380b6809f3d84051403b800600a4685876d12022a44003803b009e02f43c5909d0d6605ca05ecd0b0eda240454888c9000e148c02190eb191602a40ca898a815343ac4c580a9131d013e0008d0b0eda240454880071ec202f454a909d0666031c0278042817b3d84685876d1202232447f8a91000e148c021898b21d62e244c282e314e22c1c30680c50a8602f4402404380020a4402140b39292195c4cd4043818e021c021404f809e0f9a001c995005202cc685800705fa030431588330eda240447f890910ea29d457088c11c46088c12c845100062622060cd0b014e04e417489888167011401480070076342c05281870cc6322c05f876d12022324548878b1ff6270c0548657021e2522054c05b0baa1e2c082800705fa29c405440a59a163d844c2807b21d63b4c4c4407b800e021c03e405d80f6262201dc0010106078c275838b099e0a7c15183ab004e2b340cf82db029100a6067803b00ba029401481ec814b00040038291044e028e053876900d32404033c915130900ee02e8995000204d405180c1091a262c3288067131215e401d90eb1f72298c4c788a3124610041aa403b8dfa17bc340857900d200ec45189230a75028e053806b0181017602e80ce812b00041488893018e021c13a804383d60b8402181f70165017600080070522017417680170cfa00a42788487226e233c86b83f9004e0e3413a80cb014632ec04a801b0276066c06182b900be0ccc4ca800121d619f400b84f1090e0fe41cf8029000e0a4411380d3014a122c25b8ac50f19034e0148b890cfa005c278848707f20e7c46783bf0ed22404464860d138240bc53940cb800219f4176801721ae44dc0138029018e025405140878002031c069407d80021da447f8a75000e031c14881eb00fa0f9c6528aa706be2aac1bc87ad01ba0504374808680bb2654000867d05da005c86b8135008a001c14880cb018202fc0f6805d1e02086c567833303a2244440f89890202262a05fc001000e031c0698001000e031c14881eb017e0f9c6528aa715560de406e81410d4a021e35382030d3e021c1ca40cb81821da44808a911602000400380c70196034e10b8a690bee393c36583b08197000400380c7026a0bb414881eb00fa32945538aab06f204dc06e814104060d5a060c001026a261205fc001000e0ccc7278483000e031c36581f702e21cf406e85230dd215cc51c407d80021da44808a91000e0ccc7278a9503a21b2c29181708083225c54880ca800f001c04880071a16000402082c1000e0b640d4826b00fa25ec3388adb019e291c4f186b3170a0e7c19989850a5e1e4c48b88990c1101060038d0b0002033c03e897b0022008c8758135084e002448b891111322b9443680bf0c56207c249850301821fec10384b300820c02060c07d12f6001c40f82c519d902fe03e897b019e43ac4c28b891e5a0eba052c99d0ca2266a04dc0d30ed1025611c8269041603ba03ec00700fa02546858091005300043329137017e32040144095932a01f400080071a161994067809105b204d408a8017103e017478090d7197208644918a911fe6298435983a6810f2274000407d8002001c685809100fa04241ad407d800202440528d0a80e319bc0bf405584d203a2019c66f188d001e00380ce801314bc04d4007800e198c03884870012004438287d700aa0fb40888745168e08741208373026e2c5c4fa400980e2121c003807d010e00cc35980090032022c3b68c8b12020ccc548878b012a263c06080f901ad030600086631086045c2794095800200cc359800700fa00243b6890115221e2c29188ff13ee322c19980870116193433180a1064e26540db8a1b13da15cc3a9809509ed002601986b300fa00243b68901152202843c54009800201c4243807d010e001c3318485006613c406086b30012210c094815700fe0994645833302360a4c15a40c18d66193406080a101b21e2a060c001190201fc0ab86c70d660dd4003831f04ca09c413485cf0e6a07340d78d8b191500ce003808700fa01c40b9876d120200cc07c8515073e124c05080c081f32a44050909c80670004003807d00661db447f8a75010e022c00c807102e6121c3318009132a179c3f780d5022e393465c802704ea07ac15a83308067001c038808702e601f43268663006603f406ac0010bce3d0a019c00100e213c4003808702e601f4243866301f2179c3f785151a2204a4013839f0346040c24980330a4603063b68901112e12cc4c240338002055c7b685c7006609ec3a089f91e0a035406082b3023500ce019802f0625040e13a81eb056a057a07ec0090142427406cc2e712210026875876d1202263c54880090f15021e03e80870d6603f43b68901131e2a4406c878a8053000424384f1022a0bb400b90d707f2111c01440fd8002021c3268071000e18ac3408107190244dc535876d13e223fc4fb832704ae30b47b84087800201f400380f7010e03e6875876d1202263c548909d01b3028406bc07d001300244ca40bf8002121c33184f105da005c4678f01028a0f2407c8f6d017d021e0388487000e198c3158681020e0fac13c876d11fe29d465c857302ba09d41f582790dfa17bc1be86ab0d5203e429b81f713da009c3a980d880fb00040388487000e198c00a84e304263ebc06b80fd00fa) (ReplayFast.packedGroup 6 0x10402d8107000e025403d400d8bde1bf42b88f3b09c6039c0a2800c8083008400286810c56000c083812f20a900860038021008100ae015815d1349010e07286631eae09bc0da83c905b50016021801121d6001400180070086335409c890115221e3448387f512f60b4c29a853305fa012406c894f138207047624043808600140018cd50ede241c46c808100931dbc48088c915222e248758005000e0bf41698c87018a29c408280d88087012402180030ed200ac47f8931134a2b840574043800e031c0398043013e09d2039c0731329027e038820f01c101ce024800501490126003800500e6010604181e3015a031c06080e121ee02ea00bc0030092161c4df4005800a005c0018041012225ec5c481d70ede240447f88c9152243ac84e807f10990106008801780822e24875800503ae000c048905517ba2404464889715221e344c58985020a0b8c16e80c5160e005c7ea4041800a010402dc02b130901060038005012a021c03e899480571da44808a910a5e1e2c246852f000e0bf43b48a9517ae2404118843300810016002897b0056075c001805b1712024482a8bdd120223fc4648a91131601fe29a85330c1e031406e81651b59016e00880058056075c03f8b890952000c048905517ba240447f88c915221e34082898b14e2031430780dd02ca1fec00285a9092604aa002c00320aa24044648a9101222f745c489890a7a262c5ee878d020a12a4062805b0c1e201406e887d000a0e9203fc073004100ae875801100060244015407380ce1da2015c02b0ed6019e47f8ae100062654057892e805743ac010c1e3000e000c041809501a602b406380c1004e0cac042829f2089005e0b280dc801f020c0f1875c8007001c0018011002e019c01580070106005c0078003004200fc08986591416044475d86db02120322010c00312f600ac2498039000e020c00b800f003e00440398d0b0caa176c0e08771120e23fc09688d915c21bb437780b10c72053c40880210782027a033c7d704c61d44278848702321fbc42180c100fe055c07e85cf021a02da015c0070006020c00b800f1a1625ec053876d1202019c0588016800300ac000405b80b60e1a08dc1c3000104660ba8000822f0c14000411584ce0002088c1cf0001043e229800082170bfc000410983a60002081c14d00010406465800081fb0a4c00040f989e6000203cc079000103de085800081e3170400040ef97160002074ca3d000103861f3800081bf03dc00040dd80b63ff206cc05b0685035e470800081a7224c00040cba16e0002064cacd000102ee05d80008187016c7ae40c19c9e000205ece51000102de6b7800081572a9c0004085810a000203fc07f0001028e15c800081370afc000409785760002041c291000101c61a3800080df0d240004069856e0002032c1ab000101660cf800080a3068c000404b834a000201ac1a90001008e0cd8000802f033c00187a7000e005c01a873705ae00444bd80231a163d848758b8902720b4c48089070a5e14cc29a88c910ee23644a4899b133a267c21f8e770d720a2c561837f031d008e0018023002d00d600082630ea61f5c148808321b23edc7a383e1202641343de8a9c802f033c0008007000600444bd87a7052243ac0258a0b00b2002439b80510136038c488864f05b2342c40f886d00ee005c28190d70192129c2b38e4f006a0ea47aa815903be047a02cc00100060044875800712f60a4402c8d0b19161db419989011d662a440c28c5b003a253403789b880970004001801121d6001c4bd8291009601646858f6102720b4c64580ab120214a419988c9136a3a0c7594059826a0002025d0eb03da026a009c03d0025000e00180ce8063000414885e900ca1b8c43540138002021c0f58bd8801f000417681a904d6012a001c001000e000c01884f1090e003c08a89bb0025003e000866f022a179c06a81290fde393c013807f0526003c02c86fd16f1016600085e70fde393c33780d516f2000436385e91b5e042c5aa4029929219544ce40138002004c00181151a1602c405380690ed5004e4ca8001000e000c0188029022a26ec00940298cde179c06a8029007709d402140138002000c08a80071a161dac47f8a750062121c278866f0522004c3d687af0dd215cc18f88430e82056c13d825f0a1a009c04982e505661fbc02c90588027000400181150162001c0188d0b0ed6261448088971522297c04e88ff0c7e122c4a389070fea029c1b5880d012e1ff44278221002609d40ed8043059200a42e883168063000400380030076045468580b10061013e4a68655136d00ee0008045022a0a4401d86c70bd2021c063803300e207ac7b684351ed100ee00080450cde045414880290eae17ac2f6811d05b605248478b791e0a393c5af8163049900a6000866f0fde3d0c727802701be01fc1498b788007033c00180290076028c685804f014205dc5d940a3805200ec00180b70146265205bc001010600a4001848709e2001c14886630246084c05b8f3b0ab23d1c56681730e821d1c0cf90eb13f2170c2db80f101c23c141af8146816f000404184f10522060486c84dd1c9e2b343a990f702f9028e0008d0b000e0a4409c890111fe2a4453a80a30a463cec2ae8559213a0d1c1078329159e18b4197901119c203ac17c40a3800e)))) (q (q (ReplayFast.packedGroup 5 0x22c07c40498006001c00e80050c9e020c02f8089009a012408d848919d601e2026c069007900be8418b2b1202017c548886f022900ae0178013006a000c0038083007a024404d805f00a2375c0098003012200bc087802b009901460098003012200bc087802b0a5e01364d28d13125100be009802b005e001c0878035000a193c0018083090e00f404d807900be022465280ab009a404413a871d024901361cf802b0006420c4808897130a29740af403d800a193c003807100de024a017c0030056004c01a80050c9e001c04190831202225c5488985005e1e3c199809b097201e2017cff10057004c0028007007626ea012c08501e2210c074401b8eda24045488897000a001c340801d0a5e24543048deb1cde00ac2198607046238aa009c1ed000900260018091006d00160678003000e004c048801b12f60014041876f1202225c004811500be37a44c240098026006c00380050666030400482630ea21fba004c01312f6002454a401b8036001c002803b004a001400380c107760ccc0018091007a3b743ab80f1169d009600380050026000c045802512f6020c08a80bb010a0144017811b06e20132017c97b01060ca4195821b009a00bc075403d800a001c3f780c080370044009c0cf0026000c0484013932a004c002801b00aa00143b58909104e23fc4808a91112e015c2d4800314ea001c0418985131e24bc31f8a5f013a02d415488310f1a0544199803d1c15015e016876a80ab000c00380830cb200ec68080d5011603040138085012d006e002876b0026019c00d8006805b01744c2401b8bce196408786c7003a01140b040138036004c4ca802d0ed5004e009801a807b017c08a402d91fe29d448388d9120226344c790590bb62d4c37a836d0241006e4c2802d0ed623fc57089f7120e23640028003000e00ec0458025003627444a0895913ae3cfc0e08323049e0b5402b401b807a1dac47f8a75000a001c5be857300aa161c79d81e3001e32f42f5801a80ab1dac41488fe804b009403280bc807700d4338811701da210c018c085019100b60028007021e00b44c24013800e0014009876b12022a4444b800705fa14bc2468deb00d62f7430487d90866030a016c03d006100ae246802c803b00ec0388083018e03ec01d4005819e00ac4bd80050006001c041801105ae43ac82a8091120223fc5ee88c9152214a400e89b901ae175404581d700fd01260418ca500aa0b7a020c29501e500ae01590eb190e000c82a890115222324054802b800a18ac34080410ed223fc0158049000a01043b489011522001c2f786fd0ae2021c01d8045030e1e2c03e800a8093) (q (ReplayFast.packedGroup 4 0x420c48088dd21d6322c08280130c56001c17e898b125e263c06c80990916175411285b31b9237bc066400b8006420c016800a802f00143278007020e007402280be801f004c315876d026223fc57080168013002400780030122007c17b40098012003a011c12f210500262918013000a193c0018007003e0024271848701ce014c10985f30046072438382f1011a02e4390844b0062009a00fc0030026024407a8036801f000c010809105ee00848758523000602440f18013000a193c003808300da01146458333003e03944fc800f099a025c04d84d107be07a43a2400f83c6004c0038101010a003c012804b0046009c02082da804b004c00380e513f2001432780830146010c32081e500e9007e0418ca501562aac16f4013800a000c0038083002600ac4bd8025007e195400f803b006a018401e809b00a202242928ca500722d1c13187d7090e040a012c007005625ec0028003005e00440128029000214bc5ed9082804b00bc0028003000e00ac66a897b0026193c041802502660454027876d06661fc2017c02b12f60134297848d0026001c0018091010600ba028c02b12f6123400980070006024401a8083007a398404d404d800e004c01d89848057033c002802b137500ce002864f0006001c2f480f70d8e1fbc01980c1004e) (ReplayFast.packedGroup 3 0x2654001800b0166335400d802d0ed9002e0048013132a000c00c800700423354006800e8013004c002864f0006001c04180090bce035401a80df0076043c52386db00de0324044800b00ee129a005c0070012004c06f86b30006420c4808a910f16225c01a86db0192017c04185e7000a193c52380cb0076002c4c28a79009100260098003000e00244bd82d7002243ac04880e3000e004c004800300220244875876300ee020c06d875d02020bdc64585230666042c268809701360f4c0f08df48013002400b801f0006024405082f6803f005c0838681002618ac0018022802f005c0048985003b000c04882f70a82))) (q (ReplayFast.packedGroup 2 0x2ca006c009000a000c00c80130c9e001c041808b001a138c243806304260ed406080bd012e021425f80ef00b2011a006c00d0012000c66a800b001f001417b8529136a195c4a6400d8012000c66a800b21d600144ca8013000e020c07f8c8b0eda0ccc47f80bb14ea43dc4c5871b0cae023a005c009000a) (q (ReplayFast.packedGroup 1 0x1fbc00380c1001600240018000801b001400480328017001400a8012800b00240098003000e00144bd82d700223354007400580120014005800d003a) (ReplayFast.packedGroup 0 0xd1019e003400280130bce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h43 h44 h56 h58 h59 h61 h64 h91 h96 h100 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1022,Z1869,Z2547⟩,⟨⟨Z460,Z3642,Z460,Z460⟩,(R u57 Z1223 57),(R u120 Z2045 120),Z2700⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,(R Z2297 u61 61),(R u120 Z2835 120)⟩,⟨⟨(R u65 Z837 65),Z4088,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1647 1),Z2390,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3417,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,(R Z1904 u69 69),(R Z2588 u122 122)⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3716,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,Z1274,(R u121 Z2100 121),Z2738⟩,⟨⟨(R u7 Z691 7),Z3881,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R Z2328 u125 125),(R u120 Z2887 120)⟩,⟨⟨Z878,Z4120,Z878,Z878⟩,Z1701,(R Z2430 u107 107),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3512,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),(R u70 Z1946 70),Z2640⟩,⟨⟨Z576,Z3762,Z576,Z576⟩,(R Z1321 u122 122),Z2154,Z2771⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,Z2346,(R u120 Z2908 120)⟩,⟨⟨(R u27 Z907 27),Z4147,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u43 Z1760 43),Z2472,Z3257⟩⟩,⟨⟨⟨Z424,Z3575,Z424,Z424⟩,(R u71 Z1146 71),(R u71 Z1988 71),(R u120 Z2678 120)⟩,⟨⟨Z618,Z3810,Z618,Z618⟩,(R u27 Z1383 27),(R (R u43 Z2196 43) u59 59),(R u120 Z2794 120)⟩,⟨⟨Z792,Z4054,Z792,Z792⟩,(R u27 Z1545 27),Z2371,(R u121 Z3027 121)⟩,⟨Z979,(R u100 Z1837 100),(R u57 Z2505 57),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,Z1880,Z2554⟩,⟨⟨(R Z469 u66 66),Z3665,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 (R u27 Z1231 27) 57),Z2064,Z2707⟩,⟨⟨(R u70 Z664 70),Z3863,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1445,(R Z2302 u61 61),(R u120 Z2839 120)⟩,⟨⟨Z849,(R (R Z4094 u32 32) u96 96),Z849,Z849⟩,(R u1 Z1659 1),(R u43 Z2395 43),Z3178⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),(R u6 Z1914 6),(R Z2593 u122 122)⟩,⟨⟨Z528,Z3724,Z528,Z528⟩,(R Z1292 u58 58),Z2117,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),Z2332,(R u120 Z2892 120)⟩,⟨⟨Z886,Z4133,Z886,Z886⟩,(R u100 Z1720 100),Z2435,Z3231⟩⟩,⟨⟨⟨Z391,Z3521,Z391,Z391⟩,Z1105,(R u70 Z1951 70),Z2644⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,(R u27 Z1333 27),(R Z2164 u122 122),(R u120 Z2781 120)⟩,⟨⟨Z739,Z4037,Z739,Z739⟩,Z1513,Z2357,(R u57 Z2926 57)⟩,⟨⟨Z928,Z4152,Z928,Z928⟩,(R u100 Z1775 100),Z2484,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z434,Z3591,Z434,Z434⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z2682⟩,⟨⟨(R Z627 u69 69),Z3820,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R u100 Z2263 100),Z2806⟩,⟨⟨(R u1 Z804 1),Z4058,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2377,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z988,(R u100 Z1841 100),(R u121 Z2519 121),Z3320⟩⟩⟩,⟨⟨⟨⟨Z141,Z3385,Z141,Z141⟩,Z1041,Z1886,(R Z2565 u58 58)⟩,⟨⟨Z474,Z3692,Z474,Z474⟩,(R u121 Z1249 121),(R u57 Z2074 57),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3873,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),Z2311,Z2844⟩,⟨⟨Z860,(R (R Z4099 u32 32) u96 96),Z860,Z860⟩,(R u65 Z1676 65),Z2410,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3469,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R u6 Z1923 6),Z2606⟩,⟨⟨Z561,Z3739,Z561,Z561⟩,Z1297,Z2135,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z706 7),Z4021,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),Z2336,(R u120 Z2897 120)⟩,⟨⟨(R Z895 u66 66),Z4138,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1725,(R (R Z2460 u44 44) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3563,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1124 7),(R u7 Z1967 7),Z2649⟩,⟨⟨(R Z601 u5 5),Z3783,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u27 Z1345 27) u59 59),(R Z2168 u122 122),Z2785⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4042,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1525,Z2361,(R u121 Z2936 121)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4157,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u100 Z1826 100),Z2488,Z3293⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3602,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1164,(R u71 Z2003 71),(R u120 Z2686 120)⟩,⟨⟨Z633,Z3833,Z633,Z633⟩,Z1417,(R u100 Z2267 100),Z2820⟩,⟨⟨(R u65 Z821 65),(R (R Z4077 u32 32) u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2381,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z1000,(R u100 Z1847 100),(R u121 Z2528 121),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3403,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1895,Z2577⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3710,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u121 Z1261 121),(R u57 Z2081 57),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3877,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,(R Z2323 u125 125),Z2849⟩,⟨⟨Z872,Z4115,Z872,Z872⟩,(R u65 Z1684 65),Z2418,Z3199⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3486,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),(R u70 Z1938 70),(R Z2618 u59 59)⟩,⟨⟨Z569,Z3756,Z569,Z569⟩,(R Z1317 u122 122),(R (R Z2143 u44 44) u58 58),Z2760⟩,⟨⟨(R u71 Z721 71),Z4026,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2341,(R u120 Z2903 120)⟩,⟨⟨(R u27 Z900 27),Z4142,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u100 Z1733 100),Z2466,Z3247⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3569,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1130 7),(R u7 Z1974 7),(R u120 Z2674 120)⟩,⟨⟨Z610,Z3789,Z610,Z610⟩,Z1375,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u120 Z2790 120)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4047,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1530 u96 96),Z2366,(R u121 Z2943 121)⟩,⟨⟨Z973,Z4165,Z973,Z973⟩,(R u100 Z1830 100),(R u57 Z2497 57),(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z453,Z3632,Z453,Z453⟩,(R u120 Z1202 120),(R (R (R Z2034 u8 8) u36 36) u56 56),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u6 Z642 6),Z3840,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1424 u91 91) u96 96),Z2276,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z830 65),Z4083,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1585 u91 91) u96 96),Z2385,Z3096⟩,⟨Z1004,(R u100 Z1851 100),Z2537,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1025 u5 5),(R Z1874 u5 5),Z2548⟩,⟨⟨Z463,Z3645,Z463,Z463⟩,(R u57 Z1225 57),(R u120 (R u100 Z2049 100) 120),Z2703⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1433,(R Z2299 u61 61),(R u120 Z2836 120)⟩,⟨⟨Z840,Z4089,Z840,Z840⟩,(R u1 Z1650 1),Z2392,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3420,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),Z1905,(R Z2589 u122 122)⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3718,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,Z1275,(R u121 Z2107 121),Z2739⟩,⟨⟨(R u7 Z694 7),Z3882,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,Z2329,(R u120 Z2888 120)⟩,⟨⟨Z880,Z4121,Z880,Z880⟩,Z1710,(R Z2431 u107 107),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3515,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1100 70),(R u70 Z1947 70),Z2641⟩,⟨⟨Z577,Z3763,Z577,Z577⟩,(R u27 Z1323 27),Z2156,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1502 u32 32),Z2348,(R u120 Z2909 120)⟩,⟨⟨(R u27 Z913 27),Z4148,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u43 Z1763 43),Z2477,(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z425,Z3578,Z425,Z425⟩,(R u71 Z1148 71),(R u71 Z1991 71),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z619,Z3816,Z619,Z619⟩,(R u27 Z1384 27),(R u100 Z2260 100),Z2796⟩,⟨⟨(R u1 Z798 1),Z4055,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1546 27),Z2372,(R u121 Z3036 121)⟩,⟨Z980,(R u100 Z1838 100),(R u57 Z2506 57),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,Z1881,Z2557⟩,⟨⟨(R Z471 u66 66),Z3666,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 (R u27 Z1232 27) 57),(R u57 (R u43 Z2067 43) 57),Z2710⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1449,Z2304,(R u120 Z2840 120)⟩,⟨⟨Z854,(R (R Z4095 u32 32) u96 96),Z854,Z854⟩,Z1661,Z2398,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1071 6),(R u6 Z1915 6),Z2594⟩,⟨⟨(R Z550 u44 44),Z3733,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1293 u58 58),Z2122,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z701 7),Z4016,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2333,(R u120 Z2893 120)⟩,⟨⟨Z889,Z4134,Z889,Z889⟩,(R u100 Z1721 100),(R (R Z2456 u44 44) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1110,Z1952,Z2645⟩,⟨⟨Z590,Z3778,Z590,Z590⟩,(R u27 Z1334 27),Z2165,(R u120 Z2782 120)⟩,⟨⟨Z746,Z4039,Z746,Z746⟩,Z1514,Z2358,(R u57 Z2927 57)⟩,⟨⟨Z931,Z4153,Z931,Z931⟩,(R u100 Z1778 100),Z2485,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z437,Z3593,Z437,Z437⟩,(R u71 Z1155 71),(R u71 Z1999 71),(R u100 Z2683 100)⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R u100 Z2264 100),Z2817⟩,⟨⟨(R u1 Z809 1),Z4060,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1552 27),Z2378,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z989,(R u100 Z1842 100),(R u121 Z2522 121),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3386,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1043,Z1889,(R Z2566 u58 58)⟩,⟨⟨(R u27 Z477 27),Z3696,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1251 121),(R u57 (R u43 Z2076 43) 57),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3874,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1455,Z2313,Z2845⟩,⟨⟨Z863,(R (R Z4100 u32 32) u96 96),Z863,Z863⟩,(R u65 Z1679 65),Z2411,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3470,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1079,(R u6 Z1924 6),Z2613⟩,⟨⟨Z563,Z3742,Z563,Z563⟩,Z1306,(R (R Z2138 u44 44) u58 58),Z2753⟩,⟨⟨(R u71 Z714 71),Z4023,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2337,(R u120 Z2898 120)⟩,⟨⟨(R Z896 u66 66),Z4139,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1727,(R (R Z2461 u44 44) u64 64),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3564,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),(R u7 Z1968 7),Z2651⟩,⟨⟨(R Z602 u5 5),Z3784,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1346 27) u59 59),(R Z2169 u122 122),Z2786⟩,⟨⟨Z769,Z4043,Z769,Z769⟩,Z1526,Z2362,(R u121 Z2937 121)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4159,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u100 Z1827 100),(R u57 Z2490 57),(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z448,Z3613,Z448,Z448⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u71 Z2004 71),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z635 6),Z3835,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,Z2268,Z2821⟩,⟨⟨(R u65 Z824 65),Z4079,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1581 u91 91) u96 96),Z2382,Z3085⟩,⟨Z1001,(R u100 Z1848 100),(R u121 Z2529 121),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3412,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),(R Z1900 u69 69),Z2579⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3712,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R Z1263 u91 91),(R u57 Z2083 57),Z2729⟩,⟨⟨Z682,Z3878,Z682,Z682⟩,Z1460,(R Z2325 u125 125),Z2850⟩,⟨⟨Z873,Z4116,Z873,Z873⟩,(R u65 Z1685 65),Z2422,Z3200⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3491,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),(R u70 Z1940 70),(R Z2619 u59 59)⟩,⟨⟨Z570,Z3758,Z570,Z570⟩,(R Z1318 u122 122),Z2147,Z2761⟩,⟨⟨(R u71 Z723 71),Z4027,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,Z2342,(R u120 Z2905 120)⟩,⟨⟨Z902,Z4144,Z902,Z902⟩,Z1736,Z2467,Z3254⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3570,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1139 71),(R u7 Z1976 7),Z2675⟩,⟨⟨Z612,Z3801,Z612,Z612⟩,(R u27 Z1377 27),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u120 Z2791 120)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4049,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1531 u96 96),Z2367,(R u121 Z2944 121)⟩,⟨⟨Z975,Z4166,Z975,Z975⟩,(R u100 Z1832 100),(R u57 Z2499 57),Z3302⟩⟩,⟨⟨⟨Z454,Z3633,Z454,Z454⟩,(R (R Z1210 u72 72) u96 96),(R u100 Z2038 100),(R u120 Z2691 120)⟩,⟨⟨(R u6 Z644 6),Z3841,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1426 u91 91) u96 96),Z2280,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z832 65),Z4084,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1586 u91 91),(R u43 Z2387 43),Z3097⟩,⟨Z1013,Z1852,Z2541,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3375,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1027 u5 5),(R Z1875 u5 5),Z2551⟩,⟨⟨Z466,Z3651,Z466,Z466⟩,(R u57 Z1226 57),(R u120 Z2051 120),Z2704⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1434,(R Z2300 u61 61),(R u120 Z2837 120)⟩,⟨⟨Z845,(R (R Z4091 u32 32) u96 96),Z845,Z845⟩,(R u1 Z1653 1),(R u43 Z2393 43),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3432,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),(R u6 Z1909 6),(R Z2591 u122 122)⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3719,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,Z1277,(R u121 Z2109 121),Z2742⟩,⟨⟨(R u7 Z695 7),Z3883,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,Z2330,(R u120 Z2889 120)⟩,⟨⟨Z882,Z4122,Z882,Z882⟩,(R (R Z1715 u2 2) u36 36),(R Z2433 u107 107),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3517,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1102 70),(R u70 Z1949 70),Z2642⟩,⟨⟨Z578,Z3771,Z578,Z578⟩,(R u27 Z1325 27),Z2158,(R Z2777 u56 56)⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1505 u32 32),Z2351,(R u120 Z2910 120)⟩,⟨⟨(R u27 Z916 27),Z4150,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1769 u3 3) u36 36),Z2482,(R Z3259 u125 125)⟩⟩,⟨⟨⟨Z431,Z3579,Z431,Z431⟩,(R u71 Z1150 71),(R u71 Z1993 71),(R u120 Z2680 120)⟩,⟨⟨Z622,Z3817,Z622,Z622⟩,(R u27 Z1385 27),Z2261,Z2797⟩,⟨⟨(R u1 Z800 1),Z4056,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1547 27),Z2374,(R (R Z3050 u91 91) u107 107)⟩,⟨Z982,(R u100 Z1839 100),Z2511,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,Z1883,(R Z2562 u58 58)⟩,⟨⟨(R Z472 u66 66),Z3689,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1234 57),(R u57 Z2070 57),Z2712⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1450 u61 61),Z2306,(R u120 Z2841 120)⟩,⟨⟨Z856,(R (R Z4096 u32 32) u96 96),Z856,Z856⟩,(R u65 Z1670 65),(R u43 Z2399 43),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3445,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1074 6),(R u6 Z1918 6),Z2597⟩,⟨⟨(R Z551 u44 44),Z3735,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1294 u58 58),Z2124,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z703 7),Z4018,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2334,(R u120 Z2894 120)⟩,⟨⟨(R Z892 u66 66),Z4135,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u100 Z1722 100),(R (R Z2458 u44 44) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3531,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),(R u7 Z1962 7),Z2646⟩,⟨⟨Z596,Z3780,Z596,Z596⟩,(R u27 Z1336 27),(R Z2166 u122 122),(R u120 Z2783 120)⟩,⟨⟨Z752,Z4040,Z752,Z752⟩,Z1516,Z2359,(R u57 Z2928 57)⟩,⟨⟨Z937,Z4155,Z937,Z937⟩,Z1784,Z2486,Z3291⟩⟩,⟨⟨⟨Z440,Z3596,Z440,Z440⟩,(R u71 Z1156 71),(R u71 Z2000 71),(R u120 Z2684 120)⟩,⟨⟨(R Z630 u69 69),Z3824,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1415,Z2265,Z2818⟩,⟨⟨(R u1 Z811 1),Z4061,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1553 27),Z2379,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z994,(R u100 Z1843 100),(R u121 Z2523 121),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3388,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1045,Z1890,(R Z2567 u58 58)⟩,⟨⟨(R u43 Z478 43),Z3707,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u121 Z1252 121),(R u57 (R u43 Z2078 43) 57),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2315,Z2846⟩,⟨⟨(R Z866 u2 2),(R (R Z4101 u32 32) u96 96),(R Z866 u2 2),(R Z866 u2 2)⟩,(R u65 Z1681 65),Z2412,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3472,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1086 70),(R u6 Z1925 6),(R Z2615 u59 59)⟩,⟨⟨Z566,Z3746,Z566,Z566⟩,Z1307,(R (R Z2140 u44 44) u58 58),Z2758⟩,⟨⟨(R u71 Z717 71),Z4024,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2339,(R u120 Z2900 120)⟩,⟨⟨(R Z897 u66 66),Z4140,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u100 Z1730 100),Z2463,Z3243⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3566,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1127 7),(R u7 Z1971 7),Z2656⟩,⟨⟨Z607,Z3786,Z607,Z607⟩,(R (R u27 Z1347 27) u59 59),(R u43 Z2185 43),Z2787⟩,⟨⟨Z772,Z4045,Z772,Z772⟩,(R Z1528 u96 96),Z2363,(R u121 Z2938 121)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4160,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u100 Z1828 100),(R u57 Z2493 57),Z3296⟩⟩,⟨⟨⟨Z450,Z3620,Z450,Z450⟩,(R u120 Z1193 120),Z2005,Z2688⟩,⟨⟨(R u6 Z638 6),Z3837,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1422 u91 91) u96 96),(R u100 Z2269 100),Z2823⟩,⟨⟨(R u65 Z826 65),Z4081,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1582 u91 91) u96 96),(R u43 Z2383 43),Z3087⟩,⟨Z1002,(R u100 Z1849 100),(R u121 Z2531 121),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3413,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1054 u69 69),(R Z1901 u69 69),Z2583⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3713,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1269,(R u121 Z2096 121),Z2730⟩,⟨⟨Z686,Z3879,Z686,Z686⟩,Z1462,(R Z2326 u125 125),Z2858⟩,⟨⟨Z875,Z4117,Z875,Z875⟩,Z1687,Z2424,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3495,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2637⟩,⟨⟨Z574,Z3759,Z574,Z574⟩,(R Z1319 u122 122),Z2150,Z2762⟩,⟨⟨(R u71 Z726 71),Z4029,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,Z2343,(R u120 Z2906 120)⟩,⟨⟨(R u27 Z903 27),Z4145,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1744 u66 66),Z2468,Z3255⟩⟩,⟨⟨⟨Z417,Z3572,Z417,Z417⟩,(R u71 Z1142 71),(R u7 Z1977 7),(R u100 Z2676 100)⟩,⟨⟨Z613,Z3803,Z613,Z613⟩,(R u27 Z1378 27),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u120 Z2792 120)⟩,⟨⟨(R (R Z790 u72 72) u96 96),(R (R Z4050 u32 32) u96 96),(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R Z1533 u96 96),Z2368,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z976,Z4167,Z976,Z976⟩,(R u100 Z1834 100),(R u57 Z2502 57),(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z457,Z3635,Z457,Z457⟩,Z1216,(R u120 Z2040 120),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,Z2283,(R u120 Z2833 120)⟩,⟨⟨(R u65 Z834 65),Z4085,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1640,(R u43 Z2388 43),(R Z3099 u122 122)⟩,⟨Z1017,Z1860,Z2544,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3376,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1032,(R Z1876 u5 5),Z2553⟩,⟨⟨(R Z468 u66 66),Z3661,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 (R u27 Z1229 27) 57),(R u120 (R u100 Z2054 100) 120),Z2706⟩,⟨⟨(R u70 Z661 70),Z3862,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1440,(R Z2301 u61 61),(R u120 Z2838 120)⟩,⟨⟨Z847,(R (R Z4093 u32 32) u96 96),Z847,Z847⟩,(R u1 Z1656 1),(R u43 Z2394 43),Z3158⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3437,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1067 6),(R u6 Z1912 6),(R Z2592 u122 122)⟩,⟨⟨Z527,Z3722,Z527,Z527⟩,(R Z1291 u58 58),(R Z2112 u107 107),Z2745⟩,⟨⟨(R u7 Z697 7),Z3885,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1475,Z2331,(R u120 Z2890 120)⟩,⟨⟨Z884,Z4132,Z884,Z884⟩,(R (R Z1716 u2 2) u36 36),(R Z2434 u107 107),Z3211⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3519,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1103 70),(R u70 Z1950 70),Z2643⟩,⟨⟨Z579,Z3775,Z579,Z579⟩,(R u27 Z1328 27),Z2161,(R u120 Z2780 120)⟩,⟨⟨Z735,(R (R Z4035 u32 32) u96 96),Z735,Z735⟩,Z1512,Z2356,(R u120 Z2911 120)⟩,⟨⟨Z925,Z4151,Z925,Z925⟩,(R u100 Z1773 100),Z2483,(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z433,Z3589,Z433,Z433⟩,(R u71 Z1152 71),(R u71 Z1994 71),(R u100 Z2681 100)⟩,⟨⟨Z625,Z3818,Z625,Z625⟩,Z1389,Z2262,Z2804⟩,⟨⟨(R u1 Z802 1),Z4057,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1549,Z2376,Z3052⟩,⟨Z985,(R u100 Z1840 100),(R u121 Z2516 121),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3384,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1039,Z1884,(R Z2563 u58 58)⟩,⟨⟨(R Z473 u66 66),Z3690,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1235 57),(R u57 Z2072 57),Z2713⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u61 61),Z2307,Z2843⟩,⟨⟨Z858,(R (R Z4097 u32 32) u96 96),Z858,Z858⟩,(R u65 Z1673 65),(R u43 Z2401 43),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R u6 Z1921 6),Z2600⟩,⟨⟨Z556,Z3737,Z556,Z556⟩,(R Z1295 u58 58),Z2126,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z704 7),(R (R Z4019 u32 32) u96 96),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),Z2335,(R u120 Z2896 120)⟩,⟨⟨(R Z894 u66 66),Z4137,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1724,(R Z2459 u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3545,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1120 7),(R u7 Z1965 7),Z2647⟩,⟨⟨Z599,Z3782,Z599,Z599⟩,(R (R u27 Z1344 27) u59 59),(R Z2167 u122 122),Z2784⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4041,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1517,Z2360,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4156,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R (R Z1798 u67 67) u107 107),Z2487,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3598,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1158,(R u71 Z2002 71),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R Z631 u69 69),Z3830,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1416,(R u100 Z2266 100),Z2819⟩,⟨⟨Z814,Z4062,Z814,Z814⟩,Z1575,Z2380,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z999,(R u100 Z1846 100),(R u121 Z2525 121),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3390,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1048,Z1892,Z2570⟩,⟨⟨(R u27 Z480 27),Z3708,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1260 121),(R u57 (R u43 Z2080 43) 57),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3876,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2317,Z2847⟩,⟨⟨(R Z868 u2 2),Z4114,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u65 Z1682 65),Z2416,Z3198⟩⟩,⟨⟨⟨Z368,Z3483,Z368,Z368⟩,(R u70 Z1089 70),(R u70 Z1935 70),(R Z2616 u59 59)⟩,⟨⟨Z567,Z3749,Z567,Z567⟩,Z1312,(R (R Z2141 u44 44) u58 58),Z2759⟩,⟨⟨(R u71 Z720 71),Z4025,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2340,(R u120 Z2902 120)⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,(R u100 Z1731 100),Z2464,Z3244⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3568,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1129 7),(R u7 Z1973 7),Z2662⟩,⟨⟨Z609,Z3787,Z609,Z609⟩,(R (R u27 Z1348 27) u59 59),(R u43 Z2188 43),Z2788⟩,⟨⟨Z778,Z4046,Z778,Z778⟩,(R Z1529 u96 96),Z2365,(R u121 Z2942 121)⟩,⟨⟨Z951,Z4161,Z951,Z951⟩,(R u100 Z1829 100),(R u57 Z2496 57),(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z451,Z3629,Z451,Z451⟩,(R u120 Z1196 120),Z2011,(R u100 Z2689 100)⟩,⟨⟨(R u6 Z641 6),Z3839,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1423 u91 91) u96 96),(R Z2272 u107 107),Z2824⟩,⟨⟨(R u65 Z828 65),Z4082,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1583 u91 91) u96 96),Z2384,Z3088⟩,⟨Z1003,(R u100 Z1850 100),(R u121 Z2532 121),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3415,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1055 u69 69),(R Z1902 u69 69),Z2586⟩,⟨⟨Z501,Z3715,Z501,Z501⟩,Z1270,(R u121 Z2098 121),Z2736⟩,⟨⟨(R u7 Z688 7),Z3880,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,(R Z2327 u125 125),(R u120 Z2886 120)⟩,⟨⟨Z876,Z4118,Z876,Z876⟩,Z1693,(R Z2429 u107 107),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3509,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2639⟩,⟨⟨Z575,Z3760,Z575,Z575⟩,(R Z1320 u122 122),Z2152,Z2770⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,Z2345,(R u120 Z2907 120)⟩,⟨⟨Z905,Z4146,Z905,Z905⟩,Z1746,Z2469,Z3256⟩⟩,⟨⟨⟨Z421,Z3574,Z421,Z421⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2677⟩,⟨⟨Z616,Z3806,Z616,Z616⟩,(R u27 Z1379 27),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u120 Z2793 120)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4052,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1534,Z2369,(R u121 Z3026 121)⟩,⟨Z978,(R u100 Z1836 100),(R u57 Z2503 57),(R u120 Z3307 120)⟩⟩,⟨⟨⟨Z459,Z3641,Z459,Z459⟩,(R u57 (R u27 Z1220 27) 57),(R u120 (R u100 Z2043 100) 120),(R u100 Z2693 100)⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1430,Z2294,(R u120 Z2834 120)⟩,⟨⟨(R u65 Z835 65),Z4087,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1644 1),(R u43 Z2389 43),(R Z3100 u122 122)⟩,⟨Z1019,Z1866,Z2545,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
