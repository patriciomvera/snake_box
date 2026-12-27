import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3195173) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 128655343566906) (lf 15503515811) (lf 15503515811)) (lf 8412670172896167501956) (lf 1062977070778040516)) (node (node (lf 1695903) (lf 3342667) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 10330428900450345598996) (lf 3375485) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416508055) (lf 14698569875) (lf 9372022478413690945710)) (node (node (lf 10671579287) (lf 15436144742) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 139103053717709) (lf 17181958334))) (node (node (node (lf 73733) (lf 3260715) (lf 73733) (lf 73733)) (node (lf 101716168335525) (lf 126458065109076) (lf 101716168335525) (lf 101716168335525)) (lf 118211393151171) (lf 131407143526567)) (node (node (lf 5570224147) (lf 3318163) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 15906480331) (lf 68726792478765)) (node (node (lf 1269787) (lf 1187845) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 990910679573217476) (lf 1153052362330144944)) (node (node (lf 6644080675) (lf 13422960712) (lf 6644080675) (lf 6644080675)) (lf 1144019321196232862) (lf 6107619407) (lf 3350935))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 138553095848026) (lf 58827831894059) (lf 58827831894059)) (lf 12101532530700077006856) (lf 57731139051561)) (node (node (lf 5704425491) (lf 3506535) (lf 5704425491) (lf 5704425491)) (lf 11215841098488869093392) (lf 14027448519) (lf 15906676941)) (node (node (lf 120409073901723) (lf 15301640197) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 118211594469526) (lf 25233924152)) (node (node (lf 2751766563) (lf 16912621692) (lf 2751766563) (lf 2751766563)) (lf 13624713411) (lf 7181459523) (lf 3326221))) (node (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (node (lf 1053944579064430763) (lf 139654889193596) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 47830433718291) (lf 3482023) (lf 47830433718291) (lf 47830433718291)) (lf 4094107699) (lf 5704933443) (lf 13503584176538449985582)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 8389107771) (lf 1794139) (lf 25502392380)) (node (node (lf 1026915284114751620) (lf 109962437656616) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530505183301) (lf 57731139018789) (lf 3408153)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 116561655005256) (lf 26940786663461) (lf 26940786663461)) (lf 47834058006599) (lf 1062977070777794724)) (node (node (lf 139273) (lf 3227987) (lf 139273) (lf 139273)) (lf 12684992677) (lf 129207314768067) (lf 131407411962027)) (node (node (lf 119307280507029) (lf 3473789) (lf 119307280507029) (lf 119307280507029)) (lf 12819161239) (lf 186922681647124) (lf 16040960177)) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 1135028616763703452) (lf 17249067261))) (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 97318121808009) (lf 139652204838996) (lf 97318121808009) (lf 97318121808009)) (lf 7896134315035445444742) (lf 1044962122311188646)) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 14832738501) (lf 13429788191944845393964)) (node (node (lf 50031738740763) (lf 10201636888) (lf 50031738740763) (lf 50031738740763)) (lf 66524279021593) (lf 990910679573102740) (lf 1153051262549885104)) (node (node (lf 87650737709102135901454371) (lf 14362484822) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969645944864) (lf 8523538463) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 3277119) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736881380318609451) (lf 136354743648356) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 5704491029) (lf 3441003) (lf 5704491029) (lf 5704491029)) (lf 797232803100295312) (lf 16040714439) (lf 139104127590605)) (node (node (lf 981886983952621714) (lf 15704342533) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911276715) (lf 136903762043081) (lf 141303956185273)) (node (node (lf 6778298403) (lf 102264782405656) (lf 6778298403) (lf 6778298403)) (lf 14161600707) (lf 15369789635) (lf 3260687))) (node (node (node (lf 1679517) (lf 3227975) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 8560262138234951729288) (lf 15638012073)) (node (node (lf 10268893331) (lf 3473779) (lf 10268893331) (lf 10268893331)) (lf 3825508373) (lf 5839151123) (lf 16040943791)) (node (node (lf 8117414157133615939732) (lf 12483354682) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 121510733439131) (lf 141304224522429)) (node (node (lf 56628003282983) (lf 125355600674856) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853827) (lf 13134550210374361710628) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 126457259802696) (lf 57727649128485) (lf 57727649128485)) (lf 56630687948871) (lf 108202919607636519910162470)) (node (node (lf 1187977) (lf 3424597) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (lf 104465954029718) (lf 121510599237843) (lf 17248936145)) (node (node (lf 2214830105) (lf 17046757502) (lf 2214830105) (lf 2214830105)) (lf 11732696719070832476190) (lf 745551) (lf 3162371))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 128657222615126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 66527500755045)) (node (node (lf 12013756563) (lf 3424613) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 1695823) (lf 15906726093)) (node (node (lf 87421711769747) (lf 12483338298) (lf 87421711769747) (lf 87421711769747)) (lf 136901614182553) (lf 1540278906820018198) (lf 203416228479026)) (node (node (lf 15235063971) (lf 15302008932) (lf 15235063971) (lf 15235063971)) (lf 4765294659) (lf 1859683) (lf 3211529))) (node (node (node (lf 7379454313395251101828) (lf 3440961) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204227498147) (lf 136354877866086) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906183) (lf 15638257833)) (node (node (lf 117108525670547) (lf 3195245) (lf 117108525670547) (lf 117108525670547)) (lf 417811) (lf 5436448841) (lf 69826438324327)) (node (node (lf 2214830101) (lf 16912449541) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 119311307448473) (lf 140754200363192)) (node (node (lf 6778363941) (lf 119856968712216) (lf 6778363941) (lf 6778363941)) (lf 8338874188302428700867) (lf 15504007331) (lf 3195157))) (node (node (node (lf 9961593105864873607174) (lf 3424585) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315267629) (lf 58829979623499) (lf 61030211084363)) (node (node (lf 14429659287) (lf 3408249) (lf 14429659287) (lf 14429659287)) (lf 1387139474911428628) (lf 14430150867) (lf 17114718415)) (node (node (lf 270367) (lf 14228185172) (lf 270367) (lf 270367)) (lf 8389107757) (lf 120960977551514) (lf 140754468700348)) (node (node (lf 96218610196643) (lf 138549740404776) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 128108474425541) (lf 3391773)))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 139651399532616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007083520195) (lf 128108608643271)) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 7315497029) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 3539327) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 466969) (lf 121510599237829) (lf 17248919729)) (node (node (lf 88521290481808) (lf 11275477032) (lf 88521290481808) (lf 88521290481808)) (lf 140200551866543) (lf 1040471) (lf 3227907))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 8560118009301034107016) (lf 125358956118106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532530700077023300) (lf 66527500754985)) (node (node (lf 1677893651) (lf 3359079) (lf 1677893651) (lf 1677893651)) (lf 8781505959783715651750) (lf 647243) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051482) (lf 118761685926086) (lf 15168323762)) (node (node (lf 12013887651) (lf 15704662122) (lf 12013887651) (lf 12013887651)) (lf 5570617411) (lf 6778806307) (lf 3195149))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 138554169589866) (lf 129205167055019) (lf 129205167055019)) (lf 128107132035269) (lf 16712016101)) (node (node (lf 954846693886673028) (lf 3244399) (lf 954846693886673028) (lf 954846693886673028)) (lf 1466531) (lf 941365585509941392) (lf 69826438324271)) (node (node (lf 10805813403) (lf 1187847) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 977398781112287384) (lf 1153058409375531192)) (node (node (lf 125905692565667) (lf 136349643374616) (lf 125905692565667) (lf 125905692565667)) (lf 46734412128323) (lf 1876069) (lf 3211543))) (node (node (node (lf 1302663) (lf 3162443) (lf 1302663) (lf 1302663)) (lf 90673421238059478307651620) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 14429708439) (lf 3506553) (lf 14429708439) (lf 14429708439)) (lf 12416606375) (lf 14698602707) (lf 131407411994799)) (node (node (lf 253975) (lf 14630838362) (lf 253975) (lf 253975)) (lf 103916332482716) (lf 139103053766869) (lf 210015244632126)) (node (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (lf 7822338331541218279556) (lf 125909316706469) (lf 3359011))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 136351925076026) (lf 15503581351) (lf 15503581351)) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 1695919) (lf 3178833) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 120410416439491) (lf 130307900334283)) (node (node (lf 10330428896601853558792) (lf 3391869) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819259559) (lf 1744981) (lf 16040960233)) (node (node (lf 12819095707) (lf 15704342535) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 139103053717661) (lf 140754603065534))) (node (node (node (lf 172037) (lf 3309867) (lf 172037) (lf 172037)) (node (lf 92919941079177) (lf 128657088397396) (lf 92919941079177) (lf 92919941079177)) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 5570256915) (lf 3342687) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 14027432133) (lf 68726792429645)) (node (node (lf 32437673631771) (lf 1089553) (lf 32437673631771) (lf 32437673631771)) (lf 3825541145) (lf 990910679573217428) (lf 1071986469257216176)) (node (node (lf 2886000675) (lf 14227767313) (lf 2886000675) (lf 2886000675)) (lf 4094042145) (lf 8523571287) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 3473723) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861283) (lf 139652607492186) (lf 58827831861283) (lf 58827831861283)) (lf 114912455614661) (lf 66527500509225)) (node (node (lf 1946361877) (lf 3539303) (lf 1946361877) (lf 1946361877)) (lf 11879702701) (lf 16040730831) (lf 15906676909)) (node (node (lf 120409073868947) (lf 15301910628) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 119311441764553) (lf 206716307046456)) (node (node (lf 55528088969251) (lf 17046683665) (lf 55528088969251) (lf 55528088969251)) (lf 14161584323) (lf 7181459491) (lf 3162383))) (node (node (node (lf 1417349) (lf 3227973) (lf 1417349) (lf 1417349)) (lf 1053944579064422562) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 47830836387863) (lf 3359091) (lf 47830836387863) (lf 47830836387863)) (lf 3825623061) (lf 5704933395) (lf 16040943847)) (node (node (lf 12684861589) (lf 11274616839) (lf 12684861589) (lf 12684861589)) (lf 4094124077) (lf 6107586587) (lf 208915598770236)) (node (node (lf 1026915284316102788) (lf 116559507521576) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 55531042054213) (lf 59930162274341) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 117661166649416) (lf 22542605918217) (lf 22542605918217)) (lf 56630151028807) (lf 1892455)) (node (node (lf 270353) (lf 3277139) (lf 270353) (lf 270353)) (lf 15906218149) (lf 981897982156300482) (lf 129207851638955)) (node (node (lf 119307817394327) (lf 3506557) (lf 119307817394327) (lf 119307817394327)) (lf 104465954128038) (lf 1531270608053633044) (lf 17248936169)) (node (node (lf 2214846489) (lf 16912449543) (lf 2214846489) (lf 2214846489)) (lf 8523341855) (lf 1135028616763637916) (lf 17249067257))) (node (node (node (lf 1220741) (lf 3244337) (lf 1220741) (lf 1220741)) (node (lf 128105521160357) (lf 119861129461846) (lf 128105521160357) (lf 128105521160357)) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 15906480325) (lf 13429788191944442740780)) (node (node (lf 50031738707987) (lf 11274616837) (lf 50031738707987) (lf 50031738707987)) (lf 12416524441) (lf 1761367) (lf 811091)) (node (node (lf 11208532131) (lf 14630469649) (lf 11208532131) (lf 11208532131)) (lf 1441185969377509408) (lf 12913288354633530064926) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3309887) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 138553766936676) (lf 102816082665643) (lf 102816082665643)) (lf 119311039013063) (lf 128108608659625)) (node (node (lf 83418980732527781374738436) (lf 3457387) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1466419) (lf 1071971074416656582) (lf 139104127590573)) (node (node (lf 1286173) (lf 15704563818) (lf 1286173) (lf 1286173)) (lf 105015911276699) (lf 119311441666201) (lf 141303956054201)) (node (node (lf 3020234789) (lf 109961363914776) (lf 3020234789) (lf 3020234789)) (lf 15235342531) (lf 15369789603) (lf 3293455))) (node (node (node (lf 1679533) (lf 3342663) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 118207768879251) (lf 3506547) (lf 118207768879251) (lf 118207768879251)) (lf 4093943829) (lf 6107586627) (lf 17114718439)) (node (node (lf 1302559) (lf 13422362631) (lf 1302559) (lf 1302559)) (lf 499757) (lf 121510733373595) (lf 139104127525053)) (node (node (lf 56628003266595) (lf 126455112319016) (lf 56628003266595) (lf 56628003266595)) (lf 125907571876035) (lf 13134568224772871192612) (lf 3195163)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 128656283091016) (lf 57727112224777) (lf 57727112224777)) (lf 98530627489893313900199942) (lf 13208337187768711561254)) (node (node (lf 1319057) (lf 3473749) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 7315497035) (lf 1062978719843958954)) (node (node (lf 119309428072601) (lf 3408255) (lf 119309428072601) (lf 119309428072601)) (lf 104465551376534) (lf 119311307530437) (lf 17248936113)) (node (node (lf 270365) (lf 10200743953) (lf 270365) (lf 270365)) (lf 12819325103) (lf 1040475) (lf 3187075))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 136353804124246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 14161240211) (lf 3457381) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 5436465227) (lf 15906726061)) (node (node (lf 102815008792731) (lf 13422862408) (lf 102815008792731) (lf 102815008792731)) (lf 136351858360472) (lf 119311441748167) (lf 1859795)) (node (node (lf 11476983971) (lf 15435874321) (lf 11476983971) (lf 11476983971)) (lf 5033730115) (lf 6913040483) (lf 3227913))) (node (node (node (lf 368669) (lf 3473729) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 138553901154406) (lf 129205167038635) (lf 129205167038635)) (lf 119310502125705) (lf 136904835915977)) (node (node (lf 117108525703317) (lf 3244397) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 12396576851988690042896) (lf 61030076833871)) (node (node (lf 4093911069) (lf 16912523388) (lf 4093911069) (lf 4093911069)) (lf 855787295844221082) (lf 136903762026649) (lf 140754200232120)) (node (node (lf 88255274378863047984037892) (lf 125354526933016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 15772442819) (lf 3227925))) (node (node (node (lf 1302673) (lf 3457353) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 58829174300739) (lf 61030211084331)) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (lf 1387141673934684180) (lf 14698586323) (lf 17114718383)) (node (node (lf 4228112411) (lf 14362001415) (lf 4228112411) (lf 4228112411)) (lf 8389107741) (lf 990912328639266970) (lf 139104060407996)) (node (node (lf 11342766243) (lf 139649252048936) (lf 11342766243) (lf 11342766243)) (lf 125907840344261) (lf 128108474425509) (lf 3440925)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 117661971955796) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393167559) (lf 131407277777095)) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 14027432139) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 1105925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 991289) (lf 121510599237781) (lf 17248886993)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 712735) (lf 3252619))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (lf 12101424440460528091144) (lf 57731273269289)) (node (node (lf 46730922074131) (lf 3408231) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 647239) (lf 139104127639757)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455803985946) (lf 118761685926038) (lf 2039929)) (node (node (lf 15235113123) (lf 16643981329) (lf 15235113123) (lf 15235113123)) (lf 6644359235) (lf 7181492323) (lf 3244301))) (node (node (node (lf 1286289) (lf 3391811) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 139653681234026) (lf 129205167022243) (lf 129205167022243)) (lf 114912455598217) (lf 15638241481)) (node (node (lf 954848892909928580) (lf 3285391) (lf 954848892909928580) (lf 954848892909928580)) (lf 1466515) (lf 1728595) (lf 69826438291535)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 1117012018962530456) (lf 2072701)) (node (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (lf 55530505150531) (lf 57731139264549) (lf 3227927))) (node (node (node (lf 1433735) (lf 3195211) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 12175328519692063703115) (lf 13355929156955920744490)) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416606359) (lf 14430134467) (lf 140203773485263)) (node (node (lf 516127) (lf 15301640199) (lf 516127) (lf 516127)) (lf 138551150198956) (lf 121510733455517) (lf 141304358887615)) (node (node (lf 15503532199) (lf 119859250413626) (lf 15503532199) (lf 15503532199)) (lf 8412634141899923931268) (lf 130307766132933) (lf 3457315))))) (node (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 138550948364346) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47833655337027) (lf 1044961022799544484)) (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 129206509461699) (lf 130307900334251)) (node (node (lf 10330428900450345598984) (lf 3416479) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819259543) (lf 46734814781461) (lf 17248936173)) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 1135028616763703500) (lf 17114710206))) (node (node (node (lf 303109) (lf 3457325) (lf 303109) (lf 303109)) (node (lf 128105521160359) (lf 136353669906516) (lf 128105521160359) (lf 128105521160359)) (lf 127008023044291) (lf 1071984270166999238)) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 14832771277) (lf 68726792429613)) (node (node (lf 32437539397651) (lf 1187973) (lf 32437539397651) (lf 32437539397651)) (lf 8120639529) (lf 972894631594852500) (lf 1153052362329948336)) (node (node (lf 3422871587) (lf 14228267092) (lf 3422871587) (lf 3422871587)) (lf 1441185969646010416) (lf 8523571231) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702001000833058) (lf 126459138850916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119310502125765) (lf 15638257893)) (node (node (lf 46731190542357) (lf 3359083) (lf 46731190542357) (lf 46731190542357)) (lf 11879702697) (lf 13893198023) (lf 16980484301)) (node (node (lf 837756402579759250) (lf 15435874309) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648923) (lf 136903762043093) (lf 206716307046456)) (node (node (lf 3020202019) (lf 17046839422) (lf 3020202019) (lf 3020202019)) (lf 15235326147) (lf 15504023779) (lf 3211535))) (node (node (node (lf 1679493) (lf 3162439) (lf 1679493) (lf 1679493)) (lf 1417261) (lf 7969930299079227113608) (lf 16712016073)) (node (node (lf 10256524826167014998022) (lf 3391859) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4094058517) (lf 6107619411) (lf 17114718443)) (node (node (lf 14832345237) (lf 11275395112) (lf 14832345237) (lf 14832345237)) (lf 4094124061) (lf 50033349713947) (lf 208915598770236)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 55531042086981) (lf 13134568226422340206660) (lf 3473689)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 119860189937736) (lf 31339370061861) (lf 31339370061861)) (lf 56630687899719) (lf 13208364209916567371846)) (node (node (lf 401425) (lf 3375445) (lf 401425) (lf 401425)) (lf 15906349229) (lf 1053955576194228418) (lf 1071986469458690250)) (node (node (lf 119309428007063) (lf 3539325) (lf 119309428007063) (lf 119309428007063)) (lf 104465954128022) (lf 1531270608053633044) (lf 16040927441)) (node (node (lf 270367) (lf 16912539772) (lf 270367) (lf 270367)) (lf 69823216705583) (lf 1135028616360984732) (lf 17249050873))) (node (node (node (lf 1351813) (lf 3260721) (lf 1351813) (lf 1351813)) (node (lf 101716705222793) (lf 125358687682646) (lf 101716705222793) (lf 101716705222793)) (lf 8486466154191170060422) (lf 1071983720075411622)) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 15906611405) (lf 15906726117)) (node (node (lf 10404368998033204142098) (lf 11275378728) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 5839151175) (lf 811059)) (node (node (lf 11476967587) (lf 14630920282) (lf 11476967587) (lf 11476967587)) (lf 1441184869865881632) (lf 663585) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361732267) (lf 139653278580836) (lf 129204361732267) (lf 129204361732267)) (lf 128107132035271) (lf 16712016103)) (node (node (lf 86321931657363) (lf 3539307) (lf 86321931657363) (lf 86321931657363)) (lf 483379) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 2214830107) (lf 16643981317) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 136903762043033) (lf 136904835801273)) (node (node (lf 55528357437477) (lf 116558433779736) (lf 55528357437477) (lf 55528357437477)) (lf 14161633475) (lf 15772475619) (lf 3326223))) (node (node (node (lf 918828892453732484) (lf 3375433) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 8560262142083443753096) (lf 9150634525732254580904)) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (lf 1387141674337452068) (lf 6107586579) (lf 16040911055)) (node (node (lf 2214846491) (lf 13422878792) (lf 2214846491) (lf 2214846491)) (lf 499741) (lf 120960977617098) (lf 140754468831452)) (node (node (lf 10846892702916925472774) (lf 128654135607336) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125907840311491) (lf 13134568226422339960868) (lf 3244315)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 89462576903014139050622984) (lf 136352864600136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98531217821735768159698950) (lf 13208364209916567142438)) (node (node (lf 1450129) (lf 3490133) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 5436448837) (lf 1071985919098699946)) (node (node (lf 6789122479188201341064) (lf 3441023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 119311307530389) (lf 17248919785)) (node (node (lf 270361) (lf 10201735192) (lf 270361) (lf 270361)) (lf 12819325087) (lf 745503) (lf 3195139))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 138552827412566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453641) (lf 57731273498665)) (node (node (lf 7748434236364146507923) (lf 3506533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 663631) (lf 139104127639781)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 119311441748119) (lf 1859763)) (node (node (lf 12013854883) (lf 15436226662) (lf 12013854883) (lf 12013854883)) (lf 6644342851) (lf 7181475939) (lf 3326217))) (node (node (node (lf 630813) (lf 3506497) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 139653412798566) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147913) (lf 136904835915945)) (node (node (lf 702645114753925252) (lf 3309933) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959840787) (lf 14027448521) (lf 61030076833839)) (node (node (lf 4093878293) (lf 17046683653) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 136903761928345) (lf 136904768684216)) (node (node (lf 95119098552483) (lf 126454038577176) (lf 95119098552483) (lf 95119098552483)) (lf 46734143692867) (lf 15772442787) (lf 3277077))) (node (node (node (lf 1433745) (lf 3490121) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 58829979639883) (lf 61030076801067)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (lf 1387141674337337364) (lf 14295916739) (lf 140203773485287)) (node (node (lf 253979) (lf 14362402902) (lf 253979) (lf 253979)) (lf 139100906021037) (lf 120410617757850) (lf 2089087)) (node (node (lf 127004935774371) (lf 109963645616186) (lf 127004935774371) (lf 127004935774371)) (lf 125908377215173) (lf 130307497681093) (lf 3490077)))) (node (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678565896) (lf 119860995244116) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486189767) (lf 128108608413863)) (node (node (lf 1812111379) (lf 3473751) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 13758980293) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 1089543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 119311307415701) (lf 17248886961)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 17114325167) (lf 1040463) (lf 3260675))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 128657491050586) (lf 32438747504683) (lf 32438747504683)) (lf 12101532526851584983048) (lf 66527500738633)) (node (node (lf 1946329107) (lf 3424615) (lf 1946329107) (lf 1946329107)) (lf 3288719401) (lf 909391) (lf 139104127639725)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 11584825526706189451290) (lf 972895731106496662) (lf 25233924200)) (node (node (lf 8338730055520019054755) (lf 16644186232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97322144410151951708749891) (lf 6913024067) (lf 3260685))) (node (node (node (lf 1417361) (lf 3490115) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 138555109113976) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906181) (lf 15638241449)) (node (node (lf 954848893111279748) (lf 3309935) (lf 954848893111279748) (lf 954848893111279748)) (lf 12550824099) (lf 5839167571) (lf 69826438291503)) (node (node (lf 12684861595) (lf 1187975) (lf 12684861595) (lf 12684861595)) (lf 499771) (lf 1117012018962432152) (lf 25502392428)) (node (node (lf 774711505958748292) (lf 139648178307096) (lf 774711505958748292) (lf 774711505958748292)) (lf 55531042021443) (lf 59930162520101) (lf 3277079))) (node (node (node (lf 1695879) (lf 3244363) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 120410416455883) (lf 13355938164155175485482)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 12819308711) (lf 14430134419) (lf 140203773452495)) (node (node (lf 10805829783) (lf 15301927012) (lf 10805829783) (lf 10805829783)) (lf 138551150198940) (lf 139103053766861) (lf 17181958382)) (node (node (lf 11745419427) (lf 125356808634426) (lf 11745419427) (lf 11745419427)) (lf 8412670170696942895236) (lf 128108474179749) (lf 3522851))))) (node (node (node (node (node (lf 548899) (lf 3211559) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 139650460008506) (lf 1384489) (lf 1384489)) (lf 56629748359235) (lf 1062975421309026468)) (node (node (lf 1187857) (lf 3195219) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 129207314800843) (lf 131407411962059)) (node (node (lf 10330428900450345582600) (lf 3441021) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12013854871) (lf 186922681647172) (lf 16040960209)) (node (node (lf 855771900802187414) (lf 16643981319) (lf 855771900802187414) (lf 855771900802187414)) (lf 8523341883) (lf 995415378645057692) (lf 141304359002361))) (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 101716705222821) (lf 138552693194836) (lf 101716705222821) (lf 101716705222821)) (lf 127008023109831) (lf 1071984270166999206)) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 15906513101) (lf 13429720636300764741676)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 990909030104334484) (lf 1153052362061512880)) (node (node (lf 6644129827) (lf 14362001425) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010400) (lf 8523538511) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 3244351) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736874783114616866) (lf 128658162139236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128106595147973) (lf 136904835916005)) (node (node (lf 5704458261) (lf 3391851) (lf 5704458261) (lf 5704458261)) (lf 11879686313) (lf 16040714443) (lf 16980484269)) (node (node (lf 981871590655615122) (lf 15436128358) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 119311441764505) (lf 141303956185305)) (node (node (lf 55528357404707) (lf 92369177608216) (lf 55528357404707) (lf 55528357404707)) (lf 13624729795) (lf 15772459235) (lf 3244303))) (node (node (node (lf 1417373) (lf 3211591) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 8560226109437932765320) (lf 16712016041)) (node (node (lf 10256777031044682629126) (lf 3424627) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3422855189) (lf 5839151171) (lf 16040943823)) (node (node (lf 14832607389) (lf 12482723847) (lf 14832607389) (lf 14832607389)) (lf 8389107771) (lf 121510733439179) (lf 141304224653533)) (node (node (lf 56627600613411) (lf 119858042454056) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 13134568226422340206628) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 125357748158536) (lf 26940786647049) (lf 26940786647049)) (lf 56630687883331) (lf 13208364209916567371814)) (node (node (lf 663569) (lf 3391829) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 119307280490633) (lf 3359103) (lf 119307280490633) (lf 119307280490633)) (lf 101167016493206) (lf 186922681532436) (lf 16040927409)) (node (node (lf 2214830105) (lf 17046683655) (lf 2214830105) (lf 2214830105)) (lf 69823216705567) (lf 745559) (lf 141304291885304))) (node (node (node (lf 1613957) (lf 3309873) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 126458199326806) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 12013723795) (lf 3391845) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 8707854109071898132676) (lf 16980484331)) (node (node (lf 10404369013426501148690) (lf 12482723845) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711622809) (lf 5839052823) (lf 679987)) (node (node (lf 12013838499) (lf 15301640209) (lf 12013838499) (lf 12013838499)) (lf 1597507) (lf 23622975520) (lf 3178761))) (node (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102815948431523) (lf 128658296356966) (lf 102815948431523) (lf 102815948431523)) (lf 114912455614601) (lf 15638257865)) (node (node (lf 117108257235091) (lf 3178861) (lf 117108257235091) (lf 117108257235091)) (lf 417827) (lf 5436465225) (lf 1957999)) (node (node (lf 1946378261) (lf 16644087928) (lf 1946378261) (lf 1946378261)) (lf 102816351084699) (lf 136903762026697) (lf 140754200363224)) (node (node (lf 6778331173) (lf 117657945423896) (lf 6778331173) (lf 6778331173)) (lf 15235375299) (lf 15504007363) (lf 3178773))) (node (node (node (lf 647215) (lf 3408201) (lf 647215) (lf 647215)) (lf 4094042157) (lf 1663051) (lf 1925227)) (node (node (lf 118208171548823) (lf 3375481) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674337452052) (lf 102157552558725185994768402) (lf 16040911023)) (node (node (lf 4228128799) (lf 14227767303) (lf 4228128799) (lf 4228128799)) (lf 1024061) (lf 120960977617050) (lf 140754468831420)) (node (node (lf 10847144907794660253702) (lf 136350717116456) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 125908377182403) (lf 130307766132963) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3506473) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 138551887888456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118210990497987) (lf 13208364209366475784230)) (node (node (lf 1712273) (lf 3539285) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 7315529805) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 3473791) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 466985) (lf 121510330785989) (lf 17248919761)) (node (node (lf 88521290514576) (lf 11274616849) (lf 88521290514576) (lf 88521290514576)) (lf 17114325179) (lf 712783) (lf 3219847))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 8560118009301034123400) (lf 139652339056726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120437257) (lf 66527500755017)) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 5302214727) (lf 130307900350669)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455804051498) (lf 119311441649815) (lf 1728691)) (node (node (lf 15235080355) (lf 15704342545) (lf 15235080355) (lf 15235080355)) (lf 5033746499) (lf 6778806339) (lf 3178765))) (node (node (node (lf 630829) (lf 3522881) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 136355146301546) (lf 129204361715875) (lf 129204361715875)) (lf 119311039013061) (lf 128108608430249)) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1532083) (lf 14027432137) (lf 69826438324303)) (node (node (lf 10478020867438799962132) (lf 17046741118) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 846779546229620890) (lf 1117012018962530504) (lf 1153058409375531192)) (node (node (lf 125905424130211) (lf 128653061865496) (lf 125905424130211) (lf 125905424130211)) (lf 55530236715075) (lf 8634112179769926238370) (lf 3293461))) (node (node (node (lf 1695889) (lf 3539273) (lf 1695889) (lf 1695889)) (lf 7315365933) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 14429642899) (lf 3473785) (lf 14429642899) (lf 14429642899)) (lf 12819308723) (lf 14295916691) (lf 131407411994831)) (node (node (lf 4228112407) (lf 14630469639) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 121510733455565) (lf 8523735103)) (node (node (lf 11745435815) (lf 116560715481146) (lf 11745435815) (lf 11745435815)) (lf 125908377247941) (lf 130307497681061) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 125358553464916) (lf 97318121824421) (lf 97318121824421)) (lf 127008023060679) (lf 131407143526599)) (node (node (lf 5570207763) (lf 3490135) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 14832738507) (lf 68726792478797)) (node (node (lf 7969822190145161560200) (lf 1106053) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 121510330671253) (lf 1153052362330144976)) (node (node (lf 2885984291) (lf 13422362641) (lf 2885984291) (lf 2885984291)) (lf 17114325151) (lf 1040415) (lf 3326211))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 136354072559706) (lf 58827831877675) (lf 58827831877675)) (lf 12101532530700077023240) (lf 66527500738601)) (node (node (lf 46731190509587) (lf 3457383) (lf 46731190509587) (lf 46731190509587)) (lf 3288703017) (lf 14027448523) (lf 16980484325)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 11584834533905444192282) (lf 118761685827734) (lf 206716307046456)) (node (node (lf 1351717) (lf 16912449553) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 6913024035) (lf 3293453))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 139654620758136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502109321) (lf 136904835899593)) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 6107603027) (lf 13503516619794991923246)) (node (node (lf 14832345243) (lf 10200743943) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 1117012018828214424) (lf 208915598770236)) (node (node (lf 1026913085091496068) (lf 102265856147496) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 46734412161093) (lf 59930430971941) (lf 3375385))) (node (node (node (lf 1433759) (lf 3293515) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 10330320810210796666888) (lf 3219847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819308695) (lf 14698569923) (lf 140203773452463)) (node (node (lf 12819112095) (lf 15435874311) (lf 12819112095) (lf 12819112095)) (lf 138551150084252) (lf 139103053766813) (lf 140754603065534)) (node (node (lf 127005338427555) (lf 126456320278586) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172895966150788) (lf 130307497435301) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29d44794c5589ba314e063850898a318f41f185e4989f2ff42f24c4d8ada26b2625c38106a12a3e3c98a8e988f311c47c4c498d2e1ca2623cb330a11311648387a511e61d02621c0c705dd31061f185e5187f29d44584c3d88ce268261dc3e30bca2cbc2834b5d89f22d7261cc0710dbe1f2c45088dc986f2c942f3437d878212741ff437b86fa019c1bd4c3589e615ba619c7710ede160c5bf4c318b6616d452886e314ad30be0fd8236985b129c251860098571bbc0ff862698532b242454bed884e2fb2613c4a907f1309627d84250c4a150437786ed01f20212611c4a907fd308637589b4983f00f4020854112e9307602e805f012e1b343944c1b943219045264c198c5e00b401789330c7619044a38943182f17143024c15863a010c0834c13946e15145144c11981e284432089ea981f18cc31a89e0981b13e42ba856d0a8202b42bf8144981714ec2258540954315fc5504c09898e12fc3934c07883a1892602c7330a492d1e2a38b4695772aec3a14c038c9e189a600c8f117ff0c6c3a04bfd957a1cf25fdc38106192fe6478873c97ef07cc1874bf58e6e0c325f9c91517e32dc439e4bef91c221ca5f6c6ed0c492fae100830e97d31bac3134be785320eaa5f2cb2711e12f8e144806c97c322542f587a911692f7e197875297bb07941874bdb8eba2f66590890097af15343aa4bd58dca2b3a5e9c36f0ec1226e47a889a97a3244444c4bcf95d622b25e6c62f0c9a19645e5c945162e2502424c7c911b621225e4c40d0c192f1e2798738977f171c39c4b978b8e1ab43014b9397262e5c4a647cd804e008c28747a180e21e843e64b9386322e4a5d1c36706712e4e5df8ba3032a009c0118021020e1f843d1888f17262f1c1ad89510ee2143c49a85790b1e24f25e3c36f17252e8e0ca8ba2978b1cd43474ba397462e4a5e1c1430ae92efe18c8bbe971b2e342874bc1877e10aa5dfc93901be009c0118021032a041c3f087a3111e2b8c2878934977b1e8c447850e977706540834bb98d8201b25dbc8fb043220663d58818902723d44094bb5964222b25d1c36f17452ece5d5876097632e2417a4b17804e009458b4baf87ea18025d6c6390e892dfe3628b7e975729cc41a4ba994e622425d3c5b30c192e962d9861297471e344a84ba183f6189a5cfc2d7072e0d4a5cecb8110212e6e37e877c972f06545cb4b99883e18925cbc327004600840838b958fce1ea447c8740972700940118021020e0bd45c8cb870fc12e3e1598084971b22442d78b8b8f4a229a5c4c84f170f24144194b858c6e1d0a5c1c6670ea12e0648288ae96ff1b1c0364b7d91f22dee45587e696f319943a74b7787ea18125bac6d10c2d2dce1f8852096e31e944794b6f91e623d44284b6d897a1de25b5c4f90add1f16038812d0f8a1fae47f87ea96d3009c0118b6496cf23dc55c860e96cb13742854b6386c21d8240ac7a710292d863988b5f906224444714b5d890e15d25adc2d706a52d66365806c96af10942a04b558ec22d4e4788b51920a240a5a7c5450ea92d362a28752969719343a74b498a8a2d1e278853c968b15243a74b438f4622ea57ccaf904312d062448574967f1eac41d4b3d8dd61df259dc6bf0e512ce641987a3166f23c43a04b3591e2241441982f096671ea444a4b318a162cbe45988e111252cb61788b2b912a2ca64558838964f24144474b25955a20da591c8ef164324444874b1f8c1a2c7657588ee96372af43a14b198816183258bc5b30bd12c56477874096270b6c16c801c962323b4404483d8f5a20f2587c64f0dd618aa586c2cd1617009401182f09613107c57d4af995f22052583c3f508d921d63d48874960b1ad43b74b038a9e1d3a580c411097a1832434c8ed10d12bfe2dd873095fb100c3064afb89e2150c29e4af98f4e23dc3a14af78f5a23bc3a14af58dd61c9a579c74315e32aec4194aef883e194c2a486290e6614f2410c8db10412bb6166836705d92bae48888b895d30f8c2f44ae78b66179a572c4df0e612b2624f8ac895c713c42a2853a95c30a4c122487990f223f442f4adf8c0a180c25586c300d92b76302860309560fe2568c4c915a12b6e0fa86550c512b66371869495af16d434c867695ab16d434c8a7d0cee2b4e48088c592222312568c2b701092b3e3c5877c959b174400e4acb8b6a19f2564c4a10ed90d1639b83450add2b1e1cd839901092b163c487809587172c39c4ac18f122afe378877c957b22bc55dc90511e12ae647088be94f329e40044ab787361e1255ac7890ef92ace3c4877e9563059c1a94aaf828615ba556c7a711652aae1f18506955312b43464aa78b9a1ce2552c5070f5a2232551c62f0e9d2a1600481d115092a862be806c953f0ddc35d4a9d85ba0b7c00e4a9b8d1e1a5414684a100d92a663c4876e952f1b943474a958f121db2549c7c50f7301643cb87b895231e4c0608a8f8f220022546c5d309121a4a545c5d30baa0072544c0c9150f0024542c0590f2223f43db4a838f8623f444146bd8f121dc235dc6bd0d7601b2540c4870ad929fe39a8a6694fb0dbc3af4a7b883e14e253cc0710f2a23fc3e24a778f8a01c253ac75d14e71e944834a7191c624444774a6f878a0f043464a6d83ea18a2535c0f10a7929a620f8a6783f618a2532c145001601b2531c02b014e056c0a2807300d9) (q (ReplayFast.packedGroup 6 0x27143cd8cc6993b176464e4cb5812a02446174ca9865a0c3a3d2c6990f4931fe2da84dd07c6142c44987a7116617ac57486990c5e1e9665a89c081af10cc4dc85b5016e035c4ca87a5138231fc4d28ca90a9a15544d489a109ba0f8c28588930f4e22cc2f58ae90c5e32d63c68c48995326f44dc843301ae265463f89a50b6a32a44d4854b134232ae31e8bfd15d132a64de89b90866035c4ca8c7f016e044404a8091195218bc31f8631133230bc4da4ca9934a1cf447887a3111e333263fc0b70f4a27042da85530a8e154428d89bd1352268431e873d11e21e8c45785e70d2e2a5464c4be186b61dca3d2c5b50d321e944d285530aa226f44d0863d191d1e965f089bd0eba241c3d288911162333463f89a897c332ac2aa89a913420f8c5f08ccc81af02dc21985d9012e025402f805d196a035c3668ca9137a332c3178729137216d42198cab1352333e3c58c98999b13742844cab8a8a2d9465589a4999726e42da84331382332661f85e6998f2f244da4ca999522702662c8f10e8532a64dc85b5191e18bc31f8631133226d46548cc398ae1d0265cc7a312061d72654c09501220c546174c8f97fa179a06bc0d70f12323a651cabd0bcd323e07e8c8f00b624946514a718e6229c43a14ca399521dc2549c62f0c9a328c4da40d79526323c06b8cb90ee13306100862c997f08043144c3d812e02443178641187932ee31e89a09973017c02d8cba81af03f46478a9300ee017c02d89250ee2146c06b8019015632e2549c9c5152632f62c989ac9977146c2c34a9395261e344de4a93952622bc3d188f118b52a4e39d8cb501fa10cc4dc85b5012e024403b805f0bce17ac317863f0c6218f41e98999136a268454984670ab6106428d8515091a15b265acc8f01fa26e403b805f00b6249434b8699138232d43c687730a36161c06b855b09f2006465cc0a7196f12342ba4cb5991e1a5c4dc86990ede2702659c387196306541d34c8f991e26f41ad80b708660c84657cb3905e932b61938742991f03f402d8925191e26a42a280dc995717ac64dc8b30f4e224c2874c8f86b603f402d8925191e326c34b8c6d1953146c06e4ca78bae1ce242bc919074e1eae3d5885699370d6c64780fd0f1a326a652c7010e4d326e21989b90b6a326c31785e7115a1eb445c86651342329432689b4994b18bc206860d0d9e1b4464fc77d1389326e02d8925193626842a780dc993710cc4dc85b51936179c45987a7106e327c3a84ca3881a3286368860c993f0d6c05b831505e9326e2ec8c9a991f02dc21989b90b6a17644e08699191e26942a789a11902241c3d288b10bce32763178c9b8c6626d43cd8c998b322712647c4dd19361422219c1bf086626f464c8c8f18ed326e5d48762993310cc4de81cf192f0cb44cc4c8f812a0244333823894e729cc4584c69812a0244634443388661e8c4788c8e992b18c439e4c938c5e1cf2648c6d10c1d323e0df8095012232344cc873d0c5e08e418a8740991b18fc39e4c8b84120e92644c3e10bc9321e2738a8e990b06540804c8389d20b543984c818d321d7a63fc54b0a8e268462889a498fb13842718a8698f716d434d83e50bc931e61078106886710cc63bc1cf133131d6326878d0ea131ce48887de9893025c04a8c4898e325644908087017603145434c6f891a0f3c39c4c6d8f1a1db2635c2cb0e612d962a4854513420f8c4d2479591fe1e52549c0970122195c20f8466901306541d645e1952601c2219c1bf086626d404a80910bc11e6e04b809500be01743758af50f2f1b34391479384e609b41d645e18ca207ec11944339206223c0df89b90b6a178421987970e9626f439e88ef0f5a22e448781c90f262714368820712b2025404880870c1e18340f282330cd226842058779054205ec03887c70f3620240f648338cfa19e424984788f2f240c2da8095012208bc11c81e50e8e26f439e88ef0f5a22e430786d1138a1e4e3c489c10c231a643ae44338c16223c0df89b90b6a025c04a809100ee01d42f084330d2e1a6434e869b0bc61c9439489c10d9e1c043338669137a1dbc3b68793045e0794308479386b626f44d0888f0bc2239441985b5062a1d0c47787ad1172183c306819d081a101c4d487970af2151c4d689950f261cc4403c2cd133a1ede1cb87808f27256449080870e5e13b400487910f261edc02c87a981860bba3cbc9a1081a26a420189a50a0e136c2a0810d0abd178631886330bc226f44d0854f0a9215544d289a9132a031c5b24433915e06fc4dc85b50bca31ac4de831b0865184630788b90f5a23bc39e4433937216d40df83d30c2226841f189a518d626f43a188f90f521f9c47987a510a223bc3d688b907ae10cc36786d1138a1e5c309840d1352151c4ca877f07020e5c4ce819506ba0e9a3cbc6d1138a1b54367819d040e20fc4198959124207b43bf880707020e5c3cb899d0f2a0b341ae83390012027417744338c1a100c2068433135213c42a38995032a041406f854098d70254048866718d30cb411c4611812e025404886690e4e08cc23382390d9e079420183150c2222e43d688ef0e860cb44de4c6784661b3c0f2860e98cb0c6c631c2cd06ba0bb257ac097012a1e2457a4c618ca208ca62fc7b700b1317630689b4989b164c6264c5b86421d0262cc36f06363116622876098af) (ReplayFast.packedGroup 6 0x240c45f8d810d9e1bac69486e5136a26e430684030eba35442a086970d3214644d88d831b0a172439c86070c0219746774d85924a257400e8b131585360e00c80ad196d36064e0805b00be163465d8d7d8e7a23c448289030efa34de5b18d37133932ee04b80950c5e35fc4da86eb0e4635f42e686250d5a107c65d89b09afb1e6c2e28d7c9aff18c431b89b11342150c6b14d7d8f3610d427c87390dd61914181c7850606189a6bdc07300b635da589c92512ba2c4a6bcc07300b60b5c6bbc2db028935d627c854101ee0b5c16c8c0d091200726b9c6cf0d1d35ae05683529a8f06542d7443580b6017c2c38d6b135a10d46a28d469aab03c44ca4d458f122cf244ecab9113932f604b809112ba01dc235846d07d210ba57bcaf7117110d621a8d6b1aaa26b221ac9b5135a164c4e2877d0d9e32f44de8d45136216cc3188435135a1cf447b88e1117e18342018d511a8535b604b80950d9e1b4439286af137132f66b5843500ba016c6b68cbd138a1e043a7877d0e061dbc6b8c39706f135be04b80950d9e1c9468586af136a1b444dc4d6d8f1a35ae02d805f0b15351602d805f1a8a162a6b4cd330e7d358e31786371ac521ce47b804311c221cc21e4d678d9e1de26b2c6470c4d2c1e32f8b069ac72c1c4d04b5b87020e1c5ad4d45935a35146aac7891a8d35166aa8d44960f025c0488b069a8b025c04a8d449ac31cf46afcbe50a0d357603b805f003606b424586929aab26b46aa86e51a8d356e32d8bae9ab31afc04b80950f1a355e32c87289aab26b46aa86eb1a8d35564dc86bf0d9e10d404b809500ea016c03b805f136a1c042dd87890e52161c31786590cb619744de89a113320c7c3a188f711c222fc663860d1352354e2018d5189e214e2594c89516520bba6a7c3870ef12aee55d888e9a9b19643a84d498b6a179a3e3c7c700e1331e36786eb1a52331a671cc570e792c7e58f873c98bb1914300490f81be045221ac9ad00b6017c2c3858b086a151c6a140e580e21f2446d87dd01c9144657b890e886b10d428889bd0a8a350a59dc097012a18bc67145118b2627142888789167623dc47088bf0b1e26a42a189a10a821df457a84030d9e1bac6948c5c96771e2404b80951a9a352437589b5192a26c432d8b3a9a9b1cec4d0855d15ea352e68b87449a93324c6864435886a351e2c989c49a8b1afc39244358a22350c2a185470a8a26844de8d170f121e0418287390b6210d44da80f7159910d657a899501be1df436781950e8a23dc47988f911c223d445588bf114e1f9c30685af086a041257ac62f0c6e2bd44da4d438b1e26a26a0c5af115322ac4544d3f89e229ea69bc3971a6d34ee00c8143196d1a2623289a08d03257449286890d021ce469c8a9c9a6f34dc02f805b0f12162c2c684f31a7634f637287849a77346403a805d04be06ec0dc873896a72b4c33c476596a61d9269cc73709122a341a785748c37180430d83d09a6f1da402e805b06fd34d626d87389a671e8c4784d3186b61d82697c6370e7934b61cb877e9a5726e437287249a531bac37289b50b7626e2693c097012218bc31f846d07ea26c2692cbd90ec1348e3c7872499bb025c048862f0c7a3372690c8a50f471e8c4818bd29a3f2d444524d1d81260244078832f0239346e2dd860c9a330b5c1a84cdb8806336a68bc09301220c54193899501e2151c08e4b4781e22d1a68ac40314d531de3348c769a2733ac39c4d11839e2b9a687c1cf0bd11eb63d6890e96b72d6c4ce4d0d812e025439387670e45342e04b80950f1a342632687269a0f1a5c2f24d05812e024420f86530a9211aa681c5490ea9340606382f099ff199c4cc4b439686239267ec659136133ee48a8cf991ea22f267bc1cf05da2c945744cf5818e311c3a14cf38b9a1a32678c05f00b61632677c05d124a06bc0ee4ced8222043405a4ceb802e00642eb4a938c5e2a4a674c097012201dc4ae805f124a10bc1ff84668f4f1e1c31786350ea2266463f83310f4e031c4ca4acd92ba24942e78acc99cf171439c4ce58126024418a8327023a2652671c7270e521bac35f89b519c318c44d84b8b971623ca66fc1cf05e91eb63d688ef17fd337623689a099b32f444774cd78c861d0a668c07300b602cc0a34ccb822e0bfc08f4c7f812e025437286af0e4931ae4dc85b508662a4c3d285e7115a1eb447188b91932176404b80950122017c492878b0f361c9c4da86cf0c1a100c20689a10a9e119c4d283ff078613741e28c6b0e712a4e21989b90b6a31fc4e2866519ae26842f38bcf152531fe21989b90b6a31fc33289a115d233444d24c7f915a1eb4332864d1342334c4da4c4989ba141a3d3cc7f0cca33644dc8c990f4e1e1c4e0869919951e9e64c8cd918fe153c4d284dd086626e42da85d9012e02540488c490bce22b445987ad0f4e22e4449850b07a6119c201879b0e4e26d466dc6cf0c1933663178c990bb21e2c3cd8751136a18d464b4cb5865a32d264ec5790ad931fe4d089b9086631fc4d28c9d19a3334464c4cd79372025c04a807700ea1a5c3d287470c9a1c043924cd199a210cc4dc878b0ea219344da8cd30f5a22b457386970d32270454a857919ab163c4d64cd3881a1e2c4dc85b511721834367877c99a3176421989b90b6a025c04a874b0e9a312439385e70d9e22b43d688b90b32))) (q (ReplayFast.packedGroup 6 0x1cc447488e1119619dc33c85a108e208fc678445f8d9e1bac37286f1152a331c38487030d2e0d6c45f86f307a600bc5bf814b06ee338464b845f0e9e26244dd8987129a295c51f8a03010a0b340b5873111d2238445988cb0bd619dc33c81d108ea11c4678c2410bc11f0e47e87c288bf0f4c67888e911c222cc2f285eb0c6a06fc22f8a1518223436196875088bf144c2a7845f07d227bc11c823303e60be46534cf19a1a153c6788a029a1b27d4678c2cd0e6133861e98a5113fe1d3c3a8854f059a0c5419689eb1822073c2f28cd3964a0bb2663ca930d8a1a5c26d84e50a4e0f4c0178b7f1906148c0ae8573179e28ec64bc40d0c662a72641c3c109192f3e51f854f14192a763068bcf0bc92a4e015816316fd23ce45f8a491286287c54a870316fe1d3c0ae8545145a163c61a8a38917f1e243c58a5c915f00ac0178526913322644da8a93138a155c4e0834f137a1bac6be4899936a2a4c4e289b1069e26f4317863f13321bac3cd85cd1741155e2ab89b50d021664447cd451389155e34084350af2269426e852b069e26f44d88959010e18c42d98a9d0ab603f42ab8c9511e223dc477890511c2244444788bf113214243068b010c2614c4151809b0b3603922abc681081e104420184350af20d3c29589bd153a155c4d885b30c62269426e8959012e02540488087124232546b088f111ee23cc1e9890511c223d423388af11ca22fc4288599138a1e2463f8669086626642f383250d2e1c9454c86cf06b6183c0f481e70f020e041cb83a7133a320c0c68a7896b70b341764aa58a0e2cbc2f44a9d936226942cc89c50b6618c430584dd0a56025c048807300b6257403b8c951ac223dc47783d307c623844888689134222fc44c84650c2614c421781e501be006427f83c70aea33840a28a75872e0c4a481c7870ef90d3e21a89030af226941a789b50d0235643c689b1153a31fc53a87a78f4e31aa53ac435120615e44d28d5913621a0426e834f136a2d6c317866513420f8c5528cd2920733c4340834f136a240c2a789a114ea18bc32c89b118d62f5464c4a759932270404b80950f162b3c3a887290d2e29d445e8c97198d240e678834f0d02240c32c8d0c9af71e2c3a74903938214ac4d88d7b136a16cc6c689a1081a361c481860c9b1b199465e4903917624144818599138a2b3c3728d8b8c2226e26c4c6970eb935ee4da862f0c6635ea6c3c6cf159e32626c2c1e50c2535ee65e89a08d13025c0488403081a1a2264bc63b192d22e62b38738869f22e41a78a9d0f0e34fa1a7c8b90b9a10d402d805f0b1a13cc39c8b130b9a12242ba8d7b069e2b62583c54f160d35e65d48506912323d44484d75869e1ce269fc6f50ef922e632688b91a1b1a04667874e98e70b5c39c4b5b8f1a1d3a45cc68111721a046678b5a916323d44584b5b812e025439386eb153b2714549c5990d0122e63238a9313611a0621a89a909f21a044de8a9d0a8231cc39c8307117226d43268628917310d45ad8579134a26a434089bd117215344ca84f918e61ce44ae8a9d00e6031c4928d75137216ec69f89b10866343269fcb5b0d02345e6ac89bc9a1b15244d08b650c66326c2f44c7393521a044de843509f22a742a088b90a9226842a6899516b615e44d285b118e626d469f8d170b92343269fc435135213e454e8541151724944ae80f71515345e27c854118e626d42d88549134215344ca89a500ee017c6c18d851a1b26c45b28633086617a445988e11126031c2874c7380ee017c56685cd1b052a764d48681137a22e42a48b5b12ba01dc63983cb153931ce21a89a909f2338439c4a9d953a10aa45cc681137a2d6c21a89a909f214ec45c87870f020bfc3a948b9886a26a427c8681137a14e4201853b01be2d6c2bc89a5124a25744e28d1d01ee265467087390b622a2c4dc8acd1a1a26d43a9874f0da20c54317860d018e22e40ca8c730201343634089bd0f1a2d6a3f1c8f50fc533866bc8b13078e15d265dc68b0ae92d6e4d48681137a10d427c805b00be16342a28ae30a7203dc4e085451a3a13e402d892512ba01dc65d8b5b0eaa19945e080d50a492d6e4da805b124a257403b832d01aa26645e98525120e0f4c5e088f5160e22c44d888718b6618d468747e791ea21c2340c9a900b6017c3f38b5b0d0130362a18d3e96b7345c2c64681981a1a0439d878e8d0330344e289c1086a13e404b809500ea01dc3a088f111e6241447a8903122a1d743b0869719c20d6c39287010d9e1de41c08b6316b626746bc868106a1338604b80950d2e1c9439486e30c8a26e434c89b0953b10d427c807500ba24944ae807700be10946868739153a35ec2ba848d0d5e1b8c34781b904b91f9e21a89a909f21f9c2a0853b19c2109458987391a1b186430f8d0c99c310d427c895d00ee33842a5842b07960f1c39c8d790ae933864da8403181a10d42bc873b09f201d403b89950abe316c20b845111ee2c4c68688e10e721b3c38088bf0b62171c670860c8fcf10d42bc89a51352037c078899518b60c9c0ca88f911561f9c6c0c0c7020132ee27c8acd084a31be5898738981b10d427c807300ee017c65d878918fe2cec6a287810efa26d43678d290e7a23dc47088bf0c1a100c2a08397060a31bc6064cbb938210d427c805b00ee017c2c68cbb0e7a23c447b890511c2) (q (ReplayFast.packedGroup 6 0x10b2215c04108550ff601783fc80a300ec02844d9812e136206ac02b01a9036601580d881b700ac06d42c9812a0b220ccc0930331013601d804c809f00ec0274ae184ce2b82568c04115a103ee01e80fa87f300bc1fc40dd805603720f1c02d03c5065e0498196840b00fc10243ff805e0ffa1fdc02f07f51006017840083c300b40f041df805a077a0eec02d03b936b60158dac99071274641437d805e0df26eac6610ea91e462d985bd0b7e00240e9879111fa1ffa6e9c2d71b2537460ca8319074d373e0b3858d1b9b01ac1bf4dcb890e1a4a57fc4270c59239648288e515fd3726243868c89871c84261872897e318f45f84dc79646316a6e2c4870b9a1bdc3464dc3890e132a465c8e111951d963b28740906b23d441a48c7920a231a6e0c6b70d1a12743004dbf8d621acc0364dbd84a60d423e1c7c300e136ee25486069a37103468d4db986e61d826dbc0c306e60bba3dfc05911421efa6dac72b0bc9212642480708f2b1e540044bc5978a0d42431c8ed10c536ce1ad83509b630d6c05b82ee90c323fc4304daf8cd615543ac4dab8cd636aa6d6c0a702b6036a0dac1b503660d426d5c5550ea936a636787849b4f0ab41ac47578cd615243ab4a8389a62a0c0384da584b60d426d1c66b0ea935ae16f8d6a9b4313e439c4d9f8282061a6cec6610ea1366e2728a1c87e70fcc3004d9986b20d440ae8a9a9b2f1ad43474bb98d862ee2689c0b31a25219647e88649b2b179c2f685b707cd364e0fd830a917b23d445e860e9b2308041894d8f89e615e43b88c351afb15b4146815d159201b2678c5c5083a18a265fc5d1197d338621484c109921c8a61dc39515a1307e158825e971f160c2c0806c96bf01a40358378969318c439f8b1d0c252b961b08a0095bb2b74563c02f0c09129e25384d8912b16cc61d480791ca1cc22d0c1d70c05117e560878b100e14ac22f84f90f021df460f86f3073e021222fcd450f161dac5ea85a1112a004c00a891f12fa196435f87510e9e1db454c854502ce309c22f83750b0e22cc25281dd044e1ca244ac78b0f0235145ea85a115821e2c3b58807158e338422f85450a9a2a6435f8a451472291c4fe8a1f13a6137c2dd82cd018e225428448bf807e2e3a2d0cac10f161dac403870915ca15143a78b5f19c218bc333835b1b1a16845a488be95cb1c24560878b0ed6201c67886971532117c6c685a1117e25b44bc897107c6137c2838895912a2b9445588ea99e32b043c5876b100e33c46be8d8d8de60e643bf4d7d8b4235f445f4cf18f1633c46c3c6671a1935f6384898112da25e44b88633168533c667085450f161dac22f8a990d5e1a5c4038d450e1230446968781158216841cf8cf09a5b1bcc1ce877e99e302144b68979168625c2670c78b0ed6117c54c874f19a71c0c3be4b5f89e230cc479c02b005e149241dc4df15551dae2a48b7888bf2b3c37986f10dca201c3c5852b08be1dac27c857d0f02307c0428183030a15d42a083c709191dae22f876b02ce20ec3c58807159e1bc437985a10dca1bac1ad88f300d6018c1448b5f002a26044c285bb19a625f432c88b30e9e14646134cd3981e2d225afc0850f0206145718586969300f4020896d16922592479c45f02ce0de2459c6590c11117e3c58807159e1bc437985a1152a0a3435f86c50e061d443a783150a9a117c27c87810ade060c0ae8a6490771e2c4038acf0de21bcc2d086670ea21d3c18a83310a9223cc669828d0ed61afc1bc815d16d6117a2d0c2cb059a168222fc73b0eb6117c37286eb06b620ec4598a451472274c52380c70b762b945af82ee91671bac1ad83e3116628ec4ea84df018e2ca42834cd38eda1ca40b38c97850a0de2479c70711e52d2618b8cf7169225c25b2c4f10a8a148a5a1c3e315ca179455688e891e71364252876c900f1e2c295805b00ba1a043b883790f1614ac340877106b62a5434b8d59136231fc4dc85b511e61c0c3a8874f062a15142a68b65086626944ca85eb018e201c45b8b3f05dd23ce3c58d2c900f0b3416586f10de6201c2d0c5a1117e00f401f8a74917f2b1c3c045a192d21682459c789152a1c0c3a883150d2e1bac372870906b620ec31983e319ee179445988e1106e0bbc063832d138d20ee54a86c506b61bc4372893313962dfc063815d05de0f3441d8a0d10b2137c44b850888bf22fc37986f10dd6117c5a18a950e062a4c64b874f0a8a28bc37586f10de622fc22f88f316862a545498c970e061d3c2a2893b16fe0ddc4fc82cd0a9e282c3a883150d2e0d6c3198cc7065a2792663c1cf19a6344264bc9891466021427885230a4e01e42a18bc10f022e760c2854096871bcc37889710b430214238c39f0f01117e37586e511e61c2437986f10d9e117c5118971126e268c4b78935010a2a540b586970d8a2dfc0a5837702ba27dc16683cd143a139423843cd8ade15c41e6848c88bf1bac37287090de2117c2d08a948e1316cc2da8a4e8b432a4c36284f30a4e00bc6418b7f02ba15ca22fc6cf0dd61b943788a95198e2a4c381828d0d2e22fc379845f0a4e14a4399873709ea13dc2d08a511302251c3a885530a9e00745bf831513aa28441bb8261065a30444a381e313d606f40e7804303ca179c5ce82188b4316842c7893e8b432dfc1bb858f13f62f3c166840d0c661cc45a1860c88e3) (ReplayFast.packedGroup 6 0x23dc55c8d530c19028649f89ad1c8a28f418f8a0d0c861d0447888f711f22e1c55c8b7b0142396c51d40a1970e0b344d58977127a1b442dd8c910c1a201c0f481e70806101c3e387990142027c6a882f10a8e082c08189d0835339246fc895714be25544c789c3138a27cc5308a431c8a0c7c2c8859514b639946068a550c721cfc47881a911ed39964f9831f1386263c4aa8a190c861d0447888f7170e06a472d8a549cc71704730c4eb100d06a655c82cd0b76201c27684eb1cbe183c36a87c70f32090c0e081a89cbf07a40f38a789cb7191472d4e5d8a8e148272dc5c50d7e180c72cc1bf18c9395e30286011cab0a2c0ee4e53985a1362728c31f0e7d393e078830c9c9b0d8c725c1cb05d939266fc8e478a8a38ea722c6b51c8a2e3c3b64e458d96171c3b7828904fe181c347869307de131c6144e438b8e1ad4346876d0ede2b242c3c1670b0d39063a8832f0ab138fe3d589189c7b19643014e3b8cb21d3a71cc2ef067237441d3814d013a05b471bc12d01961f4c3f6435f824e0d7a71ac4c9085138ce35f86029c6317143004e2f89821362716c5e714ee1a6c3dc4e2b871e0e342f04e298e6a0c32713c95d15e22ffa1afc0cb0f3a1f5213cc1cd06be0afc11f82789c4b18bc2f34e238aa62f7a710c7d30f751b7e46e86de9c3f153c70ec6530e9d386e357876c9c3319343124e17945a163c51c4e15935a005400880131111384e49e89771356279c51f81cf063e1d0470488f09c23142428380c707c6273c505855517bd383e18f874084f31a7413c4e0d865e1d42705cb8712b938261668b27170e201c1788b5b0b6e16e406480c106c62a3c62f8e0787ca141a702c8070b6628ba701c58f13f1380650e858f143537fe3f58a7692bb0d744ae4df99bf237f62c98dfb8b3228aa6fcca371bef163c5214df5849a1a426f9c525077e14f26ccc25b1b3137c622b845d0e4537be526863f13e537b65dc806d07ee181a6f5c2b1056a06f26f4c1ff0c59379e12d8dbf0d1d37966df868c9bc71a54140825c9bc3010401e853c992316ec6484ddd9bba377e52d86991499377652d8c6d1499376e06b89b09bb31c24663c6990bc931b62da85e4958f00b45634c258e161c54346499189ea174c39c498d8b9e18924c4c09100a1261629281650a41260627b873892fb03dc186497984f61a3a4bac069028925c6020803f0c5925b647381b3061524460d6891092d3073c57649658a9e2586329875492bb0b3418b895b839e0bb24a9c54f123f197c3aa42818d1a0a0434a491b832a0c8c1d6491184fa0772482c48b0d1923fe0e68ae691fb18d466348f58b9e3092476c34f18d9007649d801c91d724dc47548e992a623a2473c94f11cd238e4ab88e291c3252c47048db9266236a468c92911a122ae4a388aa9143250c450489f925a227a445c9311115222649f8888810b24940424887924a221a43fc92310fd00ee014803a80632474018484d803e2132028c02900a10136014804c809f00a402740478112011a022c089008901260448048808f00cc023404580660112024c0330091021648f8084802b0054042401380260212008c011010900764ba801c91d725c400e48e9931a0072473c9890039238e4c8801c91c3261400e48db92da0072468c961003922ae4c0801c914325f400e489f92ca0072445c969003922264bc801c910f257400e487f92b6007203dc07b003901e603c801c8083010400e403f807e007201dc03b003900c6018801c909b246c00e407d80fa007201ec03d00390166426805880132134004480d909a20323dac84d0f6901c6450807090f7228443f47d791421f5a3dec8db0f791e7e46d879e8f3b236c3ce482d91b620b23fbc8ed0fed1e664768798900723b440147db91da1f6a3e9c8ed0fa51ece47687b28ff323fc3fc485d91fe234242cc8ff10f5207647f881c900323fc40047d191fe1f4240dc8fd1035201647e8804904b23d44124807920a201a1dec9050779055e4828156907f241441f47fd92221ff23f8c9110fe11fce42c87f28f9721643e5484590b221123f4c8590fd11fd645587f48f9322ac3e4485b9156227a13cc8e104f106a647081a88e6323ac398482591ce1cc23fec8e30e611fee474873089df222c27747f9910e13ba3fbc88909dd0ef642d83bc8feb21741de4279904a09e20d4c7fb03511fce3fe81a88fe31fe40d441578fe2055a3e5c7f702ad1f263fa81568f831fcc0ab40718f9601c23dec7c900e101663e080588f771eec02c479f8f7a0162004c79f00111e763ce80088f331e640044cf78c8233da54ec5b31539225631988948c37173c30d4c25802a3092670c04119c1344e0588d129b0714046c14cf5864233d269dc5011a751e460128790969316cc5a44dc18b8e37026aec1b11ab9307604a8c1c96eb16ec5ba4daf866236ba61dc041187533c63248cf09b230b646c84d118c6a344259dc789167530ae2e88c2a95b3173456c42c1811a0b02065c0230195074e01281d281cf00d407341ed806e07b20f7c03703dd104e01c8412882b00e420a43e7804e0f9a56dc5d115b5011e0108046808b008402244d3811e134a024c0210091375e32f8d02894f025c2534d1d8a9a34725e0c041178131fe3c48c7e984f00bc6134cb58caa32d2611c02f184510be020842e88530104214442d8082)))) (q (q (ReplayFast.packedGroup 6 0x3b1648a8c63906a318a6ffcdff1a9d3b0e2a689289d8307946484dff80de16742cf8387122a20d475281cf0ac23b0448c87ab06ba0e9c0458dff0d7e25ea760c915106a3a94489883f039607040e782cd0ac20cd43b7876d06b60d3c2bf82ef06720cdc1bc80c1025a018c3f787eb104224643d5891519f206fc1d383a501160af4104821114ee091c648897b12fe17143238ade9d7f1afc4a14ebd8a9211b26a6c32f1a993aee27085c1104901be2cc89e500de0c543a9854d0632271a037c999125a16644f284f91afa2a842bf857d059a0cd403786cf0eee0d7475b89c71d73031c6e88b8905dd3ade27c854d0a7614e407780eb028a15d426283c7091a378435d8eb58baa0944347406f933224b42cc89e509f235f455082650b3e258c4cb8561070e01bc3bc436392321eac489883f122a20d41ae838712c6265c2b08b5b1d660d8c0374eb386ba3ac60c683a686c70d8c1668269070e0cda037c915106a3a9448c87ab122620fc166838706ba37fc1d2833905de01bc416c09d025a1fbc41682c09d5f13744124ead8afe2dfa752c2cd06ca38be06482ee9bff24643d58913107e245441a82cd070e0d7419c833705de0e9404e812d052637fa531c0a11c5e298c7528a609d570054008803e9d0727c47418a5c9d530bbc0a783389d4f19e4249867c9d4b27c452e85611d053956302860103563952751c7eb103a091c19e809d02593a7e2e286ad1d3d3a862e28e9f8c8a180a741c31f137e262c51383871c7216643bc8a35097a167c6c7873f0c72190c5298c0d142d298e7418a631d3e289273fc1cf0b66344436e8e7e9c5b16d436c8e2c9d3f278c18f896f1346167c2ce8e998e82363e47888fb170e20fc3d582cd070e0d7474f4a639d320c5c74c85790ee21db4146835b09e622bc19a8d8f186a15b402f8077137a298c579852713621ad46414af3839e18fc5798b5a9d3b073c2f64e998af213cc45789991af938be0508e2f144e27c45308599146a15147378e990cb2292a74cc753070e25741ae8b87109e374419789da9c7324643d58913107e245441a82cd070e0d7471c4e2f9c5e3a0e4e28e9b145138be16685611d32269449b89e3134625bc2cf859d0b32286c27c8d7d0afa2a8474e8e83143e1b2c1c3835d1d4238bc3bc8851109e20d441f82ef06720cdc04e814f0f8b0a7c3e24ea186ba0b3448a8913123220d441f87ab1d3f0bbc19c83a51ba20e9c04e814d057a032c3e987c69d3b0c5418e87530a9a2732741c9a5126e166450d84f91afa2a842bf857d1d06214448a8b7f1c5f1dbc1ad8285070e37443bc89cd0d9e15343b587251c5e14e26bec7710eda35f42b74e37813a38da74cce991d3715e43b684f3115e363a74cc5790ee21db4146833500b60de274bce0b0671311e62387409d131b643bc4e3b8dc61892705c84512310eee2a68b4a81430b340508df9077625544c789c313e629845148a4309be382c52f831f0e8223c45938b87100e141c2d88e3b149a3a246324e91892a16ba744c3d3037e1afc3034e3b839e3822705ca2909be27cc1668e0b149a3a4c4ee831d018e2cb462981bf111a225c3fe87e90b6238ec2a48a190086040c06f86590c0a2b74721c4fb1c270efc2a04e0b859a073c74489dd0a9a1d3c4ae88310ffa16cc70543bb859a02846fc8e7107760c7c2c9859f0b3a287449e8977135629047098a390e8223c44778b27170e2c8472187c71d22201c2838509076a03043cc81a118c93a5618f8e4d859a3932748ca1d12ee24f427084e30f3207046324e13863e1d044788b8717021cec16681cf0c7e384c746c2f11d0f1cac28285e887770eec20ac59314810eee166852b1d0e164c2cf859d143a24f44bb89ab147e3a3451c8e4314ee1f1c3e187db10d23a4c4e8831d018e3a447448c530396223444988970ffa2fbc59f82ef06ca317c71d8549141a010c1ef84d1088210ec31d83bb08293a462ce859f0b26136c39584e109c63a42749c54d1c753a464bb893d0f2a0704166852b063a031c1788e91107215245bd8a0d0086039c0814e43871a1de436786d91c8628f2748c9ab12ee24f43a7853b0a7218bc32f864701be100c5068a3b0086397c30981030fd2230a747c1c1039631f2746c593059a3a3473989d09d1b073c18e80c705e220e4599850f07c61dac5064e8b9656143a744c31d165b031c5968c529d0f3a1c2c98a3e9d0f24542c98a1d1d0a28e432c89ab12ee24f441a8891059a1d3c3a8854d0a920c544e88a0d018e0bc417781c103960d94629850f1d020f7c62f4e85922a3a0e41a895c9d0313842718a8e9cef19045744e738a9a2f7a734c4ed0f31028673480a11bf239cc73b8e271cf139fe2f48a7709321ee273ec7c70fb6039a73dc6a900b2235a73bce771cf3164c51c4e778b2628fc2a28753070e25741ae8b87109e374419789d09ceb15145a54e739cd239c62c989e69cdf15143a74e6d936625fc2f04e6b8c86283a734c0a11bf229344f9895d062e20e459f8b7b11f639ac52f854515c61d3c06f8e689cd737bc39f4e698cca1d4c4f98a19062a0cbc4ee8e67808639960ca81049cb7246c722c32f13b9382e3268a549aa7382c47849ad89e224fe2a381a981e214ea050ce491bf206a42c9859f0b3a24fc4f389ad148228fc18f8e45147a02846068543147618e436885bb0e7e) (q (ReplayFast.packedGroup 6 0x14c0e5812d01820bca174c2cd06ce2f4c480883d16420ce419b8779053e0ba45e98901164216742cf877906ce0b3441e8337053e0ce44838835112215843e68eff0ffe265c4b187bd14ee1fbc09680c905e614240cf8eec8fff0c5c3ff4ef781920bca3ffc8911dfe167c3bc829f0b3220d41668b5b1d4a393417781c1018e3be476e8efa85d316742cf8bd3120e2dc441a88910ac20b341b38ef7132e258c4f787c314ee1d043ff87eb1dfe04b4174805301921764179819f03a53bde2b08ef69e030b3475282ef018204b277bcbd3120e20d444882cd06ce1f3477b831f130e26ec53b87eb1dfe04b406482f30a1207047764eff89c603042844ef797a6241c44887cd16e220d416683670e822d6c7528e4d05de261c4dd81c101823bda77ec5b319ed3bee4b989a71ded3be64c9895f1def16747724ef58ee21dbc3658aa0817f1f0c53b8eed188e141c1f283dd18be02fc3ca4ef387c610f2778c64f17313b5e2a581a894c707343e18a7714c63bb46234a63818a02ec62f83630f2902862dc85b70f2901be16680a114c601bc4f88a611dae276c18e83871d713bbe6298eed89c2138c3ca4eeb90722ccc41b8aad1d993ba61e986049dcf171c3014ee58f861f1c3cc836318bd3b8e0d9825c9daf27c418b89f10ac23b5c76f8a5c9dc3166451a4edf8b3228d476ec4f91db715340d44ed7937e262c3a088f1170e0e1c75fcebf18c901be531806f0141053606480c118be1eec54787b303ce011c10c406f80de27cc18b814c9d730d7475c4e0989ba28da0a6c9f3029a297c1668e09146e3b5c4ee80c706ba0bbc41c8b3319993b5e4f9814d14be0cbc3a987510aaa286476b81cf0cb2293276bc35d16b620dc41c8aad166619647668a4c9c130b341ae8e7313ba031c0ca82ef10722dec60a876b143105364e1898f12aa0b342b0831f0e8223c447d8b27170e20fc3d58ea51c9a0d7463282ef03820304704814d1d663b560968338829b0c7c3a088f1170e270c4c7895518ca07047268ea507060e140a68ead0b2e28da704c7ed0fde1e641b1879e829b0c7c3a088f1170e0b344e1898f12aa3824526835d05de031c4ee8c650382393475288f717de0e0c1c28ead01e205326c2c0f11daa152c52a853d0c72100c20b8dff0e720c4c2d88d849bff0b6416d88e2829b13e406389dd037e27144e1898f12ae12d425d853b1afa152c5508a190d96190c10984391bfe201a037c06f029a3b5c18d89ee9db303c476a42e993d20c844e3859913ca13e4078853b0a96278431e83e30e7a23c45c08b270a0e143c39582e915d13b5e18b814c9dab152c20f853c9da708042138eaa9d9f0224046821c9d9b0f8c32085070e562ba2765c2990546085a756c74111e22c9c7564ebf8e8223bc590859d0b3e1de44788b871d4a20fc59381c1004a0b341ec8ebf09c2141c1da88069d7f1e743cc87ef0f8e04b414f833e9d5b1f0c3e38c5f06c60f643cc4e09970e2e0416681cf0c7e3a3470443d989c60304623436389c20f64283414d80de0d8c2cc82cd070e0d7475c814d0d2e3ab4579895d11fa2764519883114a213e4078883d0a820ce4212842702421abc3628cb69d5b0cd47564eb796e22102756cead00b601743408ebe829b0b341c3835d1d721584037836307761de436785990b3a167c75b8b5b10622cfc5c3883d11f6213c19c8337074e0e94090814d053e022c15d82bf0e8225344c389d914661c943e184f918be15d4078848f097e302c26c4eb78ac201bc1b1859f0b3a16641c383bb0ef2072c0df83350ede1db45af857f192e0b341c3835d1d723b2c59f88fb0e823adc4ec4ecb859a0e1c1ae8eb90ac23a9417780c11d6e3b164ec899312be1d04478883f06721f1419b4eb7839e1b3c1ae8387059a3adc4188b3f107a23ec19c87410242292451984f90e421c942ba865b097e136275bc1c1039e1b3c1ae8387059a158475282ef01823a3c420885106720cdc1d3812d053e022c3f788210f7a091c4bd86d10e4219144bf4e8f839e22443f38b710e82261c4dd8a49146613e407885410a76100c2a58a1504262094708c5071bff16c41e9860684270094747850509a210ec10984388777245441a8e4d1d4a0b3458589190f56244c41f8b71070e0d7475983a506720cdc5ad82ef057a08440cf80c10e7a04b44c387ed0fde1e644108ebb048d0d8e1668561132e258c4f7838706ba0d8c3a0877911e2167c2ce8b87107e3a941778339066e03043e2406f80de0c5c1dd4c63932a34744d443bb80de37fc76582cd066a3b342cc87771d6e318c756884110a20eec3b8835b16b60ce441c8121166615bc26d84f91c210eee7568697059a15fc1ae8dd111fa2dfc49d89290776251a75bc3351d9a1b3c166876f0eda0d6c5af857f16b60de44188b87050a09fc41e884f067204847628ecf1ba23ada768c5cd0d1d3b3e39087250c9a199426c84bf0aea1a4426d87090ff938762a48e1c9d97073c19a85991d9a3ab47654ecd80b601741a78ebf86f21dc2756c6bf1d7e28b427c8ead1af93b2e19a876f0eda2d7c2bf83790ede0a143b6857f069e0d6c3bb8599039e1b3c19a8ecd170e213c6e88eca9d9b1dbc142876d0afe0d3c1ad81cf0d9e0b3419a82ef018e3b2e75b8ec58cb21c8275bc063145a3adc4e94dff9bfe3b146a74ec98b6a28c2763c3e30a1d) (ReplayFast.packedGroup 6 0xc5c5c589db0b263b7c5204f558ca62e624b0c55512c13c662a48a7a9c7338e47aa84149c9b0c743d48e4d0f7138e62818561070e3d5471c8599146a3c644d689da9e33167c5b68779137e262c2b082cd063a0d747a58f0110a2213c41a883f0f520bbc78c83369eab000c3c680008f5b2d946c78c348003000c000875b0f1d0eee3568600800300043d689ef062e0eea747c6070faf244434943bb8fae3a3c00087d70f5a28944f7856107753d4e2808f4985b61ce23ebc0010a06164c3eb8f489ea3100c5a34f4f8c8a17147194f4d94ae16d45244f4b870e3d1e1ae8dd08faf000448a8b711e96316c2818f4713ce24643d58913107e245441a82cd06360e1c1ae8c6506720cdc1d282ef04da049c09582930582032c3eb882e9e8f3d1c0004f4b8ac2140c00087ad1e9327bc71cc3171c713d1e48a8b711c1d3d1616c8f438baa1ce27a0c2d915853cfe021843c9b1f056c05380d4800300042c98d8f14ba28fc2bc8c3502420e1c7548f01859a0d746e883391d0720fc4274d8f8b2600042818e831e020c843a088f1107e164c00082cd1b1e279c2bc8c3502420e1c75f4d8f9e020c843a088f10b3a167c2c980010a060e1c79f89771356363a79fc83f059a15e461a81211d7d3cf62798579115e14842918c350ada02dc0ad80a7028a0f0424e82ef010201cc1ad848d0d761dca780c0010b323c4c7808993135a269a780c5991e02257c4d689729e030c7c707859d0b3e140c6c74ed18c922e625fac0f117ea06a23e2c2cd05de0ce419b80c102ea1f12000c0011d1f164c4bb89ab13ce287451f83871d1d3b1635a87729d7f0d7419c4e8f863e383c4788b871d7d000600082cd1d1e27bc4f18eb98642316c06388f1170e0d741774e998d6a181a747c59d0b3e0c7474789a312de28946c78c5a8f530b341b287a89d1f0c741c38b8b859a3ae2453c08f011602242d781070fc6229a000c00113de278c4b1892b132e0b342cf859d070e1de418d835d07b21d044788b27170e20fc6328ea5066e067c134829f1dc9208611d868e8003167c2ce8001134625bc512831f1d31000600183870ef20004047808b137616bc5c58e0e8ecf13e40d44001800220d43b383171d491d9e0008b711c1e276452e88350b320b341ae831712ba2d6c1778a49037e1afc74740018d9e1664166884100020d9479d8337067229744ec8a330476048427c80f10ade15d429d85410ece15f41e384c50a9610ac768848c800316742cf8561059a00044ec831f07b20d74762400190a221042cc859d0b3e1584166835d062e0e941d3833706720af415f85ad0002261c53b87eb025a3c045958efe800315841ec8e0f025a23c447b87ef170e2fbc55c88210f7a2d6c01c8001006600dc4b98211048e10fc648896b1ce225fa79dc31f0e822bc4752438f871e0e3453b4409899e102421f4f398d4a23fa79bc3871c913cd6194874086770cdc19d82d502593cce03789129df3126c26c4e7189f23b62724c36119610ba63a0817791e201be5a88b62800701bc00182e913e63be4514817713e63be45148bd3120e2dc441a8969149a1d047248a5e85d3000c738831700060ba47384f2f9cde37e2749c5c5175d0ba6001806f070e164c6998741147e3cc42c989ab12ee19d44b48a3905d23c6c4e842e98b2616647498a2a82e713c4292400385d2000c4f98a2902e605de18f831d02ee297a0b9c2e9000601bc0b98f2e9e632cfc4868bd29e5f3c5452f836717a624343d58dd1145205de71189dc82e70ba40018a2909e627cc2b082cd00de0d9c78a8a5f17a6241c480890b106a1f9c41e88a905de25a45268e2313ba05dc78e82cd106a0bbc4ee80b913e62d6c0e08e4d1386263c4aa81730f7e3c0c19e8823053a091c2e0882509ce391c51b4177816e28a40bb854f14322a8e2688d4682ef14941e983f51432010c2688aa282df05dc0b781048877133c204843a9e5b05ec2cb8a7695472a8c2204f2b8b6618d42f4417382e63bea792c7eb02593c8e41a884096732ce4177400385d2158403783870006278c7928f229e53154c3a94f278026227a792c3150b3227947928b4d13dd3c961908f139e26271a791c67512c6265c16683670b3e16745e98907120220d441e8b2105de0ce419b8779013a1f12001c31700053c8604e80ca9e1f004c4734ea99e1e2762001c0030ceb0b341b38ea880071584166836717a6241c48087e3106a20f45908b5b1c9a0bbc19c83370b321de40e0809d053e167c09687ed0fde1f4c3ed88210196039c1238675104a1fdc0018f1b011602240824f1f8e82261a754cdb9120e240441a883d1d513c766dc8bab1b6d3c6e2ce859f059a0d9c5e98907120220d441e8b2105de0ce419b87791e3302e43e24e219c42032a78bc31f1e2b34cc3a04f138b3226b44f24f118da22942787c599135a28ca786c5450aa6273a5c9c02300422e4c0814f0b939a3b7450d4f0987ea1822783c0f102353c161fa85209e072d6c72681c1150d3bee1668e4d05de1e7c04e87ef02590ba603782e913e63be618b8bd3120e2dc441a88911386263c4aa82cd06ce1d045ad8ea51c9a0bbc4b48a5f037e070406080c7149a27747498a3709ba312441283d3076a16c43028a8f0cbe317c3ffc3df14310ba6037838705d1069e1668907120220d4412883d06720cdc0d38675048e))) (q (ReplayFast.packedGroup 6 0x2c457892511d13eae08f811b02fa065a7cfc1cf113d29961ce8084924b1cdc007800d001616642c7895711121e1c4818781056e24941cd834b1f3e0212492c9030f0e1e0415b8737124a018c0308065073e02145328f9f898e15d2457c8af12760184032875b0b1616644ab878b1f3d3ea616b888a9f3f1cdc0078065159e2f543c086f30de212340428dab830615d2457c93b0e6e003c006800b115e24dc26e8f9f11d20b5c498800d0016003c49b8b63120e224441a850718a624a41978fa9128625741f1892d1b56236a7d4c735005e00b432c86049dfb003c006800b0c9a199c33288ab113e3bf44994fa781923e961f283dd150d3e8e3fe89009f3f24ec7cf8fa18b32255a7cfc06300c21e1c3b882d706f1352639b854511e51ae60e88d488d6f1ae435b806c913b14c444e86129f3b19942364f9b879213042174411881e104453c4be38ede1db4301816717c53e6626f8c529f2f1ab438f4f95877e10ba7c9c35304fe0d6214dc29b034609127c8c36f062e073c7c7c8b1106a3e362f38f8b8e5a0bb27c4c39706a13e1e24883e6950b07245424e3b8b9a38ea1b8c3710d4a1d7a7c2c5b9059e201a7c1c0390f723df27c0c3671eff0bbc59585089efb12ec7bdc17b14ed3de60fd832d04693dde05c82d105dd3dd61b78319106a22c417a82ed018602e439682cf0bce17a435186a507ae2a1a6f1c7351bc53dce31f873e9ee30fc471c4f6f8026005401e4f6d863e2bca7b5c6e30c4d3da627387949ecf00ac01785289ecb2c947954f6387ee31727b0c08f011211044cf4f578b4628b279ec0a501a93cee13483369e37031c62d8f1395e20bba134c19f04d2091a780ccd90e813bee06381029def210448a83370ce61de2095c8451219049e095812701953b46599873098870c646214ecf888e0efc1fd4ea39656142a3fdcaad0ff53a4e019803712f6396e0e7821896b31b245ac4e459d9e073c4d74e33807200d42984e11859a0d9477b4a919522317a707c5c51da136ee32687549b0b0c8c79b420d874e08341d4436986d21d8268fc323180b06541d547ff89a216ba3ecc4f91dad16fe2df81e70c1d0ed61e0849d07f5083e6c7852680a319247494003800227cc001831713e6014452680bd9e6225a2028cf3113e63c5c52f805114522f4c48382cd06ce27cc7ad89dd15da06fc3ec8891059a0bbc0608ea51386263c4aa8507104a0f4c2d883b50c0a3c0c32f87fe80a327cc78b8a5f15da06fc1b382cd05de02dc05e8a190a06270c4c789550cb201442a98c1313ba163c2cd85971b6e065410784d117a616b668f85ae841f393477d8a7707063c02028cf5d15da06fc1b382cd05de02dc05e8a1913e6270c4c789550a4a2f4c1e98907121a1f9c3d58051057a0844107843d088212ec2d684d1074e0e1453b8e4d1c8a1d5205ec54f0cbe0fd46028604800700040018a610f1a02f23ecc4dd09be28dc76e8a4280a327cc4e2891b075a396c4ee8189023e069c0284405832a032a109c3830bc102f600089f314be383c4788b87017a257452640bd800229844f98a5f017a383c47b8ab917de23c441f8b87164e28a479d88ef063e0b3400186bf06ba31947ad82ef037e27743ec84050d7e06fc3b4835d145227144e1898f12ae0b3426d84dd09be28dc5218aa11b0a17242e588e301d6150429d84030a96084a6c2c6070c061c7432d828f184e08ec1e0833d024215d21dec5c71b760ef23ecca29037e1afc1668405018207041ae89c3131e255416684db09ba137c2708a3714861e642b7812106720e041c183850f8e361425d821384262862202ce110ff90ef62e386070c061c2c32d8a6f07f102f600089f314be0c7c530800306ba2bcc526874111e223e447d8b8716f61eac3ec89dd135a27747ae835d059a0c7c5c382ef016e31940e081bf1d2a20fc35f8503138a270c4c7895512ae0cd46fc8a370ac215e479e856d0ade149c3b9855108de1274090815d07a62864036827f1c66296c19c8ea3070602f47968795080a139c2e083bc9c6727144ab85c715361c2c7194ea38242166c19a833907063cb43e88ea3019619bc04c8c83010205123ecc35d059a27cc52f831f05de02dc63281c1131e255419a80fd032a374448d80b906660e041c2820f020a037c789852b01ce0c343ec8dff075e1e52789cf5d1bf215e479e852707ea157271cc4f10a8614820d3c555123d000600081a71c72278c1c385930b32279c4f28b8b1dba271a71cc1a71c720e1c7898f0b8632229e72486758f46213a0d3ce3906ce00041668675070e164c4538f0b17a6240441e8b21067216645b6877902ea069a785c8a70b2638de2cc8e36914f0d9c1668f1b114d069e7ab8f0b034d3d5e4bb895f1dba25ca0d3c2cd120220f419b829f0672241c41a8f5700e21ef453b88230fde069c2718eed025a070477b4f1d8c06181c32f83f89e373cc47ad48a7863a229c1668f1d0b2625bc78d4f5f8cca1d527adc31d18853c2e4d589931dba269a71bcf0b14392eae5d582ee914f268c06388a68ceb38e41b382cd0a06164c2cf83871eb60c5c33a8bd3120e240441a883d05de38dc19c4f5b9eb62f4a7aec4f109e637e27adc31d121a1eac7244f5987ea14927abc023004a0bca76fc6470ea92e2e18c8b8a9c7338e400180010f1a27c271cc001000638e43c68a27070e) (q (ReplayFast.packedGroup 6 0x22bc186830b01be03c40f2893b09ba103444e5033861204540bf8196a05b0034005800f205a0c5c44f502d8636253c3338315205940c618a902f8f161d42816c00f001a002c3a8878d204540ae014802d1ef319547bc4fe7862a028c4a18029005a32544a38fe7125a07ec64982349fcf028c64689429f7300ac014838106123ee41d44fe589ba14c27edc6fb0f093f2e184854099371e143858780814700bc01680a3129e326c35f88b29f8b0acc1024e65801e00340058e650086236c2a789371b0306546c04c9b9936255c005800d001e23a4051894f115e018c030802f005a22cc32c837f0d2e1ab43028c1714fa252c2d888ab1212240436888cb1642353c33c87791fca222a64dc0a3129e1e2c3c0839f19362b3a051c02f005a028c7f34c8b96a2213a051c00f001a002c7ed889f063e3f2c017802d0146181c34b86bf11d2315c39f40a3801e00340058fdb113e0c7c7e5874511f61eac478883f170e2d442e3894b0b62248c48e801f191624ec81589571f8a0e041cb839d073e24c4042835d18ca0b3419c84b1066e2dbc1d281c1100e028c0b6829309ce29e2815c8ef164223dc55c88f10b8e252c2d8800f001a002c7ed889f1f96248c48e801f0da21de46508c91071614b425d840f1cbe40a616888069f8b003c006800b0f021e247e2902786de23a2812c20506253f16007800d00161e243b088e8991723c45a8800f001a002c44f831f19161b3c36889571f8a1dfc3c4902397a623a27e2c83f16a2003c006800b07020e5c1ce839f126202141ae82cd066e2b043398fc4a04322bc80f4c8b91ee2ae4007800d0016227c39d88af0c1e0794645901f86160c4c80cc0f10665322e47d87ab11de2c844788b8707021de44ab839712620d746458c64921f243c2984fdb8636003c005800d20320dbc47486bf1fb5406680c86971fb5406e150901aa03b06940ce82eca0370a541d24e998b8e3a6280cc00f001a002c7ed86bf0eca23a280bc195202b16bc25a84d2a0270e04808c78b0f01403e3c68b4aa01b137c2844e4b86d6392a805c36b05da09b613683a4a0130b041d6500786b60d4a802c36d03262dba0b9c54702e5400e3288626a00309641ac4fd18a8e3f42401c80303a53ffe25d860c9ffb0dbc1d24ffb84be0d5a717c36d1c5d2dbe3a08b6f074d3fe641382c08bb7176c39f4ff78b6622aa7fac6550ea93fce3ca8f7c9fe308d44964fef86de031c7f6cf3105dd3d9e15883589653031c5948c5492b7031c4ad406580c200bc01580650a4a3d9c279858a9d47073c3208ea297572eac3af4feb9dda29da7f4c6d70f853f9e4a38645182d3f2e017802d0c5e18e47e54fe58476312a42fc85f0f5e011c06383e69fc71a8c3ae4fe18e823f7e66c85309fbb0bac7434fdb805e00b432e86089fb300bc01585791faf13cc2934fd591d63f4e2a28fd189e223ca7e7c3b308f13e0626f8f809f9b15042a1842a9f97305c4a34f81818e3e027e4c7fd11dd3f1e1c087849d670e147594fc38756054c1d24fbf9f7e0e9c0a88ccc9f7f05546664fbd8a9614ea7ddc1c91dd90d0e1a1825c9f6f0d9c3b24fa983a20dac17648af801600340078fa91f6e24dc457895706ba3eea7dbc8af1f79249612c868e915f2494005800d001e1e2447488af18b2239a532c5790a4d249653289251f6e3f0c4ab4fb7801e00340058735005e00b47df88f116a23edc4a186070d2e1afc7e2c75d11d13ede5328fbf11e22e1c007800d001622bc473831505960b5c4988fb706ba257449b892d1e360cac4944fbf94ca0c547df492594ca0c547df800f001a002c49289570d9e23bc5908d4f1f5124964928a649f870bdc3bf4fc18dc63bc27dfc00f001a002c4578fb58e82239a532c00f001a002c7da88eb14ca3ef64ab8fb7801e00340058fa9001e003400588af11ce0c6c1ae874111e22d443b08fb711d129963c0839f157e29927dac00f001a002c7da8fbc994718fc0e78ca30e7d3ef6006800b001e22bc473831b05963ef478d88d09f7b0034005800f1f76255c45788e70636003c006800b115e239c01580290e8223ec3d58fbf1f7a04527dfc189074e0e043c04fbd860a1e027ddc2d712620e1c007800d001622bc473831b0596248c48e801f0e8223c447788fb164e2e1c41f8b210f560bbc1768ea5066e0ce43bc8b6d074a03040cf826d053e05d47724fb9831204527dbc737005e00ac007800d0016149c2bc8eeb8b262222761c195074e21446a4cb7118b5326e37986f101092b1e2db85b9151d256e0e78eeb05e122be007800d0016256c474878d0016003400788af1a9224dc39a8ec3158e1d3c3a889430a92153418a893311a20f8c0638c9b1f6e0cb44964fb792660b2c0e78c191d470f8c57482f10e563a8a761c8af1a9224dc005800d001e0b2c7618fad1f6b0d747d44ec3915e0c5418c8ec30ea53bf6198875292b70dbc4578d49126e3edc4a18fb512b60b2c77e4fb78cb2256a7dacfb5062a22bc18c89291e0f00ac0148f069f6b256c457800f001a002c2a688d1063a3ece333892c92b722bc007800d0016256c18a87550a9a3ec618c88d092b73cc44ad4faf920e2f4a4adc735158e250c4578d49126e0b2c007800d00163ebc06389290a9a1d54198889f06de256a7d7c2cb06de0bba7d6c6591dfa250a492c2f70f0122be49d800f001a) (ReplayFast.packedGroup 6 0x14c45a4860d01c603840f48e5f14ee0f743fa88590bca124c338847a9b0318d420683e31e7d24c649884f9001e0034005889f00563ec46d3894f065e3f4c4688937032a031c57987e11b02305446d85490a75369e0518943001e0034005889f039e18d42d9802b1f621cec64a8ca3066623c447b8fd117022c9c5c38815126e3cac766885f95e612641ee885f02163eaa579c0a31286073c5c08b871a223cac17a82f104ee0db481949319b4e24c41ae800f001a002c44f88891b4e24c405189430b663ec40518943001e0034005895d059a2bcc41887fd129e137c7ea503786ba0b3447e4da78016003c00688891b4e0e5c812c59312ad401e62b8c949b4f002c030860b204a051c007800d1112028c4a1889f0c6a00ac7d88da710722e1c59988f10e8a253c1978fd311a23e6449b4da7801e0034005889f00563ec40518943115e073c6d3832f1fa6234449b80c7200e0bd2819c0a31286248c00f849920430f740858c5e9b4f182c457800d2042369c1025025915e003403f80f920493fc607c83129f730dcc06182f49f5b073c751872d15d13c1e35788e899b31b443bc4b6f8146250c0e7800f001a002c74e85e91e561a5c2d885b5128e23843718e3b0c4e100c0f28439042e133415d872286c70f5c2db85e88217247400f82d1059e2a3a015c02b12620034005800f06ba0b3478388e70146250c5b789371f6222bc08588db19b20d8c819830d061623c45c3895d05de24b406381f71f5a24a21b1c931001a002c007835d06c63c1c47380a312863ec4014802d07021d047b688fb125a1eac11c82bb074933661b1800f001a002c78388e716de24dc7d8802f0052135423384030836107449d88ab09ba1d0466c8ff080570d8c0178029001e0034005802b003a042c46d8fb9113a135420d84669f73003c006800b1e0e239c5b789371f6222bc819830d11f22dec6c0489d872a0e4c042410b86c6003c006800b1e0e239c5b789371f62028c4a18029005a18f41f1874511e223ec5c08b270f563b34496823503f608e445582bb0b662ba45de80c705d624a47dc889c80570034005800f005a0d8c78388e716de24dc7d8802909ba1d0447888ef17022c9c5e8802b12663b34496823503f622ac2068ff080572dbc49b800f001a002c78388e71f621d044778bd109ba0d8c457802b080614c47f880df128e0c341878203083a0e54042402b8a5600bc015802908ce11a426a855b021604540768599010a255c818c6f307261e127f8cfb10146250c457853116922f7606f8bdc9f67079411a4d81801e003400580df01e236044684fad81da02121b1cfb1001e00340058f0711ce18bc3a288f717de20544788b87164e2e04051894316de24dc48e801f1f5a24b43348651126622ac1f185b30bca2ba413a81c9177a030406380c91f66125c1b18441151e1ebc0224fb39246247400f87b918be1ec45478045080e10f27d6c62f0146250c491891d001e003400f800b039e3b3446d864f1156344479583e507ba3eac16882cf151e1e6442f82f506d60db43dd485f8146250c1ee83e5039e248c48e801f018e217c0a6827104393eae0518943039e248c48e801f05e2392c063814c9d9b028c4a181cf1d993c1e006800b001e028c4a18b6f126e3ec47d989571fe224a47838fab0aaa24ec49983e31f5a23a4816cc49202722447d74fad926e1e1c3a8901312620b341ae8faca0271e1c3db4ff19f66255c006800b001e2dbc49b8fb1115e031c0ca8ff1061a037c08087e1164e3f9c47487870f013fc61c08397171624c27d9c00d0016003c5b78937115e3fc43a9875120262344816830d061e3ecc46d866b0ca63f127d9c0a3128606540639031182a3eca818c0c70fc22c9c763502d832a031c05189431f62003c006800b01be04043f08b270b3200742a48ec71265404e78390369fe3002c006800f1fe21e344744ff1801a002c0078b6f126e3ec45e989071122166400e8f0711a23f9e7f7872f18a52dbe5b78fe71fe2255a5fdc0df17f53fc67e990369fcf003c005800d16de40b44688fd3127640f41b78bd3121a1eac8098dd096df003c005800d11ce40c446881951fce3fc449d8b6f207b23a481dcfd90b1e222281ac7730e2a1dc25b7cfb1115e0dbc5fd8b6e9fe30034005800f1f62028c4a188af061a0c3c1c0903911d20dbc6e8885116e21d1464a863f128e07ec4964fe7801e002c006903111a23ec40518943005200b47f3801d206a0e04184903911d20dbc6e8885116e21d14317863f1fe140e61c084f11f62028c4a1800f001a002c7ec88f31112150c499863d0e8a23ec2c987ab12ae3d1c1cb888aa06b002c007800d206634cc4748fd91112164c5628956a0673ec40518943115e1d1464a863f128e364c4964fe7801a002c0078fb11fcd40c6006800b001e3ec47d5854712763f9e2c788891fb23c54474410b915e0184085819702fe0c327d5c061005600a47d54fb1801e00340058fe711d63ec418d88e69f630c54007800d00163ec4816c061005600a42a98faa9fcf40b44838b711fce253c81a9033062a003c006800b20720c5c4ab892d206240ac33588ab113a24ca81ac00d0016003c7d84f078a9a3c1a819c31500c200ac0148317125a40cc81a5039862a22bc18680f1206f166449d5035805200b43338234913b028c4a186330b66))))) (q (q (q (ReplayFast.packedGroup 6 0x3e19686670eb100367988aec8017028c4a1800f001a002c7d8802b005224a4197832b11ce227c0e7863f0e8a23c4338801f129616d465186990d3a23a403088eb1fb23f446fc40619702028c4a185e912623a1c0649033100d007e005800f001a028c4a1802b005224a4195889f039e0cbc4738fb10c7e1d144788b8718ca222c5a880e1128e173400f82fd113a1bdc31684c50e19007e005800f001a028c4a1802b005224a4195889f039e0cbc4738fb10c7e1d144788b8718ca222c5a88b8101c2251c457806300c2204c00f86971b8a1be40428141123a0d4c4758fd906fd1be62e686f9124924760708947005224a4007800b001a3ec4015832f11ce028c4a1832b113e18fc3a288f1164e2e0476688db1ce224ec3388fa0803f028c4a1863f039e248c48e800f001a007c0058a7d0bce17b4474872d0b7216dc7ec8e4b05da0bc449b836d07ca2a42409c00b001e0034444867120491c36346869714fa3c1a338c00b001e00340518943005600a4494832b113e073c19788e71f6218fc3a288f1170e319444580e1128e042e1cb80658dd61e12017cb550e8900a607089470e1a00bc428836b0052003c006800b2056042a017cb710016003c006802f11d603f47d8806511d23f6444487410ce2253a386c00b001e003401788eb01fa03844a38fb100ca23a438688b10fc6204c3f38b711f6a002c007800d11d606540518943001e0034005902b113e073c7e9893b1246247400f864d201e153c73289331832038c0218c1516de102410c821d01860f8414a85e08e1b2ef45794029977a003c006800b0e1a0d6c1ae8029111536061c08dd0977b002c007800d005e23ac07e8065177a23a2625c18101f52ef6005800f001a23ac45780e1128e173439c84f1207624ea579c00b001e003401788eb01fa01944748fd911122bcc1ad835d111619c4014c0fd10a200ac1998195005100b60c08146805303844a381fb1f6222bc0318029001a00b4328823305760b141d5825f18952bce005800f001a00bc47580fd00ca23a47ec88890e1a19c67e986708e1b214407e80e1128e00ac7d88029005a0ccc0fd865104660aec404406581c2251c015870d00ca24b64838a7c80cb00ac07089470e1a3ec4007800d00162dc47da875b0146250c007800d001640ac44f8f911832153c032470d8eb6028c4a1800f001a002c34b869911c21b8c2e6870d112719445d0470d8b9a1b8c031800f06663f4c3268e3b0c4e080c164872319c2112c032402f818e028c4a18fb1001e0034005802f06d623cc5c3884f11e21c34085c89f057e246a017c0c70146250c07e802b1f62248c007800d003e002c0858207039e0ccc0178893112e2ab459f82f105ea1cb41ad836d06de23a449680a3128617ac34b878d0edd00be7d880e1128e031c085802b01fa081c199802f15e6142a598c64107c62cc47d6402f8146250c0e7800f001a002c39784dd05e2007441b802f155a3a8c4994af38146250c085802b01fa081c19980e1128e003c006800b07c6236c0178c55127500be329802f0052107c2a4846892af1cbc28449318146250c491801f164e2e1c17882f50e5e0db4285892d87ca4082085cfb1125a1c3447888f916f6042a386c00f001a002c015832d11ce3ec43a0410b818e028c4a18923003e2c9c5c3810b1c5e24c45de40e18016003c006802b01c20cb4473832b11a21c3449b80a312863ec41038c9511e22c9c47c8b7b170e031c479810b1c5e2ef405189431246007c498c3e507c61ee43d880491775042e06380a31286248c00f872f0a160f941f183dd02161ebc62f8049031e041a479c36b03a20bd2386c00f001a002c38688890ce2002c007800d0e1a222401580e10146250c19688e7192a23c45a888f30b26255c562902291e7028c4a1800f001a002c01580e1065a239c64a88fb0f560cac46883812072409c6e8485f81f214ea386c00d0016003c01580e10146250c19688e7192a3f6469988e88a5f10ac2a040e18016003c006852f01c223ac2798889126219c62c7893a81c3003c005800d005619c419788d11262038449d46718a5e028c4a1800f001a002c498893b11ce325447b881511e22e04015858f111213cc49b885f066514be007800b001a028c4a1889f126224ec479852f11ce325447b8bef1f5623c45c0885f11a2360446d85030ab600bc01485990b1e255c338840308ca11a438d870d0ef914be498893b001e002c006802b065e234447980e1818e3ec40ca889f15e61f8408080e101c6137405189430c6a16cc45d8b01039e248c48e801f154a14bc1ee8e5f0c2523ce498893b0146250c007800d0016227c31a88eb1faa23cc0e7854f126640f4007800b001a00ac19788d10146250c491891d003e40fe7ba8fae9fab002c007800d11d624c449d889f1f62028c4a18923003e239c64a88f117022d445c3858f11123f644748fd501fa073c688836f0d461a9417a82ed1b720b447104fd5866600aa424c84907213eae05189430c6a00ac7d8800f001a002c408881511ee1d144a7832f11a2031c579485f8146250c007800d0016227c31a85b300563ec419788e7192a328c0e788f11e562ba45c3885e9b4f0afc0e682168ce324c449d84dd0146250c007800d0016227c31a85b3192a23dc55c88ef17a22c044788b8111f23ec4491891d003e) (q (ReplayFast.packedGroup 6 0x1c8c235861f13691b3602e805f0b9a17143664b8f8c6e338a3cdc5cd0b8a1e6a3d2c62f0d0f34cc39e4621910a134a2fbc097012201dc6b78621136217142e385c90bee26842a4865f085e119c2fa86868bef18844d885c50b8e196434386971ab227046b785f7135215142a689a5132a1d7448388910f4a27143c58751062a3f9a3d2c05f00ee18844d885c70b9212341a78c4c8bef18844d88659012e02542fb8ccf0e4d17de31089b10b8a26d420685c70cb21a1c2fb86971ab227046b785b10d9e29f44838cf90c1a185c31d81e5171d1a1e04b809500ea01dc39187290f161c02310cd6f069e1cd402f85d9187a18842a28f8b1352376c2ea85d3110e02943d286870e9a199c6f047a580ee01d4039862100be0d3c6b785d91f16376c2ea85d3110e029c2a289a90e661a0c2b98b6e8d0f025c04a8ed30e45188661e85d91ade025c048805f134a3dbc31089a10a92199467446218c4235bc2d88687137210cc6358ae9135222b446287a511da270434c8c408f4b26e461e89b50bb20d3c2d8805d00be1a5c366845f138a1b4433b846f18991a1e3d28d6f0e8e18842d88097012a1a1c65287248f4b30f44da86211ade1e944d48c6b09ba342c769c6e51931342e04b80950e461a5c44a47a58c4216c404b80950f4a1a1c3918ca58d2e1abc62089c08d0f0d3c37286870f2d1e9661e86210b62025c04a807500ee26e43d28c4113821e3422f8ca4987b17641a7807700be17342e7864d0f3612343cbcc4d138918862ec8d6f00be1e5c2a789a11dd618cc31089b48f2f18bc2ec8d6f012e024402f8f6f0c4226d431989a10a9233a2310c62f0bb235bc2e685d10f2e188430f8c3d1da626623cbc097012a017402f8d0b0f2d33a667483cb08cd3e561ad82f49f171ccc2a78eeb0a4d2e3e5c789989ef7322c1d34d6f9ade0d3c3c58f0713893dbe1e283fe9e0f1ccc03a807300ee017c2cc89a90a7214ec2c98c4d07963854246856f0baa02b44434c4d8e663132777c1430ae535be3a7865913623bbc4e2874f0c5e0d3c39985b1012e025402f8b4b0cce19944da899913423bac29089a507c635bc4e08c410d2e1a9435187250d9e3c1c6874f3199f61de2783c6651342199c4cc862f115a22d45758b330b3216fc306850f18c6101c6384d6f9dde27145a589b50e9e19944d0862f069e1ccc3b68d6f0d2e2a74201840d1deb14e44d44eef8e9e18bc1a7873300be196433289b113423bac29089a51dde2704669ccd30ed93bbe2d88c411a57025c04a86970d3234aa775c3c507f51e9e77589b508be26a46ac87a7136112ae1e284aa9dd71bac6854ed380ba07845c74ecd812a02440fd832b046d3b0e39c84f7110d2aae26e8aaa9d571a5c3914ea3863e2662738c60b012e024403b862f0c6e39944d04e698bd21cb41784e6588d63e542364ded878e1a32344c3d30d11379e32081cf186e25726f2c761120e22445b888250a120b8c3a04de1861e3f1418646a784b61a4a2eec25906a20adc34741a184ea0b9c02c8c5f100e235c2ee81a10d4e17045474dc5895a059c0364dbf89d639a26d8c3750edd36663b8876d06ee24ea538c4df14e135f645888351f1617a26b8c65103f2189a644c6a3191130ce3bc8b6d02e20a6453b45ed804e00942f64c198c4e189420c820100812f964ca8013002a004446840d988da3e6c23440ab815603625f1c16301a92ef622e8c269773017402d8d70971f025404882330e9a08ba5bfc07500e601dc2798b6f8b1e3852005c00b1edd2d660058b588d6f002c35b4b5580162f8a579c00b1af92b7e0058ef49543002c7694a9f80163aaa54dc00b1bd92a4e0058de69523002c6cc407b801601ea543c00b1bc901e60058078807b002c01e407d801601f201fc00b007d2a160058de08083002c0204971801625c24a7c00b171d252e0058bb8928f002c6df4943801630ca49dc00b16fd24de0058aa09267002c56f406d801601b2498c00b15351aee00586ba9253002c54f491d818e065401581071dde1ec402446bd8d7a2702409c16702be0d523acc00b0e6e1cd401f80410076221c40986970eb224a44508931126618a445589370a9e239c3188c9511e22e0448e852708ce2a4c38b8770926f1d6449b877112761e34473493b80161d6449b8771102624a401f80410e6a24cc31488ab1142236c3198697007632544788b8115ce06fc688889f0e3208ca49bc759126d24ce498875910261cdc44389330ee224ec22e8a930a4d24ee3ac89330ee224de4948813110e24da255c4ab07f524de39b86c515260fec29349338e2a204a498c00b1026221c5bf800b10261cdc3ac8521095624a41fd8523008200ec0b1877112621c5423549318e2e204a494c6bf1025248e2a880d4923b002c39a803f00820f4c22e85e50c523fda44ec49d09150d0e13f83429027002c03c87590ee62a5444e8812915f0c9c761489d8e6e15bc1a2815d0289204e77588e28eb3002c2bc8737007a01042a088890b1e0072386c27d04b91bde25a8f7a8ce31734316447b87ca0f7454240e18af213cc3b98db10a4d0216580840f08f61fd2031c5b3010a018c05180e080c72b9c47f806281c3397c53b821704e21ee2051c1e91d96183a042c1cd00c7070c5434061801600fc01e82cb059a29d4445402b83920b3c178402997ca142a00fc0c71661) (ReplayFast.packedGroup 6 0x27042ab86890a46035c1e287970baa221c2d885f7137a17344da863107a6033c4ca83210e7e23c45c085e9039e266402e81e100be3bac04a80910806111c5a481e504651e5e4dc8797135225a417089b10bee26f402f80d71dd61a2404b809108d6107c4da863108062b3455c88f71a952b3617089b10bee26f4318814d138216c404b8095194218344e286cf0f121c9a4b4c2e100be035c77585f7137a18bc334899912d22ab447b8e5092d3035c1e982e1136216c4687479781ae0f4c2fb89bd05c226c40a689c10aae16c42cc89c516762a5434b8c4e8d13017c17080d71dd60f4c2fb89bd136205344e085b10a8626a434484330d16166459d89c48d171cf455e85e88d13017c17080d71dd6150c4d48c99029a31fc4e040e19c7210ba06bc07300ea01dc0708e15029a270417085570e66149c4d8852101ae17542e98887014a3b4c6a140e1829a270417085570e66149c4d8852101ae17542e98887019e26542fb89bd064217344da8c9511f61eac4788b87014e1cd42b986830d1603843b982cd06b626746c08358886b15e421a42e18b8a171c0a689c105c2025c04a807500ee1afc39187290f121c02170c5f7137a17144da85c7137205344e085b1012e025431785ef0e7a23dc55c865b13420b84340840d0c1a328436789c50f121c92170c05f00ee171c2e4848d029a270454a8796829b053434482e100be016c3ad858c8d13182c2e2889885c3053421a85f7137a01dc02f89b505c226c42e385c90b96221c69d899d0d12268431b86cd82ee1cf2344c14d0d0214ac03b89b505c226c42e4842f012e02441fa865b08cd0b862fb89bd029a1a042cc8c95138a23c45a882e10eb9187e0a1835685c3053469b8d2a829b05342fb89bd0eb61ccc02f8689134a14844b489b11dd60b8431889b50d9a187a170c5f7137a2ff402f8733029a1a244d2852112d23bac4d883c507a60b842d885e90bca1a644dc85cd0baa221c052853b18ee32f24b4c7330a420f142fb89bd00ee171478289b50856358c6a8873d135223dc55c89688d130b8405b814d0bee26f4399807500e601dc02f86890b8a171c2e485cb136a221c24680a50ada14ec70a8e71159a4032344c14d0a060b8405b85f7137a017c4d88f6f19ba1a242848acd964e2fe2344c2e10a061ccc03a807300ee137c70a8dad0add0b862fb89bd05c2265419386888fe71a642f3468985c226540a687330a4626942fb89bd0d1226a426e81a08f370f8c4d046898bee26f459b814d0e6614e41e5853b05c2265429189a500ea01cc03b8b2716a21a2444380ad0ade3e6470a42e1812605343998523134a17dc4de8091023e045c18a80df01d22b344da874111e22d4417089a90a720f2c44386898b9617546c589b085c317dc4de874111e22c9c26e8fe10d1231220a6c5f7137a1ccc03a807300ee017c0a685c70b92172c24688870ada38543f989a90f36265417089a5019e149c61e8969163a1d02170c99509ca17242e588870b8e26e42fb89bd0b8a26d41708c3d0e82311c4788b5111ca0b943b04c3d8126024418a80e902290b862fb89bd0b6202dc8068c47111a379417087fc8f3717dc4de832100e601d403b873300be05342e385c9091a15b470a87f3135213942fb89bd0b8a26d42e5888700ba097c4dc875b0e6a016c3a0879b11e223dc4d288e5157225a429380a7059a26741bf835692d317dc4de85c5136a16c41fa89a10c6e103430686cf18791fce03b814d0b9217dc4de85c50b96221c07589951e2a17dc19089bc8f37137c2fb89bd0343031c623414d8bee26f43ad807500e6017403b89b10f3632942e685d50ba626d44438c95013223c45938b51170e1fcc18a81e118ce35bc4d28fe3029a26a40758995018e403470a8ce9133a0b341b382ee81d71ccc2a580eb0a5d05362fb89bd192a23c45938ccd018e17dc4de8c9511e22c9c5a88371199a032426e88f7102a2564043892103420f8c1ee847b12d205344cc41a181922e042d88959010e24842f281a10bd135be03b807500e6017465285d503c2319c2fb89bd136217344da8c9511e22d443ad879b0fe60c541b888f715722e1c2e9888701321ccc2d88527016e029c052802b186a385476989a909ca201c166899d1fc635ba769c5d30b9a1ccc7e64d6f96a21cd42d88d6f0c2607942d18313072e27126b7c959010e24842078a8f1b72317a633c9b10bee26f465285cd136a325447b8ab911e22e043ad879b0b62025c04a809100be0f4c77585e50bd2117434b81cf1332319c3914ce98e662aba4b4c5f7137a325447b8ab911e22e042d88097012a02446478ae90d2e2684334846719b61c8a3f9c9b10bee26f42e689b5192a23dc55c881511e22e1c5c088fb0ba6175444380990cde1cd439985b100ea01740f08ce90d461a946b78999040a0c7c4b481cf0bd2028c1e98ed30fe60f744d28527014a0c3a3f9c921010e1eec4ac87f303ce1e62769cb511b711fce4ac808712421eec62f879910360b3c12487f29adf26d444387330b6202540488077047208bc33481e5134210ac309840d1352342e07b854099d317dc4de85cd199f401c4da4ca58eb61e6c4d885f7137a16c44dc84330d32323a3cdc9b10bee26f43178631136a17343cd878f183930f604b809500be3bac2f885f50e45187e2fb89bd012e0254048862f0c62))) (q (ReplayFast.packedGroup 6 0x31be5c382f481d703ac68740ff87ca3582075c9bd01fe26d4318873d11f222a44788b810b6603ac4ca819518de179474889bd01fe26d4318873d11f61eac0758995064e06544788b8118de2b9c3c988f916f6329436e86db12b2021c490859f0eee01c43e183ab074e20bc62f82c102aa31e2637c9bd01fe26d4318873d11f222a40758995032a0c9c47d87ab194a1b7436d86d10d9e1dd44ac8097012a021c34b87670e4a1e3c3ad8be70d52233c2cf87c297cf09c413b83ac8ecf125c2d740eb994a03fc4da86d1137a03c45f380eb0ecd2f9e07889bd01fe26d43188ca50dba152c2a389a11ac626923b3c6310e7a23c45c38b810b66024c04880871242045c08e80b7065623cc4cc81cf19463cac17a849906da0dbc73d40ff937a3294367877501fe1cf447b88150b3226a45f380eb0ece1b644dc8c6f0ca235544cc47678b3226a44de8be701d6329436780ff0e7a23ec3d588f916f623bc5908959010e01d403980771a122db42cf859300e2385441784f90ece14ec29c899501be107c0ca810513420eac1d380431a9709bc1604d098eee32925f3c599135226f465286cf01fe352c4d08be7132a03c42a389a51a12358e3bb83e30e7a23c4593850f07c61cf44778b2111e22e044ac80930122021c49080b7022a0cac4cc81cf01821a2c1b185b916da1e642cf87c69a1326f465286cf01fe1cf447b88150eea34243288999064a35560e78eca97cf26f42cc89a91a96268465286cf01fe1cf447d87ab11f22dec3ba8195064e342432889990086041c082809b0b3e16746aa838917cd35564ac80871cf9352e65286cf01ae3bc2684c9bd012e02543918c6f0d2e26e42198d058b6a323a07fc0d70c5e18fc07f4ca59a12343c534c62f0bb2017453489bd1a0a26d431a8999065a31a465281e09a0b29a44de8cb51a0a266432089a094d318bc06b863f0c6218f44cc89b514d226826a1cd1d00b60b5c16d899d01aa0e1c5c58b651349342e2d9860e9a13342c1c3899d05ae035c39c807500e601dc2cc8d09135134de18c8fe699a30b5c03984f309ee13d4668888706b206cc1858313065e03ea685cd0b1a1f16644d44d0b99d226f42958c630ef224643d58d0b18ee3d2c4ce4d0b80ea01cc03b8d0989f2164c70a4ce997e61de2672c2d71b4133763c68d6c9963140427f8886994b02540488239035608da64cc3c7085531be04b80950e4e1c8c357878e8a27035c28983ef18dd31de06b8c7298cf050c61a4c4f89ba3582626c3df0a0d2fe6049809100b6047c08e80a501b52c8e1978754956b3b344cc4aaf87c63582555c097012a1bac6844a8b89fe1ce2533c501155d298e1c486dd0ef125a65d4900c91470164451488f837e0862433cda11c291e5e1b0875e8bef12242b642e18c96299a0a6cb230ef103fe5d0899881d733941938d5481af017c03b80d7136a17342e7848d029a27041708557189a223a06bc79705c226c42fb89bd0c62182c06b89a50e6616c403b873d11e22e0407f89a115d21ed407585388f6b0f2c21540eb8f2e182c06b82e1136217dc03b84330abe17542e980eb110d03fe17089b10bee26f431880d7134a1cf447b8ab911e22e043cb87330b6210c407f87b50bca0f744b48a630866219c2ea85d3033a221c30984031a15298e36782e1029a27042ab8f07156a2712433c8f7157210c44b484bd11f61eac3cb852b05c226c42fb89bd0c6205344e085570e6616c44ac808700ea01cc49080770a9610cc4ca85d50ba6221c04c87950f32219c209861305461f1c2ca8bf91c2a1a0c2b649698f2e14ac17089b10bee26f431887330b622564490860d0c1e100c25d8413033a14e443384330f2a17542e98099110d1ed607f82e1136217dc4de86310e7a23dc55c87970e6616c43da860d0806150429c8a8b08651ed617089b10bee26f4318873d11f61eac555879681ff0b844d885f7137a18c439e88fb0f5623dc55c87970e6616c464780ff0c26183c2018a630a7103fe17085b10bee26f44d88631191e1a5c06b89a50d160f7421889690e7a23ec3d588f916f623dc55c87970a561ccc4ac808712422aac30684030976104c29c886b10d2152c3da899517f21f1c0f581e90012012405d819501fd2fe60a689c105c2155c3b9835b0bee26f40bd8171064e0e9a566c69715292aae0a689c105c2155c34b8a631e0e2a544e24a63829a270417085570d2e1dcc1ad85f7137a152c4ca8a95138a1ddc1938cb092d30b844d885f7137a18c439e88f7157223c459387970c161ccc2d88097012a01dc06f81790a76150420183cb0856114430686130a961b3c25e82a3132a25a47558c8e92d3079406b89a50bee26f417089b112b202540488087124206fc0ce823313320ca4531479785c226c42fb89bd0c62035c4d289a90e7a23c45938797155626823cbc0770c1610bc17080d71352017c7b780970122119417089b10bee26f4318873d11e22e040a689c10aae1e5c3b686970d5e10cc57347978f123262217c3cb085d1a2613883a481af17dc4de82e1136205344e085570e6a1ccc2d880970122017c06b83d3078a3bac3448523016e1e5c2e685d5136a221c31880a5019e2654190873f11e22e045c385e50bd21a5c0e7877313320d6c17782cd133a25a42358afb135216644e28397044b0c4c112830c92d30b844d88733029a) (q (ReplayFast.packedGroup 6 0x1eac0838cb3074e02dc4ce83810a462d9466841ef81c226c4075c5530cb22c8a070c0eb138a07bc3c580e08ab716cc62040e181d627140f78847136a16cc35e8c1d0cca26843338c111382156c0708c41134903860f780e11c46265235ec1ef01d6271422f89a9108e26d463f80e1132a1af44cc863518d62f7a35ec1ef01c226541988b828ab707bc1a78697100a156c35e480583de03ac3c589c483df03ac4e281ef0f122012566c5510a4520164e089bd06360dbc402802f13792ad612d868e900b26f407089950c5e18c431f8ab5136907be4de80eb138a07bc3178b3b183907be4de81ef100a2702555c4f90a8120162ad8ce28f4f0dbc7c88695920e1d7a0f7c1ef1379155e5938b810d2911960f9830a88672e045c38f8c83df07bc4da80eb138a1bac63041ef81d6271463f89b90b6a17642ab809701221cf44788b8103de26843b686970bca179c1e9843308da19a4688899883df03ac4e28c7f0e7a23c45c089b90b6a17642ab876d0d2e179462883d30f4e2692070c46503de27042ad8c3f01c1156e0758d2b138907be0708aad11ee07bc4da855b137a18c4656455b81d627142ec855708ca017402d87710ab60de41ad80eb138a119407088b7167e361c5dc8999039e035c17682f50596031c39c89a509e23342232c0e1155a23dc0f789b501d6271464a878b137903860f789b50b6603ac4e2846501c220143c589bd0c621cf44788b5111db2f4c4e04805938203ac4e28d2b1c4a3072070c0eb138a11944e080e1032a1b94402831906de29f448687ab1f8e0e9a402c0eb138a11944e08d2b0f1626f42ef873d11f61eac4788b51064e1a8c3528195010e24840e7836f1b72201244cc3a7075a0a5c1604805874e0eb43dc8297041720a416040e188ca27044dc843301c21a640f789b5069e23b2070c465138226e434c820b03de26d42d985d9012e024403b8805134222645558c1d0c5e03842f24aab88ca270434c81ef136a03ac4e2878b11db401c4de480588ca27044dc86990bb2082c0f789b50b6618cc2f283d30f4f2014555479b96a21842232c20b03de26d42d980eb138a176403a807300ee155c63f87890eda1a5c23289a10c6617941e98aab09e213cc5b789a888cb03ac4e287890bb2155c3b6869718fe26d423284330a9e26f43188ae688cb119407589c50f1217642ab876d0d2e26d42d98097012235ec2368cbd137a0f4c6bf85e488cb17642ab80eb138a31fc44c87890eda1a5c4da85b3012e024403b862f15ce179421980e187a60384232420b8bb22e642ab89a501d627145cc81ef136a16cc3cd89bd064e18c43a188f916f623dc55c8c7f137231ec04b80910f4e26844768ae70bca10cc1e983dd08da119433484031332184c47f81c3041631c45dd48ed81d62b344e247a7934a03ac4e28b9903de26d42d9879b137a2b34628479b81d6271463f88ed0f4e1a5c3cd8d7a973326940f789b50b6603ac4e289c117321e2c6958c1d0f3718bc332879b0bc9307607589c50bb2025c04a87270dca30725ccc9a503de26d407e80eb138a035c043892100ee26f464a88f111f22c9c5a888a90c2226e43728b990d2e1a94351868d1b721ee4442901708620f8c64c855f0a0e312426d8ef4973307bc667455b8f0e0c543a8832319fd07be0f789a10c9e156a58dc4fd09f6221a34acdb50a0d156e64f869503de268407589c501fa176437580d7012e024402f8625173210642ad83ff08d91a560f789a1193e26f434a89b919920c9c0fd89990c7e2c6c0e785b501d6271404b80950bce1a5c375864f0e45226627a83e915551a560f789a10bb2182c44c80fd00b61a5400c84f507d20354293469581d6271437a81ef1342035c03b805f16262a9c27984f70916221c34a81b31991327e075884713892aae2908ddb0a4d07be07589c501ae1bac0f78893133107be55580eb138a211c4de83270e8a23dc40a81ef0086396a630c0eb193d2aae07589c50c7a26f4423c78b155520162788b7f135116e62dc819d0bcd1af63b689c083df03ac4e286eb03de26f40f280d70c9a189a0f7ccdd134207bc02180eb138a0c9c31e81e50bb2182c44c81950e8a23c447c88fb170e2dec3d5810501be20141898381072e0e9c4ce835b06c21af2402c2d712ba26720f7c1e50bb20254048805d133207bc16c81e118c107be07589c5064e33744d0863d03ca182c0ca874511e223ec5c387ab1a3a0c4c6a182a103de20145888827108e05ec1c8835d18ca0eb43c982c09a8703ac4e28d1d032a03f4039805b1e8e0e9c4ce835b06a635ac0a380fb1a4b13e463b4d1d87020e5c7a3899c99bb035c07589c503ca300a664c0d701d62714601c6eb1805329636e8c698ef20a846854a6980320352482cd250ef103ae04b8095194a1b3c0758599135229a44828cb5136a16cc66e89c10cce1c8c6348697037e3322482c0eb0b3226a468e834f00b626644828b6501aa13c406b8f48920b16644d480eb0bb2025c048805f134a24144d085490cca3e7423583bf07fd24160758ca51aaa26d466e89c10da226e42d9859918c60d3c4d48d4314d21b3c06b807700be310434b8d6309f213ec4824d6381ae1ce26aac0eb0b32318c19189a914d2329436780d71eaa268402183e31aaa10f42018e189aab03ac2cc8c63032a21dc3f48d09818e041a63cc5531b75) (ReplayFast.packedGroup 6 0x156e319855a92b70c744ad49bd86423c6a4dcc66f1bb11ae634e86b892fb0b6c4be458980b6056c03645858b0a01a42c4447b804a11ea208c03908210ef635683bc80031dd400049b5806e397a4d8c2cd1f0126a618f8ca2934b13d46f949a1928a39b24cec317206d266618c8fee932b0c5c72549818d823d8a47fc63511fd25662dd8ca0924318d479c48ed8dde35c237bc08f0ded22fe01c8f7c910f17446f446a78baa1a9a433c6f50ce10ece1d98f868e1b0b5c7c44681855a3b8a2fac4c5193112ae2fa84aa868706e41a145ff835a1c321efc469098211b2070c05b0026004400a88aa81af301c04a4097815a312a04ac05b002200540098970812727bc0fd8a508123033c05a407780b622fa03ac013153d01ce7708a6080b7016c4d080e11362196c039831b063226f44ac899480e702444e080e11362345c44383df059602444e080d7012e025403a807300ee024c3948789138a16642c9886713510f7e1ef8091138203844d880d7012618041e9874111e22c9c5c385ff18921a022ffc0e1136206fc2ff89208ec71fa444b409181221a5c3b189a501ae03844d88603037e23b44ca895918b226f24acc05b134203844d8892d865e069a476c36f0632031c17a8b2b1fcd221e4d280930ec7016c4d080e11362035c5d74435970e2d6a1efc0e10ec626c202fc3810ef1016e02d88ed1225016e1ef89bd0126221c3c589c5012a025c07089b10cb21c8c367805b0862035c02f8d4f12590f7e1ef8093012e025439d89590c5e10d43c7872892b31cf447888ed96a20f7c47644358126025c04a862f0c6e308439143df8126016c1e980e1136235644de83df138a2a5457a8681086a313c4d243df81c226c43ba805b0862035c02f83df0cba000c496c99d0b3226a463983c309e20fe21efc0e1136235644de83df0e7a23c45c3809301ae01d403980770c0606fc6328593133a38542cc8d25135124865f082ec87bf03844d88d59137a024c06b862f0c86180c4cc81bf03ae0c6c3a088f1170e31944ce859907be26a2487c2dd0e71221e07089b1012e02546ab476381ae024c301453389e21ce21efcb1b18e50d3e34f85e0860f14cc3a7408780860c8c10e405b80b603844d880d70126180202dc0e11362016c32c89bc80bb0b5c1cb830a80b7024c07089b10cba016c4d4862f01ae3a8c2cc89c50e8623c45a88b870c0e06fc677891100ba27043c48a9917721e0202ecaed133a34c47c4405b81c226c432c865d137a266418f809301c226c432c86450cba18bc02d89a5137a26d43a188fb0f5623bc4788b27133203844d880d712b2021c02e89210c0e33bc0ee819b0356358c26d84f91aba26e477f8cf50a12141c2dd899501920f7c1ea87fd01e21e6417283130f760e0415f83a480b714ac34080e11362035c02e805b09e2181c290852703ba151c0f7c01701a9024e07089b10d2e1afc4e0809183de26940498091060e0c541a7831714fa0c644cc8907132a318c65a889111362fe42aa84dd199a26d44d080b7081a243a1a7c31b13790c1e183889112590c1e1a7899d198626f418381ef134a035c3b189a918aa2654443873913521d6c02e805b19620cbc2cc89c5072e0dfc0da830a910f33544d44763860e07bc4d280d70ec634d462947638a56330c63189bc869f330c4de830703de269406b83670ec6241c44888351a6a0b341b382ef01822bb40df8ea501c226c406b8959010e248428383d30c0a197c33089a1133231341ea8f02860f0d3c18389bd06363eda289c36717550c1e16d830703de269407089b101ae33bc4438995018e260430283d31d160c1c4cc8887132a07bc4d282cb0a263d6a4c0c0e119f9221e53e8907112220d40f783071332269407e80e113622564043892116260cbc16b8c63075e069c4ce84dd199a26841b38eff0192313418b8f02860f07bc02d80db060d144e1b3834e860f03844d88661059607bc4d2836f14fa241c41a8307062a0cc47f78994860f0b2c04a8093012208e411b81bf05e6031c4ca830702290d3e16b899c83df03844d88887137a0d3c0f78b6513522dfc29385130a4507be44389bd03de260407089b10cc22cea4c0c05b01aa006458980d700b6260406a488797762e0c0f780e113622e3c0eb8887019e30f46614b8f83de0cac0f780e113620254048865d04712e0e07089b100b600641f784f5170614ac34085211732149a5c1c0e113622e0c0f78b8f0cc632f42a88bbb932a29f46a48906971f2e0c4da8b8f13412e662a380d4970707bc5c181fb01c226c432580d717d12e0e4e28b8309e2343a5c1c1ef01c226c43258c77133a1e5c65a8ecd120e26f46a489949677154c583c3310ea91af616f873883df266435e81ef137a190c4d08d270aa2265462b8f3483df266435e8b3b136a18bc07089b1160e07bc76f4b0781ae2c1c1008b8316263b0a5c1c0e11362035c5c14b078a8a03844d88b0701ae01dc314842900362e0e1f78e56967703844d886390c7626f458389a08d7b1af467189bc908f0b5c5df46bd8d7a2cec4da8545108e343c4e24b3b8a8a26a407089b10cb22c1c4d0840d012e02542cc89c50f161c9c3678d290c1a201665c88ba8d7b03844d886bd0cb21d5235ec0e1136219640f7c1ef1af627144ca8195062a03844d88b0713422664021834f14fa0dbc483890d0fc6)))) (q (q (ReplayFast.packedGroup 6 0xe7c7c0c0ed06213df637590029eef12243464f63884a010237fc0f90dfd3d6e1cf8ff09eab0dbc1d34f39884e30ec1c983951de93cde54f862885c317141704f3585521c92793c011002a238a78dc0f709fa1502787c6ed0dde2f82143c7270e3e0a1c1644f07884a109c008804095ff08042e880130dfa2bfa77cc0150022004c00e4ef59b6a025430c87330a813b8e1018aa10a81026e04d80e69dc31bcc378800a9dbf17442e7803c96fb0ca4021874516fa040a57cc32900862be2769c4c108513b361648ce08dff1bf437f8be09d8713ec2a04eab872e1e12751c6e9058a1c8a74dc6d91fd13a4626e8fdf0e793a2e6c6877f0de22f8273ec1fb061d39c638e8715051d311e26f8c469cb339642b74e5f89e630d472cc56d027612040364e35865e0cb40264d518a8a35426dec3751b793816335854f1b530cb43aa4c378a9e19946bd4b7786b60d745cf89fe96c3075c3024ab392ba16cc5b041338c4e38d4314402d97fe23c45a884f1026628d4016851796c627e20fac257002504ce2788133145a36a43578a310b6a1b1c34b802d13f213dc27a801d09b60b340fa8b770a2e2d8472c41f593f20d7418d8a310b6a136c0fa8517037e30dc632451793f20d74166873709b61ccc0de823b04c237ac1578ab3146e0e1c28b8841066d36a62788133145a13cc515802d13f213dc27a801d0e6e136c3998da9129e0c6c1ae8593146e2a6413f8289037a2ddc0fac2cd1eda1cfc4f288f103ea38126d4c4f109e628ac54a85db8b2628da28bcb71106a0b3418d8c650bb62092099c4f1005a27e427b84f5003a145c0eb81d9129e1afc09945179b521afc39987730a2e181a6d4c4f1005a27e43998da902ce397a736c6ff0efd397e35f8a950c0628dc32e80009b5313c401689f90e662d6430386030a2e1974099ca95000500b601684f1026628da4e0c393002504ce27884f30b2628aa016c4f1138228b427b84f5003a13cc39b802d1b5239b4036839706a20d4c12a813300261bc43c24da9872e0d6c27889c1145a00b45ff88f7157223c45a884f709ea13cc39b87331b520ddc3b08a349b5300744a5806d1cbe076413f8a310c063a840de862f145e07942dd8da90c1d00b627884f709ea007427987370e6601a40358a9b035606b41cb8313005a0d62736c067049e0d441ab839b028d397e12d868f0d4e1bec2454e5b8ee639461bb837500d936ce3b8876d06ee2d626cbc7331b2d27067ae84f1138228d43c48e4b128630e61ba894e938330e45ff88f116a213c427b84f5003a1cdc72886f10de62704009875f073636ca728c7330c2228c46c4868e98732ffc4788b5109e213dc27a801d04b628c461c8611146930e62788c39146e13dc27a801d049e253c725c7891b3130e63ba8f5c96a716d4640869916a52dde2788c39145e18bc27b84f5003a1ccc0d581f513ca18fc3218a2d16ee282a61cc62f09e213dc27a801d0e6618dc31c86311416279451681d716ed1a263bc8b6d187109ce13b868884db09cc1364e25869a33f270cc6e70dd200426f9cdf313d218e45224df38c6218fc4f54dc5949618fc4f8405b80b637126ccc05b1b31002e02d800a96b3016c5ac46b780b61ada5aac05b16a92bce02d8af295bf016c56f4de980b63a6a550c05b15412a6e02d8a9a9527016c5494a9180b62a42543c05b150d004e02d80128023016c008401580b600524a7c05b129d252e02d894a9877016c61d494780b6251a47ac05b11e9250e02d89429277016c49d493780b624da499c05b1265013602d804c809f016c0274ad180b62b42036c05b00d924c602d89308d77016c35d492980b624a26f2c4dd1f921d026edc63103a22b9c13b82ec9bb3193c3768dbb883a18aa6dac05b00ea004400a8013008218aa6d6c5b30c6217926d0c6af0d21362e02d857b0aee01b2091c7bb02461f1a3f9c5b50fe5360614481e09aff0d646b8c15d028d35be1958e4e9adb0c647bb4d6b8b92172c4734d6380b600547874d5d81720bba6acc7950f720b3c4ca4d578d32156a6aac77f153e0c4a6a4cf3719161e5a6a1c05b0d761a3a695c05b09fe01b449b847f0ad934a602d80151e4d2bd602d830f0c522bd43134d27898e349627c8575155615b468ec15f17d1345e20584cf087d0976349868d05620972687c05b0026004400a888a99ff1a3434885d519fb0abc12e4cf580b61afc1f98b5499df016c1fa8f050c0218144c284ad051601b266ec4c5078e122a66ac6550c4d334607b8312999f075c6f54ccd80fe020c2148cc9803203ea65ec6ff0f092fa60c08be8996b16cc6284cb38c8a189a658c6490c4d32b60c1856e9947106c29c4ca183ca342a64fc0f500f132660c280b4845b016c116804c990b12fc77c4c7f84f60b2263bcd4f17b21e5a625c3e3189531c6101862698d70a241a84c63881a1b4454e4c618b6a331a626c6991539312e3198a9c9883127c2464c3d89ba30867d1875c983b27f40e789de980f15d42b6815f02892fe6033858c97d302b40a24be180b600440054bdf9a6e2752544c4e103922a225ddc37d0aea15b40af84a90b192ee60fb830a971f031c18c8c849707058c1bf4b7f865a0d640d9820496b71bc458dc05b0026005400888e8962711a423584a307fd2bd60c28ad0953f0ad403a49c59332273a03ac05b00e9270634c86e51461) (q (ReplayFast.packedGroup 6 0x45a849ca6721253bde3178ef6a10f0b5c5454eef8a023bba77bca67212215b427f88e90d0e239a439ca5f143227cc52a8a3713ba10344398b848ce72e4c39e88f111ee23bc5b88b51107e2fbc55c8b210ce633ec66c8ef714a533ee50989ed149e28c467d89d69def33644ff82cd06ce3bdc3cb4673940e296c5308a1914aa28dc16683670ebe16ec206860d0ce60cda7a4c49d07820fe208bd097210217c415981170742020c83f8c83210e1dcc2b9815d1e92051284cca03059a0ce2843d0810cb2045c84b83a105520adc04184a31a4533ee2068f3e9727297c52b8a151466294466c840d19f62562493cb93124d045e84085f10566045c2799086a12f020464190709d7f0b3475f50959452281c52d8a3714aa297c166831b1e3b16ec6f241598006281a08bd0810bfa17c4159839f210e1cdc27f8501007e00ec01e9091061e15c4837814500d205641fc8f1d08ba198c08b8332a10f1ce42b7856d01624242840d08109e6421c1598c350286424e2b6909199060f0403e4c639492295c52e8a151466294434c8c62a11f0efc214508d92121e5a845ca590da2294a251c45909461362843d08120a730d40c1906f09e615b424e83c120a54206840837d2042421a844c1df051d412e5268a5b0b6a412a843c2b32102421c1be866507fa13fc1e2857306961ce2843c37d07a618bc533856d09fe0ff447488e711c22284327873d157a26e2840c2b321020df4838837d210a25d42b850858ada420e27f850100f925d600a801112ea0ffa840c37d056641fc2b6506f814e41ba83fc4ff0a0201ea83aca4d145228645308a551bbe156a6eecddd14c141265da90410636412439f88f111de2e045c38b210ef2409482b906b940a3f664ae89f0856741ac7ec82b320f22702835cfd9056641e400982af00ee41ac2e585fd20e941e60c18c34a0d701fc15984f30036005c61a814520de01a4829d05f07f50ace7ec801b20d641e42e585fd0566004c0a085711906120482942b385ba0acc83ec255037941ee1cc839b002541e68358fd906fa15c40a089c0a0e732344f9506b9fb241ac32d9072a0ef0adc157868ea0eb0b640de507380360ffc1be907100d2005c0a28570976b2ed452f506b80360ff41fc85cb0bfa01a424e906b20e3060c2b8506b802e004c03b8145055e15cc39b81bca09f0e7c1ce80129fb33f64827906b08ba02042798017186a148c837c15b028941ae827906b09e63d02836c003140941ae0408fd9209e006c00b83fb00d2051461a505f88ba148a5d1c2cd1745413e00d904f20be11f4829402980521cf20b0c11b023a058406d50698b76183a833c9ff1e8e2752832ca230b762882831c4f90a7141864fc84dd13ed417e8278fd90102006c00b8571028a01a4829c65b07f1413e7ec801b06fa020c040904f07413f6616e8fd909e62b0c7ec801b20a619941fd849d20bb13cc2b65057a082415a82dca47145a29145079059881a256282bc5e91372073c4f650539fb230d41a0839709e6006c317856d08fa121c1fd864f20a541568128778a0a70f4c3b9838120a3410c5da904da02e23bc5b88b211f5e296466c8a52976b295c5248a5114ba33645da89b8a087297c530873d157a377281dd04120aa40943458f119e22295a812ca470da229127ecc01b1fb2199432c83fca02f0c6c3a2500f94be35845144fd9a01e413400d865b07f2127435386450bfa172c16e83810c5e409481d8571202e0d3436781bd03ca3f648288ab9208641127ecca5f1fb22982826c65b0de240ec80b500f80360df4827862f07a60ff432786690ada13e439986a720820e048128571201e0d343679053037e413482ac779122a22c45b885e90e7a2922829d04105ba0e040de81e52092414455c860f2089414648b8778a0934124530504f8de2403a826ca5f0d162932825ca5f13e629340e7868aa093297c4f98a4d1bbe26a2823c599145941162cc8a2ea087324430a8a13081a28c2820c709148e16ec522503d946e3124514503b8b96339281cc599146540de2e88738a06707cc0de502b8b6a1a2a813c5d1121d4096810847d1cb540862b883410ee5405e2fe85cb05ba006c1fc849d094615c4265834d085a18740de500f8ada13cc1ff83fd0946111c265500386ee01b27fbc45709460fe2782c02d1e093fc618a830e9fdf23ac4de8be49fd306140c083589fcf073c18b82189fbf18c457b8d0a9fb308040f98a5513e618e418f8d688bef13fc2fb4b8586422e127eac7330a75062e0c5817902093f4e0f48fd18daa183a793c0131e4d3f361f18b81164e31ec7c5cae915133bfc2878a890a0d2ce629380b716713d8e37386e917c13b0e392871f054a09ec32e82c8967b312428384df14550b5616a87fc90971bd43c240f589fa03d42a0439190960e4257fc5c50c96189a3bdc0e906651bfe2e2864919dd002e37f800b16791bfe00b8f1b0dfe0e741cf8f068dff3c6c16d87850c463342005c00b0f0a1bfc6c88f630a823b0c39b803f0625002e1ce839f0ef62bfc783800b00fa173c7c583090c59002e0058ef49f6b0d9c3cb812b06713ec616c80789f5b05040704ca38a86328a7d5c39d073e00527d0c525130a0352084c527021214827cdc657083229fa7c8c6571b753e3616c81f31eb53e2e00a84211d853e261cf80f3062536ee37e8dba9f0f) (ReplayFast.packedGroup 6 0xcf419c829d048d35666ac8a76a193045c85c4fc99f921cf2443c095110e25c2789cf130e7d431e052803ca18b1a341588692a18707dc15c50c183aa06f285fc13f00f13ec616d8fb0a1731e142b690b7898e320a5dacbb507a618bc85c873309e60ff41be864f0cd21a3437290b6a17b0d9c19e50bb862a0c420fac5d503ea1a3a85cd0b90cd242c2611c135027e308c036477b86260c2c3bd803ca17342745da8d050c9e0f4c31790b78006280c4fe89df183a27fc18d873f21532af47954d05876a19b43718cf298473ad403c4bb58c5e42745da84f318460ffc1fe8669216e34125dacbb5215237d285bcb5f0ee537765268a5b14c2377453986109beb15b46fa837ca16b280c5248a57142a27bc52e85b521671a646f34c31870e27f25dad0b10c9e2eec22c909d0f1e0f4c3179043176a30c46fa50b1876a0fec254856c9863362c39e8c3111e22d440d890af870e2812856c6d11a9d2ed65018387176942ae1c38a00a15315e461150a7802205126fac56d1bea0204641509d822e326a764c1cf205506c67cf87610c222b9208fca051e8e276a08bc11f1d9206c408b84a9210d425e2798c72a10f196484b4ffb87260b5c7fd4f3584a61a4a0d8c11f03623b261e2908699f7132c00a41b1822e12a40d88bbd8cba19a41fd48738b3228c2251c73905be0b7454244619d9228b20d8c117213a15e408f851f08c219141fa85f10362362c2bd8bbd07a618bc3c784a319ca26241c08395032e332c4398cfb04a61a4c24385991df133ee5c9873d11ee23bc5f78b2119f6372e66c90448947020c2514461822e12a41fd864f08b211840d8909d1b1615e428f857b177a047c1e9862f0f1e3cd46e5505185ba077a6e5c381072a0b5c0cb8ccb066641441298dcb1f8a0c3c852cbe11ec6121c34850a3a0c62b443be4dc38df6370a84ec11720c2308a7f8c34d0ae93bde0c28be08ce724dc1ba8ade83630e5c08fc1170ce62aec0d88117023e13cc8304bbd8a322ef208fc11f0ce606c42f8811720c2147c83b909d0741111e2cc89f8823f06c432c811e82570d840958bd2823f045c3398abb036217c422384f30af6147c28c8d8b20ee0e041cf81971b961ce481082db05ee358c687803b023e0d744578be4957713fc77b4447888e19cc0d885f120ee045c1e9862f184e198c85187370a02159c34686fb073e413c54f8be11df2358c7f88abb11d5428e83b83d3073e1ce481082d905b63be46948d6311d60c9455d44478ce606c42f89077022e13e439c8ef7088e14646c5853b030a02bc6e5803c9def00642448ef6888f309c5de844720c5128e2518f34a0f3289c26e8a348ce7045c339801909fe41e24baca2312ea28a2627ca27146a313c52e50a1944a280c52b8a3314a2137462485bb059a3b4284fc2cd137941c6483890116e22c8439e877914bd25d666c8a208ce725d408b9071036218bc32e86450cb215e41fa89890a32147c2bd84f307020f4c67490630ce641540cb8cca99d310ac04084c119d125d608b9071036213cc2f8839d12e941c60d8811720c3196c6134cc7800631164fb90611ac12aee55d8c4892eb41c48108738836306c408b8cc708b225d428f83e9188a427a6e5c251002617546e5509f8af213cc3328ce9213b3d14824c185030601e416d80b4825704ac19b4c45822e06c4663845909523b3c3728a6f07fe15e46e186e5159e19a46224f9f96c627f2622c39f073a2c6c0088d0f1ac634a41b083251889331e2548cc7080133a667483a09e6b0adc79a41b18362199484e434b800628044fe8a050d320d2a0d8cf9f213a06c408b862f07a615e432786690702412284ec11709523e7c663c4f3076a42741fd4c3198621c941638d0498631b3c3bc891511622dc439e8a4914ae29746188cc69a0b000c50089fd140a280c60e86991a09427600c8ef6a13714fc5f48574a12f19941fd508d8b6218b482041b19f3e13cc08b81b1003241e61e08ef683633e7c2799055022e362c2bc85190a3e15ec25483d307f611841ce90710cca06c2810c2d905b601f20d8c381032e4084665862f0c9e1bc42eb877d037606c438e828f06b641e4840ca491406295c52e8699211a2ab44dc50798e7a23c45a88761115e276a838d0551906004477b50558102060c6418574a0430e041cf81970e72332c16c82db11a2222c47488e706c222ba7cfc975022d3bde1598574860b0c1439c4ce985520adc691497586fa308c00c82b309fe15d21a5d0410eba241c48088b1164237742f290548567057c0c18144822f045c4ba82b319d213cc61a834b177d33a608b82b312ea408477b42b3a0e241e42798975022e0acc1e985f714ce397c2b6807b114201f412983b5210233a434785b10cca3e7c6b14ce991c601ec03e83810c5e1b3c3328ce91ac542061cb8974a0e325d408b837d1def15b42b88733069a1a4a4bacef720f2045c4ba85f1056641dc61a905f028a019c67e868f0dca0e8277bc11712ea17c415985f70cb63bda82fc50115020042829c18300f214042b74ef79e923bdc1fc50218cb63d224bac2b3022e414c4ba4f9f802a0044317868b0cd23e7a6fac4f30ada15bc1da906f20bd25d61be90711bea42141be8975002a15cc1ff87331def01ac12e4df5856e37d467f4117822e3bdc3b9837506ee01b424e90209def420432c82b31dee))) (q (q (ReplayFast.packedGroup 6 0x3b3e61a83550512362a709ceff080e26d2682c1c1059e079c3f84cc7890601f2630c48300292fe60358bf88be3196c31785f115352f662e485cb1787166400e4a9b963a2a6c3438a5e95372c74867831b0b322f622f8c65b09f217c42b685f515352ed61de85409537150429c80f10abd17c632e862f0be21b3652f85fd8d0e29822f8c78f0be20e048268a5114ba295c368907117a517c616b8dcf06a60d440af858d00d6129476182b104be06d480f445d8f32207a127c5f517860102125c4f90aea050c127824b008210841be440185120d521dec5c90b9600f21a2ca5112b2295a08bc34b0c9a045c64d834486fb13fc00a81410ae90d161a58345080215e4254837d077910061a5834506fa100454d8d0509523b3c27f83c10aea057c5f48aab07a618bc630904288031004279834b068a12a41be864f1dd631ca200c37d068a12a41a583bd8c9e10021bec64506970df41a585f106890df608b8c9b06960ef41be834509520ffc27f86cd0afe17f4767840108ba426c49b8f6f176a2a3413f9104976b100433483d30c5e331c850487194a227bc4388a488d9b0d2c1de834509520ffc27f8bba8bfb0d14254834b077a0ffc27f8f6f18e517c62549108877b0d14254834b2212045c64d834b068a1b342f88bb507d6384c2fe89371e6a0ef4546905184fe1dba79ac65d07a618bc66390d32129384e1a285f1176a0f04366857f09fe15d45f48e12989f1cf4622c6d102991b3684e85f1176a0f0427f8575068a0d2c1f583bf07a618bc6228a6f0d9e3cd462786cd201f297c8708a02988b15d41e98f35189e437c366c6cd18893cd60af8cfb97d215022f8c5fd06960d14254865b1e920fe427f83bf0aea057c0a0806d0be20dd456f871b0e1633ec73845f18696196c7a48345095217c41fc4bd99ad228ca2f8c34b068a12a427f857502be16321a5c117193617c41a284a90cb23b3c6a886650cce3bac2bc84f307a618bc79a8c7320a20d2c86b8bd89e6b17c432c8665076a0d142548ecf1aa2199c77590870af2362c5378f350d9e2f62631c5b317912f66836815917a62f6486645f1822e326c1a285190952318c2f88ecf20c533ee1258cfa8be3318c2f883ef19ca2a6a6eec041007a14fa631c3450af2403c6c583d30c5e415c1f490911bba2c743438c62a1230f141e08a6f1e6a1b3c867873d11e223bc5a88b2117a643345305057868a15e48078d8b09e612a408b83d30c5e2a6c5de910720823774848814321520b74127835106b643ec80b904711e22e0482b90fca12315d48818f9305be4242883cd8b04a6441c39a85d51f26050c854500f89e60fbc8078a9aa20f362c349856b220d442632c86650801441e16b8f92a20b30943b7510385ba093c1ac4345868a13fc1e0856ca1ff285c51389f11496256c4ed50ed98da3a744f64ec195723b02630d0390e7a01cc4788b8110e6318482350c994b2275c57290ab1ba1430e16290c2a0a3281c530836121913b260e789e29bd72c440f64d8d94462e3c4eb43fd8f1636321a2c34507fa15b424e90869b4b26644754d759aea1a4a387c2dd1b49116616e90ec868b0ff42b6849d177a43fc22c8a9b07fa3964129856f028215b42438ec9022e0f4c317834506a22f14828870e868b299c1a28289215217545488deb002542a647388a11156227c80b81cf215144065c08f2aa1ff2a6c22c83fd1cb2094c2f8868f0bfa43fc387c70f051d43fe22c8a9b07fa0d145df50f98326226287ac1f1057143265268a5b21d6298222cd0c9153643d416e90f907fa045c858856d21ee116485b824f06a20dd41428d22a1fb43c42f4422b83e60c2c11581bca1930ff486450fb94ae29748758a48a1f30ff454d85f1121e43d287bc56d0ade127409d806ca1eb0ff48498a9aa17700f401f90baa1e705041ac4d058c9e19446824ec987fa3b2454d8eef8b9a31ca764c3fd21e62a6c32783b50c5e194477790271d913da653b84e91ed13b261e98ec8a1e72a6c1fe900f8be231ca1fec4f3201e0ff432c900e9d93239c450889f1d922382878c1cf13e1403e27c84f309b60f4c317909d201e433c2cc8d61143543be0ca89d4a1db096c1ac4b1d94ba29845298a3514b2285c39e85bb163943ae4dc8a731901323652b8c8d13d941f665285e09e2f41f40094a9b95363c5c5da8665210e0ed4254905ca1d3080c18550e7a18e3782872c4f30ada30d464190e3810241ba830ca4512ba27aa7b2c1cf1eca257278bca9b176a0ff633283fc976b196454dcbb515363c5c2bc9060a1c32d8c5ec8d4e9d2f03b45f04a9b976a191484e8a9b176a3c5c3b9865b06b6438c5018a5714a2297c36890e1186a04841668e96a1c3297c3178f4921c2434a871d09d15362ed478b87730cb618bc87184f3186a05745f4865d0636439274bc3871d2e353a872c15900061cfc50089f513fe23dc36885bb157225645e484030a8227e2871c65b16be0fe2870c4f90ad92a6e5da8f170eda1dcc32d85fd0be21c2c612868f1e9209fc2798a9b02ba15ba78bd09d176a19740018a0313be3c5c50250dfa1a6297a58ec6d1163a2f2286ec38713e9436e2b890db0289435e86b90aaa1b714042b650d980ea2f8418850d78da2434286ac0ad0079434e50183871725403e704900ea1a30e1c4ff50cfa072297a704ce09145143366a78446a197) (ReplayFast.packedGroup 6 0x1de436e87c710d2413405f90fd84e623fa86fc3250b3e16743bb83890b7e3e543e388ff039a09c413b87b3043a246c023504d800e079c209861287cb0f9435185e49f2b167c05f4e7f89723f3a46ac79b11e114b625d852d0772104a207cb510c22289a051c14d208218bc826875b081e26dc4c18949148e293c4f689a9039e0c7c34b873f022e23c45c38f951446073c18f873f11e22e042f483dd1352126447b8ab9102a028c47d87ab170e39fc36d90df0716235286fc31f0f86233c35480531bb60b4403148d584e61aa446788d50f861efc0b8902986da0e9a73fc1cf063e1cfc4788b810bd20f7447b8ab9102a028c18f873f11ee2ae42df860d0c1e23bc59088f10ef212ec0bd88bf136a3bb4814440f829a4134820862f081e27ac52289a9039e0c7c34b869d0d361cfc08b88f1170e3e5451089eb063e39fc5224f958af23f5c3b980b71f2939fe73f90dea1f703241b682f49cff1b5c36c873f11e22e1c593859f1cfd437e39f88ef164223c45c38b270ef205ec1c4859d1cff25144bf89b3134202fc1678e2e881f41340a6866d0c5e103c279857915e615bc38a81170a423f5c2a88d8e881f405c47b8ab9192223bc5908cd90da2256440a88f1118e2e1c5c0831b208215842078b17054205ec25d80370d7239fc4cb89e30f8601c463d8c5f1016032401581ec9cff1ae415084bb1c8a0e1c4d481cf21bd103e80b88ef164233641c088f7157225642018c9103ca41042078c3120c60b5c185854b0665169e36d8e7e881f25044d789e9143e28b418f873d1bca23dc16885a70b522ae46488959081e26d2826c14d208218bc2b0904d202e23c447b8b81118e2ae43d289bf14a6292c52c90af13e2422c648895921e20cd41c486b9135212ec86fc8bf0bd21a6c40e885907620a6c23c8acaa1af150c83150a981ee105c020509b864a0c9c4e34af193fe1b4450045ef95e231920a6d09b0bde197435f814d02b14286208860ca13b353c4fb49179196245a84dc5ef0d7e053432d865d1a0a18bc84d8003125e259c4cd8a0313fe277c4fa8a010636405c36885bb11e223dc4778b87157216642cf859d12b216fc7e989f914ee100c20384f91e362ed43ca860705a206fc3fe809f05e1426e35f85c70c0e27043b68adf051224da848c0e90079421e2a084510a7540160af8574841f2e4c6c5820e8bdf17bc32e9005198d35ce4208915066e1de411d8d72a00b17bc32e862f200942161b382cd066d415e1b78f12a00b1a1c8364f6f800627fa709c1770e7d35ae42c838e9a0b17ec1a54cc78006280a5ecc12121312a6e063831d020517be0a685ef0d5a196c54d4b939b1630d254dc62f19ca2a6a339ccc7210905e62418574829b045c0a681790b8e181c33989c18b8e197438589110d1d19ce339876c849f0e544e04179829a18bc32e865b1c2616c439987350b92172c5c989f314b6295452f83250e8a23dc55c8fd311de238c5e8814314320c9452a898f12aa270c53385750afa24dc2bc848d04ca0dd47c98a290962187c1c0823b049e341451b8e09081a14c480281791d592e4e70987350e66053432d862f17b235ac0a18a67049e24dc5c983811f252f66709814d0cb618bc2e585c90e6a1ccc7b78bd914ce1dcc2b783bd007e0d041894bd98f6a1ccc2be8d3b176a2f627b7c07d0286299c2ba89370bea3e4c1c090171e36415a709c14d0cba045c30389111c26295452d85bb1ede07640d589370eda1dcc38d870b0e3a0ddc03684af08fa424415c4f6f8c5e053452f865d022e181c80b88f715720c6c4f98a5512220774144877315be187c2bc871b0e16238c51483d9210e3dbc848c39507263c9a843c3af12aa270c25884830996100c2108613146e166c4da4e139c26339481c4e138cba045c0a68607122218bc70981d9035624dc3b687730e361c2c38e837700da12bc23e82b907020d042b784f9202e415e477901f96423b3e8228cd910e50ae616e8359057205040094e138cba045c303891103ba0a24709861f85be187a709c117029a181c32d865d0c5e0774144877315be15e438d870b202e23c447b88ef164e2ae45908ecf11c2236c455887f109a227c4758959192233641c5859d1c253b3e80b88f71572077414489111d9e3dbc80f856b20870b5c1ab501f87260df27b7c1dd0512244468c4ecf8906132c2018421208a25644394bdb97b61de26b1c41707a111fe2b7856d027611fc03649238286299c7c983530aea362c0b385f1893e1632200c4f31b16149c4918520829b045c32e85f1029a171c36689251e4e05041ca84590c0e244420081dc829b17c432e8117029a171c36689251026181c0a08911151a358c0ee839508b1358e14481d906ae0b7c47348138022358a0a6c5f10b8e2494366865d022e18bc2e3873d0c0e244434786930d9e05341c08f6f1026050439b8358902712044888f6f028215bc76788130b193dbe488801303ba0a2468c49258dd22492635cc6b03b92c762fa85408a5f00545f0852e8d9b121c373868c8be318bc36685f10cb63dbc81c862f163a411427990430ada11bc439873d11e2231c2dd86d10cee1a8480f50438e7a23c45a88d8b0eba0994439901f8e7a23bc59088f7157223c45a889591922336434f85990542269c49c8db91f053dbe32d85f109e6093e67285c90b96093c79acf1b1769)) (q (ReplayFast.packedGroup 6 0xb1c035826509e6356464c814305be248c2ba84870f1e136439283951c313266018884d10fe23a42ce859f0e7a23c447b88ef16a2444c55c8b211b7241f25fec0a30cd218bc39e88f117022c9c5a88ca10c5e028c334873d11e22e045938b5111ee2ae45fe8c991ac6396264cc73d11ee2ae42d9911111e22e0458b88ef16422d445938d59198e096c12c8d631932163424085750286389447588db10fe23a485d859d0b3e32ac6528371039202fa6b1c4f917a601ca64cc165027615d4243902305be248c64c8010998f1cf447b8ab90b6644444788b81162e35646b18cc70b19358e09d8167208535662e984890d9a24941be4d2389b2348a663c4810d4e1a4434986e70dd2331c3998574998f050c0a08b1b10fe44825fecbf90bee299c5fe8ca19422288452983e30a0e1d847ee850e97fb094c81185d505ba3ad486086cf194124ae2ea81d505ba40ca438c045092e110207fc28f0c3e06fc0ea8cab11b5028e49580ff0d8e24dc3578715014605346cc88709257028c52e80ff0d2e27bc0a68d59149121c650189ef1492294452b86d11d0a353a07fc0a31256045c0a6866d01fe15e471c903881ff05340518a2514a203fc52b8a490b6627bc4dd8987129a19b431781cf062e433c27c908701be03c44ec80c7171e1f843f287df17022e1c55c8b2110e2340401583451fa633641ee82d11fe503fe051814d0cda24ac86784f9022e03fc663910906ea094c30f88e717fa1c3a495c0a3125627bc0a68a4914ba295c34c8d5994a22fce61f8d109257053433680a317e624aa633c2d709e62ff45468c670dce1ba44098d298282341e7c98b9298cf2a4447385d31eed2ff61ca83931026121c3738ff10d212fce27990cf0a86421c07c8f631f2924ae051814d12562942548c5d505ba2a42495ca2514ba29242d989ef0c5e1f642ce859f12552a3616f89229257073c4dd8987129a0dbc18b8faf125622c441a8e8705e924ae0e785b31f5e20d467c8d7d104a0bd40f483dd05a203246ac48ab83ca0c2a430c3950726204a3ecc6a3187e0f922eeca7306e1028e051910e85d3362c72f41c38e7e23c45a88bd3149503fe2e984891ac5028e0a6866d014603fc27981c30af21abc08b82098a423f5c2a88d8f0add070e0a6866d014603fc25784f3041241142a181c30d66362c5c985890a45070e0a6866d014603fc257820914a627ac19281c305d227fa0e1c14d0cda028c07f84af0412294c317873d11e22d441b888ef16422dc44a2897f1366070c1c48fe3222d12be358848109ae0fc42bb84ae8413028c07f862f04121acc6c58b930b122ff42d9834b1fad0826317892b0c5e2fcc317873d04122dc47d7906c889b022c04683aa841323dc40a814d0c5e391431788f7157207a42d9911111e22e0458b8b5116e2053433680ff03861ddc30684030412248488991168413435c03941c3814603fc3bc86cf038617dc6338e5f1d6a3ebc47441c3829a19b43c78d8b04a61a3c39a81c306b60a143b0872500e6113486b41c39b16094c0e18690839b004469441c38ad60d5a0a9c1531b7a400a0a9c35306a204ec88a40ff829a028c33684310c5e443c0a9820913d62884822873d064a13e447b88ef11f6205459087ab092a27fc2cf894512fe26cc33781c31a9e03fc34481cd1d951256357910904a60dd4546861f1156175416e86cd0bba3eb41ab41c38702218486840ff8b3e1a243bc82bd1d960a8c7e18d1f0386086c02387af0f623a0407f87b8841308242cc89e509f2125400089de892b1abc884825306ea2a3430f889f0baa0b7436685dd06ae050469442098c5e0c9439f862f0fb2166450d84f913461d6c3378431132e43f424a8208932f0e041c389f710c30b5c6de9108892b44741f3c8f9115223c45c081950ece16bc24a8dac8413167c47b8ab903d216cc888859d14ee217443088f117022c5c47d87ab0d521ee46d68ae703260f9c1d8860d0c261ddc10483aa8fb323e4454911b0c5e10c43ec88f1170223fc2d988f71572444458b88fb0f56205459390df04e51f6631784311a0d054e887814d0cda10c43178997136625fc4a289eb1442294c39e88f111ee23bc47c8b2716a2205459088a9208a1d742ce859f0ec21a8c35281532206448c19487d913a9448e7658779052e0a8410b51038386178c2878d6102aa31f20a9c97f13661f0c0a989a0932f443c3179103125724ac4b1899713e21cf4890c8f111ee23bc5a8911315722c8488fc75d194a1a9488b51038c5e1cf4887814d220619b288ec9cd0b321f6450d41539106054c88cc4d30b5d3e5627c90630a76106c20b80f703ea3772683c8f7157207a42d9911111e22e0458b8b270b3216742cf8f951a0e1f1a881c62f11ee2ae42d9911111e22e0458b88fb0f5623bc5908815164e10c488c89bf2206289a88cc8f91152446488dc08f011616ba88cc8f117022484889862f11ee2ae40f485b322222c5c5a891178b3a167c53b8db90f7107a60f486dd1a1543f647d87ab11e22e0487e511584a601b2889cb511fc5444601c80370c25391618f8e44a21f05340519105208e13e4885910d800627f2885c6af2212094c1ba8a8d0c3e22842ea82dd0e1e1b3449283570306004a884c9371cb1441e24084aea20b1e945254d0790d241321a5c62f07a6341c1a55103864a167c2ce859921be) (ReplayFast.packedGroup 6 0x20bc1608495108222c444885e91f76141a24ac345140609943348a1506e628941f18987129a19bc3178561059a0d741e88337109e091c002846586ba3afc1d4819302590f465c088071f7617a21a2c2c70d5e35641ba855681ff053407a80a30c5e03fc823873d11e220fc52283d109f2442c4fe8c3106890f4627c910b13fa1cf447d87ab11de2c841e8843998621de21e8c93704ca167c2ce897b135e081c3bb86dd00e220bc160838d86ba0c6c1d240ff81fe0dce357811709e615e461a856d0ee617dc3b68fd709021c2c2c48c2306ea41ba07fc62f0cd21abc08b8373208a16cc317873d11e21abc33483d101fe1ccc26d876d0ee6201c3858c250d1e120413f806d06ee166416689f884af166450540ff8e7a16cc4778b2111ee2ae45f780ff04ae1de43068d0b0112265c150838d117d0f4635781170cd218bc49b83d10e66159c61290510d250f462cc83d086e713e41b98579186a14847eb838f8a8e363a1b9c439142228841f183730e5635821b9c59f0b3a0f8c27c849513fe25144bf89b30e7a23bc59088f1107e2c9c65584650ef20dcc1c7446592fe26cc33787770d120a7c6b0850f0e5e0bac19b443989f216cc39e88f7157244444788b81162e23bc5908bef0a56095c1e8846501ff1cf412b85b301fe23dc55c911111e22fbc41f8777097a1b742cf843907c63d841c68a76887315bc0908ebf13ed0f4639e82570b6603fc47b8ab9222223c45c08b1711de2c845f7857f07a210e4232c7790c1a342c0bd82a10976265c1f18cab1ec235840ce8fea887324dc39e88f911521abc33786cf097a1b7475a859f223624dc13285b30e7a23dc55c911111e22e045f788ef0eb615843de87a114ee235c1c689f711d6026416687fd09de0f5c20385e508721344354438d8b661cf447b8ab9222223c45c08b1707c632ac1b9cfbb1ac1095e2d980ff11ee2ae488888f1107e23bc337899f141227d42ce859f04ae0b343fe83450eee0e3430687a110d614b21a2c56f02423afa12bc9f511de2c8449b825721ba1de212bc2650b3e16744cf85b311ee2ae488888f117022c5c477875b0dba1e8453b886b11ae0b343fe852d1dda2e940ce85b90bd2126435440ff8d5e35648848375058e094c43880ff0c3e23aa047c2d908c902260478089134e103421f41918392432a0bbc2e70a1503d60a680a30cd218bc2b08177130e26ec5288a49142a29742d980f514ae1a643688191140642043cb83e107ae241c484890119f2232c59083450cee1de425d8d6b08f1064652b822f14a21b442d98a151376261c4a683350f3622ec489834519221de425d82a102f601c43e18823032108be2ee86b883231a6414d8b530cf20dcc4648c5f1162322207ac17714ba028c63484f318ce280c16680f51b162e4c2fb856d02421204243806d026a04e440988e70dd20b1412b90f503ea0e0434b8fb481eb280c279814d149229442d980a30cd2285431780670d660b1c08b8bd3120e22c467c8c8907a2241c41a890b0b3e16748678265059a0d9c2798a511376261c4a68cdb1d5226b46db80c30322013c18a82f30f9206fc090822f0aea2d740fb81f300ea17d407a88e698cf0ba43598c6699b7317c71587c30dba41c2634c177144a29740518669142a05345248a511376261c4a6862f0fb30f8c2d9859d0b3e1f642ad8c690d4a241c45888911f1531a62d983711b72317c3e186dd193222ec4898c6899330f8c5c08b271f1531f62878507019231f22abc2530c3e21c44734177829a028c33482070c5e15840bb90410aae26bc4bd8a45204a283c64c8a468aaf05dc0a69041014619a4103862f0ac2155c4c589bf14a6296450b908b19331cf4491c8f111ee23bc4638ab9164232444ac8cd9054212ec45f840702f61f1c42c8b111066068c0f6455782ee155c64948d389e614822abc62f11de2c8447b8ab911e22d443cd89b7130625245279113223d08ae03e848c82ef053431781770d2e08ac6718a4a845705dc4a386b30d2e053405186690c5e08ac2798d8b172615b40ad83b51fad08ae39e88f117022d443ae8c9882ef05dc491814d0c5e1cf44788b511f3e292a0bbc22b022e19bc0518669040e18bc469817714a6285c51385b319561cf44788b81193209d42ab48d389e6362c5c9856d090216247eb41778c5e1cf4491862f02ee234a0fac5d50d9a07d400948d3925e259c4cd912113fd07d637481f484570534317822b0d0e292a115c067022e248c05186690c5e234c27987a514a601cc2d9873d11ee23bc55c8b2107a208ac47480f705b615046748224845717541288eb50d9a1b3c374877916360e047d8822a87a3174c24483d119b62a1a469c0671246028c3348bf911a601cc27c856f0ada348e5f48b1c91a718bc39e88f116a22fe42fb80a3058e01ac33488d30a0215bc2b6813f090e386469148d39a623284438c1d504a20a3a2abc9511316294c50b8a270b660f8c655873d1ac2072447888f709c613843cc8e81164e155c5f788d30f5e143c35480c710e1362602284409ac7174c2448280998f2d8c4ff4cb596c627d2650cb631115248e0a680a30cd218bc49186970d660ba439e88f117022d446c48a4b1933294c50b8cb5144d248e0a6892322092ff624086a6925712040b2806c9247028c334862f17fa248c3438a5292470ba4129892b05d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ce6e7899f0a020b7c4cb8738933f1e8c47449978e66050c65d861e92530e7c64d48b98baa1a3c34681b91171248e05a8185073a429242bc01510ad22162fb8c9b0f92414c82f4871811221961cb8c9a90af00443e445178a2e28d23e4cca111d11ec61cd907b002a0044475470f996a285a042c085151d11ee060847a8d7b215c66c46898e5e38ba2f8c5b30be117f635d857f12521dc22f8cae708f617922eec3211391159e2be8e510edd155e0a1807c89df13cc5664495870e0d741668d7288ff0a04174440184b606f21a5c9c916c6276a1a2cb8115d2074464c42d5813e032a157cc5f029b3a0416a8a8e811302240a68a4d14aa16cc23f82af080213bc503835b14be18bc18d82cd0e7e3c4c47880b717022e1c1a58ddb1fae0d12200c2af08fe02240a68a55092a11fc157837706ea34ac044893714ce238c72886c5022e05342798c35080215b4579834706820504336847d0e161c7487a8f26892b3944362837706ea34ac49b8a6711c62ff452f831b09290abe23f82af206a02240a68a4d14aa16cc277ca5f0af224dc132834487a3317c3dc87c3110a063488c43458c5e28a439e88f717de23c45c38b27140e263c4aa89c3063605641ae82cd1dfe25746328ea50cd226f423d81c914320f441a28c7c855f11fc0448a5f14aa053415784ef063612544a187150ee512565148a5f14b618bc39f88f11702293463d86b911ee2ae440a8b87164e16cc4c7895513863f3477f849489df022452d814d149a29542d98a5f131e25544e1862f0af224dc51482650e7a23c447b8b81170e205455c8c7b06360f647e68495943219a44f9904b039e0f7424a90fb0b66317c0318865151e166c82644958da63ffa157c6af092a24dc157870b0edd12ee0f28fde88ff022423f449594ce17dc471825b05ba1c3c1ab81830276251c0fa447f94be18bc2fe44398aea05942f8437385ba0d5a157c2531ab23ad430f88e284970a9439241f1814622ea07fc2af06a503d616687fc81ab31bc47840a397022e1c7468806811733ac35e408981ea022c2bc84f301fe02240518669029a18bc61a856d15e60ed42fa87151fae056c06a8cfb21a503562bc8c351fae029c3b984f30a4215b40a083751ca20d046c7847f08fa042408888e7102607c4188408b8c5e0534051866901fe022450a8a49144a0f8c52b8a511376261c4a690410116092c48a8913116231ec06a8c6c849742b4501408b8c5e0534051866901ea03fc0448a25142a022c52483e314ae29444dd8987129a433c27c856d0bea0dcc81d81d104950dce1c082d71ade157c831408b944a295c50a8a4914a226ec4c3894d126e09941259039070e022c501424ba082336448a891311621252045c57d1ca224dc1c084f905ae35bc7c983510abe15ac1258538811303fc07a80a30cd2053431784390112022c5238a450e7a23bc59082eb98623362045c62f066a1cf45238a0f204a29144d790410ac223c447b88ef118e2ae45908c9112b2416c66c82a10976101c45f84f9103a21642b6883308de0a6c1358676811318bc0a680a30cd203d407f84390112022c17584f3186a37d42b68fd70bea056c5f4854120890bae5278a11128a25fc4d9904105d5022e07f80890c5e0534051866901ea10e482082070ac213bc1b986d10aae13cc61a8df515e63f5c649871502b641bc47b88fb0ee62fa46568ab90f560d6c8888c9103ca248c188808b011a0c541d645578ac21cf436888f717de2ae4888855686e713bc07f80890c5e0534051866901ea10e41b984f3186a37d42b68fd70bea056c5f48aab10e50dce8208207144632ac39e88f11702314413a856106e513be051866901fe284c04490dd188a324a044c62f029a028c33480f501fe10e48208089149e2844533862f09de13cc61a856d02760ed4822852117323f5a277c94512fe26cc175ca210e7a23c45c08c7b18a2035634e8c98811303d4317814d014619a407f843914ce4104103856105d613cc61a856d02760ed42908fd701aa1cf42a388f711de095c80f8bef15721ddc044911118c6248c51842eb8cd2081c317856105d61cf447b8bef1572444427786d10aaf248c4d183e31ec113be4788b81144632ac628827506e50bae4b5873d11ee23bc55c8b2105d510e682082070ac224dc2bc82650e7a23bc590855709de409421c44ef91e2081c2b084ee8aaf1cf44778b2111ee2ae447888c720820cd42ab89af148a40945078a470ef241a4306859d0542101c45f881d10b20a6c419455791e213be1b98b81136625fc4a28a11149e288424acc7b19310dce47b8ab911de2c8488882eb06e6288c4d1849486e723dc55c911111e22e0458b8bef07c63d846b0872f06e51256368892286e72c9c1f1850f1932031c1e8834589a21ec46c442eb933e284c5048cd912b232442cc859d0b3e0a843d0886b082614b41ee8d60833b04841c38ebe81ff03fc81c814d01fe292452880f50d5e028c33484f9033a17dc2b7856d090217d470d870b184607d447380ad0a8106763348a1506e628941f18987129a18bc2b089370b3e0d145018495070e16cc3bc8915122622c44488cf9107e17a428785071a16027c39784e1033a1e7417580c90fde3b5224ac93706e628943348a150b3e167413285b307c626ec4c3894d040e18bc3bb86dd0f7a01c453b87ef1046) (q (ReplayFast.packedGroup 6 0x341404180810f0613cc64d88e70af6362c2f98739204235dc0bc45f38b9617cc131837b1ce11e0e2e386e50d5a1d1430389c10f05070643881c0951b0e6c03c87a58a022a32366c5c70d99070605f865b1a0a02240e086bf0f122b3454a8a99158224dc2be857f050a0a2426c86070e4a1ccc2e486f3193624a42468daa8383022464d8089017e07043178d050f92196c39e88f715721d141cf839d0f49248624f85748f4b2afc3be8ef90022038400980150d9e238468d88da8e8b1b94356847e838302fc32e8d05011218bc38a870b0e8a1cf447888f711f62e1c55c87ab08fe1e944a8898b137e294c5028a59144e27c42dd8fd3073e0e7458d84b1064a319474a8eb31d4a070475647458e16022438a8381017e196c32e8d050c5e13cc23f88e70af615dc3d28951131626fc5298a0514b227c450b85bb064a1d1447888f711f62ae43d58fd3073e0e7449484b11e8e276c4d68a35081a267c30948e7986a3f5c0c1906e88ff171c83b868f0bfe181a1f2c9370d8e36c205fc08910ca02fa106c487041a40145404123890e11fa05fc089193602fc04481230f12091a106c9470d99048e05f8a511492022409185b919361c2c38a862f14ba28942d98a0306c21d8448388b107ca24343d5890b11522dc467c89bb130e25341c082af142a19a44f78921073e0e7440984b111ce32347e987f307a2064c10648e783ea121c8418cff17f215b2157c5b30ec2241c45883e5120220f444883e315d2156c283850f0d4a1cbc2708339066e053c0cf82ae8b73091c64d424d8de61dfa123c39f073a2afc40941238112326c123862f017e29745248a0306c2320448388b1120220f467c883516a243ac528824d024611464ae89ee824728cc1c0862f14ba1a6450183610cd228542068d1b07c22e9436a86d30b72048c5ec8c348247280c52e83611b1609941038381140626ec4c3894d03da2c440919098849b0e046228a02848f02fc0448a571366022464d80bf14ba295c38a808914922ff463388bb022e1c6c3728a51049a362c55d8eb511ce091c3368451073e0e744094247946616cc3178669142a10346318ba50546091a22ec55d0a4909362fb91070499091e50182cd0702295c4c3894d1b162aec5e9812b04ca3ad4473890703460264412824709ce1172633c0890dca02fc5018785070231164278f47135a27625feca0300de2972126c24d18692e6616b83971d16355247fc013002a228246cce4b126e1b1c1ba8a988f932ff43e440bf8112219405f43458d3a23fa0d2c95d13c502fe0448345017e2b0446c8bfd034a334c49b82650cd237a4317873d20821df464d86cf0de60e045cc831b0e7a23ec3d588f7157223c4593892f12ce27fc4cd8a0113f2343c4fb89df1f7e05ac5808fd30b7e3ab25fec4f90efa421c55f8c9b0de63bda5f4c6cf0de603840098011002a3be446d8c63114123660448345017e37a4317873d11e206948208cd3126e099446c8b9999a623bc55f877d19361bcc5cc84db01e92e662bf857d162f0e7c494d0a7002a32da46cc9fd125e259c4cd8a0113ea3f344fb47c989f21df455f8c9b0de61f2429747f7957e2c5a05fc1a5068a4104044862f11b21cf447888f711de2c9c5a88ab9036225444c589bf14a6292c5028a59144e24a428b87f709ba19a43fe8b0113e20b4c7e98279064a2afc05f816b1a5a2c6a494c4f90efa326c55f86f30f922c6a46cc62f1252292c502873d11e22e1c46c86691fb12c5e3be8c9b15cf1bcc1cf8b1a91b3069482089290c5e02241a288d9146a1cf447888fb0f5623dc55c8a59140a294c4df898b12a2285c2068bc90c261b4c36a899f970e0b3418d835d1d66201c80e8f6892530694317873d124723c45a881b091b313cc3be8abf19361bcc3e490a30a8614ba3e4c18503061f242ba47f7944e13745258aaf142d10b605280fa868b02243c48715022e1c740d290410c5e324c4788b8116a22e1c21687f7036225444c589bf1496281452c8a2712ba31ec1a289f10cd2285a442ca05101b0d7418d82cd16711fde61a8fd720de060c64d47c9a10e2c72216c83f170e2d445c0837b0c5e06c44a8898b137e292c5028a5906ba257463282cd0d7227c40df86690e1e3f345138d8b051e08ec19b8381193506960d280890dca1c543be41df89e615bc8378526834b02244d988710e362214279811701121b940d285f70ade441c12641a58c5e21c40ef80890cda081c3c4871b110a045c3728d8b1d6a1f24494873d11f61eac47b8ab911e22d4447784f30a0619bc3ba856110ae12c46e184870d9a100c1e580410aea16c4216809920de3f6c29581730702419c306861305461b8446f88d9101a07b400381a50fee1ff23e4c089095f0e7469e41df910a12bc43884f3022e022437281df0bee15bc126cc2320de3f5a0efc089193622146c580890f1221c41bd86690dca3ad40ef8e71049a18bc80b88f116a21c6c55d87c908a20e7c008445189e6045c6e1848708a215d4053852491730e5c69e4885811226cc0448c9b011222141cf81f4910b0224317899f0f1222e439e88f116a20e7444248b98e7a23c45a886e517f222e455d87c919fe33f428084810ad61a3c036873502ca248a4cfc089133e2b363c489b2933f267c04449b38dca1df24cfc62f0e7a23c464d839b03ea35644d98a67133d) (ReplayFast.packedGroup 6 0x334c5e98907121a22443d590c90da2438469b89c899a729846b98a06990f1fdc157815b0eaa15346eb8a2713ee28844e68361032a0c6454a8a2904ba0e1c35e8a22952b056c81749c5894218023ebc4e9190d097612e85c70d5a18043018f490fad1fde3fb80730fee2086567878b0de216e23fbc7f71442331c4808cd3145e13744ff82af02b61e2c3a880f5062a16c46e147f7938a2a64157815b1aaa2f4c4808b21104216c42e387f71c1203d2410cbd312022c8454a8a37059a0e1c87087f702561b3c3568820952b2f4c4808b21120e224426e8c4907a6180435687f7152a296a12ec5c70d5a18043018f4903b6075c12e49c5938a056c6bd878b1c8138962dd8fa29c333d246d2d0c50bfe1a4a4e2cda515323694157815b000627142aa8b06938b355470c89c50b8e1ab4395860107a635e270cc9c50b7637d64398a5a9b9316645144dc3801a35e40df8ee89af335e45e941a78662069a6d2c15b159e35ec3c586f30de215543c08da51b570e7c6874da58f161e0456786f10de6413c7d5839f17ca00441668da4803f0c7400f4d7799f23dd45d281bf1f6535ae4ff8a211ad62752157c2af0f162afc56785b9055e1e2c3c08abf159e1bcc0ad87510d9e2f548208d770361362627c85490a5e060c0c28b1d0ae936161cf8ef89aef0e0448388911aee0cbc1cf8d3717c935de480883d1212232c4fb8d771d7e03d4237812109b615d26bbca1f15ae288a6acca05144e2984857906d17160cc44ed42af855e056c5298cc7120e22446698a211ede2f7c3e6c54d160d0abe157815b0f9a35643aa47cd855e15342a487cd1a4d0abe157815b0eaa0cb465b42af855e35dc54c4d838b32281a6bbcd551a4e16cc4e24d7393ba35ae1668998938b0b344e28072855f2a642aa82cd055d35666ac8d6b140a2f4c48388911a6e3b744e44d6b865a000a6acc9f70d760cc46b547cd8f9a27dc50289c919f72f4c3eccba91a6d1f366b58cfb059a2f4c48388910f9a26644af89cb132618cc3ec89dc938b2f4c483882509ba2712157cd551ab235540398387055d35ae5138a29139a2f4c6458f4a9ab329347048a191a3b16cc1f18d1c855f095c82385b307c618cc68e836109ba24e44d38973055d35565148d318b32286a669d04514a92a662238a06913f12b425287288d77000c4fb42eb8c7627a20adc08905d61c0c2798de90af21d1c2918c350a42056c08b86bb21c91c0e04486590e06199c04447099a2633da381c2eb01121c2448187870f020adc3328acd0e062b046698a990afa15fc1ad889e99ef00642808c670ae9227e820839f1f56413c4948be11a1e004447587371bc20b3445088db113e0c5467b4709811219643844d2d81ee3782695ca1913e6256c4ee4d2793fa293450f89d3154b0e1c5c547098112199c04482eb154a27fc5108a55148a27ac1668665142241841ae8317106a33dc2d887090d5e1252552c089196e19940448edd0c5e2a948864d1d9da2141a552c5b3000627dc4ef89f5183a27241f1895b0e5e2a9265bccb702b134162fb84f90ada1ce42fa85d50a823c6c01e4cfd940a289c67dca6119d3276c671d0af1715336e03c807d00f624a247fc3e31431201600888fe85d70bac0448bd50cce05644028089140a0bac5ea8667000530fe0d5803e900b201404482eb17aa199c61f8cb78006111a61fc0890cb20bac5ea86670cca18bc572854d000624bc4cd896713ea307481f89c8979b3dd44834ae589f232dc29d480581121964333904713d227f40448f9f121a1eac6c28edd13a50bae04486670cb2199482082eb13fe27ac5228a4f142242cc52947f790e61b4486642eb8fee0224333906d0fee022433381590112199c3fb8ae50c5e022432c86670fee0bac88688050d321b4463b8446900b3544201880515cb000c50048058d3220144ac42eb81121964332862f05d629145278a211422294c34c83e30c2229cc63642eb81121fdc333906d011219643fb866520ea336c820862f0362241c48088b119f22c845e6911105d62b9450990dd19b12b9661f8a01136e2b9485582ae85d70bac5234c3f87c626e634c8c3f1371336e51389f71446287c5148c4d0d3231da65dc2cb100d32de29c85f5192532d651b86d1146132b68128a4c989b288c3688a288fef02243c58781157e1df43798703022e1fdc27988e70aee15ec58b4ad393fe29145278a530d322b5c56987968fef02243c5877d0de61b3c55f87c90f021964332862f0fee0e7c8278fab01c23be400888db11422384475840d07c63132364c6c90afa1db264ccac11025324e2b68d1d0ae93236064847a98df3abc5194c6993ee2e3c4e44c67898e1232622c28906f12ff61ce878489070e7c3c241458102006424181450ae92f666328d0e95cf03e45f04aa98df6372254ac5bb01e927062648d268f0702b46c18575093e15ba140c487050116e65738780838305fc0c2811c82f3120455440bf80d212b486d4089811221940e08089017e2b043c140bf838202242dc81c101121e0c0e080bf0e2a1b3452b84b102f2022452e8a03144a19744f789bb130e253464d838116c624343d58901107a241c41a8891210a0b3477f83171c5e3acc805824104863b920bcc08902f221c63c48de882f3070404481790f0717cc64d839f102517ce1ce8c9a82f3022455f8089017e))) (q (ReplayFast.packedGroup 6 0x3226244837c8f630e643d84a898e76082c54483e58f1a0f946cc4b7f85ae0c345bf8312951337740398e2b1c4a24e44d38973145e28b45e985b3120e22c44488d37139e0cbc70c8a0b07c618cc2ad8c890bd21a945444e259bba16647124e2b9bba34c47124a8b8ba62a2a712ca4d14522f4c4838891207a34dc1f189dd143238861978e198aaa3d7a6eec73b04161e2c55f878b07fa1e041cd8ddd1635382e244825b00f137763c583fd0f022f5483d839b208200446c480151df2018445088e109ba1a6461043bb8b8e0eea6e1cc4313b936ae62189d29b2b17fc347472797a62962253c727094e1c82126c39d0499362600880151b1109363c5824c91b7004400a801311b5362600988ea9a1b19ac6864d798b8e1ab483b4d738f1a361a6b5c35d059a310c4ae89c69abb1e2c6c34d2d850a1c92362c78d0cb21b143a74cf58f1a2e5e6c3800292eb19942aa8d7a8e073bfc2f84385870a3afa105c22d14a225d42dd8a570b66280c381820b19ea1d6c5cb4d2b819214224bac22d1466289426e8a03089a08b44ba8a5c99eb29744818a4892eb08b44ba90ce8b4f18d42d34ccf802e333a57cc64315f1318e3198c6299d30b6c7c44cd185b63342031c63500c5267e01b899e923b0c6448e47c5897a1f12619c6d71c5902360468c3299a717b46ca412b859a04aa667c2db1a592df63218b7c99832f8477a41e98c6a07a265bc51f21c932c616e8f16994716ec7e94513859a144a637c7331e692ed63998bb4961b0b3485e4abb957617da550c5d119812a4e2788ca2937b171465849818b96333a048c4f70121234e1018aa0913b175454945058af2234a248c4911cfd12562488fce88f717144c0428d8782227202dc28d00b511361668af286d31ad47734085818213747038ddb039211ec02c8c5f11020212105c20b06d22b3454c822d04160da456686af02b6433c6aa866f0eb61584166835d06361d0447888ef11f62dc45c08b27170e20fc59087ab18ca2c341778ea5037e030424a8ee7089a141452a444d86363a941ae82cd070e353c6f28b6d089a25cc3e24505931e270c7048cb7149912562d8849514aa16cc3018a4c86d3082c1b489f90b32281c3c48ac10efa2b143798daa86d3082c1b489bd059a0d7418d874111e223bc5c38b2118ca0bbc28283871d9d14160df822d0e8223c45c38b0d164e2e04166815b19a628bc4d38973146228dc2dd8789100e2b0426d850519d228b435f82af0c1217242e5877d158a31bc00e4ce98c62376c0e48c7b18f9334e1668de5212a16c48208789055d26f61168a511466295c26e82cd0b76201c4898975215a297a4bac22d048f1e241238ac486d3082c116815b144a28848328bff059a23c4477880716420da4514838712e90da650d8bff11e22e1c63281bf09b60b341ae831b05de25bc49a878915820da407e89bd143e1afc67a86090b92172c3be8ac511d631be3799055002126f62748bff11e22e1c63288fb0f562e041ae82cd06363db46ed81c90fae1f3c41390f901950da64e688af07022b12105c22d137a2e5c11689bd041603f41b44b97845a2e5c60446cd8d5a1b325cbc66f02b60b341ae8c6f06361d0478a88f114a625444c589bf146a2e045938b8709ba31941778e2f037e030465b8b97149532de3188e071bb639ec2f84c6f859a056c5288a3314ba13745e98d79120e0f4c63785b10b660eec5244c09944a2d5662c8a26937b280c62c8a0486d326f41b44af39f462f4a4dec2cd137a0c6c78a8a53146a3c7452c49bd859a29445198a5d14ae13747128bd286d328945138a21126a268c50d8a2306362ffc7db8361059a23c434f86a116a22e1c472836905de13a4710420b841626f4579420b944a289c49a89a312de286c4e68a2320ca0c6c62d8fb706c222bc0ca82cd11e223ec34f86a107062d445c388070f560da46ae84e7075a1ee4781820a937b0b344de4af393b231644ed49bd93320d744de8a5c952b43745c589ca9207171c35a86011c32180a3fbc3871a9e382c75f4783a082201a384c5490a7642a429c425d9a562932116c78304ba056c3c6822d1c36119c3b58d87196d08b612e878d02b61d3c362822d09f21dac2338af28d8b1e3456f86bf055e1db42e4893705120a144598ff70e5108b63c1825d0f1a056c3a883151c1a361c116857d0afe24dc49d876f06b60a1439084c30e021c2403f82b7056a03ec18982cb000627dc4fc8b291391119e2be857f126e24ec3b7828507ff1ca426184d8845b1e343b68af30ee224ec36284ff02ba1d443a783ff0ae20f342ac8c09098a12fc11684668f07097448187870f020adc0ad845f159a2afc3a883151c1a3eac1cf904f1df22f940088d0f01c2018447584dd018e23841ae85bb05de03d441842af8d921afc5aa425d8f062a54157815b04ba1fdc3c58cd28fef056c157878304ba2a5418a87f70e9e15344e28c871ad628146748a269ad7321c6b58d7313ee273451183611ab30e1c0ca86bc938b1df43c08abf0de636223c1ca950fee13e4157815b0a9214ec29c841b082e324c3c185c705f61ce23c1c783190612341de89c499a7334c6ac41af89f214ec2e386ad0e72180c05781af1bb9334e54a87f71dba0cb464380011ae627da643ccd314512a563fb82af02b61d542a68dd7190e2a5412e8cd31ae633a45024d739ad6) (q (ReplayFast.packedGroup 6 0x159a5fbc5cf0ba2159a5e6c20114dd2eee5148a1913e6277400f8a4c910f1e9422c86f9002a004c0208f37110d07fe31381ff036643cc6da4bb9865a374a5bfc629153e1892539c4c7098a1892537c627099218a24adc97d17c2256a4bec32d12f927162dd867885d7304450782eb148926de164827b050a0d424d1c28b03c1265e00d8e5692b70b5c1968ca900ee0c3249ac90f0c021284036490f8c0a0a2c300445991a205043d2845900f1234603f80811911007600e808b0f161f244e2874e85e7031c17947df91b636240e68be512b620123d8cc4d14411b164a48983136e178230bc94112f626bc2f04567808200f42a045378a92368a21cc3a121b107de16281f7046d0fce6638a52845b199c3e6408b811608b2127c5cb121d03fe07f8356811700741f985490cca1d541f284f905ae339471a84390a6e29bc045841b082e010412781bb06a2373c2b68bbb091a126c75e453789f2172c3844439803a13e42338708886f1ca438f82ab05910fce1f2801d07e629845148edd13ba1f6471243f3887210dc1f283f3003a0b5c67285371442288c4e689e31412289c19181950c760dbc35e83810c2e159c0a180f70f622dfa30bca2706de25bc4d18935143e1d840e78bcc8acf17242e588ea8a6f0fcc29b801d0b6233ec5e989d51396271c4eb8907196a1b4431d8cf90c1a100c637453785ae00744f88a17211614dc4ed8317008617242e58c4111d21f7c0a180f70f622c8402f8b7e886f0fcc00e8bf7086e10e429b8567144224d44d1896f143e27345048ec9181e40fa2b3c01d05ae2a2c67284f908ce34146e7899719f6234229bca2713b643fc52589f1142e1cbc00f44399dba007221bc78d0acd0fce00e83f30a922ee21f9c667086e0fcc21c861720e9119e16e8f42886f1e34233440f94e617aa1f9c01d19ca199c196875507e610e4675853709f2150406f8d731dba103c51089d514a634dc3b18b8e881f00746728667065a1d541f9843919d614dc27c854101be35cc76e8437122a244c3f18b511b1a1b142078a1e8d8b2f4c5c789da886f00746728667065a1d541f9843919d614dc6b98edd09f2150406f86c5143e288c4e68a09144e18cc34c879b032a0c641b785ad0fc2041421b90ea8d8b1b1467d8cb59396275c6ab89d28d8b422c4ed8a4b142e29643bc8b8f0c660e043f28ec11bb910e600e86c5087131064ed81951a112fde27c85c71cbe1ab47a48d750ae910e627c82d7065a33942e485cb07aa050c07b80b50872299a54aca9513e92f7e667816097730cb46d14b91940e28a4166825c82cb097c1aa40dd82ca0372589c32d1b392a262ba8c410add29d619687568a6f152429b87b5079632a40f9807c94df11a41e28b1292fb0b5c1c98bb8924b076c30447b1828613e476e80f7072602d41a9816301b91b265c88b8e8bfb03c45fb45678bfa159a30bc01d07e70b5c672832d151617541ea897d028603dc1ca8b5d00ee0c3a1eac03d007e0c3a0d3ced118a505e656f889a822705e4036410d8d820fca00ec73b0416043400e83fd0f162afc56f8ef8803b043450d8a2f15121cec1058a371c1628d45e98907112234dc4e7801d0d9e32d432c8e5f0d5a3704537892d07f1007651a8a1b17a6241c4488d37139e24045908973134e24e43bc859f0b3a0e041c487a514ee0b5c496832f1dfe282c18683bd18e6136c27f8507003a0f540cd8794821b2a2439d820b0f62069c30b86c914a60dbc3b0890711222f7c32c8d7b07fa1e2c3a88abf021a044c070839b1b3d185e2cc8a54834f1cec10581a70d9e3aac30b489b80ea2f8416b8a748c2f1ec454481a70d8a24942cc89c3131e137471289071122226c6248d371dfe12f42cd83d313ba397c30b8a5b081a1b540728530924b1cec1058a89034e1b143678a612116171c35686cd124a1a343478dc9163538ae7c9825e834f2a2471581a7120e1cec1058bd30d922082715c1a71c16241c2cc8e2597a62982705c6c5151137561968dd488cf119c6cc4ddd85ae0c2a676c7af18be011c0e5821c93270f4c21e41a799da264c3d88a89034e37747168a889bbb2244705859913e618ec30bc92d1431069e67687b115121cec1058e2d1122312470583d3034e397c67c889b09ba166450c8a5b081a16ec2988ddd0c2d33b64c987b115121cec10586c91aba208444884dd1a6e31241e98e2b0c5e35ec3c58abf0ea238942d887330e6a17242e5882519da0182715c3fd0f162afc56f8be493271ec44c98a891c8a224462483d31c56397e32c83ba9c5733e44968e2a9c8b1ec444889931512382c716c6c500e5264e54489930cb21e2c7064ced828633b2712c6050c02395c488894b20f60b7409d835893271cec1058a891c4a22443d88b690d921f8c4c989db07fa1e2c5c78abf01be2c6c1cb814116fd264e67c88911a6e312477f8993138e0f4c32c83fd0f1616fc1dd8abf13ae2f942dd8ca302d64282712cd5d15121ec47168e249c8316c46394e2d8cc233e44488c4907a6069c1dd8e2b8b32286468d8a5a9c4b1ec46ae8a890d8a22440398e0b9a6e16644ee4adf87361e023d8c73b0f62082a2d6c5ad14f91b263c38adf0d9239426e4ce0b0a0231ca3d8c7b11b9137760f280df19511ec63c58abf0f621e02654c2d719512c1e44887e3106a24722b3c5670ed919ae2aa866b160d) (ReplayFast.packedGroup 6 0x26ec4c3894d17a62bcc48084e709d220f458690990482090c3ca8f2c8b5719cc0d7814509e615bc0a09031102608363788eaa835f06bc2bc820d0a56362c13280770eea15843a68ae50a8e31645298951137e285c50289db0c6e0d74166831b170a065478988f911f6030c45487ab0b5e3acc25a84d1114616aa442c7850e0a1e02106c1af0af21d3403b8c5914a625444df8a35142e296450285bb0c6e2ffc20688f111ee23ec55c87ab1a36184c36a820c8e9b06bc339cd8b08bb0e5c16b8eab1f261bcc378814111350a2e46f86e0835f01dc279856d0ade17d43a681af0a8202b40c08be11dc219cc75581df1e820ed20d7c1af051613cc438856f024242e41c0831b0e8223c45a8883f17a63222145c1af11ce0a2a1decc891d6e2ffa145c14510e213cc03b8089035e11742b6846f0ade077c7eb8521016e363c0888885051641047c3878503ca1b3c5698c950c622d9a0d7c077028a0224279856f0ada04ec0d784f3076a424c87b894b03b3172c0ec8602835f13cc2b6874d0ade0504630813b14ce01dc0a28089035e252c7eb8521126a18246c781110e6a0ef461f830e835f21c4279856d0e9a15bc0a08c6114ce01dc0d78eaa90ff18c431b8a0e835f1bc40d78013100a2c6c45d879b11c120365ac806d0ee60a24301474d89e615b40418c8300fe40c40ef42c385862c5a2fdcc5717fd11762798fd70a4215b42ae80d3019e24d42e485cb101a222a1cccc95157a36b2145ca45141e27f431b82cd0636415a106c6d3133d06be3798be9100a18c40704123858e08e4145872280ef01dc22e884b02462aec10683990c8a1d1428c81ae841b01dc22e85cd09e60834425812315761bd485885fb0af6251c83b839f19811bf67a38a048bf7239c4254399909617342798a810ade239c0c185fb0959048e37a85cd0732048c55b8cc088bb01dc27986fd0b8a1bac322878517da117425646fd8dd61e141cf80770dfa1bac3c28cb50aee13cc2f9839d198117ce04184271e3608aa181ca4b135227c2058c13f151101de05885cd0dfa13cc4258abb041a10a4433839f00ed02c627985f30162171439c86eb060502c62f984f3016221fc85886eb131902c63758cb50af2051437e80b1216a339460040b189e617cc22e82b301611176040874c85671e141ce81fb1b6a131431540b18f0a1bf40a284f3192615d4159818320de02c473e832b08b932d637e84f30ada0ed447380648e3b173c2e880788be719142f945fb8bf6045a2f9c6fd09e61bac4388c9b0ca21df438e8715022e239c2bd8d8b0aee17cc1cf89290456005c1bd8cb499cb2e1c5a881b1199f41ac5254cc796a220fc53e8c899d7e28125cdc5c507de093c5cd87389787173c5e146fd87323aac1cb82d70dfa34a444d4b9b85be00fa58bc4d90e452b3e52b8a490d3229724b8c63d0c7e27820a2cc3702891e960c983a68ecf06544e9474d8f0a060c5448575078e2632282c6eb159d05163b384f3197a05142e686f5154e3d4c6398971091209346f1414589e61d9c65e8c89065e0cb40a285c50c8e3d4c3a6803e828b32243b384f30a0a1e941da887f2162173c0a28fab0e721e0417c87490c511e96279876718e6173c8584505865e14143d2874b0ece331c5cd84f3041e1e040358067162d1e9627985210a4a3e842bb8d8f19ee2b3a282c32f0ece0e5c282874b17362b7c663889a8a0b13cc28287a51f41331e1ce8e6c991332248174cbd85b240da65ac263211108ae1158c06991319343b34c118b6a379a115cc61182208aa3b3c78b0ecd313618b89c6841f13cc107487f877e42c23ebc1c90fad21562ba8d13180d1f2606785248ecf2f5455f87c91c461d9a3e4c7c91cdd1d9e6f4824d1b0e05e43c08381073e3eac82780e100222f9458d8ef91a1e073419188e1109a00c443f8e49032a0d842dd8851109e21541668835104a2d4445487971ada36dc27387671e05310683089fe985712ac08b474d87de395c3a68fa09607197c5814bf794e615d25e6cadd1cae077403583f8951b07ec1968af51b2505162ba856d02be05123c3c01d03fe2f34040839b02822b7c425878702ca0b741e6835282cb05041cd807f01022a3427f856f079a2fe40b24bcd83fe0074326878b07fa2afc3758db487330e6465e4bc38dfa108c312491780fe01e416f83e48c3f30ac00943e59c560d621bec2530d661a3a0ffc01d07ca07fc39985d10b9a0df40a18a670aae15d45fc808308fa187a1bec73317ee0df22abc143122e299a0ffc01d0c9a155c5e681fe879b373c1e6892180d237322abc01d0c9a221c0ff86ed14e618942ba84230aad07fe0ff801d0c9a0e54256461f8b1a097c0b3861e922f248469d488789fe140401f44ad96fe01dc5688626854f19dc48b877883ff007432683e50f4a07fc27c8bf717da409c15341ff87ca1e9400e864d06fa07fc3768a6f0c4a108c100807c86fb173c2e88bc311c507fe1f2801d0c9a0a9c16e8c2b03fe004c37181411f260d4c1bf806902ce0f32153c3e50f4a00743268887007e13fc6268c41078e0df42ba86ef0276189c2c682a7095a1294391403f807e01043144c4d8ada15bc0a08b7f078e0102443c7a508b2221c3718947012a25c409d907f168131061f28bf9003a193431486250dde2a7c12f81411b9e0d52608c4c7098a2a82607c0150026)))) (q (q (ReplayFast.packedGroup 6 0x23c447b88ef11f60b4c5938b510f56381c6248fbf07c60f74387814d0906317c13c89f0879b1374317873d11e22d4432786450e1e2abc525428f80ee00345aa4247801a01dc46e8eab05ae1bc444d808982820f340a0839b06a501de12388dd011201dc5628ac11b0902265628ac1073e413c7d5801111c101de6a28ac1011216ec00688dd051e13743798ac5073e343c03b8bfe8de70e5c562428f958a2b041cf8d888113003451088d909ba1e24044828f17fd1b8613e825e8ce72b7c64c456b83f62bfa257c039006a3f944b9448383f63e42014c3e30051117650a83e31491116e2e28cb287a324cc0ed806c877b191c2e28b7e85871b947cb40e5806a0392157cc5914a508c647888ef16a20fcc39385bb17a608c2147c8ef11e227fc16680f50f0616c4157422b90fe2844109c63d148905164fa8c1d0b6a32aa042c0851e2501de07a88ee801b00343728483001a051403b88df04560b0c14788710dca362c2bd894704263ad42328812842713542438212858713cc0068a8104561b94451887116360514409856f02422ffc478883f0586343c7e38ba285870034147c45d05d108ae257800c8163006405840919be61cfa006c077001a0fc41f483f510e2051427982c301221bac85b86f30de215b42ba8c930af6429c43c80b120aa336c7d881f3062502461618077001a0fd40a2887101222adc3c24091801a0a3c28c857b058632dc03b83f107d20fd40a288df10e213cc3c29055032e0e7466589290892116c0259021099621e42b58dbb04560c24048428f801a0b0c438807707ea0514279856f02420f4485c8381077a0a3c277c85717fd0ef61de8a5c87a301dc00682c3196e13ba161c00d09e63aac85b86730ad9003647388dd028a01dc46f84f30dc215ec6c58577001a252c0ec890f0c1217241418cdb01621bc426a8722816302c4494400d8f921b846c582650aee15ec47388dd10e201dc218814509e62aec3c286eb0de224a4006854310bd003643c820707a225344c38a571406292452e8a3306de27645e9879b06320654480884f001a2264161882687a32ffc47888f910ae2d445c388a9069606c44a889bf1316292c5028a3514a60c841c183e70b2e1ea41e84abb91ce1f240a28871156f0e0442b8bff1353280c4cfca5d1e16276242bc8f111f62d443d5834b03621bf23e4c6e10aee362c2bd88e7028a01dc46f84f310ae252c0ec890f0f92172466d485780ee154437085770af6239c46e814511be21c427989ad133e24a41cf87850f021bac388885710f1267e26a846d08c6012c20e8878926b060c24ac4950ae90a3e1b7828f13b1239e33986e091bb1bcc5fe487990f22b3c46e48df8c9e022246eca03149229444ce89ee83fb0e740fe82d9062521e66f9901719ca23c242bc04b1cc9202640489c88faf292c5d38a528f9315443e4474d8102121c60346e1841201da2d5c66316c1133e32485c5121d125626283c715110826279820887670ecc43c8494858716d43eb80f4846303d450241af94b216d4525412b8cae08c203bc1af0dca01dc267815b10ae04aa0efc6e10c0504ae0a285ab035e2b3452e86e5099e280c03b815b09e629240958081114615ec6c5857717a6251c26c89070e4620d41638450825705142d581af159a297437284cf140601dc0ad81df0af6362c2bb89470586121c348823b1fb60e0409542c38586204a0efc1af099e077a2d5c4cf00ee051404481af0dca215c2d5878515762374215874d030a2aaa46ec6e509e62a04243857b1b1634944a384c104251d360d786e50f0a01dc279874d0a5d228e2fb856d0ade120409a8947184516ae0d786e500ee051404484cf0b56215e2e386ad0d9a394c301868f0dc31c8c2ff82c5122116ae2d586e110fe1a1a0efc4f30bee42c40ef474d89e62aec15490b111ce15ec2bb8947162d1b862d580771422291431e86868b5705140d78acd099e01dc04486e514a6285c51a8637081a1cf447b8ab90b5601fc37085c70d5a365430146e1835e2b3403b8a53142e18dc5258ba50dc207940d786e509e615d45c984890d663ad467480788dc306bc37281830f0916ae0a281af159a01dc5298a170c6e1cf447b8ab911e22e1c2678a0501121b942d58a4b0b8e1ab43668e530c061a3c58d8ea3122116ae5668a17081a18dc4c589bf0cde1dd46318ba503ca0a8c2d58b1b09621b8446e859b00e116ae63281bf21e20b1411982310656013a267c8b9035d11965ff88f116a2215a131c5fb14a5084e348827b0e4506be1318145035e21c452e8a1500ee16ac5728a030a8e0d844ec84651b1609940ca8a0306c226ec4c3894d17a60b3418c890b121a3fb445487ab018616bc7a38eb3099e13441094465828a01dc572854713b213cc2b6856f0bea04842a08181015a3b843c28381051f42647418dd084c705140d785ab140601dc43880891466295c52e8a510b7628544dd8987129a13cc2b0837b059a228c2bd8d8b17a62bcc3a68265120e240448684e709d204844588cf9107a1eac2ba859b11be29244a581d908ca18ec4f782c703b618241478c830106098a232c40d0b762f2430986cf0daa1b4c4da878500e21ef41c0882f0fde0b0423248df8c661fcc63181c90daa1b4c53c48a3828a06bc2d5887114ba01dc5198a5714a216ec279856f02421d3650182cd06c2) (q (ReplayFast.packedGroup 6 0x215e0098015002223ac42588558b323c9a425c43917ca0c6400a8013002200343c58b9900c2385444589b106ba23a422f8b291df110e619783d5001a1e2c70a8e730b1e3be21eac015002600441ea82d708711f262788a848f6b0fd4020807900fa01ec01d865b0a621afc23487330a86154477c87c90f6a149a3e4c57916dd1ed65f187728f53019c1298d428acf005400980110b32164c77c888909f2159a3b1c6670ea90a1e2538763050d1e6e5a5854d13961e6c0068a0d1f3222444838bd308be285a3cdca190a062a540ff859314191e0e026846c85ef0bf417b883f170e0e04632835d059a06fc19b82ef047602dc82485d1037900fe170842503f6192c2e28a6f0ad6334401f82d91b222604573478191aa1cfa23ac4750da619da34acf8f0d291d8e26c806b05911d36033858a882b105453047278b261b32339ce09001a0e6e339839b14351c3e4fe8a051902280237dcddf14c11b3651c8a410d3228f2361ca1707c6292a339c39b1b350ef612386ed077917ce3b181068bdf3e4c5c183528b1b2f046a8457189e214947d080a515c50bce52682f317e2297a2abc63d0e790bce218813f1452293444882f3039e27cc2838a291c12137c52182310a9a27740638ec685e722445268a29086204fc2ab883511622ba460d863313e62954283872f1c12137c52187870462281c2a689dd1a020bcc18a836718ea29822abc72b0a0d058607881608a631afc6ad45178a4a11b439984f109ee1c4460c80d88a2706fc17a44ef906a22445148c43059a281c0ff8f991485102e60a82bf01861ee2203c407081629e2259c3b10825115622a898889072a3c1b68c5e88fb1954546446594e61232210ca350b1e29021e6c5b3191d0e6e26f84dd14550c1615e83831a3d0aae27a84f711c50a06159860101060aac140871e8567180426187290503115c729427989be290a118c32d1fea0072105c00d13f505962898a02829b15e42c989fa827f28a447f8a4c81df117451240bf8d6625e43904089802a004400988e0810b06fc043406587a618bc304400d80ca0034282801c80ef216c298406580ee05340328089010a13e400680811fb61bec2438b5d15021d3409c8bf90b1a02fc67f4085810a2374409823100cb02140a6808900ee01944e08785070203bc55580f1135103be03b808900ca021452b800d144a053452e841b084e28545288d5705022922032c08514ae022403b84f911ba204c0b287850d9e03e4555853b00ca29440ad888501de29241058417088a2a247d88609027e30fc7ad40ef801a05340428a2514ba02245018b63121622a448488cb06c205ac4dd898700ee13e46ab8b5315ae2854120846f01de15b42ba89d917f204d40ca806d0b5e123c2598a82829b2b34560808500ee237440981651589022675586f111ba021413c814d010a01dc27c88dd001a022440942798f1219ca04ac1411511021603b84f9010a025413c89c10f0a0acc1408aab18de0c12147c6c30e450a064e0878509f20a04147815b01022374006841b098a10842608c070ada15d4649902117f2309c09c894b0e4618241648227043e0c3a159c27900ee02144e08785012a13e4140838105662aac07884ee856727043c284f905020a3c04084c510a90a3e04084f9084e17cc23e8d2484f3083404242478b8a191431240959582021603b84f911ba02540428231873e34f2077c0ef1f79021646e807709f2025404281650f0a1e04032815b0e0a03e4555853b0462082c20b844515123ec4304813f187e0c4a118c07711ba13e404a80f91556100c0b2878500ca2b143678085208208c420b8a891f6204fc1868041062a3e343a08df311e22c7c5a883f284634104157887f163d082e3da8bc10c01019603b88dd09f20254032816589f206140c18495155502560088c0e810b01dc27c88dd001a155c0428ac5181e02260a0816500362a22042c39b20f600542b34077801a01dc044808504161bd43be827900ee022400680850416237404a4085811201dc337800d0ac208c412386fb1fb61df4366827905021ccc554869704c60c6c3a088f116a2145c0428797200e27f2042ca27137e25444c58a53140a02145254281890e1bec006874d150215d45fc8139128e33fa042cc9511ee2ae44788b87164e2e0447c85b30c62137418d82cd06ba3194695808484f3121c2e68ad9050230943408626848f237403b8231011234f4827839f08c908fe7a389cc84632b3403b41538bde1d0204ac84b0dea17341cf8094811301dc46e8089029b0e5c7ed84591135022603b88dd072e0b5c7ed8dbd02a6226c49b8481028215c203bc07711ba00340a6823104163aac16b86f10112204a118c07700ca0e04006814d1466289452e88dd0b36295c26e89bb130e25345e989071202224441e8d2b1dfe042c501839f210a204c1208243047e12c4772414d98b22ffc03b828f029a28d412384dd04610536123807711ba053451a851704f2241c3758b710f0a1d041cf8315064a36d415989e4829b31640a642b3978640843c2839f174239f439982b3192509e6317873d11e22d4432281b0829b0a3c03b824711ba1bac1e6878507020e7c58d831b0e8223c441f814d0b8a116c100908317ee0484644414d91ba1bac3c2839f16360c6c1c08a59035e292c502898b12a226fc26e87411bca) (ReplayFast.packedGroup 6 0x20f419c8563089f125452142f786ba0b341c088250ffa2104418833718ca0bbc11d81bf016e06f482442ab86ba0b3426d88250ffa2104418833718ca370c11d81bf145206f4155412b87020f246ff80e9065a297c19589dd062a29340cc8a5b0b6a07ec39985d10256376417b80110726281c1ae88ae85ef41241ca8183016e281c54482cd06ba290c177883101ea139426f8a371452150c53d412b8e660f246ff80e9065a297c18a8a4d143218f43a188f102560e5417b8a06825729341e48dff01d20cac4ee832d14be286418a863d0e8623ec3d5804f0ba20e040fd865102e618ac095823305763012095c65103c2268c113806b19c21c8c21384d881d307ec3288d931cfa061457a8f0f1dbe174431580f701d204ac769804f0246078411a412b83f619443158dd900220b140fb812b089e268c39143c98ca207ec2e78629084a106450c862702e60efc1e488ed0036066452687190ca207ec2e7862702e62934314841910f20e545038a19033235cc6c3832d0eaa298437d87130f2e30bc483804f0aa60bca43cc65103f6173c3148425083228643138173077e0f24476801b03321e044ee87190bf22ee46b98c868e33297c31e87188f030cac7c04719946e296c2da831b0f021d0c53088f111de2e1c38c8a07059a03d41ae867309ca0bbc52180b714c91c6616b8c3b062606041f241338036174409945f98cce0c6407e82070a06270c4c789551ae638141968a611432013c3aa8c1306de06542fc8a4d0e322954206887910a2241c6e883ad0b2e166c1b882970f86209c44c48798c6635da38cc199185e296c15d8c8119160eb22fccd871ae6140c333832d0eaa304c2a280fd1c0a013c18c85f9047208d438c82c703e622cc28c83f707de01b403c858f148604e461a45f994c20dbc0ed8761120e20d46fc8d8b037e13cc57682f5140e02dc63985f90a4d21c612d85c70c02216c14686a690cf29bc3148133211e265a0bfc6e70dd200420bec17f02fa0c4a1edc79507b61ee242dc73310af1a3c2638692909b1d2c29d484b89fa13ec03c481387264002402ce510f1a16046cc47b58f1a34323c8ca7f1cf91c0e3c38d730b091bb65c08b270e0519fe2bd801c81a3034403c45f78bee299c03c44ff89fe2d021b9c25b06e516f62de8e608acf13dc27a80790e660fd42d541d583aa215c860446387d2118a250d00f14b90d7e2e684a119ba0d7a297c5931431140673c8a4c80fb140427f807880f7150429d841f0abd01e603c807d00f600421afc67f0c490736294852709e215720ccc1fb0ca203820b9c6ef0dda00420b4c5a3148103862e68f6a81131bac778407589be308201fc56b007e07ec1708ad1030a0c3c2128fb080c30cb44f64041873e004201dc6730ffa20c4018c35d05da00c46b58ec8806336ac50f4015829206640b4401382660f2431440118ace3c9c0068e150026005400880410076038403a886702e600c40e683d510262c3c37588db048e423432188a10e8623c45c3808911d21e24321806114e2073c17688eb06b6250a044c3d518b2204a01dc03b0ace3c9a01dcbe1001a38541ea88130062073431c8015002600440b9874311e200ec2728ef909be23ac0208afb0c16136c297403b802a004c008803b114216cc03088068077004c00a8011007623ac0068e1509be00c40e683d5102618e46b083d306be23a439e88f100c2239404486b50b8e1d64303848b00d607723acc6b50b8e3a3a01dc03b16360d7e44d83d510262ffc4788b51002a004c0088ca080770f544098015002600443da800d1c2a182c2c78ef9005a14ba018c013002a00440208075007620141af80e10eb205cc2b38f27002a004c008806107aa204c3a088fb0f5623c45c3900b107e003470a82070062182c42584e51136222c5ec835d1d7e201c177809d0f21212e1ea881300260054008884b11d601045f08ef9005a2bec297435f8c961714314417387aa0c6c409403b87aa204c01d8c59163500ee00980150022212c47585671e4e0f5440985d90eb2003470a803b00ea1e244a1835b1b020c6c030835f129e160414282330e8218bc5de88fb1e261eac05b858f1ba23be40b98be486bf159c79380150026004442588eb0f1201841ea88130636250c1ad8759001a385442680311c96386c44580890b6a1d0447888fb170e20fc4038e630f560bbc176833909da37440e4835e9097159c793800d1c2a137c1ea88130eb2081c00a8013002200c444d888b063601841ae874111e223ec5c388070f562f64177900b1096030442d47598ace3c9c1ea8813002a004c008875916362ffc4788b51113632823acc5671e4e226c1ea83810ace3c9c4098be1002a004c03a801111160c44189832b00c20d743ac8fee90b71e44070485784f608ca42ac4df1659212e2d88013002a0044020807510ce18a4044864b0b6a22823efc7791c7e3ff23e4c2cd156510e63268e3a87ab0044009801507aa10e477c87c9001a2dba3e4c011002600541ea843910aa3be221cc5450f910f5621c8be5002a004c00888eb07aa1e3467d8b1a87ab004c00a801111d6212c1ea832d08722f94063831910ae3be43ef801d0ed6004c00a801111d6385426f81cd0082236c59888050cb22ed45e647df839a2f940098015002223ac063804117c201d41de8aef1142236c598872f0fbd))) (q (ReplayFast.packedGroup 6 0x26220b0c54d09e213f41978160873725a45e941e783ce13c427c84db073512b65e980c712d10e6e1cd801f09b212b420a44d993ba38945d48c52895b164c23eccfb13a110de1ac8d7106a10c1e39b873308f90ace18c8c4c84bb3e645958c4283cf212c808878b157e413a043c84b0caa0c1c56d403b93f627dc7cc89c8803f10dc3c6825d1ce6007c043803b0cca193433382b309721514278875303ce15c2248ca4713fa274c526835d1ab1117e00189de88971f8c082443784ba117c00f849108960e6e2c38a2884bb007c248825d0896380212ec491095a10dc67a401f886e00ec3328491003e14bc506401f89220acc280878d04ba39cc04384910076199c1cd89e7003e27421cdc2b30076199404386670a061e3412e8e730b262eea12ec4911bf1021e24880870f1a0e6c739825d007619942ac82b309ce199c26c872f0e5618bc18e81cf0b4a2ba45928d008b4b1244043839b08be09e42c3c5931439156650684df1411139e51c84df143d13664f384df13c509764e684df13a1021e043854509b61e34159803b0cca388c2b8844b0ea6079e57182fb12861ce45af8eea810f1e34711844b0e56124401d86650c9a199c31782b309b224e45168a2b134e25cc50589e5145e27e44e783170086073c4ae8195106e20e4556881516f617a47f38087020e0f840f382bf0186097226cc4e509ce13a451c8a0d13ce24f44e889ab13f628ec18b895d0086065441b8839102a2fbc5bd81051fce345c07189b48973287c4fb89e30f922882248c03b0c9a1e346f4801c88971e3440289428557102c53b425d9b7e1eea079c95d17123d2a045cf99139d00ee3c680f31b3235cc3a7844b0a9200ec2cc800113f100ee6b9878d01e61d44045874f089615542a48491062a36643578697056600ec0068d4520820aac82084b913ee09744ff44b9859a00c441c8b330972271c4f38f9913c512e6166899d039e28ec4ea8855144100ee5268a5b140e16d401d444b89221e343a787511ae603cc6cc844b065e1564159845f1721112e248878d0e9e35cc04580f30ee20d6c6cc86af0d2e0acc3ba84b909b215342c38d27089619042d28a23182227da2d2c3e321da22dc59f87ab1ba235ac4e44587952a282226cc78d0ea20cbc26c45638b6a000450044d98f1a12442ac874e897312443c6874f011624ec079877102ba366470685590b262dac25244918f1a1d3c6f485451bfa1242252c38713f512466b9878d01e6022c3a7854f0a8a37a435786970566385c6f484a50922279c2c789e4892337a46cc8491095b27e42c789fa894b41042da8d4514b512464ce8de71432351450844838b322792238c9df0c8227d222bc9ed13c241644f240b5816a01e2079c78d0ea20cb40798437958210dc1268010886f0e7c56242ab807627f212ec03b13be27ec4e48d11165e3e6201dc2cd0075069e4ce89e481e703cc04586af05661e343a78751062a1b1c4a7893b02be24dc02d86971c1a069c2a48df8834f097426d872f04f21404155844b034e28444ce89f485570b5c1a9835718e606ec7fd425d977614042c98a3b141a225450e40f38f1a1d3c3a8808b1276057c363894f05661abc02d8e0d0556097439780f30a92117c5dd910d086e112c16689f7003e2722079c08b0d8e24dc07942fd859a281a12ec08b0d5e1b1c02d893b02be1e343a882ab1c1a0c543a7893704ba03ce6a28df8807b03cc01e425d8d8e253c49b82b30d5e1a5c3c6845f04b90aae16b8353072a0d5c7fd82fd02e606ec313425d8a9210dc69381a784ba112c0d382aa8897277c4e38aa513c510de3cd8a08834f1cac2da81a714450aae32081cf0bce22d445b8b33167e00c44fd883b13ed069e15589ed138e16d40d342ab839e2cb44e889d7139616d43208b4284bb0974514427984f228a2058cf571471022e058878d0eda1dbc0b387510e9e10dc03682850e520ffc2a7844b05560034045862905f21ce465f888681631e343b6876f02ce1ccc3a7843700da394414287290e42130c1ff854f08960aac006808b1c7605cc37780b10e3910de3c6816700d6160425284370e060de2159c78d0cb21afc15987510eda1dbc0b3828500da12a425288b3044e10da159c6bf0cb21e34394874f0eda1dbc44f816707fe01b422b828911650a0615982810c05114e25c8245104621ec03885a50921043632d810c889f27b434c89e888930fbc30343c9805623cc24182f485ef180c30485c9184e1dca16fc47100210aae3b685870edd0a061408283059109862e28c5c8467212c63941d585921c8a0dec8d70d5504ae2e386ad1c7902b632a87cc814b0b7c03c40778ca229340cc81fb14b616d41e48dff01d20c54196812b0626037c0ea87331dbe03dc07980ad146e3c3c3158403014a281c16681bd00ed02960fd8651079237fc0958313033203a418a832d0656075476f80f31e1e18ac2018a5f01ee28dc05680a50ba21ccc06f83e51f260b1466681e10466114c22485250ce63f820eacdff0626037c52f86290c4e100c0b980f9030228dc7f084db037b1394227407780ee1cc2095c3c91bfe03a41968a5f06560c54526819914b616d40fd865107020bfc09586290c4e29bc47684ad1876060c50382cd06ba0aac17b84d918ca0bbc6e181bf016e28a482480b5037a09840ea804f08a611247d044d99062) (q (ReplayFast.packedGroup 6 0x7440e48e810f5e317c24b850f0882031c022439b839217a2155c32d007d082e15589c904160e6c3268b228417082c2aa840a84170e6c4fa840b0a9a27e410589fd0f1a1e2c6c1420b841627dc1f18c491122241c44a440b93920aae00f8a05041633ec4fb420b925e266c4b3887b13920c6410589df003e28141b7819517a6241c485890d0fc622a43d588091ba20af4155854f0b5e27d4268840b0ded0aae10589df10f6272418c839b003e28141b78bd3121a1eac40482bd1ba2242c45489070fc60654026840f0c8e24bc4cd89671af6281c1c5847113ea351c2ce84d1055511c65a583f500a21c5c7ce420b8736082c363440f803e2814207839b17a6381438489fc881f226c45089fb09e6003460e887b009a27f44e4831907362cfc00f8a050ef60dbc48382f50c9a02dc238854f1c3e145c1e983e9081e21e62e6887888e324bc4cd896708e1228660e887b13fa27241cd892f1336259c00f8a050ef6241c4508e1f08e327d42388f7491431e2c409489b921a225600f877a90f70e6c2b1c32f18f1036e0c280da881f2804502836f140e27f42b1870f183a1a64207461f835607722eec4f91e31112e07b80f90c3d10de2a68436873717744fb801d13f6007c502844b0cb20e6c06389c90b1e0cbc5eb89f88bbb1774105c54513f2163c2cc820a8bbb007c502844b0cb217744ef831710f627d46bd8755140e0cbc4e48043032a16644fc8ae301be0414445c7e31f5d21ee2ee844b125a153c58183f50cbe01343e2c46d08d2130438b8baf0b96068421745dd889637542a289f91aba360a225c7c51aba1f142ee878b1c461f1400689fb003e28142ee8c3713ea277c4e48323032a010c2c789f917aa2b8c0d880df0896241a3e2ca990f8a27ec409c593140d1f162ee85450e3217744fe801f140a27fc50389df0c6a1f145008af10d3216cc3ae890719f22bf46a847c58bba1f142e9848920ba19fc543817f01f22b8a3e2c5dd09e23d143cdc0f715c5177600f89fd140a00744fd85dd17a51dee5e98a048e1327d44838b710aae280c2ec877b0e1227ea3bdc19908511c264838b710aae280c32a8891107627dc2c7859313f2281c3c58e6e8deb17144fe85cd14021a644ef84710f4d1ade0e4853f1f0917f60fd8137062517ce2ce85910417082c50344bd897a0a643e145dd93ee137c48388910a0e0f8c4fa85930b1e281c4fc878b0ed505560aa850e8b0b0b4406082f08a7f1cac39780a2814302842f385e503920f6a29ac54319dd13f601e8131016913de2f9850888eb3a943e244378eda1e6a1fcc0fb0ef50f0e08c83c286f716ec23a42db85b217f212ec13d122d06864258708832f34e4052414985ae204a0a3c6f519e504de7cd80fa823313d408c40fb85b203ea03cc13700f104c60988078827b04f403c40f781ee01e2066c0cd00f1033e06780788287050c03c40a9815201e2059c0b300f102be0578078823313dc03c40a7814e01e207dc2db00f1026604c8078803300640a34017802e051a06dc01701f502ae4f88af9142d00ee20d854b0a7d0056425873703420c3c0d9830d209e0054055839f09fa00341cb8149070207cc10084f109b610dc06d81970076045408c854b131100ee006837b007628fc5128a0313b20d74166825c80770acc006888b0e8216ec47888ef164e03d401d437b9446275c5c58a0081571adc42d40158e6e0684186839f09fa00341cb830f1096413c27d8c3f09e21ccc034837b07f2106c29f854b01560054560858487f32b741fc86070e2a2afa1bdc7370342212c186904f072e2b041bd44379bae05820d0c84b09fa1cdc00680f903420e5c02e81b31afe06d20d0c43709e203c426d85350bba27240d089f68a6b03e427e80f10a6a3b843c24535909613c41c0904f0a6a0c6c78a8ac113b514d629a82cd1d7114d618d8ac110f510de29a84f101e2225407c84fb09fa1cdc4ec8a25086e226c5014437801a0e5c4b6843691370c64063800d147e0d7416682ef10722ccc7cc4895923e0582445ca51144227545bb909f13fd22262c78a34910f15146ea43c3979a0f0c72b4885832a276a43dca2713ee229c4e648799ea63d1403c4139827201e242ac0a5177d20166af8740814b0b7405245138ee618241ad85128f931cd418781b71bc11e6e078832f13122f7a22ac5530ea907067d382f4823b13c4078832f05ae29ac08d845517ad046e186811d0236070406981968f1b191c706477197660bb23b6c32f01e23b6c39b8beb10951cc62798d8b0a42148c61a83f10b111c762a78f5e8e330cb43b147038a8a36a2377c545045a15c2365c95908063542214c0ad03f307e4099c6c70a9e013c2a2865502650e860b9862a83ff1bec53e41f98aa60cc47fa40ad803a1bbc19889610dde0cc400e8655001a07fc38c80ad0e062e841d086ca815b195404181f919aa18ac2e780ad08511c66377801d02e61c0e198865503f60c1c0768781126a1e42377c01d0dde13e40f0c655065a14dc65e804f1ef207846174133865a07ec7bc8c2f0266078614181e08ddf007c377800d03fe349c67e88730b6a1a643818cfb1aa91c0e4e689c9139e0b3461e46ef801a07fc64346cb8e6a364a363c32d1fe916960fd862a8ab310944c6452f82c63112280cdb3129e1b2c6d844e78cb235ea0b0c1e710961cdc19781610bfa) (ReplayFast.packedGroup 6 0x19541e983fb14aa2b8c31d80df0ddf10f443b87e90ceb0654191810487f719541df80fb07a6100c27889f31432277402182b319ce293460d83fb039e10f4254886f16ca2e045c380b71cd1195627885450a4a02dc4f98a1913ba010c00f8a610566065444581068c4731cc16b89910232096c312885b0c4518b600f8a608c4b1a3c34984c70915188e490861d86a20e541c980108c2f26f42a786ff07ea04640d58c1688ab0cbc22a43c589e215145b283c50a4914f62798f450bed143e3238e3089871b8c34741e18556078225ac3dd0bd112b62ec8def0c62066452a4491862e0af41c486d90fbd118e6c785ee88af2c2420f846b06021c44315444f978e1e1a225ce570c0a18040d587051ac906c65be8bdd15f1069e0018787041502ce0598ca682f328bc5188a350d32069a0b7c9d1018e28720b0c6551741047637881788163154c1978e2318f21d5470c878b0cce154c19787550c5e025453e890719f202c45238a45149a416c4ac81611a2902c653e890719f2154c19787550c5e1e9c4f5845f13e6047422b40958eb602c43bd8c59159e0254710850e812b02c43bd875b18b22b3c332816f012a1e3461b854f0df606540d8844f0896167c2c9859d15c62a4c3668e0501f2000c008836f04160a4444a8bd30c2e048448680c30f95113e04a878d036213c43ad8c59159e02c43bd8c370df6153c07e85931aa21b3422184951b1e14920d8c75b18b22b3c04a878d089e06c4404444f8eb6316456780b10ef6153c5bc40958eb6316456780950a06007425686cc8897105c23143c589523baa151c613054618321cfc38b1d6102c621880950eb602c456782130d0d0aa67bd876081630e7c3ad82a90d9a02c410585930df621946bd439f8eb60aa43668753101215142a6878d095a143a154c75310120254006801d05521bbc2a28003114615c217dc545065e15c2154c753101210c404a801d0a8a1a5c08b875515c61d6c00684f90e320bec17f8003041631cc1e28eeb01ee24840dd8350850f1e2c3db41b18eb61e2c38141838f4622ea0b7c6a30d3e291a04ac09510121d6c38185050eb6124204ac6230eb6060c04a87850df5025629e842501f6060c0b780f9062607ec227861d1b22212c186807f012a109c31184c3086206c44268286836303ec07c830d062a1d6c5678cd711e22d441b7838704ba1c3a0b7c095030614f421280fb084e100c261875b11a60044189830b0522037c22580f1062a18bc32686510a1e2b3c227804319ae2df447b88f917de2dec21f810502de125c25a81b0812b060c29e842501f6109c20184c30eb60254469801106260c2c14880df089603c418a862f0c9a19442878acf089e010c66b8b7d11ee23bc47c8bef16422dec21f8b6d020a125c0c581b182a2185a04ac0950eda143c1b786751ba1025629e8425030603e46c8884b084e1d6c0d880950e4d06c63ad8acf0a7a109407d818301f20c4c0fd844f09860c3418a892319ad060e29e8427055200441ca81830c3a06c20c1c53d0eb6109c1548011073e0e5431184c30862060c0fd8287114a1e3a0c1c53d0eb6109c1548011073e1bec0c186230c4e1ccc24a8726855314f421280fb0c461a5c3ad8203073a0e4c15481b10c4e112c3908733061e21343c741b18eb619440d8864d159d06c63ad8709089e188c2618cd711e22d440d8453d8c462a84425853d0a822a8407b83090b9e18b229ec6230b4a2a8442584c308621a5c3ad88d5159e19342ac86250c5602c407d80f71c521bd4101853d136e1d2c39048d58eb6188c2d28709089e2a8442588d50985169632885a491ab335c47c8b7b0a82037c0788e670a1d188e3ad849102e6235440480f90eda079c28780b104160b5c1ca83130c4614f467d85450f1923563ad86eb0e052296058820a89871dec26188090ea71d6c2c78752912b1e1c2798a888ea71b3400687038b321bea261c64f083e32fc26180f91129130e327841f197e212c2a0449198b22b3a109c87f042508b639084c30e0102c6116875b0e061b3422782cd06ce1c243b881cf0ec2241c41a88a50ea61d6c38482cd066a3104058849100621e2c46a8e6f10112296116844f059a0d9c19a875b0e121dc40e78a470d3e26bc4bd8761120e20d467288a5109e009432680b10a1e3d1c6a383051c9a1bda381c22d001a000a116c75b0cce235c37d8599101208b436687030159235e3ad800d0d9a0d9c166822d11b22022116c22d11ae0c6428748d98eb600343668761120e139441285b120821bac44948d78cce08b428789b10e061e3246ac2cd09ca4104579489b8f16000a3a9c505000502c644d832f11aa00743a9836f01611d4e197875281631d6c37d8cad120a02c41c08bf491371d6c2a6889b10111d4e46a801d0ea6153470b47538f161d4a46ac5530eb63ca422a878b0cce1bec2cc8a2d0006228e08e820a9143000c105489b8b32385c00686fa912b05cc2ac80f688971094213844a8d8b0cac362487b8a721ccc536884a8d8b03c43c88e7d084a03ea30bc617148e1a9436246178d421a6430b480994621a64516478d94461a6450f477b94261a6450747098e120c5c4f84709862e113a287c9d70d32274a220c4410302005a220d0d5030200620d8c45b0361027e04f8404881f1b6c7ff440b95ea0c2a022c3e30c7a1cac3458c51039e))))) (q (q (q (ReplayFast.packedGroup 6 0x86c4b142db86560b6a15dc1030c4a3b5c4b9421b864a086a081c95f0206258c194821b8c72060c01b803300721d0c47b881517de2ae410d8b75174a185415d898312f61b3c35687210e4a196c4b584cd087d040e4af8321006e00cc01a80391692316c4bd88f711f22fbc55c8b7b16ea040c4c180c70cba171c356896f1ab625ac1dd8637132519562a18f588307060c4c38655131e1e244c5831b17a6241c5b881831e3d19563ba8183007200dc4c3831b169225ec312865512de00b437d865d0dfe260c5df83bb07de03ea37fc183130e18944b9803700722dd455c88f718b626b44af46fb8306261c4b180030c72259c39f8c7311ee16c455c91108cab1dd40c18039006e261c18d8b4912f61e3c35f862512e600d43a088f111ee23e45c38ab916f62dd45c7898312be171c32a8963000618e44b3861518e61b3c425825b1b2d195632e832b05b6180c42581bf18e631944b341838caa25ec00f898b006e00e437d818317491bee31289730c5e18cc31a896b12c60cb468146558df6195400f87750c4a25cc01b80390cb2000c10586ff16ea260c35683bb025624442e3868f0d261b9c1e0828d09f2215237fc18313151bee3c5898e8cab18944b9888712de007c4c586610f9a33ec4af46479e12076c4a7462d97fe261a312c58f12ee00342cc898e8c2f3f9c4b142158b96172410a45f9810218722f7c01f147d05a60b48a348bc318141df8adc866309e401080330bc109e613c89bf1a42446a13cc33104f115562a183f50ace2612009c733002513665648e5086630c6c1988740820b2e54082433191f222a488d42f38f462042028c6491c3e185c382805084f3007c4dd40bf8d1e1c8405f82a5059108c64bb85a312e507d6530908b0fad02162e68fc0807f00fc042801f03ea28a4118827909b2021401f82f283eb021401f81f505e70cc43b141f583ea021201fc085007e154c0fac5f913b900fe0428a29007e15242aa87b50bdd00fe01f8907003e389201fca19010a0bcc316875b1452198419681f517ae00fc00e827909b107d658981f50b8a0b842b583070c3707fc1e3c3c70e0a0efc30d45ef8ce61362287c407174913be4c3894d14f111c62e38a96887b154c38c443b8c8610f221cc84b1db110261f48a690a490fee0a18356878718e44f943bd85ca255a1a7d0e91d2e0c3210ac0cf0a4907fe07d873883d307a436e83891e6107062ff80830519046e32f8b44810b007c530811b010a0dbc0e08bd3120e13bc49689dc8383254c1fa8b030a9e197c71a84710f89046e04289f3149a046c52a86350382007c3328455009a08540ff8158842b298452686fb0f4d07fe3328455003e29841b7854f0e9e0c5c31a81cf03fe0f4c6be86fe83ff0b5c28b846d1b1e13542f78149072a00420e0c11b149a27cc3168a2914aa18d44e18955131e073c18b836f17a61e9c3b889070d4a0b441678835038235f208dc9f3149a073c18b801f14c20dbc08d8a290ee20564397878709b21db46fc411b803e29841b789f3062e02143298a4d039e153c4b28e1f0236296c37d81ff0b6a241c45888350bd60bd41e980b71c6a145a08dc0850ca6038408d82010231046e04286531c7610642e6815901c7029439c408593e6286408d89dd00860fec18e8085145219cc063819509ed021608d89dd14320fec51b8439003e298404280950429021600f811b13ba28641fd8a3701c6021434b821594c227cc18e80431386263c0ca836f14fa241c48687e30f56165c7aa891b052e000c32a40e38872007c5308a5b13e6046c4ee831d1432010c1fd8a37138625544c78811102e20545a88b7b10a606541b78a7d0cea36e42cb8f5512361a7c35080e3052e1782042c4390cb2007c5308a5b13e6046c4ee831d1432010c1fd8a37138625544c783c3121a230c43b808514aa171428788671d420f4c1f781e5035606fc21d81dd042a09941418ce1077a36e40b58a7d057a0d3a042c65914b6010c51b863b081a346c21f843d0d9e13341e9872311660aec04243c3803e29844f9811b13ba0c7450c804307f628dc4e1898f0fd22cfc3d5819506de0f0c7aa891b052e189452a863b0006102432a4625863a06547aa836f12360a5c02185c50a1e18941e9821108762bb432a43c390da2bac59f84390cb2007c53089f30236277418e83fb0c8e171428788671d4206ac0df83c315da2e6c10546478f561fa400f8a6114b627cc50c811b13ba010c1fd8a371386263c52a863b1a36328c00186d30ca910e621c862c8c4b191c433860303ca223a21cc7030b8e27cc50c811b13ba010c1fd8a370c4a21d421c86ad0256397c48883d3087a18ec2618a548c4b20e438185c713e6046c4ee831d0d5a04ac72f81bf12220fbc1fb8aed0416425c3124703803e1c0c53044398806103421c8a548e0727cc52681cf1836046c4ee8a19138625544c7903e8cab0dbc33a8dd101c6212208dc11b07f6007c53081f50c9a0dbc32a86ff920e1d8232ac3fb14322244179903d0b8a0f4c72a886683eb28dc00e8df682370cbc4c485531c46115400f86590e2a2984058815905ae264408d909101da17540fa862287f70fec2a6865514521bd627881a88cab0fec281843687f70fec4ee89f3064606545148a19008619543f08d088cab007c5308a29164e34da1fdcd5113e628644ee80430806) (q (ReplayFast.packedGroup 6 0x196470689d10cb2047467d8f2f1439047600f8659148235344e8811d06c20ff45158e6f143a1f643b043fd803e290408e83611a9a27440ca86590ea20c546bd8bd5147a1cec49e8b1313ce0b344cc87a3143a1f844278bcf182a246c75983050b2e030c15f821900721bb426885ac823b082c1fe811d0ef91e9639d85ee8f4317bc520479f8d5a197434684bf0e3d0a2e095828a8f3b37ac10d409b832a0c8c33a809b020d00ce16c803288d315143cc8dd5085e0fbc2b8442f81f603dc6f040d987ea11a423684c1085e036467747998f320fbc17d479989e23d043cd46478cc6160c5ac864683ab020c37881d48e9b01ac3a64519929e146449247958b26327451f4013823213c410080128d830fdc36047918d9e15aa180c0fb060202d23c6c067051e0a0c499444b8b8a112a020c39d00811dee29786068ec7164c4f9475797da05cc63880108ea7196c784470f85ae1c3c00846c18d8218223a1c955128a1b444a4472789e612546a847098e4e234438447278e12006c0a0871180fe0b5c387c39507c91c260a08b93014a0e547c9470394be29347ef8a548dff29746408a488df7093c42a825c8def17242e583fa8ddf327c05a46ed8d421a7c01c46c79466433c2c7800d147d1b161b687a48a1f08c401c4279843200e200ac01504f2143a277c27909dd011600a82790089028613c8015014112f613c80150979114e00a827908a5195e00a82790dd90f6e13c801507b50f2613c80150791101e00a8279080d190e00a82791f49039613c80e48c5b09e473d462584f233b230bc015160d185613c8015191917c613c80150be1181600a891c8bfb09e400a8c7c8b4f005456345a3802a09e474d44af802a36fa046c0150119018e13c801500c511d600a86f6887f09e445f441184f2104221dc2791f0510e600a8eec883f0054740441984f20054619434f84f2005423a432984f200542d34327802a09e47564321802a09e47724009802a0022179c0150f390b0e00a8794857700543cc4231802a2a3a113c01504f229da10dc01504f21f1a10cc279002a1f0a095c01504f21e8208dc01504f21ef2038c01504f201c2082c2790f3d040e13c87be80b309e402c40db84f21eea043c2790f7100e613c8c5e806f25c473589e8806b1fcc5258a27035e1b0c2f44033861e036c1854015810e261c18d803312e600544c7800d12ee139404389871e0238ca019c087130e04ac4d68034802b021c4c3810312c60c940828087130e00d42cc802d12e6040c4b18325002a25fc019803902363b642e2896b19ae00dc47b81bf17de10ec1e986450c0900de0438987006e00cc3218bb719ad046e043898712f63dcc31f88f7102a3a4a081c01512fe040c2b586cf0c9608644af86c5006a021c4c3831b0b8a1d044778b211a9e08c484b8966820700d4081862512e62d1c10c895e8207021c4c3897b020625ac31e8035002a25fc08d831b0e7e23c410c895f065639f439b82cb05ae03ec4b38425077e0d7403789731672262c2d1857912ed046e0438987023604ae10d895e823703c408d4103802a25fc0fd8657026e040c20e8419025608644af832b069e42442e88af48433021c15d412b802a25fc09b8087130e39f418a832b0209040e00a897f0cae07ec04389870c5232fc31585cf0d9e040c2fe879107020cac3bc8dc712bd040e00a897f007a05ca01ac087130e25bc081895f064e1d0447c8b7b0069040e10c810312c625bc00a897f11ee23bc5f78bd1095e07844b5812b12f6192c362412b810e261c019803902550866043862c8207021c4c38227162a086404389870206190c4b5862f12de00544bf8bd1095e0aae20f8cbf087108660438987044e0416082895e8207021c4c38325010e261c3a1801512fe00dc01988f111ee2d4440a8219037e3a4c7a78102806b00cc01a8efa844f021c192898683c3195c20f854b10f504ae31e8ef2810f021c08dc62512e5021e00a897f006600d401c811b12f604ac70e896b044e257c04389630c8207844b783e30ddd078600a897f025639d2043c227002a25fc095808703c1089e00a876d12fd04ae00f812b0a8a15344af898b19f625ba095c98b002a25fc09586c712c504ae3c5898f023625ec00a897f0b2625dc09586410bba25aa0c1c5d101ed04ae08d897b006e00cc1798fe6823700544bf876d12be0aac4b18033006a19d43f08b51003e040e5e9898a802b00540c1862512e6040c08d897b0c6618d44b58a7512c5046e3128973002a060c081811b12d618ec5898962820700540c1803700720b0c2d885bb0b66260c4bd86ad02061854367865902561c843a8874f044e0a02161c037006644444618819020625ec30b9111020625ec4608875002a060c3128973006600e41968b4d0eae25bc779896a820723045bd810312de00540c1862512e600cc01a8e731626257c54d8962820700540c186251c8e25ca00ac98706360aec4af89870206263c0c1803700722d244bd874111ee2fbc55c801512c618e488885bb1366260a00ac1830c4a25cc01980390656197400a8ed712d618dc888843f0b76133416189828577261c10dc327020b00cc01a81950209040e10d810312d618dc0c18037006600e439e88f717de2ae421f8b75174a1854266898312f61b3c356865d0e3d040e312897302060aec42582db0437) (ReplayFast.packedGroup 6 0x168c01c413382d2079c09940f38c9a05a44ed81e7149620845308951040e0134442831921e203cc50281a70a8a13c47378b4f1c82115c50b823706c617a41e983e10a4a261405b8a6903de305404c87e1170e0f2211bc16913b6069c2a2864d169e081c0268e6f08ae285c27888b516f605e406f853a82d310f41978563046e05a42798c730f9203c40d34237904241b20b4c5530dea20840b48a6083cf079c0d341f78b8a2a345d082e1060e0f1c07d41e7846e0a040f389db0b8a196410781f70a8a217c3ab41f7904229840fb8a2685031db411bc659041e00743cc8b4e841f208420a41f78f0e338c10541a7904201ca0cbc00d084105e6021867482c317241e0860082b71cd423a412382ba1102019c0331bf21e2c0454117818203242874033822e003401f80330002082a08bc00d007e00cc10583870116199c08b801d060e06640fd842902b6335430d8628822f0cb4045800d0cce00fc019820b070e13cc59d8e05009e07dc08b81610b8e174c85886671676013c006803f0f46083c48986b3058e1de411c86cf0bfe048c642869082c33d14105800d007e1ce40ff84ff091204846f186cf0fed045e3338b3b1c0a013c006803f07f6056c0b08117208905861968667185e1c4c0b0415b87f6003401f815b208a1714214415b801a00fc08bcf3319b100ce006803f01161e1c38484f302b60fec16b8c7300661c2c0b98455022e05e4654832d12b606dc18684c7070215d480f81431202172414041798116003401f878702b600cc3858455022e1c240b984f318e6112c02687c9062a1d2c0d38178822f1e1c2798709012e33242ba84c7112900ce3c384f318e6022c0ad8709032e00cc3a387490e2a045c32686590a4a1f24058842c8067022c006803f0f0e056c0cb844b09e631cc22a804d00660c543a581790e62019c20481a7204e08dc0a18a88834f411406c9047012a2fca0bcc36f08960fec006803f04ae069c2e2847d02f206544e740338f0e1154006803f02b6065c2798c730eaa0acc0db803285670b5c27982b3092a30d42ba8b930a360f3c7c980b507020c2431582e997a6407c48042b385ae025c0a185cf1bc1065e3c384f318e60b5c1fd8709001a00fc333832d167638144ad804f032e025c73e830d07020d041a6901f0dee2404140c611208d065e2798575172612fc091415b89e61c24174817f08ce1acc1298d6301371a440a1848702920042045c15b01160fec5ea8df90136082c3c3874f0a9e065a04dc08b07f62f545cb408b9b0e112c337815b0116388c3a8874f0566153c1b7809b001a00fc12b81a702f23c340ca847d0b8a0a04433869705f23524227820a88fb13cc006904500061af4105838105ae1ce412784758b92050c68341a7a08e025432087a68137056c6fc87b704160474045874f1b0e388c159844b0f461f842a781790b2a164423a8f0d14160e0c021809a8117056c6c381a7023a2f4c48388911c1a05e40458a1a834f00340d3447582f2229c4e7444b82f227921fdca3102f316642c7803f001a04720adc179007e16646fc862f0c9a1994333865902b600744f28a2d032e20243d341798eb6003408e858f0f6e082c32686670cb22f540bc8a2c860b010c182809b8506026a0cbc70909e60ba4233817f0d66094c6b181970d220fec6428d2c81ab035439f421587ea356c3998214863f0c7c0e78b351ee5107633484d708d90ff61959091061d0a0e3ed821a846f107426a846a846b08d41418236823b0ff422589e7023a28e400f8a4108ea1b343d344758896279c08e8a39003e290423a878b0dca1dfc05e8397041502f618b80bc87fb0474225847513ce28e43208a0d12ea274461b873b0bde0ff223ac44b11421cec2f78a41023a28e423a8a1d0896279c0e7831706de11f451e86cd016216d464087a7009a241c3178641116220d45068bcf0bd60bd43a783d3016e145a23ec73b0bde00fc23a8a1d08fa37e42788f45034111f616b89910896279c08e8a391482283432087a70d2e188c2ea85990f3628aa23ac5031bf21e94520847d08960cbc5eb8665086d112e6c3844b143a199c3c587b48897047451c844b13a214dc6d78a0d07c61e945208efd0a9a11d229bc44b13a21e2c29b8a3b0b1a28340f08df88b1b1e94520853714762f4c48388910896274408e8a3907c61db459e45378f4a290408e8a39127a16cc29b8a0d0ab618cc35286a307c62f4c48388b111222ba40e485fc8a6f112c33589d08897031c08e8a390e76112c5068ec720261e82225c73b0f42031c8098c550a1228ac3978537062a0dbc7f6411d823a112c3c5803e892324b42a68dd5135a10da23ad02d1455112e32c844b065e2f5c6fd4469810e11d2225c661023a19643dd84690b8a014422583ef002607fa234c7bb13a212442e584691bf512c64888c6a89231e9433087751476000c1058a4113ce1ee451e865909221a5c53e890719f216645158f5d0d9614d431d8a0c892328ec0ca87a514820dbc33089e706461dd4001820b0f7228f435e838b0922196449e8d5b0c0228341fb83ef00861664515879b15c607642c680df00da12c433a814b04321f843768cb88f73171c356862287fb0ff452046618cc21dd43dc87cd1bf11ee63dc87bb943a1e9423e8a408f7319843ba87b5865a2d3c6fc43fd99f6287208ec73b0f42))) (q (ReplayFast.packedGroup 6 0x2ad200ac1d3023a28fc1a088ef03da24f44788b210b3e00b451d8a63020e16cc18d8b49015228ac09989fb05ae100c0b786310b3a089c47b8ab9164e2e0413387fd05a20b0c00a83af0762283407b85e915f60b9c16c4267927a0ee421c82c3143a264404c40a988220b4405441ed823a28fc0168a3b020e18c40e9834111de2c842cf8a630b3a089c478831b0b3207b400280071f0a1adc3fc41ed83a61dd46fc811d147e00b451d8107068223bc590859f14c6167410d8b11044e23ec3d588f7157223c45c38b81063624f411982670d8a1de419481ec84cf07941a088ef164204740e9802d1476298c2ce859f026627ec1c082d70f3a0c4c1858207203108ce31885b30636376c10781d105a21ddc34582c307622e9a0b7c11d147e00b451d81070c62074c1a088ef1642167c531859d044e207447b8ab911e2231c5c081330eea28f435c8c9105360d22083c11d147e074c1a088ef1642167c0168a3b14c6167410d8b11044e216410c87af11f22dec47b8ab911e2231c18d813313f61dd451c8df904661de41c082d704ce28f42dd82b313a206541e083c719222dd431b8403141a0124637853102de041a1e3c1ed0346001c41943c1840e18e419988ab19210ace08e8a3f01e235bc18989e703ca18e4648426785ae1ad45df84fb10960acc54888710d4e1c2c614423383a628e43ba8df9005a28ec09989fb0d9e1b4451e86bf0b8e1a3c12d8232805b074c3ba8df904ce04cc4fd8381005a27440788d91109604f2016c52b03a6099c1c4811d147e0d042cf88f916f60c6c2ce821b0fb600b45c783d901cd00b61338381026627ec50e802d07470b5c6398aa70ba2173c12e80f71dc60c4a133c11d147e074c1a088ef1642167c47d87ab11f222a45bd813313f60c6c49e86c50b321de45b68a2b0d9e0c044e881951ba20eac1b584bd0072099c08e8a3f127a0cec50e430181e204f44258d911e722a8209ec0f105ae06a42a084251e72393c1898d9102220c0409e88d286770c6c36280fd032a2e3c6e883ab01be0dac14c807b064e066c4254267981a1ffc506408d870e02341d187eb010e099c19d43918ee60d6c59c41d383a629041c88a4287431724224439182661bcc4fd434d85a20aea0e9c11d03a50d2651e85bb1486167451e86d10ef23a9c33e895920d20a841db847910b210fa183c42707410ace425825b10b500b608e8a3f005a05d60ba8a40805b3d7408e8a3f068200b43c4894305660c1a18ecc9b0c05005e0ae801683a728fc0bac1751e29063e1b78053031e3ee46db8899059e20a440081d283eb198c0fa429f819e0cca149c2d70c3a048e0918358815313a44034069823201a41fb852714d2363c054835284231a8c0434175823a0c6c51f417182460d42099c35d059a0cd408e8a3f06360c7452184a502da353c5b6809d074e0e940b884bd0f9e0d044788b87107e0bbc1a78ebf03260654790409d86ba0b34428884f106a20fc17783371d7e0a7c0ba809d029e04ca0b6c35d059a0c6c48a8913123220d45b8883f0f563194177873f066e3afc1d3900b074a08440a8829302da20b21a0c11d17fe28fa18ec11d147e0c6c3a088f100de0b7c520430793f623c40378a4105be047451f831b13f60b341ae88f1170e0bbc47d87ab11de2c8441f8a43094a16a41d283a71d7e0544046809d1e490b7e16f8ac485b3142c50e413785ba1002028c5c505b2014409b8738841337e46c5820885b319242e283f5060e0b6472b43078b8a1ce4028c31d0ace0fd42678649182e187c67889110e6e17145d78697060e1afc0288c03068214a402d80030c3a280c2fd8a0486831544199431d8ace0fd42678649182e187c4de85c5175e14541fa894b0e0e034c3c143078c92171420583f5099e192460b81fb0c3d06e60388390815f14cc3c2868f069213c4347868d08fe06e42fa83ef015e150217cc5b3174a0a8c3ce42158aa2085216fcac100810ace61c8e4a80430084012821c850301c441741dd8b961cd448881dd0dee1d32126c527016e144a11bced705b6212a107c63104e609b41e640eb8a863c12058c01d01d602c20f3c4630a46079c29241f583b63c220f3c4a90b16057c55841a18d1e31fc392416987c6190463640ad815a1e2c056824d157e0b7a056c03f015a164c08e40ad807e140c00e87870416000c8708791015904ce096804d8fd6089a01ac04d006a208420a85dd00e50136026801d041d00d601a820e81e720ec5134035942e013451381e7149600743c3820b059a02b44f890f10c8204cc52c8035116e2cfc079876d13b60c7468040f3a0f203ca099c1e71496285c410804d015a27c432090f10f0e082c166801d144e1b0c53085cd215e0c5c1ae895d1afa20dc4208aad066e3a7411d8697098502b600e8199015903ce5258a59035e1fec01a409b85ae14f438484f3151619fc6c5817f1e8a251c129809a809b04cc51a823703ce292c2a288210e32199487880f30ed6294c4f8863502d2013427884151aa22b8c0d087ad080619fc7a28f3d03ea145c45d83d3220108de0998a350a8a1c644f8816913b6285c0218d5115c6037c33a87e517de100c50b80f314a6079c52589f10c6a15140b489db1e7e0f4c2b841339042166453040f382d2079c52588210c9a04cc4f8804d01e6190450b854f12ca387c22b8072834f) (q (ReplayFast.packedGroup 6 0x2d4c524410b872e3aac16b800d0652005c0dd81ad030203663788cb081630f9408981708103020416b8397061a0cac18981fb062a019c19a8eab0d9e1bc4008816b016202543ae890716e21d041b780d88163292c0588a5281b3003c00680150eea297452b8a49159e29444ec875f16a6065448482a911960a741bd81b88103003c16b8397061a0c5418981e500ce042c1029041036a0d6c75586cf0102295c5248a5113de1bfc31a88bd120d020682080911be623dc55c860f055d019e06c82d7072e0c4c04081b50e1a0ab412f806b00ce0b5c1cb8313030a08941e887330b921bec106801081030b5c1cb80d9062602040d982ad068e0f92040c2d7072e0d640ae80d90102252c09182d7072e0c4c0c58185056a3aaa0c5c2d7072e0c4c2e581ab0639061608582048247003c0ae894b06b60b5c1cb830d062600340fd8225065607cc110860906fe0f4c0918185023207d42ae81e6830b00343ba86730ec2241c44885071c01048e425853b1d56150422286f1178103661cb82d7001a0364091835081b303641cb82d7001a044c0adc2b11d55044e1f2825f00ce110206cc39705ae003400b825501b1005e7f4801681b33aac06c80f90de2004206cc0811d560b5c00683970652017418a809b0e8223c45a8876106b62e7c37881810021026e00786c681033aac040839705ae026c06c81131ece0f92089c00d0882019c0ae8c1f0e1903661cb82d706261bc454f409b81020e5c16b800d0136005e1a8801706b1026e04082b116b502061cb800d010201fc06c818105263aac2dc870f013606ec382870b0c050366755800f05ae0e5c18683150626079452e8a590d9e036412e81f31b2227c4529863915ee41a206cc6eb01020b5c00d85b9072e0c34189807f040a1c1464d8221032e390c30440b1801e1b3c52e830d06260c5425d40ad801e0c0c52e40618ba6358c089404f80fa06142ba892b0169010e019803517fe00fe007899e806b23c447d8b510f562f4c37e834a8067281462c81d28063081c2d8817513ba28640ca8c5b11ee23e447d8ab911521eac1d58dd10d8a09bc2a0817512aa100c2138a550c6e0a8c16088291546021a00fc9ad13b900763a08174801f003c282804f0416000c01f801f006a02b4027820b003a01bc42785931e9638da00ec00f0c9a07e40fb8d86801f007c007801d006a1c642a28032803b007402788a0803b003c00e854500c100760078c371af6199c0218060801f007c01a80ad009e082c39d801d16c60b3400a8907106a164c0ba878b0162273418c80d909ce003c01840d9803e00d400e873b002a164c0ba80330f1615246c380428163007c01a801d015a02c42a68e0081631e2c00f8035015a013c10584e71dfa069450f408b801a0052030c01f0f16022c01a4043809e007c01a80ad00c2010c510854509ce00fc868804f04161244833806f109d010e00f803500860184027820b0a8a139c0014043815a14ac027820b13c6282431d8b63120e24343f187e70f5610dc4e683230086345c0c5830480c3007c01a80ad009e082c03089e3017a287a030c04f0416018444d8b4c80c3013c105801f006a01bc3f082eb065e0bec1e98ae301be02c403089eb13aa05e450840b193d2274c0bc8a0e80c3007c01a804f06de082c8758f6508be2f54030409b835a1b8204bc8230535013e16b81ed050e13cc027899110f2026a027c0b1050e007c01a804f012e0cbc16b81ed09e61ce406c8d8f078a00ca06cc01f006a1c9c019404f850e0b5c0f684f30e72013c2e5815a809f0a1c006801f006a07b416b84f30e72171402780b10f3217242e58143007e0e0417f901f016a240461a851f01a2252c3b088b306b6077204bc0b11c6a0cbc14382d703da13cc39c854f0e62019c20480970b96171432f81430e4e036204bc2b3050e007c01a800d016207b4197854f0e62019c11a81ef05ae13cc39c8bd31212232c29283d3037606dc813819b012a099402785b1007e1c2419a835906260d4404b8539050a2a4c20182b907aa1b3c148859f0b3a089c40e82450cf2293c52389ed0c6a2a72159c287003e00d405881ed0a9e13cc17f853b006508d6058832f03da153c14384f30e62019c2048e3505ae1ce438485d70286194c7c9839305fe0f5405a8c350a3e0f7a058c1ed0e3a013c16b828703da13cc39c80b10a8a2d3c6158525130a08d41e58619085e3b740f742359aa207b2058c01f006600d2027c287003e00d4006803f03da0b5c702832d01620e043338455169e013c11a8e7d05d108d61848097046a2e4a058c97d065a0a1c00f803505ae07b427987391772023c18683e502860f2c6a880b1012d059e0b3837e850f0a1c15943298366048c0da41378baa04da16cc4f105ae264423380f6856700fc2c980148493171463941ed803e00d40568787050e161c01f41d38416280a0bac03f14bd05be3a0802503a207240e7876302de23bc0ba87fd0b66164c52a417591f61eac4788b8709be12bc27584ed10560bcc3ea8593140e0d7444c82ef032a064c065416f8bb204ce2c98076823b1c2c582410786363ea2016c0870c41005608e8a3f02ea047451f831b026627ec0e9834111e223bc5c08b871642167c0168a3b0b3a298c113881d020e16cc0b7866f03da3f7c36786af04ce005416781c90fe2376c12442678baa) (ReplayFast.packedGroup 6 0x16047b841a58862084a0cdc4ad02e9065e18d803283170c6c0ba41859b8a013a0c0cdef02e905ae07882db109605aa0b8c56d002905ae73e8b5701f5059e2ba801481d319440fd85a515fe2e841e5873501d1059618d804e82bf132454f8701056e0c4a0adc5410982302c215414781e20cac18741318b92172c07b400f801e0f02093c00f0675048e0078f10823f003c14f4113801e3022085c00f0e0503ce007879481df003c0e6407b801e01ea076c00f09dd03860078f4c819b003c25040c5801e059205ec00f08b902ce0078ace815f003c4304093801e4262048c00f07f1020e00780928103003c754407f801e0cca035c00f13dd0186007894c80bb003c52b405b801e1e3a027c00f14b9012e0078a148087003c2ae4041801e28ca01dc00f144900d600789d88067003c528402d801e292200cc00f14ba00340ba8593002a0064367817f094211641c0836f12090066007800d144a026c0ba8593002a00644838901112220f4016800f14ba280c1b0800d02ea0e1c2c9801509f2000c84c8d37024227642ba84ff05b6066407b8237163900b627c80350bee00cc0168bf902ce13fc0528352806b1754133889d04b60b741be813b06ae016c72c402d8bee00cc5fc816709fe02940164033827601840a1402d96ba03fc27f804f002100660078bd314b90036007800d002a012c566806b003200b4372803314ba2924519836f0b6613943b08907104a0b3475581d28067003400a8acd00323164444402d801e0abc528401991720064019806b159a012c3378207001a005462c8951140a292c52982cd06ba18c42d9831b1e261cfc47888fb17022e1c41f88070b7a1eac6ed8c6509be13b40e484af0462207c41587cf219622640ca81268033003c019806b159a012c006801514ba29244d988b9006a0064016805c806b26cc4d68018805b003c2188a0316c6242c45489071122240452885b3129a289426f823713b216547038507201a06541ee80c5017640542d78591110600b410c8231047a0b4c0e381eb0fe100ce0198acd0dca003401a80830076010412c8bc50d1e1a442e98921091501060258acd00d6003c0208bd3120e20d45b880431492114450140439be6405a020c00f14ba28145258e2713e100ee1ce80358dca1e1401a8041001e01ac019804b0dca106c26284c10cda1a44391827b03a900d63728eab00761b943c2806b159a012c0208043006a1502021c0330dca1ccc425885b0d1a094425f81d4806b0e040788081213600d4048403b801e1b943c283810efa01ac0198acd00961c6c336807f04ce00ec07880428103003c4f789d9064602ba01dc78500820e0401d804280ff003c33687851096421c5ce80110996121407b406b8dca3aac01981470dca17343478acd0096003403f8681036601ac66e8e3b0c5e1944040809b0e7a02c64788b870f46333a040c84b1f961e1203fc00f0b9a2b340258c031efa0384317807f14ba292450180bd13dd01fe3438a051496285c4f88d530aad00ce00686b3117200cc69f871506be03843408ad88067003c006801500962b3434b88b900661b1c2fd8a05149628d452984e50c6216cc1668fc88067003c45c89470d2e2b34025807f016200cc528800f1172280c0258a490d2e01744ce823713dd00ce0a5800d002a03c413180b30e6e0b2c07d80cd0066152c43f873d11e22c9c5a8875d149603cc50b40338066003400a8a6b082e0c6c43f85fb010216cc52540cd8a8e034c4d240b384c61ce42998d3510960b6c6f98bff0bf612e44788657149502c600788b90d2e2b3405980cd14ba28144ed80b118b5033634b89b30eba241c5b88bff003102ce3728fc6816323c447d8b510f561e5c08f407f80fe26ca057c00f14ba280c45389d881033f2470984df144d01fe00786e5159a251c45c87330e6a17542e980810d061a5c025871700fe1e142658381083603dc255853b015e02d4090815f0a4e157c02e826310fe0c6c6638cc4815f003c06880cd0abd020664f81310f0a02d41c080cd008501fe34285b10d2e2b3402586e5002201fc0078a5d073a430c181407f801e004434285d30baa1a5c02586e50eba241c5b8839d01ee430c7148315012229245288bf313dd012e45c85c70dca1ab4346807f001a012c32d860303820eea025c5c70dca1ab4346807f190a077c31786e50b8e1ab43468081190a012c03f8ec30f12003400a84210e7a023e4788b5116c6380a040c6e50f0a0e5c37287851af21ab42e3868d00fe17fc30186071d3e196c0578f488097003c02589d9032a003c372877d0f1229743c2838106de0c64154404b8b8e1b94356868d00fe020404d865b001a012c24d84bf02c2122a025c54b0e460a9413d82c9009611ac236841b0519020602e809a80ff1ab4238405d801e1b94006801513661e2452e87851d5626b45018a2506c21d8426f89071122141c1e9874501dd00663c486e5001e1e1475583811351005e033839705ae003400b807f00ba0c4c0fe82ad04060d441ac80b302ba006202ec01701060e5c006815b0525005e00782d7001a0e5c04080b10652017400b81bb011e06b419980ed041a32c206cc00f14ba295c4dc8a48811f023c0858b9e811f0e5c0478eab0d9e0c5416b800d0652005c0dd823b035a019c1ad80d901f2044c0cb80950ec9044e0078a5d14ae)))) (q (q (ReplayFast.packedGroup 6 0x1dcc06e865d0136164c17b86090c0607cc1f585cb026207c60a180b4837b05d404d859303e6080c6398ac3046a17240a1415782621f22032c065007626b404d412f859a074a009c5c50c8a004c6394065800e04bc027810302ea026c165802d00ba1a5c0de815704ca09c413a826b00ca07c44468b2119b200cc2c9820b83e6339a0f8c72f0d2e141c1e982610e5e14240198cd912321eac171827280cb05d4397872d059601741c083890716393c6b780f1062a01ac18981e50c3e0b3c1688f4f0066048c0f8888d101e141c032821683e32bac462859d16ea19f41db80ec837b1cbc39682cb000e00b402e848f09261264283888d164223142c981f319ce00cc0918cd91a9e19f41c081d3034f08ec728835082af055c092c1750e5e018416682d1024a016448a88911a55055e0ba8061070e0e241c582d1059e1cbc39686ab00b2233c695881b0462168c10c888d048a11cc462867c825f040c0ba809b0e5e001c02e80610d2e1d6c350869f025e0cd416782d117a6241c4808891164234ac2cf81250b3a0e24190412f80b605d401680cd0d9e048c70785c50c8a1c7c5f68e52820704043ad872f0e5a113400b81d282030b7c027405980b206f2059c017051900260a1820b0b921ce2003c0070e5e00240e9829300ba098c0ba869d0d3616d40308101059e0b440928915122624644488cf9118e1eac28482e505c603240638117073e0e941d38103007200d42d1882315c2166433e804108ee11cc1db80b3050a00cc80d8b74824b018466c87790b3e2db415c812500661b64142859300721fac17d80c906da04bc0ab884e824b1de436c81248347080c03641258b3e2db4113410182ea1cbc03082d107160e242ce82850432046c01c87ef1a5603241b688910f82164c097404d87160e2408085930b3a01340974101818e0c640ca838b0712314c27b859d112e0cc41b687ca800f00240e9829300ba098c0ba869d0d3616d403081250066048c00384e309ba01040d1838107120e2c16b81f1006a06540d38319018e1f84080859d0506039a0f8c0f11ade393c189806b062a079431a81cf03e2342a0d1c293000e1384271805d0b6a098c0ba8009024a00cc09185930d3a018466c89151226224441a8cf9118e068c03586350b7e342c5d382bb103e21f414d8acb096e20ca0d1c00903a60b5c149800709ba01041318175024a048c01981a3046e0a1c02541a38526017434e869b00c20a7a003c26302ea0494019800900ba1a742da8825122a33640ba805d0066048c2ce859f0b3216d440388bb104a23242c98389044e086c40e886905fe09140d1800716ea3244319841285ff089c42c85b5159620cc00383b712b22dd431a879c824b098c146809b0012074c092838103e60e8a092c29304c605d402e869d0d360494428891505f5069e5938b87034d0bee030877916da0ae436786d9050a00e413d90288573167c2d18778824b07cc34e869b00c2224441a8125053f00d40d3c0c7063238bc680802b0072178c20f850a824b22c42da8ed9009605ac03581cf1ced02ce0f9813c812701ec06f8b8e80131764149805d04c605d4059869d0d3616d403082cd0136164c2cf859d05f60e1c0498835024a069c1138241104a16d427184e10012016408288810fde20cc096829f1199002627084e30b6a0d9470883370392210c00488cb110220ca0d3c835010e0ae470881c90871049641a85b50db2209475d84e305fd024e0f9805d00c221044648093066e0c0c1b281a6812707cc19a805d00c2090412182270872021c064836501260484092823502ce03b410183af18ce09ec7bf42fb82ea16742cf805d0b6a048c17d4303867e19f4090846f02cd0bfe030822701da021c0e48e1085f7353c1c3835d122a244c4128ebb107e138c19b8241048603b2175cb8b12ba00d40b5806a8573032444888350a1a178c708429f908a0cfa149c5d9016600ec131869705260a7c0ba820503de176415c817105ba148411a838f05590ba603f830e85bb320c8718234857305d4102877303de149c29182b903de03ca15cc3b5216e08d46f8815d192d0a7e102877302ea394414f803505720ab216dc2b30a4d0b4e63985d10b9e033a164c55116e50ae610281ef0bb2151c0d582b58a420ace1da8170855f1744251429d840a07bc14e42ad8b320102152c14304690a7e07e820503de05d414ec599008206ac0798235093a363c077429384c60a362c98174850f318c31980411a1607940a342858326063413c427b862a0c5c074806a84c7176416f80b2817702ec0e640ab8156276a12ec5bb20363f4212dc5bb0da62c6212cc4df1f461d82014c63d0051095632881fb060d07b637381ec847b158424540158ae6005211ac56f0029089685f80148287050c00a413982720052110c5770029084e2bd8014841b15fc00a4135826a005209dc13b002905060a08014841715a400a42058af20052101c57d002907f6243801483f3122400a41f78902005203ec07d002907ce27c801483df13cc00a402180421892050c5ed014107b62e3879e83d713d420440ab8156013a0f3c65d07a1045e011811683bf03ec1fe41dd81f613f20eac02707b507360138642838f41cc0ba40eb8a5603aa0e0c4f10a6906ee16b861c836f172c2d5416b865605aa0dac4f10ca906ce375845a8357) (q (ReplayFast.packedGroup 6 0x34c0ef410980e21b7a077c2050d5e1dcc1218e5081d3081411a813b03be0dd472883f10411010e7ae804301de04240ba818b05fa281c526801d11e22e1c632816f01d1043e0b5803481df010c077810902ea007c5268a1918b618f447b8ab90b22043c52d8c731dde0b642d88a550b2a1504201860d05460a2a087c10902ea010c00f80ef1432316c2c888f11702293431e818b02171ae40ba8c5b11f61eac0ca8a4d066a165407b8a5507ce043c0dc86d50542042a087c95507561b1401c84bd04320a5408540f798e6174407b41098b2603ba07bcc730746173c1c9839501ee3c1c2a040ef808603a6102822d046a05c42a38d8f076a03ba021c109008603a40ba818b05fa281c5268bff06ba23c40b7843481d3164c02140cf865603a2021c109040a010c12b817503160bf4503835d05662ce2021c2050212386c357877306b62d7c0b18379192e09fc14482410a4e148405b8171008607e40878111019e1754498870b0472000c60e81d3063632ba12bc09b021208140eb804305b60c6c10281d70a3a034c49d8205088e0b341c8410982120704102410982121abc3b98e510486095c2c78a3684af164c121c1f7002a050e0a1814102fd042608482ad02e904260e0810914b60c6c3a088f1149a286431e85b5146e23dc55c8b870486077c1ad8257016e0b6a12bca4d0056337c4f9807714aa1034580859b05f104262c982db0566088c18d874111ee2ae4477852102120444169901f07020c440f28257208e41143bb81a51a15090e09d823482c7058c0ae8527076a0052120c3b51dd61a4a116c1ef0569088e6c78234843f07bc0ae8234822b088c08a4217870e111a0ebc1ef03ae148a0efc93b0ee5075e0f7817105ba14820e0c58f0bb506f6526839914a906de3bd852681ab1804303862f037e03520d3c595044d068e2a184f107ea06d433181b703821724863853a831f07f40b8418d8cf619e436b8478828704ec0bc889d028505e60fc85d30d1904b6346837d03ee01b2092c1f702e1047e3678d42820304ec00a40e3802e281206bc6450b8a05cc449824718e2035c84784231d9901360f98c72807f17143228756807b03ec08f90e6800f1dcc29785268003017401e80330b7600040ba808b009a0b7c0278007008213945794007800205d4003805105be013c02e869f0d42013434b802d05be013c030801703a62d8c483890b121a20d445487ab01c6081c4d68035007e065418c818f070611a42d740e3809e074c5b189070fc60d8403583170ee206fc3a983a1009603ec4d68035007e01fc5fd817880a300040ba8101009a00040ba803d011600ec02e80330b760dbc12c403d800e00b42e2800102ea1a5c3228ea103661bac300824700a2130401e40518f1a1c8c10f861e807b110c729400180a2001c000803d03a501660b38235093e119201ec02d0c8a171404d859311ea07cc071400180021a5c003802d00b2014432585c5007615ac0b980b50c0207ec17083bf01f600f40ef8313006a0e0461d8b8b03a501463ba804d000e00b402e80610d2e04942c9812d0136055c027805b0d421a7c32e805105220b14394818d099a0d6c3b0859d12160a146a040518eea048c04d802d0b26055c02781a70cba016c11682c704be068c1ad890507020b5c6b780510069069e016865d0169068e1b78905070234620c6c65d0e5208b439082b705620d541a8813b0e6a30b40f3415783e6052e32e80b5025e04ec0a185c902c218040f384a902e104be32e823502ce08341018161091a319c03684bf058e0a3a096c1d3000e013402c81250b26081c02e80330b76048c3ba803b00c2353c1c389151226246475d8825107e1eac066875b06ba138c19b8339048209ac121841f0576209c46787ed05821aac1d48055031a04b2092c059000e00b400081d30136164c06ec1f318e6093c2e48143046a03fc06e8dce81ff07cc16b8c73049e002407f870f18de059c20d85f481e736cc3b780dd8406394205ac5cb0b4102ce2e483ef0c01016602c808080d313c472e4065891e069c753405980ca074c02c804f01fa1a5c2c98205053a396a032c05d000e00b402c804f0632065434b838706ba166435e8041006613c42e2847b0c8a18045f683ef091a03ca02cc08100ba1a7c350804d00a30654030836f06320aa47f6859f0b3a0e240618278809b0194081804d00b2001c016800303a601fc009809b1eba055c639401380a2004a026c065006a0164035832302060654003805d0076000c0638069009a125c24c8b8c80d309d413b8bb117cd01360ba8cfb05a21cbc026812480b3019401a805900d233ec01d4069800e00b402c812f02061d6c02d817500ca00d40ca82cb00ba1a5c1b782cf05a20c6406e81d703b602d41bf806d08f600cc35e838106a601a40598008816b0464030814b0dda08c41d780d100f202d407b809a81bb197402e83a10ea63a8430186c10066172c1ff86bd058e0b141c0806d00f20f9202cc10300ca001c0168697009e016409781750cba037430186c11ca21dcc10285190b1e01040988fd481bb076c4a787731ca2164c14e4059800e013c081817500ca00d40ca872f059600b4030869700760b3418c80c703a603740df81db03461dcc1ad8e5105ea123c41c8b871666213c6958be700b1068e2c9820d034503760ba81bd1ca2) (ReplayFast.packedGroup 6 0xe2410d83810e8223c44638b87164e251486882d702c601940aa89a080870c6c3a088fb0f5623c4820859f0b3a1d0c3bb80930da21b642d180428127293c318809280f70c6c0f98a23143e28843d881351fbe18c419a873f11e223dc03d8b81118e2ae41c486b900e2025c17f40d5878e0bfc1a2829a80f71de4077891516e2316c2ab89d51dae2842021c8270e8223c447c88fb17022c9c45487ab008637cc115863f046e43bc06a4025819e07cc003807b06361d044778b21004a353c07b89fc804b287c3a088fb0f5623e45bd89410b3e16743bb812713a600940b5910c80f7033c0f9800702120c6c0b7874111de23e45908b7b1a9e03dc03d816b1db203f203dc07b01be31a208fcc7b023d05be003816f11de2c8407b909c8213182c06781f30b3e167400386cf0eee0c6c0bb874111f223ec5bd87ab030625240848299024e0e344eb83011401060e3a088fb0f5623e44548b7b11e22c9c5c087770d9e167c2ce86d90b4603dc0c1816b1db2000c07e41838b6a249c03d804301f218bc2ac81830ead05de0b788fb01ee1eac4fb86bb02d608fa0b7cc5b0aae273476c8a08819f167c2ce8599146228b423080cf208a1b443188c95163e23c447b88ef1702231c55c8b2120d233645318d4f087e01c417f881d10b2202c14d8345078d033e2cc8939000e286c516859f0b3a0c6c3a088f111de2c9c5c388c71642058c0678d4f0ef2111c1c083890436086416b806500720556083869d0e5e04a41ee8156819f0c6c3a088fb0f5623e44548b7b11e22e1c5938b810b3224e42cf859d0d9e1b643bb85a3008618f431f86050906033c4e74043910631ec0b7803900860a1426983a707c605520b7c69d04da179a092c2030249058e3448d2a827b16cc58f8b87164e2e0435b877914c610fc21c82331a56381c21d40938dba1b6c2cf87770d6e1b141078326804f1ad4347868d12223d2474c4025827a024c4e94023804e008c0128e6882bb2da449c40f39b6603cc1068b5882af2e04593880702ee17aa0a8c2cd06ba3cec632414d85a207340bb85e8801f03c40074145864a2eb209aca1f14421ec4318831b0a22427208fc6b90071044626f8d2a821727dc3d8838702da427207ec145140103be3188c4e81d319440d040d58756352c1d3409f869e353a034cb81164e201c0bb8ae8803b137c703401584ce212a009c07d0549001e16f800702ea164c00a801d0026171c35a820503de3b140db83ef03fd005600381750026164c0f780ee8027001c0ba800100ba004c0e982cd070e01a401981231a9e16ec3fb82a7122a2094090846f09b61594102801480d3001c0ba859302220072009c00702ea007400986bf0b260074003809b09e208140ab87731ca20ddc1fb852700d23cf403f87c918e50266166836502a20bba003c2df000d00c616b8fe90625007e1e38c90800f007435f801f00620fd46ad87530e66001c323815900060532018c01f003a1afc08f831b0a0600c42c989551432281c0ac82fd14aa18dc1ae82070cba02d46978f130166026447888f711f62e1c41f85bd15721eac632810b037e0da452d88e504ba096c10d80710fa60aec417809f038a4022018c01f003a1afc08f831b0bb208140f7877306b62d7c3a088f111ee23ec0188b87107e2ae43d58a19140e056417e8a550c6e319475982070cba06fc1b4821f046a296c036812104ba096c132833d0436067c4014031823e007c10281ef003a1afc3b9803103de08d40b8815d1a4500c618d874111e220fc074401f803a1afc08f831b0a02007c1fa8d5b0cb608543a987330e6a17242e5874111e22e1c126894f0c8e1da413e807f09620d5c7e290d5061d007e06a801d038213c409a801f108e296a00fc11f026a29542dd801d063603540e087411432007c2c880fd0c6e23dc55c84f1066a165416b8c730b9204c4637840308560a8c30981b903ca00c417441358b260352094c2cf0699035600e86bf023e0c6c10281ef0ee60d6c72883f70a4e02dc65780d5037e17242e586c10cba00f208fc31b003a3d3c0df80130222054c40941118c8a1afc23d85c5040a1dcc10f880c8027004c00e410b82520e12069c2c5094d029e0e484af05e620ac3ea8899013f064c04f401d85be0072021c2850b5d007602180d3014e05d40c582fd140e293400e88f1170e3194085816f03dd042e17e818b140e0d7400e88f1170e0bbc05b817518ca042c2a1852302de0812085c2fd0316281c1ae801d11e22e1c17780b702ea041c63288fb0f5605641038a3702de3acc1ae82050a4615444ee81951e8e22641c185970501029e7ae85930086044408580d303a6081471c83e90a86148c0eb81ab046a048483780a70b1204d43fb85d504a2047a088c09b0217164c021810b040a150c29182350352363a085c59306361d0447880d3107e0814074c447033a08d2069cf5d008604440c5801d01d206ac2a1801f1ca203f40698163129e160c0f5810b014a296c12982090bf205fa0b1c11102ea03a402181ab1ca2150c71c87730a46077c1e983e90d2e034415781bc821723c45c08175149a16446068a550c62042a074c111008628dc2c780e881a7150c10280d302c504462c981108413094c0d587a91b42174c549823c8223010c10280d30222150c0b1c2230a450446074804281a7154416485231ca2))) (q (q (ReplayFast.packedGroup 6 0x11c2e386af0cba02d448183690c0201f408681db07d6079c09c803080a3004c026804700a22a640f98bbe80a3011c2e386af01f605e40fc86e90d2636941a1811d06d1013602881750026011c0e98387000e00ec5c58035059a00b404d859d0b3e07cc07881a90a82152c02580bd009a0c5c0358199006617d42d9863302ce048468e87f71d7e138427186dd108203b4458839a809b012c02381d306ba0b340ba8387009a00cc2fa863302ce048468e87f71d7e138427186dd108203b40e48d7c809b011c02681d280a3004c023866f000e1d6c028895514522934503819b009a1cf452a88f111ee2e045938b8717de0c6c0ac82fd020e38bc1ae82ef1b8603042f8862d1c0e19cc0228237143101460098047000e01441c38c3107120e2c49789f706361d0404988f113fe2c9c5c3802582c616cc318874111ee2ae44788b81081e1adc012821b064e04a40e884b480a3004c023866f00ca027c18d8bff11e223bc5c3883f164201445ff88fb0f5623bc59088f113fa24bc10786c50c621adc5b6859f14c60c9a04fc0650026011c18d874111e223bc5c3883f1642024c4ff835d013d024e02386af0dc601340bc80fb154e07cc22340658026011c0038a1f13ee0134510866f192a23c44778b87107e2c84028c59d0b3e298c038882302a101360cc8002808f1abc0a18047040607dc12186a700f9011e0a482d71ca20dcc1a9835700fa0e54129801100da07f410681008063049411a820d00d900962d986310e8223c42ce86b71f9210e41134013808e05d42c980470026074c00180bb0135004e02380250062004c04d403180ca00c2023c047004a1afc0038051009a28a452d8bff09be23c4593850707a6098452a82fd11c901465ff804d00a2295402380071452137c52d82d7066a009435f88f111ee23ec5938b8711ca2ae43d585090a0e165405b83d3077a0b3c18d859103823e644ee816301260e040dc8d6f07860972049c3a7074a06244aa81c10b22024c4f982bf057a0c9a049c0f10cba051c19581150c1101460238007009a28a426f8093004901362c98047808e296c0268a01015221ca026c025009a0194009404d9bea011e01280470b760134028806513fe02a605d800280a3013402385bb00a200940548a5513fe43440b680c681531cac049c6bf04c20f4c18d8804809b011c2d8804d008e16ec012803114aa011c2dd8025208a00c635f80311e9d011e01280470126019400980bb02b1024e0238051146e033c023805101aa295451b802506361d042cb88f1170e2c9c0b188f715720cd44aa859b012627cc31c8ca30372379416782d101520c9c748836b115e039206aca37004a1afc7a78031019f0bf418d8de4808f0144012804700ca0c6c3a088f111ee23bc55c8b21002602ec00189df15e227fc2f9892f0b3e1de431c83810b7e298c007c8c7044e086c42c8b11087232ec00740bb83e6009435f865d01761cd407d860107da05840f3820d02e102ee0f980250d7e04bc32e806500263d0439c85c9026231bc0ad8139044a057c39182c7192e01b41018772802707cc7a08c730b92004c079876901fd01960f9820b007e03ec07c8b56808f014401280bb06361d044778b21018e0b5c3a088f1164e057447d87ab11de2c8447b8ab9102a231c5c3904501261b4466c8a63070205ec032859913ca16740b18639044e086c04389590b7e1ecc02340c7842e372a05dc6bf1e9e06fc18d874111e22e1c0188c65088d00c613085c50c8a31cc03e820103b206b465f862701ae30ec01840938d7e052c32e80b500f9011e1b5899503960afc168821d1236101c0234051800e28a401280510216166406e8a1a80a3001c5148f4f037e0c6c3a088f1170e31944fb82d7041634c2012c025051a00940ba8093024600cc016805d000e014401d80bb09b6138426e84e30136033c03080d50b3a167c06340d5863206541c481e919b21af448a836d1162185c31985f0818f031c18c811b01da1f7401580e70d9102ee01281750126048c019802d01c2017400380510076026c29581f30176033e01a80f1035215042a584031896012a05dc0610176031c40387fd0fc222b444688311a22142c1f186048177167c2ce8319032a0b3c067838919b20a9c35e891508de0db444880bb02e1033e16782d1043603b43ed83dd01ce055c3f08b8e8177083410185070a1201b413280ba81270094003803b0126136c26e8041012e03dc0e9409782ea0e1c0018b8b021d024e012809b03e600b40708007007605d407b81d3070e03d441882ea80f73b640b5804b02d201aa012c025149a024c0e38c9500f5024e00380251452293452d895511e22c9c5c3831b02c6010c0c0863100f701dc52a404991f22dec4788b87164e031c014860480872e0408f86b9164e16d435b841f100e0b440e6850b05ce40aa012c593004a4104067859f0b3a001c18d807b0e8223c447b88ef11f2231c55c8b2116f6010c5238cad148a1de45318381186201c4095821b05ae202c44087b3001e37cc0d286391ade01244e987671a11003e0f98b1f20d2100c1e3800f0a81010e0038025063616742cf80cf00f61d0447d87ab11de2c8447b8ab911e2410402180931292293c318813c81271d044778b211a9e23dc55c88f1118e2e043bc838900e204ac40588231102024c06a8fde8127) (ReplayFast.packedGroup 6 0x208c00580130ebe031434a8907120209a4412883d161a053c16a401386ce0b3435280131b7224047f68771107a053c0c8400b800e013c0e9836700c2002c009875f018a1a5448380b903a222c405040138d4a0842005c367059a030c7f64005800e0084003800b000a3c545294005800a18c4005873f11e22e045e587a3000e022c318873f0b66003401288f114b223ec3d588f715722e1c071863106ba319412e81c9002500160058005166e001c3d18a52800b001c005801d0c621cfc4788b8116a22f2c712804500560014011402b8c621cfc4778b2111ee2ae465285b3081e167c10c8827044e217410d88fb0f5623c45c38b8100a601541b681931132073c6888f2b05da1aa409483b112b10016318873f11de2c8447b8ab9194a16cc207859f044e1f4447d87ab11e22e1c5c08503000a0dac0e88ddb11e610cc168840517cd0016318873f11de2c8447b8ab9194a16cc207859f044e1f444788b870a06021c1f38057000a032c0154057800e276c318873f11de2c8447b8ab9194a16cc20782270fa2086c47c88f10a06015c39782d5063e3d4417c4057810e2e0440382d1025202840ea8b470926100c3fa4027800e42bc66c8026808b18c46b4403184421ac4121402983fa059a00fc00714a6103c10d8b110256220452c908b0b26007a005c00700163c545254025800e00c2005cf15000e0094045801d001a06bc014800b0c7a285c6068a3509ca1d04018c8ef01ea038a005c0070016003452c873f11e223bc47d8b81170e1eac2f285e70d7207240718007040e254404580f509ca12bc51a882b181a285c1f0835d01b6026444c400b800e003400585df02a6038a005c007001a038c003873f11de022c07a84e5001628d2014c025000e003400b800713e202c47b94027800e28148578150804b001c0128a61149a009c50c855711e22e045a88b871b7201dc0038a61149a0dc431e895513e6073c7f1836301b604a41b782ec804f00942188077000e00944aa8a4d14c2007428189f30302073c7b988f117022d441b88db91fc6036c431804519a500960128029004e2ffa014c025005206640184037806e1c7a024c65103f6017c0b9825501a60042014c007004a00a400e805b00ae285c0118199000e155c4778b210b3e23c44638b810c7a081c026833514b2018c02483891d11018e34b865103f6017c0b982550e420b14008405f85ae050407c839502fa061a02bc007181a01ca026c00712a2281485782cd06ba05b46a78b6d013a0e341cf83a7053212f441382c100a6015c8058f2301190096003802514960dbc3b280071496011602d8044804b001c02d80251986011634b80950b9a1b8c347868d017e193c642824b034100960038029000600740f7818513e243c4502873f11e22e045c38023004a02b474e872d035e0f4c178804500bd009600381850e7e23ec3d588f7102a000c502801d03de1a5c0128c0d00be296416b804c80bf173437186f9025a084c00a404d8e7e23bc590859f11e22e0449f8007142e43c44f8895100fe276c05581b10186079420c805f0615012600381af14b2179c2f286b90b3a07241eb83e1044e207442c82450319011605b89470426149a013c8f116a206640134029826600a201bcc850d1900a60038029149629346618007149602540228037010a3d5a022c007038500a62c9800714c227cc6998f72804b001c4f881850d2e099434e82731b4e078c52c838103ca04dc2e686e30ce237b4048401d800e0074027803b0032000407080250116040c03a4025800e0074027803b17a6241c4488d37006a22c400c8001005a05d401280330ab634442cc804b00d608dc0204025800e0074027803b17a6241c4488d37006a22c400c805d000200b4012804b1076026c0f9807a804b001c027803b17a6241c4488d37006a193c155809a803b001c089831b000e008400e874111e22d445e980070e8223dc5f788f1170e2c9c5c08951142e1b0c31e81630d6e01140148e0700d21cb42db8107022d007618d80070226001c00e802198b2292a00ec0070e8223c45a8801d0116003426f8bd3035e201c00b804c803b1d044788b51003a2f4c003874111de2c844788b87164e25445308a5314c6167c012401d9e2a001c3a088f916f623c45c38b270862254400e80210046081c0f0860513b5007600389510c9e1d043978023010a0aac00e89db0c7e0122026c007059a2814623809505ca1d92011c00700e50086003874111e22e1c58588f7102a2c9c0c289f121e21adc18f82ed0146340429f8585019216dc70385a7004209bc08b401d800e1cbc396874111e22e1c5938b810046013400e8a5880a30c6401a404d97022c9c5a886b7100e0dc46dc814c808f001c0b240438276251c0a14031812a330a013c0071496025453e401d9a56010a009c4eb09da0b0c009401583e6063c11a81410021001e16f8006802716440d3400780620a3418d803100261abc003874111e22c9c0238a2909be141c1e980150b8e180474c865b0cba24440ac8759004e215c38584d90375005618d874111e22c9c5148f9913ba137c2838c470222165447b8ab9102a2e1c5c08a4d027e007430a83dd18ca281c514831b188e03044aa81c10b22005411b8a5500c627ca023c59300610056371801501ed00c60098007009a00c400180508063)) (q (ReplayFast.packedGroup 6 0x22c18d8047032e0dbc081805d063216ec01a858f00160102003c007000a026a003c003000a0144002800302ea013c18a89ad003200040918bdb000e0e0416b8e4e800b0c6c001c00301160024002858f00810016002800f0b8a000c006800900020174081808b0112004c01a804b009e0dbc030801114fa2eac0ca85c30b82243406180b90ee216b411887ab09a21e4c01c4013800a003c2e2800301121bac12386450012013c1b7800d02061dc40df85c5135a1782007c009009e0dbc001800d00020174081808b006616ec007804109ca1ff4480875e801f000c002808b00120034081800100ba00cc2dd800f002300d4027836f00c21d7412c8bab032a242c486803b016e030c3b882a911521eac0da83ad0f26012c14b8d4709a211a2007c003001a002402e80330b76013c1b781030116002e12c89ad00750026001808b00123c542c78044801300140018009036619142e286eb011602245f6855900161d044788b270f46018c7cc805f09e211ec729878d00da00fc10080128017001400485c50006022437582470c8a003478a874111e22e1c2e28017004226b463281bf0bc10026001800d000a00243a0800b01160114032805709ca16ec012400b8e82022c033808e8013000c006800500123c5403e805700c6022c3a080650b76009426f805f11f61eac47c8b7b11ee2ae44788b870e5e14ac00b802100f60d747598c6507060bbc1d68793016e06d4029863704b608641828ff88013000c006808b00163c540328057005616ec0a2802509be0022005c003001a005c04582370e8223c45a887a30122019401080530b760b3431b8a71001326b402f4003800605d42c9800300120014005803b0136025c00781d28017000c0ba8005001207bc037824903a5000e00a8593002a002400e801b000a3c5400580030042003e0f986450b8a0044007803e803b006c002800918b207bc00185c518e6008200dc0151e2a002c0048f15040e01340f980f6801f0504388801b00b1002e2cc8044801300240058003001e013c0ba803303a600645e9805d0002048c48482d70b762f6c2c988cb0702026c4e2867703e608ec237835100e605c2007c0150012002c03f874111e223dc4778ab916423c54034807700ae00ac2ce859314c6167c31c80230022019403a85bb19b216fc1c0800e8023010c0f980290021002e004800b009e05d401d801919f60004091803517b6001c1c080950135002e005801598b20152005c0090016081c3a088f111ee23bc59388c715722c8403f8f1500ae16742c98a630b3e089c038812b10b2202c43580230a56005403280750b760f1c00f8b750c6e12cc2968506802b008c2c9805b000a010c0f6859300230b5c0a48015002201cc1ca83528017081c3a088f116a2164c5e9804c8013001400581750012000c0e9802f055900260ba806f03a60ab402d803302ea013c27881a3003a017400081230b7629f42c98909119619dc23782d702ce05c41278008803b197435683bb01660fdc00e400b801600b452a805513e60dbc013402d805a3164011402d8016000c0168005005f164c16b84f118e6093c2e48131007a07c2016c02106de27fc4ef80278c7200ba005c00b1e2a008a009c0d103b9002e002805b0026316402a805700a618dc69788f111ee23bc5c3883f118e2ae4590859d14c6167c0388823004e015c10382d7001601942dd801e803b0294278865d0b8e1ab401b81e7016a05fc03c80d10ddd004e32e83f50a8603ac2aa894b03ea3c24036841d0452227a005c65d0d5a2efc05a8118800b0014027800b011600b4030801d0a06003400080e102062f4c610890d09da13ac3d5836f17561dc40e781d1014d002e00e8005005a05d402d800b0026026c0ba805b00de074c2c98c0d00961904024806a8027013c1b780610a0600cc31a8031122a244c48c883516a21eac1b88fe31b721d7c00981050bbe20a43ea82ed05ea226416884048063026c2cf80330b3a18d431985b30c5e013c1b7850300de020453e8907116200c402e81230b26336456a8b5307120ecc11385eb103a07440e48244806301bc0e984f100d6164c0188043046a059c10981f9128e01b40528f93058e0e046b38720810301bc0e984f1010e0002005c0050136001402d800b02ea00b4027801d00de074c04080010f4e01ac2c98c0d00910206027808501021a5c3d3819900d5020637185cd0df21a3401b8c8501d101be027806f070e213c7a3808080170014027836f02ea00b400e85030066002c19a809300020174091808d14fa1a541178ad516a6241c48081c919f22c846528452812713c4049409585ae35ba049c175010f164c0188043046a059c10981f903fa01b405280af1f25004e1b88fe31b72021a005c04f03a6002c34c8012800f001c0664019800e0062048c00707e5005e0038016811b001c06c4067800e019a03fc007022501f6003888480f7001c37e4077800e41b203ac007211501ce0038dce80d3001c4a84065800e296202dc00700b5013e003804e80c7001c4ed405f800e289a02bc00714a501560038a6080a7001c50b4045800e28d2015c00713e100860038a04802716cc166806f06ce23f445d89130d2a103c6488ca50b3e07243ce400b800e16cc027806103a60b3403783671176244c2078ca50b3e086c03882270fa6) (ReplayFast.packedGroup 1 0x6001c3058047000a09ec18b83190d9e1b8c375817300d6020c01a800102ea1e041ca8c7703a5001e0018007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  intro h26 h32 h44 h46 h47 h48 h56 h58 h59 h61 h64 h90 h91 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z939 91),Z4085,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1745,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3670,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),Z1886,Z2730⟩,⟨⟨(R Z550 u44 44),Z3873,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1356 91),(R u121 Z2109 121),Z2858⟩,⟨⟨(R u71 Z723 71),Z3968,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2372,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3522,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z979,Z4117,Z979,Z979⟩,Z1783,Z2633⟩,⟨⟨(R u1 Z383 1),Z3756,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2762⟩,⟨⟨Z580,Z3900,Z580,Z580⟩,(R u26 Z1391 26),(R Z2164 u122 122),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z802 1),Z3992,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1584 u96 96),(R u47 Z2393 47),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,Z4138,Z1019,Z1019⟩,(R Z1825 u44 44),Z2663⟩,⟨⟨(R u26 Z431 26),Z3791,(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1186 u56 56),(R u71 Z1991 71),(R u120 Z2791 120)⟩,⟨⟨Z622,Z3925,Z622,Z622⟩,Z1457,(R (R Z2222 u111 111) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z847 26),Z4012,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u65 Z1673 65),(R u57 Z2505 57),Z3380⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3633,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1054 u69 69),Z4167,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1841,Z2688⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,(R u26 Z1270 26),(R u57 Z2072 57),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1485 32),Z2276,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z896 u90 90),Z4036,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1705,Z2557,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z4102,Z952,Z952⟩,Z1751,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3701,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),Z1895,Z2739⟩,⟨⟨Z557,Z3877,Z557,Z557⟩,(R u91 Z1365 91),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2889 120)⟩,⟨⟨Z739,Z3974,Z739,Z739⟩,(R u32 Z1543 32),(R Z2378 u112 112),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z989,Z4122,Z989,Z989⟩,Z1794,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3762,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),(R u70 Z1949 70),(R Z2777 u56 56)⟩,⟨⟨Z596,Z3904,Z596,Z596⟩,Z1395,(R Z2169 u122 122),(R u120 Z2911 120)⟩,⟨⟨Z814,Z3996,Z814,Z814⟩,(R (R u32 Z1611 32) u64 64),(R u47 Z2401 47),Z3337⟩⟩,⟨⟨⟨Z164,Z3610,Z164,Z164⟩,⟨(R Z1028 u5 5),Z4150,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1829,Z2676⟩,⟨⟨(R u26 Z440 26),Z3805,(R u26 Z440 26),(R u26 Z440 26)⟩,(R Z1210 u96 96),(R u71 Z2003 71),Z2796⟩,⟨⟨(R Z632 u69 69),Z3929,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1465,Z2257,Z3096⟩,⟨⟨(R u26 Z854 26),Z4018,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u65 Z1681 65),(R u121 Z2522 121),Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3645,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),Z1849,(R u120 Z2692 120)⟩,⟨⟨(R u91 Z503 91),Z3839,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u26 Z1283 26),(R u57 Z2080 57),(R u120 Z2836 120)⟩,⟨⟨Z682,Z3952,Z682,Z682⟩,Z1491,Z2309,Z3200⟩,⟨⟨Z905,Z4041,Z905,Z905⟩,Z1721,(R Z2565 u58 58),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,Z4107,Z964,Z964⟩,Z1763,Z2617⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3710,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨Z569,Z3881,Z569,Z569⟩,(R (R u91 Z1373 91) u123 123),Z2144,(R u120 Z2893 120)⟩,⟨⟨(R u48 Z752 48),Z3978,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1560 u27 27),(R u48 (R u47 Z2384 47) 48),Z3317⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z999,Z4127,Z999,Z999⟩,Z1799,Z2649⟩,⟨⟨(R u65 Z411 65),Z3778,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),Z1958,(R u120 Z2782 120)⟩,⟨⟨Z607,Z3912,Z607,Z607⟩,Z1421,(R (R Z2194 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z828 65),Z4002,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1644 1),Z2488,Z3352⟩⟩,⟨⟨⟨Z190,Z3616,Z190,Z190⟩,⟨Z1037,Z4155,Z1037,Z1037⟩,Z1833,(R u120 Z2680 120)⟩,⟨⟨Z454,Z3811,Z454,Z454⟩,(R u57 (R u26 Z1226 26) 57),(R u48 Z2022 48),Z2817⟩,⟨⟨(R u6 Z644 6),Z3935,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),Z2264,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u26 Z863 26),Z4023,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1687,(R u121 Z2529 121),Z3413⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3654,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1073 6),Z1860,Z2703⟩,⟨⟨(R u91 Z510 91),Z3859,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u26 Z1293 26) u58 58),(R u121 Z2093 121),(R u120 Z2840 120)⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3958,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,(R u26 Z1499 26),(R (R Z2326 u111 111) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z925,Z4046,Z925,Z925⟩,Z1730,Z2570,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,Z4112,Z975,Z975⟩,Z1775,Z2623⟩,⟨⟨Z368,Z3716,Z368,Z368⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z2758⟩,⟨⟨Z576,Z3886,Z576,Z576⟩,(R u32 (R u26 Z1387 26) 32),Z2154,(R u120 Z2900 120)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3982,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1575,(R u48 (R u47 Z2388 47) 48),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,Z4133,Z1003,Z1003⟩,(R Z1820 u44 44),Z2656⟩,⟨⟨(R u26 Z424 26),Z3784,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1158,(R u47 (R u7 Z1973 7) 47),Z2786⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,(R Z1451 u61 61),(R (R Z2217 u111 111) u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4006,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1655 1),(R u57 Z2497 57),Z3373⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3620,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4160,Z1045,Z1045⟩,Z1837,(R u120 Z2684 120)⟩,⟨⟨(R Z471 u90 90),Z3821,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u121 (R u91 Z1257 91) 121),(R Z2059 u112 112),Z2821⟩,⟨⟨(R u70 Z661 70),Z3940,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),(R Z2271 u112 112),(R Z3104 u122 122)⟩,⟨⟨Z878,Z4029,Z878,Z878⟩,Z1698,Z2541,Z3424⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3661,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1079,(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R u91 Z519 91),Z3863,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1350 91),(R u121 Z2102 121),Z2845⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3962,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,(R (R Z1528 u90 90) u96 96),Z2361,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z931,Z4080,Z931,Z931⟩,Z1741,Z2577,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z942 91),Z4087,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1746,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3689,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),Z1889,Z2732⟩,⟨⟨(R Z551 u44 44),Z3874,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1359 91),Z2117,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z726 71),Z3969,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1536 32),Z2374,(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3524,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z980,Z4118,Z980,Z980⟩,Z1784,Z2639⟩,⟨⟨(R u1 Z386 1),Z3757,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2770⟩,⟨⟨Z583,Z3901,Z583,Z583⟩,(R u32 Z1392 32),(R Z2166 u122 122),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z804 1),Z3993,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1601 32),(R u47 Z2394 47),Z3331⟩⟩,⟨⟨⟨Z161,Z3594,Z161,Z161⟩,⟨Z1022,Z4139,Z1022,Z1022⟩,Z1826,Z2667⟩,⟨⟨(R u26 Z433 26),Z3792,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u120 Z1193 120),(R u71 Z1994 71),(R u120 Z2792 120)⟩,⟨⟨Z625,Z3926,Z625,Z625⟩,Z1459,Z2251,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z849,Z4013,Z849,Z849⟩,(R u65 Z1675 65),(R u57 Z2506 57),Z3382⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3635,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1056 u69 69),Z1846,Z2689⟩,⟨⟨Z481,Z3833,Z481,Z481⟩,(R u26 Z1272 26),(R u57 Z2074 57),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z676 70),Z3945,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1486 26),(R u47 Z2289 47),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R Z897 u90 90),Z4037,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1707,Z2560,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4103,Z954,Z954⟩,Z1752,Z2594⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3703,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R Z1900 u69 69),Z2745⟩,⟨⟨Z560,Z3878,Z560,Z560⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2141 u44 44) u58 58),(R u120 Z2890 120)⟩,⟨⟨(R u48 Z746 48),Z3975,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1544 32),(R Z2379 u112 112),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3547,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z992,Z4123,Z992,Z992⟩,Z1795,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z403 65),Z3763,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R Z2779 u56 56)⟩,⟨⟨Z599,Z3905,Z599,Z599⟩,(R u91 Z1409 91),Z2170,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z3997,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1612 32) u64 64),(R u47 Z2408 47),Z3339⟩⟩,⟨⟨⟨Z187,Z3611,Z187,Z187⟩,⟨Z1032,Z4151,Z1032,Z1032⟩,Z1830,Z2677⟩,⟨⟨Z443,Z3806,Z443,Z443⟩,Z1216,(R Z2005 u111 111),Z2797⟩,⟨⟨Z633,Z3930,Z633,Z633⟩,Z1466,Z2258,Z3097⟩,⟨⟨(R u26 Z856 26),Z4020,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u65 Z1682 65),(R u121 Z2523 121),Z3388⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3651,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),Z1850,Z2693⟩,⟨⟨Z504,Z3840,Z504,Z504⟩,(R u26 Z1286 26),(R u57 Z2081 57),(R u120 Z2837 120)⟩,⟨⟨Z686,Z3955,Z686,Z686⟩,(R u32 (R u26 Z1492 26) 32),Z2311,Z3204⟩,⟨⟨Z911,Z4042,Z911,Z911⟩,Z1722,(R Z2566 u58 58),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,Z4108,Z967,Z967⟩,Z1768,(R Z2618 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3712,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),(R u6 Z1915 6),(R Z2751 u125 125)⟩,⟨⟨Z572,Z3882,Z572,Z572⟩,(R (R u91 Z1374 91) u123 123),Z2145,(R u120 Z2894 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3979,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u91 Z1571 91),(R u48 (R u47 Z2385 47) 48),Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4129,Z1000,Z1000⟩,Z1803,Z2650⟩,⟨⟨(R u65 Z412 65),Z3780,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1153 71),(R u7 Z1962 7),(R u120 Z2783 120)⟩,⟨⟨Z609,Z3916,Z609,Z609⟩,(R (R Z1427 u90 90) u96 96),Z2198,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z830 65),Z4003,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1647 1),(R u57 Z2490 57),Z3353⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3617,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,Z4156,Z1039,Z1039⟩,Z1834,Z2681⟩,⟨⟨Z460,Z3813,Z460,Z460⟩,(R u57 Z1234 57),(R Z2034 u56 56),Z2818⟩,⟨⟨(R u6 Z647 6),Z3936,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1477 u125 125),Z2265,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z868,Z4025,Z868,Z868⟩,Z1693,(R u121 Z2531 121),Z3415⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3656,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),Z1864,Z2704⟩,⟨⟨(R u91 Z512 91),Z3860,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u26 Z1294 26) u58 58),(R u121 Z2096 121),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z700 7),Z3959,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1500 26),(R Z2327 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u91 Z926 91),Z4047,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1731,Z2571,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z4113,Z976,Z976⟩,Z1777,Z2626⟩,⟨⟨(R u1 Z370 1),Z3719,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u70 Z1935 70),Z2759⟩,⟨⟨Z577,Z3896,Z577,Z577⟩,(R u32 (R u26 Z1388 26) 32),Z2156,(R u120 Z2902 120)⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,Z1576,(R u48 (R u47 Z2389 47) 48),Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4134,Z1004,Z1004⟩,(R Z1821 u44 44),Z2657⟩,⟨⟨Z425,Z3786,Z425,Z425⟩,Z1163,(R u47 (R u7 Z1976 7) 47),Z2787⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,(R Z1452 u61 61),(R (R Z2219 u111 111) u123 123),Z3052⟩,⟨⟨(R u65 Z837 65),Z4009,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1656 1),(R u57 Z2499 57),Z3375⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3623,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4161,Z1048,Z1048⟩,Z1838,(R u120 Z2685 120)⟩,⟨⟨(R Z472 u90 90),Z3823,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u121 (R u91 Z1258 91) 121),Z2064,Z2823⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R Z2272 u112 112),Z3158⟩,⟨⟨Z884,Z4030,Z884,Z884⟩,Z1699,Z2545,Z3425⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3663,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),(R Z1876 u5 5),(R Z2725 u61 61)⟩,⟨⟨Z522,Z3864,Z522,Z522⟩,(R u91 Z1351 91),(R u121 Z2104 121),Z2846⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z3965,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,(R (R Z1529 u90 90) u96 96),Z2362,Z3246⟩,⟨⟨(R u91 Z933 91),Z4081,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1742,Z2579,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z4088,Z947,Z947⟩,Z1748,(R Z2591 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3690,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),Z1890,Z2733⟩,⟨⟨(R Z552 u44 44),Z3875,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1360 91),Z2126,(R u120 Z2887 120)⟩,⟨⟨(R u71 Z729 71),Z3970,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1537 32),(R Z2376 u112 112),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3531,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z986,Z4120,Z986,Z986⟩,Z1786,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3759,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R u70 Z1946 70),Z2771⟩,⟨⟨Z586,Z3902,Z586,Z586⟩,(R u32 Z1393 32),(R Z2167 u122 122),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z806 1),Z3994,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1609 32) u64 64),(R u47 Z2398 47),Z3333⟩⟩,⟨⟨⟨Z162,Z3596,Z162,Z162⟩,⟨(R Z1025 u5 5),Z4147,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1827,(R u120 Z2674 120)⟩,⟨⟨Z434,Z3801,Z434,Z434⟩,(R u120 Z1196 120),(R u71 Z1997 71),(R u120 Z2793 120)⟩,⟨⟨(R Z627 u69 69),Z3927,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1460,Z2252,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u26 Z850 26),Z4014,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u65 Z1676 65),(R u121 Z2516 121),Z3384⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3642,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1057,Z1847,(R u120 Z2690 120)⟩,⟨⟨(R Z495 u27 27),Z3835,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u26 Z1275 26),(R u57 Z2076 57),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z677 70),Z3946,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1487 26),Z2294,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z898,Z4038,Z898,Z898⟩,Z1710,(R Z2562 u58 58),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4104,Z962,Z962⟩,Z1754,(R Z2615 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3707,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R Z1901 u69 69),(R Z2747 u125 125)⟩,⟨⟨Z563,Z3879,Z563,Z563⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2142 u46 46) u58 58),(R u120 Z2891 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3976,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1549,(R Z2381 u112 112),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3548,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z994,Z4125,Z994,Z994⟩,Z1796,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3775,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u70 Z1951 70),(R u120 Z2780 120)⟩,⟨⟨(R Z602 u5 5),Z3906,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1410 91),(R u47 Z2181 47),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z824 65),Z3998,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1613 32) u64 64),(R u48 (R u47 Z2444 47) 48),Z3341⟩⟩,⟨⟨⟨Z188,Z3613,Z188,Z188⟩,⟨Z1034,Z4152,Z1034,Z1034⟩,Z1831,(R u120 Z2678 120)⟩,⟨⟨Z448,Z3809,Z448,Z448⟩,(R u57 (R u26 Z1223 26) 57),Z2011,Z2804⟩,⟨⟨(R u6 Z635 6),Z3933,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,Z2259,Z3098⟩,⟨⟨Z858,Z4021,Z858,Z858⟩,(R u65 Z1684 65),(R u121 Z2525 121),Z3390⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3652,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),Z1851,Z2697⟩,⟨⟨(R u91 Z506 91),Z3854,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u26 Z1291 26) u58 58),(R u57 Z2083 57),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z688 7),Z3956,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u26 Z1493 26) 32),(R (R Z2323 u111 111) u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z919 u27 27),Z4043,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1725,(R Z2567 u58 58),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z4110,Z972,Z972⟩,Z1772,(R Z2619 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3713,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1918 6),(R Z2752 u125 125)⟩,⟨⟨Z574,Z3883,Z574,Z574⟩,Z1375,Z2147,(R u120 Z2896 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3980,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u91 Z1572 91),(R u48 (R u47 Z2386 47) 48),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,Z4130,Z1001,Z1001⟩,Z1806,Z2651⟩,⟨⟨Z417,Z3782,Z417,Z417⟩,(R u71 Z1155 71),(R u47 (R u7 Z1967 7) 47),Z2784⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,Z1428,Z2200,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z832 65),Z4004,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1650 1),(R u57 Z2493 57),Z3359⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3618,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4157,Z1041,Z1041⟩,Z1835,Z2682⟩,⟨⟨(R Z468 u90 90),Z3816,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u57 Z1235 57),(R u120 Z2043 120),Z2819⟩,⟨⟨(R u6 Z650 6),Z3937,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2269,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z872,Z4026,Z872,Z872⟩,Z1695,(R u121 Z2532 121),Z3417⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3658,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),Z1866,Z2713⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,(R (R u26 Z1295 26) u58 58),(R u121 Z2098 121),Z2843⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3960,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,Z1516,(R (R Z2328 u111 111) u125 125),Z3211⟩,⟨⟨Z928,Z4078,Z928,Z928⟩,Z1733,Z2573,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z977,Z4114,Z977,Z977⟩,Z1778,Z2630⟩,⟨⟨(R u1 Z373 1),Z3721,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u70 Z1938 70),Z2760⟩,⟨⟨Z578,Z3897,Z578,Z578⟩,(R u26 Z1389 26),Z2158,(R u120 Z2903 120)⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1578 91),(R u48 (R u47 Z2390 47) 48),Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1006,Z4135,Z1006,Z1006⟩,(R Z1823 u44 44),Z2661⟩,⟨⟨(R u26 Z427 26),Z3787,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u32 Z1168 32),(R u47 (R u7 Z1978 7) 47),Z2788⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,(R Z1453 u61 61),(R Z2220 u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z840,Z4010,Z840,Z840⟩,Z1661,(R u57 Z2502 57),Z3376⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3629,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),Z4165,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1839,(R u120 Z2686 120)⟩,⟨⟨(R Z473 u90 90),Z3824,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u121 Z1260 121),(R u57 Z2067 57),Z2824⟩,⟨⟨(R u70 Z667 70),Z3942,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2274 u112 112),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z892 u90 90),Z4031,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1701,Z2548,Z3427⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3665,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),Z1880,(R Z2726 u61 61)⟩,⟨⟨Z527,Z3866,Z527,Z527⟩,(R u91 Z1353 91),(R u121 Z2106 121),Z2849⟩,⟨⟨(R u71 Z717 71),Z3966,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1530 u90 90) u96 96),Z2363,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u91 Z935 91),Z4083,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1743,Z2583,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4089,Z951,Z951⟩,Z1749,(R Z2592 u122 122)⟩,⟨⟨Z315,Z3699,Z315,Z315⟩,(R u70 Z1099 70),Z1892,Z2738⟩,⟨⟨(R Z553 u44 44),Z3876,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1362 91),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2888 120)⟩,⟨⟨(R Z735 u111 111),Z3973,(R Z735 u111 111),(R Z735 u111 111)⟩,(R u32 Z1538 32),(R Z2377 u112 112),Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z988,Z4121,Z988,Z988⟩,Z1789,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3760,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R Z2776 u56 56)⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,(R u32 Z1394 32),(R Z2168 u122 122),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z811 1),Z3995,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1610 32) u64 64),(R u47 Z2399 47),Z3335⟩⟩,⟨⟨⟨Z163,Z3609,Z163,Z163⟩,⟨(R Z1027 u5 5),Z4148,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1828,Z2675⟩,⟨⟨(R u26 Z437 26),Z3803,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u120 Z1202 120),(R u71 Z2000 71),(R u120 Z2794 120)⟩,⟨⟨(R Z628 u69 69),Z3928,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2253,Z3095⟩,⟨⟨Z852,Z4015,Z852,Z852⟩,(R u65 Z1679 65),(R u121 Z2519 121),Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3644,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),Z1848,(R u120 Z2691 120)⟩,⟨⟨(R Z500 u27 27),Z3837,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u26 Z1277 26),(R u57 Z2078 57),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z679 70),Z3951,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1488 26),Z2307,Z3198⟩,⟨⟨Z902,Z4039,Z902,Z902⟩,Z1715,(R Z2563 u58 58),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z963,Z4106,Z963,Z963⟩,Z1760,(R Z2616 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3708,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,Z1905,(R Z2748 u125 125)⟩,⟨⟨Z568,Z3880,Z568,Z568⟩,(R (R u91 Z1372 91) u123 123),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2892 120)⟩,⟨⟨(R u32 Z751 32),Z3977,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1550,(R u48 (R u47 Z2383 47) 48),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3550,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4126,Z998,Z998⟩,Z1798,Z2647⟩,⟨⟨(R u65 Z408 65),Z3776,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),Z1952,(R u120 Z2781 120)⟩,⟨⟨(R Z606 u5 5),Z3911,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u91 Z1411 91),(R u47 Z2188 47),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z826 65),Z4001,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1640,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3351⟩⟩,⟨⟨⟨Z189,Z3615,Z189,Z189⟩,⟨Z1035,Z4153,Z1035,Z1035⟩,Z1832,(R u120 Z2679 120)⟩,⟨⟨Z451,Z3810,Z451,Z451⟩,(R u57 (R u26 Z1225 26) 57),(R u48 Z2016 48),Z2806⟩,⟨⟨(R u6 Z638 6),Z3934,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1471,Z2263,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u26 Z860 26),Z4022,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u65 Z1685 65),(R u121 Z2528 121),Z3412⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3653,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1071 6),Z1852,Z2700⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,(R (R u26 Z1292 26) u58 58),Z2086,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z694 7),Z3957,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1494 26) 32),(R (R Z2325 u111 111) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z923 u27 27),Z4045,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1727,Z2568,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z4111,Z973,Z973⟩,Z1774,(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3715,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1921 6),Z2753⟩,⟨⟨Z575,Z3884,Z575,Z575⟩,(R u32 (R u26 Z1386 26) 32),Z2148,(R u120 Z2899 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3981,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u91 Z1573 91),(R u48 (R u47 Z2387 47) 48),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z4131,Z1002,Z1002⟩,Z1812,Z2655⟩,⟨⟨Z421,Z3783,Z421,Z421⟩,(R u71 Z1156 71),(R u7 Z1971 7),Z2785⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,(R Z1450 u61 61),Z2205,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z834 65),Z4005,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1653 1),(R u57 Z2496 57),Z3372⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3619,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z4159,Z1043,Z1043⟩,Z1836,Z2683⟩,⟨⟨Z469,Z3817,Z469,Z469⟩,(R u121 (R u91 Z1255 91) 121),(R u120 Z2049 120),Z2820⟩,⟨⟨(R Z656 u46 46),Z3938,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1479 u125 125),(R Z2270 u112 112),(R Z3103 u123 123)⟩,⟨⟨Z875,Z4027,Z875,Z875⟩,Z1696,Z2537,Z3418⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3660,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1077 6),Z1869,(R Z2721 u61 61)⟩,⟨⟨(R u91 Z516 91),Z3862,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1349 91),(R u121 Z2100 121),Z2844⟩,⟨⟨(R u7 Z703 7),Z3961,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2360,(R u47 Z3231 47)⟩,⟨⟨(R u91 Z929 91),Z4079,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1736,Z2574,Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z978,Z4116,Z978,Z978⟩,Z1780,Z2632⟩,⟨⟨(R u1 Z377 1),Z3722,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),(R u70 Z1940 70),Z2761⟩,⟨⟨Z579,Z3898,Z579,Z579⟩,(R u26 Z1390 26),Z2161,(R u120 Z2906 120)⟩,⟨⟨(R u1 Z798 1),Z3991,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1579 91),(R u48 (R u47 Z2392 47) 48),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,Z4137,Z1013,Z1013⟩,(R Z1824 u44 44),Z2662⟩,⟨⟨Z428,Z3789,Z428,Z428⟩,(R u32 Z1174 32),(R u71 Z1988 71),(R u120 Z2790 120)⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,(R Z1454 u61 61),(R (R Z2221 u111 111) u123 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z845,Z4011,Z845,Z845⟩,(R u65 Z1670 65),(R u57 Z2503 57),Z3378⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4166,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1840,Z2687⟩,⟨⟨Z474,Z3825,Z474,Z474⟩,(R u121 Z1261 121),(R u57 Z2070 57),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z668 70),Z3943,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1483 32),(R Z2275 u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z895 u90 90),Z4034,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1704,Z2554,Z3432⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3668,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1883,Z2729⟩,⟨⟨(R Z549 u44 44),Z3868,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u91 Z1354 91),(R u121 Z2107 121),Z2850⟩,⟨⟨(R u71 Z720 71),Z3967,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1533 u90 90) u96 96),Z2365,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z937,Z4084,Z937,Z937⟩,Z1744,Z2586,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
