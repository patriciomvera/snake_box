import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2039929) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 990910679573102740)) (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 1105937) (lf 128104447402149) (lf 128104447402149)) (lf 17248526513) (lf 139103053717661)) (node (node (lf 117108257235091) (lf 3162407) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 10201366552) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 128108608643271)) (node (node (lf 102815008776339) (lf 3260747) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571348) (lf 15435874404) (lf 846777897163571348) (lf 846777897163571348)) (lf 1695823) (lf 1135039063399170220))) (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 3473789) (lf 55528088969251) (lf 55528088969251)) (lf 11658900734477227884572) (lf 136903762026697)) (node (node (lf 1302663) (lf 3227913) (lf 1302663) (lf 1302663)) (node (lf 1342104577880981547) (lf 819207) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 6644392003) (lf 17114587355)) (node (node (lf 10268893331) (lf 3457325) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 136350717116456) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906183) (lf 132506789404841)) (node (node (lf 6241361941) (lf 3391835) (lf 6241361941) (lf 6241361941)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (lf 13893198023) (lf 140203907735783))) (node (node (node (lf 319495) (lf 2089087) (lf 319495) (lf 319495)) (node (lf 810742502000967812) (lf 1089553) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100905971885) (lf 122610379350171)) (node (node (lf 1204243) (lf 3522835) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 11274616849) (lf 7315234859) (lf 7315234859)) (lf 46734412161093) (lf 193520221159456)) (node (node (lf 10330428900450345598996) (lf 3391803) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (lf 120410416455883) (lf 130307900334251)) (node (node (lf 4228128799) (lf 3375461) (lf 4228128799) (lf 4228128799)) (lf 16711622825) (lf 114912858317001) (lf 9372026984762097385646))) (node (node (node (lf 368657) (lf 1153061708313116862) (lf 368657) (lf 368657)) (node (lf 15503581351) (lf 819205) (lf 15503581351) (lf 15503581351)) (lf 12819325103) (lf 68725718605901)) (node (node (lf 801725406134829203) (lf 3244315) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906218149) (lf 1916945) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 55531981545509)) (node (node (lf 7969822186296669536392) (lf 3227973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638464533) (lf 139651399532616) (lf 31339638464533) (lf 31339638464533)) (lf 6241787981) (lf 68727060930605)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 51132995510293) (lf 132507057856689)))) (node (node (node (node (lf 286727) (lf 25233924152) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 14966907031)) (node (node (lf 385041) (lf 3285391) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 11274616839) (lf 128105521160357) (lf 128105521160357)) (lf 1153025970829459632) (lf 1135028616763637916)) (node (node (lf 99516339658901) (lf 3309863) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 136349643374616) (lf 12819226791) (lf 12819226791)) (lf 44535120437257) (lf 128108608413863)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819308723) (lf 16912449636) (lf 12819308723) (lf 12819308723)) (lf 7449747535) (lf 62129856897071))) (node (node (node (lf 1089541) (lf 208915598639164) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 12685107357) (lf 1117012018828214424)) (node (node (lf 1695903) (lf 3195149) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 1916935) (lf 129204227498147) (lf 129204227498147)) (lf 15235326147) (lf 17114587343)) (node (node (lf 10671546515) (lf 3309873) (lf 10671546515) (lf 10671546515)) (node (lf 11879686313) (lf 109963242962996) (lf 11879686313) (lf 11879686313)) (lf 128106595131529) (lf 136905372803273)) (node (node (lf 10537361557) (lf 3195229) (lf 10537361557) (lf 10537361557)) (node (lf 66524279021593) (lf 139654889193596) (lf 66524279021593) (lf 66524279021593)) (lf 16040714439) (lf 140203907735727))) (node (node (node (lf 1368199) (lf 210015244501054) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 11274616837) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705583) (lf 122060556427418)) (node (node (lf 5570207763) (lf 3277077) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 12482723857) (lf 4094009381) (lf 4094009381)) (lf 97926090784102505085681668) (lf 6778806307)) (node (node (lf 88520954929301) (lf 3178813) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466531) (lf 131953878499386) (lf 1466531) (lf 1466531)) (lf 129207314784459) (lf 131407411765419)) (node (node (lf 6375596059) (lf 3506533) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 941365585509941392) (lf 62129856946225))) (node (node (node (lf 630789) (lf 17249067261) (lf 630789) (lf 630789)) (node (lf 31338833174565) (lf 1916933) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866527) (lf 6241820701)) (node (node (lf 29139004465171) (lf 3522845) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 16643981329) (lf 3288719399) (lf 3288719399)) (lf 12027736546106338197510) (lf 1603336999258325028)) (node (node (lf 50029859676187) (lf 3227975) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464596172608782356) (lf 15705210964) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315628109) (lf 13429788193594314162220)) (node (node (lf 2214846489) (lf 3309935) (lf 2214846489) (lf 2214846489)) (lf 11584834534455804051482) (lf 1531270608053633044) (lf 9445818464107210014928)))) (node (node (node (node (lf 548899) (lf 141303956054201) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3506553) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 122060287819926)) (node (node (lf 647175) (lf 3416479) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 12482723847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1153024871049330848) (lf 8523604059)) (node (node (lf 6641530511650192507012) (lf 3457321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (lf 1477220814650114056) (lf 131407143297191)) (node (node (lf 2214830107) (lf 3277139) (lf 2214830107) (lf 2214830107)) (node (lf 12819259543) (lf 136354877866086) (lf 12819259543) (lf 12819259543)) (lf 6375989319) (lf 69826438291503))) (node (node (node (lf 565253) (lf 141304224522429) (lf 565253) (lf 565253)) (node (lf 88255274414894044026257412) (lf 3506559) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021045) (lf 51133398212635)) (node (node (lf 139273) (lf 3326221) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 16643981319) (lf 129205167055019) (lf 129205167055019)) (lf 1017924579749298371) (lf 6376103969)) (node (node (lf 1253401) (lf 3473717) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 126455917625396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 1117024664621465800)) (node (node (lf 12684894365) (lf 3375457) (lf 12684894365) (lf 12684894365)) (lf 1515701) (lf 5436465229) (lf 140203773485263))) (node (node (node (lf 79790579942186610048679940) (lf 141304358887647) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766243) (lf 12482723845) (lf 11342766243) (lf 11342766243)) (lf 12819325103) (lf 1810525)) (node (node (lf 5570256915) (lf 3277079) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 14227767313) (lf 11879686315) (lf 11879686315)) (lf 117111478853827) (lf 15772475619)) (node (node (lf 119307817394327) (lf 3277119) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 3424615) (lf 10805829787) (lf 10805829787)) (lf 12416524441) (lf 5704933395) (lf 13577312605488510795824))) (node (node (node (lf 9887797121271134814212) (lf 141304224751857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 16643981317) (lf 26940786647049) (lf 26940786647049)) (lf 12819341489) (lf 68725718556701)) (node (node (lf 46731190542357) (lf 3359011) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 17046683665) (lf 4228243499) (lf 4228243499)) (lf 13893181639) (lf 61029808365607)) (node (node (lf 50031738707987) (lf 3408201) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447603) (lf 139652204838996) (lf 103916265447603) (lf 103916265447603)) (lf 15906480331) (lf 139104127639757)) (node (node (lf 10805829785) (lf 3441009) (lf 10805829785) (lf 10805829785)) (lf 105016045559987) (lf 121510599237781) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597573) (lf 140754200232120) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 3375485) (lf 15235113123) (lf 15235113123)) (lf 68723570860061) (lf 14564368537)) (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 14227767303) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 69825364451407)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 11275108392) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (node (lf 104465954128022) (lf 16644915320) (lf 104465954128022) (lf 104465954128022)) (lf 14027448523) (lf 132507192090855))) (node (node (node (lf 1613957) (lf 140754468700348) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 1089543) (lf 99517413531813) (lf 99517413531813)) (lf 12685058205) (lf 12765570287955624935450)) (node (node (lf 1187977) (lf 3260687) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 17046683655) (lf 1417261) (lf 1417261)) (lf 55530236715075) (lf 1585318752055590944)) (node (node (lf 31338296188949) (lf 3211577) (lf 31338296188949) (lf 31338296188949)) (node (lf 3557187603) (lf 138550545711156) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 1117024664621220008)) (node (node (lf 14832607389) (lf 3490145) (lf 14832607389) (lf 14832607389)) (lf 1515689) (lf 62127843418185) (lf 9372026984762366017742))) (node (node (node (lf 6198790635083801870468) (lf 140754603065566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 14227767301) (lf 15503532199) (lf 15503532199)) (lf 1564831) (lf 6241869853)) (node (node (lf 12013707411) (lf 3490073) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 819217) (lf 11879686309) (lf 11879686309)) (lf 954873085387358340) (lf 15772442787)) (node (node (lf 119309428007061) (lf 3359043) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834789) (lf 15705112648) (lf 33538661834789) (lf 33538661834789)) (lf 5436448843) (lf 68727060930661)) (node (node (lf 10671579287) (lf 3178861) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 1744981) (lf 132507192107185))) (node (node (node (lf 1286277) (lf 1157564759124410608) (lf 1286277) (lf 1286277)) (node (lf 10920688686960707141640) (lf 17046683653) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17248542897) (lf 121510733455517)) (node (node (lf 83418980732527781374738436) (lf 3178789) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 102264782405656) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 1612345298024710182)) (node (node (lf 120407194837147) (lf 3539273) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 131956025983066) (lf 101716973625493) (lf 101716973625493)) (lf 14832738501) (lf 1135039063399416012)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 990910679573102740) (lf 679987))))) (node (node (node (node (node (lf 286725) (lf 3080313) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 3539315) (lf 6644097059) (lf 6644097059)) (lf 102816351084699) (lf 14967054535)) (node (node (lf 1679533) (lf 3227907) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 1187975) (lf 128104984289447) (lf 128104984289447)) (lf 17248526497) (lf 1135028616763703500)) (node (node (lf 99516339626131) (lf 3211559) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 44535120453701) (lf 128108608643239)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 828761849185206420) (lf 1917028) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465227) (lf 1957999))) (node (node (node (lf 1597587) (lf 68726792364093) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 3506557) (lf 55528894275619) (lf 55528894275619)) (lf 11658900734476825231388) (lf 119311307448473)) (node (node (lf 1433735) (lf 3293449) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 1106020) (lf 102816082665643) (lf 102816082665643)) (lf 97322144410151951708749891) (lf 14967070879)) (node (node (lf 10671562903) (lf 3178801) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 138549740404776) (lf 11879702697) (lf 11879702697)) (lf 128106595147913) (lf 136904835915977)) (node (node (lf 6241624093) (lf 3440987) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 139654083887216) (lf 31339638497305) (lf 31339638497305)) (lf 14966972619) (lf 132507192058063))) (node (node (node (lf 581639) (lf 69826438225983) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 1187973) (lf 1368103) (lf 1368103)) (lf 139100905971869) (lf 121510733373595)) (node (node (lf 1543675923) (lf 3178773) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 11275477032) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 1859683)) (node (node (lf 10330428896601853558792) (lf 3440955) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12148170915) (lf 12483067962) (lf 12148170915) (lf 12148170915)) (lf 129206509478091) (lf 130307900137643)) (node (node (lf 6375612447) (lf 3391845) (lf 6375612447) (lf 6375612447)) (lf 16711622809) (lf 132505178595533) (lf 9372022478413690945710))) (node (node (node (lf 630801) (lf 140203706269886) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 1089636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819325087) (lf 68725718605853)) (node (node (lf 1220629) (lf 3277083) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 1917073) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 119860995244116) (lf 33538661720085) (lf 33538661720085)) (lf 7315529805) (lf 68726792429645)) (node (node (lf 14966841503) (lf 3162479) (lf 14966841503) (lf 14966841503)) (lf 34638576050203) (lf 1531274456545771588) (lf 141303419347153)))) (node (node (node (node (lf 548871) (lf 25233924152) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (lf 846779546229620890) (lf 14899937478)) (node (node (lf 647185) (lf 3293443) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 11275395112) (lf 128104447385737) (lf 128104447385737)) (lf 1153025970829459616) (lf 1135028616360984732)) (node (node (lf 117108525703317) (lf 3375401) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 138548666662936) (lf 16040452263) (lf 16040452263)) (lf 1477224663142154308) (lf 131407143526599)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416606359) (lf 17046683748) (lf 12416606359) (lf 12416606359)) (lf 5302214727) (lf 69826572574799))) (node (node (node (lf 73733) (lf 1711436585126035516) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (lf 16980091067) (lf 1794139)) (node (node (lf 1695919) (lf 3244301) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 1917063) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 17114587295)) (node (node (lf 10671546515) (lf 3375413) (lf 10671546515) (lf 10671546515)) (node (lf 132503030833321) (lf 116560312827956) (lf 132503030833321) (lf 132503030833321)) (lf 128107668971721) (lf 136905372803241)) (node (node (lf 12684861595) (lf 3342685) (lf 12684861595) (lf 12684861595)) (lf 1405154423310975000) (lf 16040845519) (lf 140203773485287))) (node (node (node (lf 1630343) (lf 1720444884026638398) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 11275378728) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823216705567) (lf 999920078253801626)) (node (node (lf 1812127763) (lf 3162391) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 12483436602) (lf 7315234853) (lf 7315234853)) (lf 97926681079912863791333380) (lf 6913024067)) (node (node (lf 84122774184073) (lf 3277117) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466515) (lf 136351925076026) (lf 1466515) (lf 1466515)) (lf 120410416439491) (lf 129207851638955)) (node (node (lf 4228112407) (lf 3539301) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 1080978823360118928) (lf 62129856716849))) (node (node (node (lf 368669) (lf 141304358969585) (lf 368669) (lf 368669)) (node (lf 31339370061863) (lf 1917061) (lf 31339370061863) (lf 31339370061863)) (lf 17114325167) (lf 8389369933)) (node (node (lf 46731190509587) (lf 3178785) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 16644186232) (lf 4228259887) (lf 4228259887)) (lf 113812943986883) (lf 13134568224772871192612)) (node (node (lf 50029725442067) (lf 3260743) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363446580124630417428) (lf 131955623329876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 139104396091627)) (node (node (lf 2214830105) (lf 3342703) (lf 2214830105) (lf 2214830105)) (lf 11584834534455803985946) (lf 12544200348022960848916) (lf 9445818464107210014896)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904835801273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 3539321) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 14899789974)) (node (node (lf 385055) (lf 3449251) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 12483354682) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 6376087583)) (node (node (lf 7822122132367603810436) (lf 3506473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 109962437656616) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142154248) (lf 1071984270166999238)) (node (node (lf 1946378261) (lf 3375445) (lf 1946378261) (lf 1946378261)) (node (lf 12013854871) (lf 138553901154406) (lf 12013854871) (lf 12013854871)) (lf 7449731143) (lf 13503521126143398363182))) (node (node (node (lf 1122437) (lf 139104127525053) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 3539327) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 52232909905947)) (node (node (lf 270353) (lf 3162383) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 16644104312) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 6376005665)) (node (node (lf 31338296188951) (lf 3506485) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466419) (lf 15704948788) (lf 1466419) (lf 1466419)) (lf 8560226109437932765320) (lf 1117024664621465768)) (node (node (lf 14832378013) (lf 3408225) (lf 14832378013) (lf 14832378013)) (lf 12416622761) (lf 5436465225) (lf 140203773485231))) (node (node (node (lf 79791760533807327459983364) (lf 141304358887615) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 12483338298) (lf 127004935774371) (lf 127004935774371)) (lf 12819325087) (lf 6241869909)) (node (node (lf 82814444134824463330082835) (lf 3375385) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 14228267092) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 15504007363)) (node (node (lf 101715094462601) (lf 3309887) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538930286643) (lf 119860189937736) (lf 33538930286643) (lf 33538930286643)) (lf 981897982156300482) (lf 1062978719843958954)) (node (node (lf 10805829783) (lf 3457383) (lf 10805829783) (lf 10805829783)) (lf 16711622825) (lf 6107586627) (lf 1657386792661942320))) (node (node (node (lf 1286289) (lf 17249050873) (lf 1286289) (lf 1286289)) (node (lf 31338833158153) (lf 16644087928) (lf 31338833158153) (lf 31338833158153)) (lf 17248542909) (lf 105181121517887267174711324)) (node (node (lf 46732801155093) (lf 3424547) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 17046839422) (lf 7449468971) (lf 7449468971)) (lf 127007486189767) (lf 61029808136231)) (node (node (lf 10404224882845128286226) (lf 3424585) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996995733) (lf 14630551642) (lf 103915996995733) (lf 103915996995733)) (lf 14027432133) (lf 139104127639725)) (node (node (lf 10805813401) (lf 3457393) (lf 10805813401) (lf 10805813401)) (lf 105016045559979) (lf 119311307415701) (lf 9445818463007429755056)))) (node (node (node (node (lf 1204359) (lf 136904768684216) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 3391869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810925) (lf 16711885001)) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 14228185172) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 69825364451359)) (node (node (lf 1252013892092182534) (lf 3244331) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11216124826914660876304) (lf 126455112319016) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 119311039013063) (lf 1071983720075411622)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 101167016493206) (lf 16913350780) (lf 101167016493206) (lf 101167016493206)) (lf 14027448519) (lf 140203907735787))) (node (node (node (lf 1105927) (lf 1153060608667254972) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 1106053) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16980091061) (lf 12765561280206010400794)) (node (node (lf 1319057) (lf 3293455) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 17046757502) (lf 3288703019) (lf 3288703019)) (lf 46734412128323) (lf 193520355475488)) (node (node (lf 31338296188937) (lf 3277113) (lf 31338296188937) (lf 31338296188937)) (node (lf 3959840803) (lf 139650057355316) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 131407546245347)) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515673) (lf 7583965261) (lf 9372026984762366017710))) (node (node (node (lf 7379382255801213173892) (lf 140754603065534) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 14228168788) (lf 11745419427) (lf 11745419427)) (lf 2089151) (lf 51133398294605)) (node (node (lf 10403111059) (lf 3522841) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 1187940) (lf 12685025453) (lf 12685025453)) (lf 954875284410613892) (lf 1053968771877191842)) (node (node (lf 6789122479188201341064) (lf 3391811) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 131954818023496) (lf 33538661834773) (lf 33538661834773)) (lf 5167996997) (lf 62129722662989)) (node (node (lf 12819095707) (lf 3195245) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 51132995625029) (lf 141303419363561))) (node (node (node (lf 1417349) (lf 3162371) (lf 1417349) (lf 1417349)) (node (lf 10920724715757726105608) (lf 17046741118) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17248542881) (lf 139103053766861)) (node (node (lf 83418980840616371454885892) (lf 3195173) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 109961363914776) (lf 11879702699) (lf 11879702699)) (lf 15503777987) (lf 1612349146650951718)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 136354072559706) (lf 103915996881045) (lf 103915996881045)) (lf 15906480325) (lf 1135039063399415980)) (node (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 120960776315028) (lf 203416228479026))))) (node (node (node (node (node (lf 548869) (lf 25233924152) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 855787295844221098) (lf 14967054487)) (node (node (lf 918828892453732484) (lf 3252619) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 10200743943) (lf 128105521160359) (lf 128105521160359)) (lf 17248493745) (lf 995415378645057692)) (node (node (lf 117108525670547) (lf 3227943) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 15704719384) (lf 12819226795) (lf 12819226795)) (lf 40136939708425) (lf 131407277777095)) (node (node (lf 120409073901723) (lf 3359055) (lf 120409073901723) (lf 120409073901723)) (node (lf 846776247694688404) (lf 16107044964) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436465223) (lf 69826572574823))) (node (node (node (lf 1597603) (lf 208915598770268) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 3539325) (lf 29140078370853) (lf 29140078370853)) (lf 12685107381) (lf 136903762026649)) (node (node (lf 1695879) (lf 3326217) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 15435874311) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 140202699612367)) (node (node (lf 10671562903) (lf 3211569) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 139649252048936) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035269) (lf 136904835915945)) (node (node (lf 85837127663781805736280084) (lf 3490139) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279119913) (lf 138555109113976) (lf 66524279119913) (lf 66524279119913)) (lf 16040714443) (lf 132507192058031))) (node (node (node (lf 1122439) (lf 210015244632158) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 10200743941) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 122610245001371)) (node (node (lf 1812111379) (lf 3195157) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 12080021521) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 6913040483)) (node (node (lf 10330428900450345598984) (lf 3506491) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 131407411962059)) (node (node (lf 2080595991) (lf 3424613) (lf 2080595991) (lf 2080595991)) (lf 12416622761) (lf 132505178595529) (lf 1974385))) (node (node (node (lf 237573) (lf 141304359002361) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 15435874309) (lf 1384489) (lf 1384489)) (lf 17114325179) (lf 6241820749)) (node (node (lf 29138736029715) (lf 3440925) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 16107044881) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151012419) (lf 1603340847750594628)) (node (node (lf 7969822190145161560200) (lf 3162439) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93089501971846011145191444) (lf 14227898452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241755205) (lf 68726792429613)) (node (node (lf 1318945) (lf 3211631) (lf 1318945) (lf 1318945)) (lf 32439015923739) (lf 12544200348022960848916) (lf 141303419314385)))) (node (node (node (node (lf 286739) (lf 141303956185305) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 3449251) (lf 12013838499) (lf 12013838499)) (lf 855786745484361882) (lf 14899937430)) (node (node (lf 253959) (lf 3326211) (lf 253959) (lf 253959)) (node (lf 128105521225897) (lf 12080021511) (lf 128105521225897) (lf 128105521225897)) (lf 1153025970829394080) (lf 1826911)) (node (node (lf 117110136316053) (lf 3408169) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 139648178307096) (lf 16040583343) (lf 16040583343)) (lf 12101424440460528091144) (lf 131407143526567)) (node (node (lf 981886983952629915) (lf 3162451) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416508055) (lf 15705358438) (lf 12416508055) (lf 12416508055)) (lf 6375989323) (lf 69826572574767))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 3441023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 52233044189267)) (node (node (lf 927837191354318982) (lf 3260685) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 16107044871) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 1144036915530023070)) (node (node (lf 1237139) (lf 3391797) (lf 1237139) (lf 1237139)) (node (lf 16174686381) (lf 119858847760436) (lf 16174686381) (lf 16174686381)) (lf 128107668906121) (lf 132506789159081)) (node (node (lf 14832345243) (lf 3211615) (lf 14832345243) (lf 14832345243)) (lf 1405189058262892568) (lf 8781650092566125297862) (lf 131407411994831))) (node (node (node (lf 1122313) (lf 1720444884026638398) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 12080021509) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1432179320012783646) (lf 120960977551514)) (node (node (lf 5570224147) (lf 3211543) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 13422362641) (lf 7315365933) (lf 7315365933)) (lf 97926681115943859833552900) (lf 6913024035)) (node (node (lf 101715094462613) (lf 3309885) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (lf 129206509461699) (lf 1071986469458690250)) (node (node (lf 6375596055) (lf 3359079) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 6107603027) (lf 1657386792662171728))) (node (node (node (lf 630813) (lf 17249067257) (lf 630813) (lf 630813)) (node (lf 31338833174537) (lf 16107044869) (lf 31338833174537) (lf 31338833174537)) (lf 17114325151) (lf 8389369885)) (node (node (lf 46732801122323) (lf 3211553) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 16912449553) (lf 7449485359) (lf 7449485359)) (lf 13490512067) (lf 1603340847750348836)) (node (node (lf 50031738724379) (lf 3342663) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 136353669906516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 132507057873101)) (node (node (lf 10625473221738958618640) (lf 3375473) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11584825526706189451290) (lf 1531274456545656852) (lf 8892402629997261095088)))) (node (node (node (node (lf 1204357) (lf 140754200363224) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 3187075) (lf 15235080355) (lf 15235080355)) (lf 68723570860085) (lf 14564368585)) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 13422362631) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 8523604047)) (node (node (lf 7822230220957683957892) (lf 3522857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 116559507521576) (lf 62125695672361) (lf 62125695672361)) (lf 1477224663142137864) (lf 1071984270166999206)) (node (node (lf 4093878299) (lf 3391829) (lf 4093878299) (lf 4093878299)) (node (lf 12819161239) (lf 139653412798566) (lf 12819161239) (lf 12819161239)) (lf 7449862223) (lf 13503584177088541343790))) (node (node (node (lf 1220741) (lf 140754468831452) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 57349) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 12765570287955625001034)) (node (node (lf 401425) (lf 3211535) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 16912449543) (lf 837765199746654370) (lf 837765199746654370)) (lf 42336097181763) (lf 6241787937)) (node (node (lf 31337759301641) (lf 3522869) (lf 31337759301641) (lf 31337759301641)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 1080992019110232232)) (node (node (lf 12684861589) (lf 3440993) (lf 12684861589) (lf 12684861589)) (lf 12416622745) (lf 7583965263) (lf 140203773452495))) (node (node (node (lf 79791760605864921497911300) (lf 141304358756543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745435815) (lf 13422362629) (lf 11745435815) (lf 11745435815)) (lf 17114325179) (lf 6241869901)) (node (node (lf 10134659219) (lf 3408153) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 14630469649) (lf 12684992683) (lf 12684992683)) (lf 117111747322053) (lf 15504007331)) (node (node (lf 119307817394325) (lf 3350935) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638579237) (lf 13422592072) (lf 31339638579237) (lf 31339638579237)) (lf 1053955576194228418) (lf 1071985919098699946)) (node (node (lf 12819112095) (lf 3506535) (lf 12819112095) (lf 12819112095)) (lf 16711622809) (lf 6107586579) (lf 1657386792527724592))) (node (node (node (lf 1417361) (lf 17249050865) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 16912449541) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819308721) (lf 121510733455565)) (node (node (lf 46732801187861) (lf 3457315) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 92369177608216) (lf 4228243495) (lf 4228243495)) (lf 15503794375) (lf 1612349146651181126)) (node (node (lf 10404368998033204142098) (lf 3457353) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 99517816152213) (lf 126458467762266) (lf 99517816152213) (lf 99517816152213)) (lf 14832771277) (lf 139104396091597)) (node (node (lf 725166411895472272) (lf 3482023) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559963) (lf 121510330671253) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 1153058409375531192) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 14564270233)) (node (node (lf 1433745) (lf 3178761) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 14630469639) (lf 32438613270563) (lf 32438613270563)) (lf 5033746499) (lf 12913288357382577569822)) (node (node (lf 1252017190627065862) (lf 3260715) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97318524526761) (lf 15704850472) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035271) (lf 136905372803303)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (node (lf 104465954029718) (lf 17047568510) (lf 104465954029718) (lf 104465954029718)) (lf 14966989007) (lf 132507192090831))) (node (node (node (lf 73735) (lf 139104060407996) (lf 73735) (lf 73735)) (node (lf 774711505958748292) (lf 139269) (lf 774711505958748292) (lf 774711505958748292)) (lf 16980091053) (lf 12765570287405265141786)) (node (node (lf 1450129) (lf 3326223) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 10200743953) (lf 3020251173) (lf 3020251173)) (lf 55530505150531) (lf 1585318752055590944)) (node (node (lf 84626873552489231146975240) (lf 3309881) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959840787) (lf 109963645616186) (lf 3959840787) (lf 3959840787)) (lf 1486230763086635074) (lf 131407546245323)) (node (node (lf 1302559) (lf 3195235) (lf 1302559) (lf 1302559)) (lf 2039993) (lf 7583965257) (lf 8855513644349823500462))) (node (node (node (lf 7379454313395251101828) (lf 140754602934462) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (lf 17114325167) (lf 68725718605909)) (node (node (lf 12013723795) (lf 3162395) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 15435874321) (lf 15906250925) (lf 15906250925)) (lf 954875284611965060) (lf 59930162520133)) (node (node (lf 7969714099905612644488) (lf 3178821) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 136352864600136) (lf 29140480991253) (lf 29140480991253)) (lf 7315497035) (lf 62129722662957)) (node (node (lf 14966579355) (lf 3244397) (lf 14966579355) (lf 14966579355)) (lf 34638710399003) (lf 51132995624981) (lf 132507192074417))) (node (node (node (lf 1679493) (lf 3187075) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218145800) (lf 139271) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 17248526521) (lf 139103053766813)) (node (node (lf 86321931657363) (lf 3227941) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 116558433779736) (lf 11879702695) (lf 11879702695)) (lf 15503843527) (lf 13208364209366475784230)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (node (lf 6936804533563976614036) (lf 138553095848026) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15906611405) (lf 1080994218401956012)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 105015911276715) (lf 118761551593620) (lf 1859763))))) (node (node (node (node (node (lf 155655) (lf 25233924152) (lf 155655) (lf 155655)) (node (lf 87650737709102135901454371) (lf 3375481) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221082) (lf 14564253847)) (node (node (lf 253969) (lf 3260675) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 10201653272) (lf 128104984289445) (lf 128104984289445)) (lf 855787295642878112) (lf 1135028616763703452)) (node (node (lf 117110136283283) (lf 3260711) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (lf 44535120453641) (lf 131407277777063)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 16643981412) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 62129856897103))) (node (node (node (lf 873787397950718084) (lf 208915598770236) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 3359103) (lf 55528357437477) (lf 55528357437477)) (lf 12685107373) (lf 136903761928345)) (node (node (lf 1433759) (lf 3178765) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 15436144742) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 140202699612319)) (node (node (lf 1253527) (lf 3244337) (lf 1253527) (lf 1253527)) (node (lf 16174686383) (lf 102266661453876) (lf 16174686383) (lf 16174686383)) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 10805813403) (lf 3178845) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 139654620758136) (lf 66524279119897) (lf 66524279119897)) (lf 14966972615) (lf 140203907735759))) (node (node (node (lf 1237127) (lf 210015244632126) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 10201636888) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 122060556427466)) (node (node (lf 3422724115) (lf 3227925) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 12080783412) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 10330428900450345582600) (lf 3522875) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1532083) (lf 15704997946) (lf 1532083) (lf 1532083)) (lf 129206375243971) (lf 131407411962027)) (node (node (lf 4228112411) (lf 3457381) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 132505178579145) (lf 62129856946257))) (node (node (node (lf 368645) (lf 141304359002353) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 15436128358) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 8389369941)) (node (node (lf 46730922074131) (lf 3490077) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 16107315312) (lf 1433647) (lf 1433647)) (lf 12027628456416746422278) (lf 1603340847750594596)) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 126458065109076) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497029) (lf 13429734148748914294828)) (node (node (lf 2214846493) (lf 3285391) (lf 2214846493) (lf 2214846493)) (lf 11584834534455804051498) (lf 1531274456545771540) (lf 141303419314353)))) (node (node (node (node (lf 548883) (lf 141303956185273) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 3473785) (lf 15235063971) (lf 15235063971)) (lf 1548349) (lf 14497136790)) (node (node (lf 385031) (lf 3350935) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 12080701492) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1153025970560958624) (lf 6376087631)) (node (node (lf 117110136348821) (lf 3424553) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 98967321215016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101424440460528091144) (lf 127008828350631)) (node (node (lf 1286173) (lf 3195219) (lf 1286173) (lf 1286173)) (node (lf 12819259559) (lf 131956831289446) (lf 12819259559) (lf 12819259559)) (lf 7449731147) (lf 69826438291535))) (node (node (node (lf 303109) (lf 141304224653533) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 3473791) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 51133398278171)) (node (node (lf 1187857) (lf 3293453) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 16107233392) (lf 129204361715875) (lf 129204361715875)) (lf 15235375299) (lf 6376104017)) (node (node (lf 1302679) (lf 3424565) (lf 1302679) (lf 1302679)) (node (lf 16174686377) (lf 12080414772) (lf 16174686377) (lf 16174686377)) (lf 8560262142083443769540) (lf 136904835670185)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (lf 1405189058262794264) (lf 1712209) (lf 131407411994799))) (node (node (node (lf 40134926082057) (lf 1720444884026638398) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 12080685108) (lf 96218610196643) (lf 96218610196643)) (lf 1564859) (lf 122060489179290)) (node (node (lf 3422773267) (lf 3227927) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 13422960712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 112713432342723) (lf 13060754226330580041762)) (node (node (lf 119307280507029) (lf 3162431) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (lf 129207314800843) (lf 1071986469458690218)) (node (node (lf 6375858207) (lf 3408231) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 5704933443) (lf 1657386792662171696))) (node (node (node (lf 630829) (lf 17249067249) (lf 630829) (lf 630829)) (node (lf 31339370061861) (lf 16107217008) (lf 31339370061861) (lf 31339370061861)) (lf 12819341497) (lf 68725718556749)) (node (node (lf 29139004497941) (lf 3277089) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 16912621692) (lf 3154468903) (lf 3154468903)) (lf 127007083520195) (lf 1892455)) (node (node (lf 50031738740763) (lf 3375433) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 138552693194836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 132507057873069)) (node (node (lf 10805829789) (lf 3408241) (lf 10805829789) (lf 10805829789)) (lf 11584834533905444192282) (lf 121510599237829) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335429) (lf 140754200363192) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 3219847) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 16711885013)) (node (node (lf 647215) (lf 3514795) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 13422878792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 8523603999)) (node (node (lf 7822230220957885309060) (lf 3162411) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215841098488869093392) (lf 119858042454056) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119310502125765) (lf 1044962122311188646)) (node (node (lf 6241361947) (lf 3424597) (lf 6241361947) (lf 6241361947)) (node (lf 104465954128038) (lf 16108044400) (lf 104465954128038) (lf 104465954128038)) (lf 100949364644900102929465414) (lf 13503584176538181550126))) (node (node (node (lf 1351813) (lf 140754468831420) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 1105925) (lf 99517413499043) (lf 99517413499043)) (lf 12685058221) (lf 12765570287955625000986)) (node (node (lf 663569) (lf 3244303) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 16912539772) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734143692867) (lf 193520355475536)) (node (node (lf 18143619751945) (lf 3178809) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187619) (lf 136351522422836) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 1117020816129196200)) (node (node (lf 14832345237) (lf 3473761) (lf 14832345237) (lf 14832345237)) (lf 16711622837) (lf 5436448841) (lf 140203773452463))) (node (node (node (lf 110512261243017) (lf 140203773386943) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 13422862408) (lf 127005338443943) (lf 127005338443943)) (lf 1564847) (lf 8389369947)) (node (node (lf 10403094675) (lf 3424537) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 14630920282) (lf 15906218155) (lf 15906218155)) (lf 918844288368394372) (lf 15772442819)) (node (node (lf 101715094446217) (lf 3547567) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579221) (lf 126457259802696) (lf 31339638579221) (lf 31339638579221)) (lf 1679437) (lf 1941613)) (node (node (lf 14966595743) (lf 3539303) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 12470404363979179180050) (lf 132507192107241))) (node (node (node (lf 1679505) (lf 17249018097) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218145828) (lf 16912523388) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17248542905) (lf 139103053766869)) (node (node (lf 83417800140907063963435012) (lf 3522851) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 98966247473176) (lf 7449468967) (lf 7449468967)) (lf 13893165251) (lf 1612349146651181094)) (node (node (lf 102815008792731) (lf 3490121) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 15705260122) (lf 103916265447573) (lf 103916265447573)) (lf 15906513101) (lf 139104396091565)) (node (node (lf 1335331) (lf 3506545) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 120960776315076) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 1153058409375531192) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3441021) (lf 29139809902627) (lf 29139809902627)) (lf 11658617006051033448476) (lf 16711884953)) (node (node (lf 1695889) (lf 3211529) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 14630838362) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5570617411) (lf 14967070927)) (node (node (lf 10268893331) (lf 3309867) (lf 10268893331) (lf 10268893331)) (node (lf 11879702701) (lf 131952670539816) (lf 11879702701) (lf 11879702701)) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 4093878293) (lf 3359067) (lf 4093878293) (lf 4093878293)) (node (lf 104465551376534) (lf 136355548954736) (lf 104465551376534) (lf 104465551376534)) (lf 16040730831) (lf 132507192090799))) (node (node (node (lf 188423) (lf 1153060608667254972) (lf 188423) (lf 188423)) (node (lf 810740302977712260) (lf 1187845) (lf 810740302977712260) (lf 810740302977712260)) (lf 16980091037) (lf 122610379350219)) (node (node (lf 1712273) (lf 3358995) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 10201735192) (lf 4094009387) (lf 4094009387)) (lf 55531042021443) (lf 193520355377184)) (node (node (lf 10330320810210796666888) (lf 3359035) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1482931) (lf 116560715481146) (lf 1482931) (lf 1482931)) (lf 1486237360290627659) (lf 130307900334283)) (node (node (lf 2214846491) (lf 3309923) (lf 2214846491) (lf 2214846491)) (lf 12416524441) (lf 101553901283135817486237712) (lf 9372026984762365821102))) (node (node (node (lf 237585) (lf 1153061708313116862) (lf 237585) (lf 237585)) (node (lf 15503515811) (lf 14630821978) (lf 15503515811) (lf 15503515811)) (lf 17114325151) (lf 51133398294557)) (node (node (lf 12013756563) (lf 3195163) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 15436226662) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 59930162520101)) (node (node (lf 7969822190145161576596) (lf 3195205) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286629) (lf 138551887888456) (lf 33538930286629) (lf 33538930286629)) (lf 5436448837) (lf 68727060930637)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (lf 33539064487963) (lf 46734814781461) (lf 141303419347177))) (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218129416) (lf 1187847) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12685025441) (lf 139103053717709)) (node (node (lf 99516071190675) (lf 3309861) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 131407277777123)) (node (node (lf 120409073885339) (lf 3244363) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571364) (lf 139652607492186) (lf 846777897163571364) (lf 846777897163571364)) (lf 8707854109071898132676) (lf 1135037413930401964)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 105015911276699) (lf 120960574849172) (lf 1851570))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x331e6638ccc996b00bc016802b196a292466a8a6510c229e43488ccf10c229e451f8a37147a00bc0158a35188e330c1308459015a160427e80990c1e185c52c8cc91326265444d8891144e243442782ed04e921861de886d08b60e74130886099ab29240988067147a00bc016802b0dde333453c869119a6293419a836b125624b444d8891144e243442782750f0a1e4418c4cd3877a28dc014833f188e330c1848263004208241bf8383087211cc0898cd18c2e2062667ca4d066a0dac4968891121a09ea666c1e5146e0ef4436845b07320e74247834905fa098a65ac3c1196a2994665c2590e4a0e6c63584fb178d32d651e802f005a28d46638a790d22332c526833506d624ac44d8a27109e1e3c65a4ccb947e28dc51e8a35188e330c12a8459015a160404c8791109e289c44d89931992296461786170b4e183a664c031005a3132663c3c103ca21b422d839d091e0a0c40b4cc58792205a657c455179132ae1778133038a04640328001146a047446688cf1102221446f88b702e632ac6578a6499771a444244caf995e32ea661c33f07620e62657c259194e293419a802f005a09646574cab995632ee6608a48995732ac1998335149a0ecc1cc845b197629e2655c3b9197629e422d8399067e32ac5264cc1805e00ac65fc63104f531be6378910997b1a8c3094cbb947a28d44038a071136289c42488470b2a32d265cc32f0921218651f8a3710c21aa435580ac90c328fc51b861309fa1c44056845f10c132de2888a54996b1e4404c4caf994e32ba49ac899126932ce1e9832f052d32c644d8a27108d32be6548a4c995b2244483ca09100d222621e80848bcb322440342ef85de29241218133038a04640328003000228d408e88cd11a2220444488df120e05cc0ba824b05ea329c5268335195629c41e08c57073a24ac499889b112e289c4cd845b0bca212453c4cab805e00b4654c80914122874496836a994f0cfc1d9839a994b17a4651c897133532864398818993f1ba464ec5e91937271c4fa899899330dac64bc99b137624ca64ac971192728744ca4c91879a206a647c36b0dd232365ff89309917211c644ca07190f28a45134c858eb22982641c6f5190330dc5034c7f9826202263eca0b141a27c263dc6a10c2531e648e817498ef195c4144c7589c61bd2639c6c50dd131c64ba8c6f93ea283a636c87d122e0a7a635ca37005231a61a58349004d2416502890498cf21cc632c3bd102d318e62b8a4c98c30f9c49fc89b127d317e51f8a37077a0e7422c84570159316e44d8a071011165e3ab836590d220d2177c2ef048604cc0e2811900ca00bc0158001146a047446588cd119e234443e8881110a222446f88b7120e25ac0b981750b2e29c46238a4d18ae24b4448890d06ca09fa62bc335188300bc016836a987f0ef440c43658486311c5268335147a28d4174809918820d9444d8c3f088e0ef41ce4c4186220794207841514ea0ef44398490987f0c440f2893f144e0f9c20783bd18b612424c2c4f51895165e51e802f005628d461f82470132165c13f863198ae24422cbc9231016281c5058a0f1136224c44a8985136a25d46208a5500ce28f418c868f0f0e16d435b86310ca6165c52c84df189530fe018802f005600140018a3514ca093461f809705d22954274827f0a2231764bb891298b721b443b8a7914da31663c5884692ef225c4bb4c57912a283c4044c3f806200bc0168c3f09ea2824625889114b226544e185e90fea1ba45304c558792314e43b881698a313d438b4969940a25a261fcc3f18a10bbe0e282ee86cb00bc016892b140e0d945268c4718a320245384c4f87623122177c2ef00ce000c0008a35023a23344408919053d31362e685e8989718543074c11901218ce608892c8bcb00c4016868d0d6218cc61785e514b13106018802b1881312621d8490923b238c444891d053d311e19f83b7073531164348c43887620da620c5110b0a145261fc4f50c36183a61ec9e7123930ee19a841506cd30e64958c379452273261ac4c50dd130ce36286e6986310dc0424c1f8ade307a617c6170c19309e2d48c26985b1edc2d480ac98570acc3aa4c2984a61c9438b4c27861a02b2612c86b10b1308e36a8026984315c416b8084983f15c441a4c1d87f2192260dc2a30811306625984b0982f1e9c60ac86710b1304e4e18c11943a2822607c9f513a5303607185e6981711a435588629813101c0f18648980f061c3244c0588a6101a601c465080d300626f85ac97ff22544e34bfd898a178a5fdc46510c52fe61a3840697ef1b443ff4bf58f36216a5f9c87f00252fc607685e697df226c4c94bed84860e7a5e9c01304562f4a5f5c67b01092fa621a8bce97cf0d341a7802697cb1d3c3aa82e30ae202125f1c46508092f861a3840497bf22d45eec07111532204454487b90f6004a5edc6d70aa21d4a5ecc6d70db2009a5ebc0f517ab004c5e9c07110f628544534bd1916628544c34bcf8ee61dc40424bcd8a9e2f2e352864697930d042128406978f1ff45d94bc589ea182a5e1c4eb0a9612c25e0c013013221fc50b88b4977f22d404c4bbd904a2eee4498a1e97731fec40289f91452281a5dbc4a9094e1d325dac1270c1d2ece12c8716976308d41c14baf821a17f25d6c189002a02125d5c03501ae06a40c4809b0109) (ReplayFast.packedGroup 6 0x113c1dc839f1492090c6604133800a29c408c8a4d067e0ec41cd88bd0752292412c8a651006282444889c3026522f60028a7102322934661845b14f2111c016802b100e281c5048a0f1422226c4488895112e289c4ca897511b2212445e81469a2f161c68b4d57878a33aa65cc3c51971355619184869aa700c40168ce29aa30d04212837e9a570f141978486917b00c4016802b0d1a1acc35885ed14b21834309861509be34aa447c099111e22f2692c41507d1343e2de86be99a72734514896e998f1ff43a74c85830e193a0e2ca65026734fc53040058232001409981c518c6186c52a83a1006200ac40b8cc7149a0e8c5248ce11909331e1d0881718c6186c52a861714b204c4018802d0056331c2f68995112225c428a85bd14da1cac38e8cd2998f1944333891514e93216532872b14da29842de8d3f1a1e1452631c3a1103107160e286170c36296452a8031005a21cc43b8a7514da199c6924861932a28744d941c5806200b4439887714ea29b40e28a590cce17b44ca889113661aec346860c838b0e84018802b185e183c346881b09be071452a85bd0a221afc6918972838b04c4391872f14920e8c6698a4c800b001408c890b190a185c52c81c5088e21844cd889712660ef446f8ce518c62942430c031005e00b42f686510cce29d441c8835081e10ec3ab8a4d06de17a44988a610fea22544e386ea8a1b1fe42f441c58c2e29642868a79038a2184663450d8c2e296430d8a55006200b401581c51aa217b44c9899511362244513897110921a34359850d09be184a6a8c02f005a19443338a751072103c21d842b149a29441b783351a9f24bc1f4889312850716018802d0056051c46a8891132a17b4328866714ea20e4207843b038932164858c3e98bf129427f490b823200c4016802b1216185c30d8a5914aa21cc43b8a751a9e29b2485c119006200b4439887714ea29b4642887714da21b453c887314ea28fc51b8031005630bc307868d09be169c4858a550b7a14344b98893136a1adc32886570bee297425286a309fe02b41308c5e921730bc30785a70d1a13d44858a648e1f1c3c3ff4d4f8cce16f42f68995112225c44d9850d0d6e137c3468612990b296433385ed132e224c50f8c85104935361de881a9a9729542de85149a930edc40d4d47886220f2673c1870819245621d88389133226448a490b8f0a2114513889b12160ef462f881b0486339a6a2c78f1089243e506890e9a8734dc4144d41993a30d269fc031005e31ca69ec7750fe534ee3ba8d0a9a73116c6614d37977624ba69acbbb132d34ce3c28ce98d8a1bd2665c6c50df1300e36287850ded237e2278ce8910b096438a42ef868e300a0e2c6b91499001617781c50232000451a811d119e221445b8005199628fc51b8a3d146a237c1d483a714922934653825904aa330c532845b08b229e4056858101321e44698c8471a5f289c44d8a07100534b63da88589a57143452a4ccb888e332c1d083a707320cfc5264ccb85de237a626c4f50e25237e016802b1a11019612c8ca6800b01940e28001146a0474466888111be05d40b982ef023200c40158a71000a111c1ee8ce5149a1ae41d083a31492332c5328c4d102e2064397872b0c2e29545368a590b7a332464a8514989b21cc436887714ea29e453686910cae1e1435d884b908a321c4d846b9805e00b4015814706de01a668988d4800b29c403281c5000228d408e88cd1102237c0ba8173119e221445b897d05de0464018802f005a31341d0884b1032185c52c86530b9a17b44c989951336226c4488897133e26cc499800514f2116c6728399073a293419983a306da205c524840f05061222002c069000a1a4431a86b91a53160c29e4d27861202b2692c5ed0b7a265c3608d23912626d2425ca3d146a21cc436887714ea29e453686910cae1aec4d8889b144e212c3c5878d013134864cd8829112e288a5f7cbef144d3136018802d0056051c46a88d71122224c4968995136a315c5268ce51a42345430b8c4d14b1348622d887314f229d434886570d75347e38e88149a3b137c37a4d1b8d2a346635f8d178b122112673c02f00561cbc6734d1587922062689ca1d125934462f288449a1f25c4686ca1d1385342e3bb80849a13201c0a38d07942234164dd88d8991720143c28c8a9a071ca440a4d01900a33fe4498a0a91bb285446e4cfd8e5e324267dc8490b2a211a67cc65119ef103c41c48b5813205d445a8cf5942e237a679c7591865317662e851499df33bc4954cf1908a0be42264c89900e32244244cef9136289c4244ced88760ec42454ceb865e123a674c3470731339e13d8a4899cb0cfc1db8398922322544884cdd8d3e153c3274cb788562fe2177c2ef088e04cc0e2811900ca00c4017802d0056000451a8cdd023a0ef466188cd07322934440833318d60dac46f892d126605d4448889712e2266c6648a590c2e183c26f84ed196d338e33385ec99c31c9466fc3d3102d337617784470266071408c8065005e00b40008a3514e2047466188cd149a220446f817307c232a266dc68d108933663d0885a99af19fc41a4cd59012333e4148cb5941232ae50e8a1a85df32ac53882ef0266071408c8065000228d408e88cb119a233c43e8881110a248c46f88b702e632d40ba4ccd8c2e206a665c3c11995)) (q (ReplayFast.packedGroup 6 0x3a460968e2c9d1f2a0c5218381020e38b2745caef017a02ec5638e8b144e226c50c8829081e10542438e8d889e2b2a745c0bd017601d4039884510921e0c3c2844715c62b7c24386d10eaa11141fb87fe9d131aec4148e87995626ca742c0bb0172049c1e181629cff397404f809b0cee1ab2449c07300ee1a843448893133539de0138c2306921ffa449ce5d0ca21a3473b8ae700e601dc35086891cfe2bac72b8acf0742224c1dc8e85189604b41c587ff18461cca742c4f50e65224e73b8ae70ca2397403980770d421a2473f8aeb0d1a02fc05c86150a7214dc25984df09ea2b6c56f88050d8a281c5048a0b1136224444989cd138626d437a86e50f8e1ada615c6d918553a0e0b386369d031d5c41b4e1b89be386a73fc8651cfb185c61f4e7181c639c273dc78310b539e608383849cef01cc03b86a10d1239d64338e1c9ce7049c6c44e71896617f2737ce310ffd39ae1148c329cbb01dc0398e5d0d421a1272ece3515a61a345798e5d15ce2b8c735876b017e02f443a87ef0f061e6456f8845144e226c4e08a0710062bac394872b106e2b3c5618adb087613143628ac704521ba2736c61f1a9539ae3b580bf017a398c3c187f310e22bac734cd2f1089399e5fc8aca9cc702fc05e87f1105e1fb272ecaf300ee01cc342863f0ca21a345698e5d159e398c5758803140e226c5138ae315e61a3404e80751cce1b443ff834706920ad46c287549ccf2bcc3468adf1ccb1e144224e6395e61f1434680bf0172027c04e80771486186c7298adf0f821e145718adb0d8a398c26d853109be1bd44e8c9d1112628b44224e63813a01d401286d70eaa1ffc730c3470569397e13387ce9cbb39344d889b311362244513899513862b8c56d84c50bc61fd442286e50f061e143ab874d0da22b7a72dc349056939663ab86e49caf393472acd231005394e05f80b909ea1c8c30d85369ca3186c40d4e4f81e60daa726c5bd0d6d392e5168e49941a2742723c22906ce323461a4e458ed61f0a721c0bb0172390609383bb02c538fe6e188089c7302ec05c83a1074e38e271ec6d10e9938ee3b58ae29c732afc71bc12702c5313e05e80bb189d38d603b80730d1537861d0899b90d2378244bc99b1bf6225c4fb4e33867e2b1a718c02100461b6a717c3b7158d387670e8ae29c5b2f645714c239506290c3698c229b8302f405d83a11b8138ae419848c9a47348c5054e29881e20a2713c22906dd38961148c729c47137c2984e21898a2b6a70fc3a91011387605f80bd0f361dac3f74e1b8f061bd270cc3c10735385e207883c9c2b0f3440b4e1383d21afa708cd810dcd383e05e80b9074236b2706cc130dcd382e12f871a9c13097c38b4e078aaa193a702c867106d380e43388349c031b6c3ff4bbb977627126ffc3b7067e0dfa6fec5bd0f9937ee2de87d49bf302f405c8259051d37de2158aca9beb0ec42484df389861b926f8c4b30bfd37be3ab883c9bdb17a43348deb8b9e17445ea4de986860d140134de794fe28fc05780e701e22f526f2c40f06fd378e30d8617159e1314569487f942e21fa5f9c1eb0281220644084bf17e52f7e5ef80989bc302f405d8dc09bbf03bc1b44ddd85261e0c12186f69bb71c9c3894dd98d1a19226ebc8a700e1372e34686911b95375622784869ba72ef45054dd188aa12326e7c0f30bcd373626286e49b97191c56b4dc9867221ea43ecc9d0dc921ee43e887a9b8f111c207848c9b8b200c0798dc39422328c2f34dc188b6123a6dfc0f306d136f626286e51936178a6ddc0990f2622ec4d789e89b7332343734db7942a25ea6dac4a70ada136a6d9c209071a0e0a66bc8751b6222243ba8cd69b6320e441b86811a7536be1dc8dad84b20a5a444c43f111136ae3d2825d0e2936a61dc83969b4f216442e845f184d359e27e8d669b4b13ec38986130f4a1e8c09780ac9b4715e426d477f80ea01dc05f877f0fe536866ce87770eea2fac0428d9f887e20e26cec835106e10f45f54d9b8746366602781469b2f185c5b84d958d222dea6c9c64f0c8e184c06d867d03113646306851b0c25363e0e981df09192fae33e8bea9b1b116c42e4d8b88760e026acc4f30e2524b66ac892c9b1318643074d87848609ea6c2c7831089342e0d9857d1a15360e19784889b03304c4014d7f84120dfa6bec251073535ee50488029af334bc4244d7799fe200a6bac9f512e935ce27c871b1ae31e0c6984d6f847235b619f8382912b25d444a8d6b941e200a6b4c4f10c21359e3d187129acb0d045fb4d6384861c6a6b0c25f07351c3e38786129abf324c5044d5d84861c526adc3c31031352e1e78818946b0f3c40b490b8da21c4a000ca711216000451a4c63992617b251ac005148a187c63149c784860e6a000c90b14e200041d08119006200bc016802b146a21cc43b8a7514da237c5288335082a0db44968931112222544b889c71aba352a51ac3a11ab50eb6412811b990e2862000c90b000a000451a811b075a232c50a89369abb1c8c0e24d5b800a2914660c61f1035242e538890b198130963cd8c2499830014522861f198220626acca1d1219242e4858a70998300141e18a44995b2fbc4224951986e270246cc099089a22e44f38950917b090c37d41338cee20f2002c119000a29c409983a7195a00bc016892d18ae0dac528833311be) (ReplayFast.packedGroup 6 0x1be24e2c6e5177a2712784c6c51d6d3c167568af29d633ac44124e91868e0e7a4cbca0d132e178a716c759098a209469a85e29c5728344cb440388061ffa6c9c7cd112227ba5ecc82517761b9a4b9ca0d13891c2e715897317b21ffc54188930e16026c5218d9297b32b8c449870b0c26290c541812d17b11c2e3858aeb1c5a186c541809f1d2212b478084fe9d23224c7488e2a9c5b38ac449860b0c1a290c541812d1d3e38b246bca0d11ad3a7e7848e9f18d13a967888a2e9d3f12ac3274e9b90da206273bc8771a3d398e43b8d149c8b1fe42f3497395de1c2c575889300e601dc328868b0c2e182c30b83bd103221dc5738ead15e6206c7428abf09be25cc57384df15be2b6c71ac7591a663a6c41249739ca61c945678adb158616f43ac804f104a144c50f870f941a25ca385c70b0e1e200a505c61517891c3e57786511d3e2bcc5048a1d143620a420788250eae282c5068a2d1c5601cc03b868b0e1e2b1c7538acb068e113c2038405030e1ffc04e807514862a0c71a470f817a02ec04e807514862a0c19f83b1090e0e042238107108e1e0c5718bd90e1d313e0cd86ba97cf041c1c0470f8ffe1d343a7855117cd1c2e3878ae71126313c309860d1c8a13ec63487ff0e021c2c7314e459d3e38ac3878ae711262a0c04f8e771c8a148427f84ad1e0939de3878ee8989f1c3c573812d024e2afc75284df1cee21d456f8ed5189e201c50789f513a61bd43628ada9e23303c37a4ea595c638ac449812d0136290c5418bd91d493a7e3878ae71d3e224c3878ae712eb21bc42c470f95c638ac387867715de1f1440080bd017619444ba8adf0da21ffc78888791006282450e8a1b1052103c246838909213c464ba8adf11261eac6e3c45b10c525d6715870f12ea185456785bd0cee2bbc32888031412283c5058a1d13ea283450d89f3145a371c22d889310c61e0c75887cc9b8f2bbc3e28801017a02ec57988790f0a20a46e388469e1f1d2c2064f0d8f0a3c2e56f8f018da22b8a71ac21917b20ada611c09b00e63c1a387ce2b1c6a224c3878803141e27d44e98c231e023a467488f058956193c78487fe9e03224c7158e350e1e200c50789f513a6308c7804e9198d21ffa611ca431506308c748861298471b0c56f84df0dea1e14782470f9c56224c04f80771846049c30984fb18d21c3c3ff864f0da21552634ca43150631a2387c1271e121c3c1dd839a9e13026c03983471e0f0d2c0c44d939b262b8a611c8931c5625d44008e350c5213d4309812d18463c0604d8a4315062b8c752c7ff1b27184c09683470692364c2a880269c731b143ac8dcc92eb224c5218a830ca225d4306812d1d4a18340968aef14862a0c71c88051412287450d8ea715c62b2c5ec8efd868e1ffa779c2431b513b263ab87830e9d39de5218a8309f639da719c7830f99388626285ec9bd3290c5418de90ffd26561e8848692eb224c3068ec915e619444498e2b0cee2b4c4018a0f13ea274c4ba8a09143a2654093812d0c162afc26f8ef31c662b7c27a8acf0b7a38842854e338f0a1bd43fa85e70ffe03cc7194ef38d86308c7798ade9df3036c2034ea5958e0cfc716ce2d0ffd38ae4498e2b0ca22b5c7528ef915d63bf45738f011e0b3b0c5794f0397b21ffa780c6911e023a2c56f4f018d22395c5e28ace9dff08a41b54c5b98b6273277ecefd10ea3a9277ecef915d63a9456b8efd1c3a2bca77ec6911daa39a277dc3d30e69391605f80bd013a027c7318e450fe53aae05e80bb088e3aaa77ccef91c5630fa76ac0bf017a3b5277cc8731d493bde6998e4b109127464e88d329deb1d646e94e5b817e02f43ab8e5b0fd93bce3c286f49de32014777c40f199d3bb6239837e9dd7111c1cb4ee990ea2b9a773c6911cad3b9651787d31dc727d44f94ee18b7a142a76fc8031abe178a76ec3450ffd3b6e3488e68989302f405d83c9189122de45b80989ba7374c4014c839906200a76cccb510053b5e2ad853c989f0e9c6278ac6914f01c4453897b942a25ec29e4e2b95ae01cc03b86851c561a2276ac7831da938ae715861715d53b5671d87ee9cb71e645714be797ce396a715ce2b1d922bca715c615159e1a446bb80bf017a02ec32889b5145a3934422884915ce1e0c22388751c553b4e24e853c9da3026445c89e711de07b2715ce2b0fdd3b3e19f87fe9d9b0e9c4034ecb94862a0c7484ec991263b0a763c7ab15c53b164da86c09c1f0ea47078ac29d8721a46c64ec190062baa4dcc9bb13713afe01181871c0d3af63cd88629d7732d44164eb98aa22b8a75bc7590dc93ad63a485549d6702ec05c83cf0c4a3972758c75915b53abe5758ead90da02f405d845b1d570ef42474ea9817a02ec243885509213a9e20a88289d4b01dc03986889d47119442d4ea18eae3a7c3f748919122286c4124e9f8f362b8a74ec8050eb2374a74dcc371431289e5138e99945227b274bc7c10e993a5620784869cbb04340b248939cba2bac44988029cff046c4144e67904a226e08d88449127224c73f8aef15e61a3432880bd0176027c04d8a071412226c4488a27143621244148447081e1ab4243864107622b1c20a8e669d27374c4024e8f9a02287a745c7851cd139764498af31cfe39743468651013e026c5418a430c2e0ef440c86ad0c7e21dc5738e8b067e1ffc747847319ca))) (q (q (ReplayFast.packedGroup 6 0x11c013407192aa01c2009c955002522964aa88a4813326bc04c488b935e222a451c9af114522b64f388ac911b279c446488793ce221a4c0c9e7130125ae4f3896a9107281444148fd940a23f2467ca05119d231e50288c69143281445046cf942e1b3a478ca1711e1267e50b89da9323285c4d4497d942e25f248cca17123123ee50b88fa918b285c46248e9942a23a24a7ca15129d245e50a89169203285448048cb942a232a490ca0d1241239650688e4931f28747a244a3943a128a4c6ca1d1341250650e894091ef28a447b48e79452239a45fca29117d22c651488b092af28a44cf48c192ae23020d2c9570349034e4ab80d2928f255c4a348db92ae236a45dc9bb1175256e4dd89a4859f27d4167420793ea081a3fdca030ff5256650087fa924327f43fd48f793f21fea47ac9ff0ff51b3e4de86ce91e726fc36745d79322175a478c98f0bad23a64c685d68947256c25148e792b2128a167c921059d081e47a820691cb23cc10348c191ee081a45fc8f1040d069647481a49177239c0d248b991ca0692069c8c101a522c645f80d2813322ec04c48ad91720262038c8b100e122ae4558070911b22b40384013911a004a445c88b0025221e44380129107220c0094bd98eb22f626d2c01f1b49342e05d8d0a9cdf037c7374da78096369a6d0c8751b413d4e3628f529b670d246d9477f817a1dfa7cfc3d71f3d3d7e1a48f5e9e9f0eec7a74dab8daa36aa616c04b18590c6605a8318863702d418d41ed816607b207cc02d01f103ee01680fa862f02d418b4231805e08c2116c02f045908be017822e823b00fc08e424b8082092a126c0410499139e02184e689d3010c27444cb8062132a264c0310991133601884cc98531b5461440538056014a028c02b00a116fe05b85be80ab00ac02a40f7805a03da7cdc2d31f353fb64398fa0989321cc6244f4d817e3d32742c61f1d09317e0258c5e9b4700e46d144ff809613fa26cc03909b10176022805c8b9302fc2e445cb817e172a088c0350221044e01a8112822b00d408a4331817a0cc202cc04500b1016e022805a83eb02ec0fa4c278096309a08bc035022d098e024826289b700e426d44d78072135a26ec03909b9090601b8240847b00dc11e423f806e08fa11dc03704753dfe05d8f7e9f3b00d47ce4f258ada3c926dac0391b693fae1a38f609fd3015c0b14fe78a9e191a7f2c4fd0e353f8e3b588369fc307cc2484fdf8fd6167c3f94fdd8a061f327edc54f0da21eb43a64fd98a9e16b27b2c6971ec93f5e50d88069fab015c0b24fd38486137c38b4fd18e861932497ca0d125d3f3e0d3848a9437286c5044fcd83ba101a7e5c0e50281342e41b8d0b10713f263b6876f01093f1e3ab87ce9f8b2f3c41b4fc3855610127e0c1a1105122ce45980989f7f144c28a849509993ef63368fbb883a20a27dcc69710913ede077841d06d13e661888f989f6b06841b448af80e226bc4574fb38fea1b927d8cd7713e13ebe32b8b629f5b1fac2bb87f093e727cc4fa89b69f57075c2474fa989be182a7b4cf690f993e9e3628b6490ff21fc00949fb862e22a603888a91249274e50789f513a6282450e89fb0d8a1bd43fd849f09cd331e66384049f4b01c426488ab12c328144b04fa3881e038c1b4495f942e257a7d0c42b106d3e7e397862710393e7606b81a902293e6e10582409f3307942434f97842608442024f9589be1c4a7c9c65710493e4632886ba9437287450d88269f1f0b4c2024f8d8f56218a7c5c78310c53e26397861b10392f462df8bd101313e1e15984049f0b0d042024ef9869e3be24e1c78513853e06276860a9387200c3628a09141e28744fa89c313e6274c37387cf0dee08747c04f838d42218a7c0c31104860a3a7bfc1d1034e07d27becc8110053dee39588169ef3103c4134e998fea1bda4e6ce9913993dde3978e509eeb0a0c2474f738e5e206a7b8c4f70c153dbe2a684b09e072a6c1dc834711be04b452d8f029edb2dac7b5c75916c93da64138cab13dd3d9e206840503562f923bdc099116622723bcc77901061dea7b2c317013222cc4914965942a25927b1c6e70dda1b1c2644f6184b20e5a781cf0316d13d7e12f839e9ebb020403f877c9eb719dc41c8f598c92191c17181ab183e0212627ca1f136a19b462788289c131b547044f578d0219fc0424f5588fa11cc1cb4f53900a320437c4f5187060dfc0da81129e9f116409183989e9b15dc2e44dbd8d8a36f27a5c72b1c293d164fd87fa9e7b140c35b4d278092349a79bc4651d2138763d4846710b5337e3958cde9c0b21ac79b8e050ed638747a48f4510ba305c2368f3c9e931ea47a3c46b10b53d1635586a91e793d0e01a80390bf93d062e68bfc9e7f186c6814f379e6e1ea43d3879b1c3a3b0c3558f3d955602b279bce1d10d6216442d86a90d563cda034c06906d13cee30b85fa9e7315d441a4f3788ba10f421f8471015a28ec69d8085106a3cd62ba87ee9c3b21ac70e4f3388da1aac42e4f3184523c9c7354f2f956602b2796c1df0c253cae3628b8c9e5306ac32648b3942a22ca793cc8d06cd3c9625385549e4700d40da8d3a9e4300d401c85fe9e3f1c7c72d49e3942a278a78ec33506cd326e2f18c9b0dd13c6e262850b1e3332542f14f178eba1b9a78ac86510b13c4e43588149e2321dc3f94bbd8486) (ReplayFast.packedGroup 6 0x24444248447089611241ee908916fa421485950ed84521b147358d4521d71ba45df856717b942165768ab5074a0cd41b3840f18ae176430c861516162d7c027902f062212340f28d1b0d7e1aec5df88b30b6e4212859cd1306d6038c4c685fb1ce219443fa8636a11308a41d28d1306ce103c1b590eb0c32185483d90b32112013c81780e504f60c44020848d03ca346c0a288b7119e0472875cd1306d6038c68685fd09663a0437650e99a1a08a43628e6b0f0a1ba42b3907b21cf1da403889e0a13f1a4484f50e5809e22dc289851512d2438e24a84e8a1c3438473e8ba4a1c339f485050df8c2e205286ecadd154a2f7a83fd07f175139c66868d130dd239c41b550db8c324366093860ca1af174c4c750d583da1b02869c247048a2f02868c655219f16dc35b50cd9722428c58d50cb877643260938398a18f10441128366a10b231432c86b517ba05141129084a18b09fc13e81f90499430e2ea85d302de2f02860cb970b7a2d62453c9210c6a18dc36585590b0605b445350bf93721ada85ec7851096393285dc1b90d0942e607986530bcd42de4c790b594562112859cb5914ae2b3c83c50b1931e35ea857c59b0b9142ae8558b88a15b0c4c3e950ab94c642a656d90791705429e225844917bd42963fe8398a1470e9440350a194e62bac83c8b98a13709ec84d827ea13f297c56b8b7d20f22dda84ec0f9110e232284dc2e9213322a418c50978e3a205a849d093167142561de8398a1272b1c5279079166542460b88bd4a11f2c8c525908d958641e458e508b8c4a356a844cb05157e291c83c5087918e22aa842c3350cb219546eb841106da3c7406183a301f1420e18881e5091d42062de8512a0ff29ec5799079173941f63918814a0f702dc05986bea0f34194340867f20ef2f3c83ac889106d41ce3628b450f562d1a838cad7003e006c00e89a8a0df297454e8ad5162e2dec11483a5100e4174504506d899625ee4bd895ca0d7189c6ad5069866a263a826d04d02e5419e4bf853ca0cb20d441c843f179d418e1a48262a0c31d5c41a505f83da2234477498183da14f44c088eea0bb0cd46498d13131e0dac78e86c70d9203d4076841110f6375c82dc66520b3131c2f150578a7a220c4bf50478d8e411a82aca85157a414457f505391d607b2828c5cd0ca61adc35d8d17115a23bc0f68191033218dc2f38e2b134541064249051136a26cc497898d20823c72828c8490892112c19a86b70d76345c0f28bbf091625f420788891e3a155c495895711ee18d4827c6c70a79413667a8bbea0972a245248ac11092112c22488032093194c5048a11192626344c789b90bce18dc31a86c70d921adc06285831781411e3648bc0a08b25f429e50438d76346c3328bdea0830f7431b503f854a1d4281ec5fd094a183a81dc65716f540e635486ab003d40de2ce85a70a6d3d9e1598f66a06b29c45588ae9173e2c2435d86b703d607a4819c5bb0b6a2f7a818c10f08720e02817c3a9009e09fa816c65716fd40ae04f809b0d5940a60eb81f4a04f097438d502585663f243a750239f921d32810c0ab0b46407e3aa8a290569407638f8712a037169c2d184b0a03301f403c86891e41405e02580470c1d405639c8733130a1b4c36a8046a027195c5bb501183ba06227fdcffb172d403e2de804f0a2540362d586ad014e07843e087050c1d402e01b80350705402636c83430ffd401e3ed87df0e99401636b87fea0071354298500189a214c27ffc6d30e253ff61c08387068608f202ec0b900b93fee3ac8b829ff306243264ff794e62bac0424ff19b4a3fc43ac8ff58cae2dca7f7c6d70db2009a50eca1d1fde2092547c5fd036e17da449c8930cea2a3a7f9c12d07313fc66d28fef904e105432b8b2c9f370b443a74f458cae26a2551c4a709a62a8a545c021068a2a2a6d2cea7104a32de3ac8b2e95771c5438d85210e712ade20a8759153634dc4134ab3808e01241ce4aaf8c9a2a8c555c08103112a9e02580490e352a8e3a68a290f012a7e10883968477082c11d4a9b845230ea300c74d14521e042bd857d0c012a5e5258ac30bfa2a4c25986c30dc92a4e2fe85fb0af22a3e31f867914520212545c107150f0e0c1c082df04792a0e26b85f6943b28744124a818c4228ee391881a946f15442584a298e9a0b5c3aa423b85a608ea50ec6571681285e1138c3293e71af44f987d4942b1b4c6d2402794de009a501ca5b1405280653b8a0093ff29cc4ff49fd94f627f24fcca6b13f127d652b89f493cf293c4f349db948e276a4dfca67137d26f653189bc9377292c4dd49af94a626ba4d4ca5f135128362278cb6815b290c05649a5948626924d0ca41134101160198044807728e401d495580522552502c0371f350176019805c80b300cc02c405b8066016a029c0b100a50146058805080ab02c402a4053807a014a028c03d00a1015601e8054815b28ec056401f803e02b200ec01d0159006e00d80ac804f2abc0134a039536009a500cab7004d27fe559802693fb2aec01349f99556009a4faca97004d279e547802693b72a1c01349bf954e009a4decaa3004d26ee5458026935f2a4c01349a9953e009a4d2ca83004d268654080268147028c01340a18142009a025c04b004d01260248026808b0114013403b8076009a4aaca37004d02960528026808f)) (q (ReplayFast.packedGroup 6 0x28444dc8a7507b2440c2098b9b21d22e4c36887ff06920d2c500855114521d5415a826120ef13ec38d4f5ba0ee3d6a875c75b0b761f32854c2290d8a39ac3c890eaa14307b435e5077a0ee42a41d290a0a15341dc33b8839081e428488186771e4242a2881c22918223c72880c757211b12cc376507f84521bb283bc6771e4242321f2c00b07ca39f45b7504f80e226ac33943e587b20f945798cef16e10f961f28f5a916b0bcc45a5049877a12227acc8391eb220d27adca5b15a62da45d5d0650cf619f483b43e5866a0f6433b8839106a0b8c67780771e760f945d58dd89e53168c7924cef8cee20e441a82e31e423d6c67781b5010a307c32680d7202133be17186771e4217ec2ff86210af6135c04284a71e510f96171840f1e42185c79d85f71032038c0da857b074202141b48eab19dd002e83f800b16762cac5878a4d151a2b1459683e5166e2cbc32985cd0d22200c5048a07131a321c31b884902de11241f0904887cb2cac5968b2f0ca617343488ac5151a0f942f389931926255c64389b30c6e18d442488450d6e05bc2c7844907c2156444788f71306413a1f2c6530b9a1a445628a8d149a44041f2884907c218dc1de89a3103238ac30d85e3098a2ca21f2c33d0676194c2e68a2d145628bc5188e2b131a26e42f186370c6a1adc25f84c7098a0f940b683df0b0621ec4c38dd70b7e089c3ae8315059d440632985cd0d222b145468a4d22022124422844b08920ef440c861f0c362bdc59480e7098a178c4c9895711ee18d436386c90b1e2f02880c6530b9a28b45158a311c5624844c689b90bc61b1c36486370c6a1adc26381710b06415a87fc65b20b1412e3cc8712801741fc0058a7915722bc45928b7116fe17348258ba7074a201c5048b8b21fb08a482e504b96e2194c2e68b2520962e2a837c6530b9a0cd464c8dcf043e08944c98c9312ae23dc4d986370c6a1adc0b68171094215645ea504b866a08a482087c9a1122c32005d07f20961f24005869120de2d8a87dc6690cca2f72863c3a514bf0cd4863400ba0960e9452f88071412281c5088c871372002c837cb73074a201c5048d131a1a200419a822920de43e61b590f78fea177c374400b90921124225907b131a324c2e6865320aa414431a85e30bce1aec00580910ab603d44c04a5fa0960e945b18b6f100e28245038d0d1a262634643884914be2d92740c65517b9297e52d8ad3074a08a478e840f07ba2da483288370ca21d5c31b87f50dcd1f263e48b6f16fa2e943488e811092415452f4e818ca617345168e2b1b9e297e8448b0a8f933a043e4869116c62dec52f8b72a1eb16dc28a4c8f8936132a646c21f044a37aa52fc691066a08a452f8c8d20824382646ca5f0d221ac4870822915aa2a7452e8335074603cc82e836b11aa24ac6cd88f716a61b1430d907d16e9297e348868d066a297c8708229074603cc1b589311266303c65185ed098a2d4c30d907d1e7e182c5ba8b7909be34ca52fc7f5045217742ed8a5f15fe187c40c83a1191d2b5e646836a94bf08a41d18c8e8f930cd43e48b6314be2b5c5bd83bd10322ddc30f861b20ca2bfc5a98b730ca20e8c0798229098a0dac64b85ec8f932124224844b088e1f245b68a7315622ba42e6865320aa2c2409383bb07320e741a4834b0092265c30e905116ba26d471585e3211f13145c349978c1e183427d84f70d5a029c13147c99092112422583350f9217343298997213e415632985cd066a0e8c0798dcf132626744ab89350c6e0f741b44997845230fc30f861b2082415457d89b5098a265a820c3a3193303cc64c8dce8f932b4c52d8a5915a22a641de88190c3e186c57e8b510746013c5b490650ca22d944248447108a08a482087f50f9226d435d81e5091e122c188840f04fe24b478e47c9845225cc48786e90dce09fc26187c9211d3a0651889b9145626345168e2b066a3a045b68a7115622dec2e686530d2224846e790f38c6e18d40b690ab82e205bc5c38d2989421b2443f801311da260c0f686bd0ab234a2740ce810d2242aa740ce8121572d8c8558b72a1e3173c2e8887aa1df199486750ab95ae297c5168e2b066a42ac3fa8b7720ca19446e790e1a1122bfa855c229145a25cc515898f2156186c61a8b52a15724bc4b9881907421ba42ef836a9d0328b47158e8116ca17343298dcf213f30fc30f8b00a13739345834e81945a38ac74083a10746206430f861b15fa2bec5fec5cd0ca62ff2740c229145a24bc78e840f1d0228b44978f1d0822104c19a836b188228c44dc8a2b0fea1b24363909b0c3e186c83d90ab01e6427a855d07b15a6296c54c8b6915fa2d4483280e50ca2220c35b85b71155426e36287f5145a24bc19a836b188228c44dc8a2b1032426c07983d5157a427e542905ca1372b4c52d8b6916ce419468f907d0ca22dac7268b509d0328b44b98e810dcd423e497890f1e3a104c208909aa0970cd458a8b17211e2c846978b190d2217348255093824e057a847cb170d222c5432985cd151229245608335211e264c4ab8c8711ee18dc31a8849108a05c40b784a10892163c45b8b190d92220a847d09310320f5484750938c3e423e2f380f315e9422630f8d5aa0ff41fc84950858baa220a83fd07f211e4384855909f04520e9419a88051412344c1b38a11137234145038c87141e) (q (ReplayFast.packedGroup 6 0x1a5c5758a73066a20ec87e892b127e081c15c841117d64452103cb8721fa24c45ff89331946451c5ae8d05125624fc5748ab114e20cd431591390eae39ac5c884f52296182c30985e70c3a04643fa85cf0ba22c245f98206a2732bac5398d9c840f44d417982f7040e44e28a5c0f31612452630e90d8a28f13142f187f5186943f65c38ae9156229c419a8f5b14be0dac0798b0921fa24344b881270c1a184c30e84df16ba131428585b717ba2efc89dc2ed05ee09da87ecb8715d22ac45758a7314e2343489d90fc90772ba45588a71066a194433486650c92059c41d892b127e0fa41f78411228b0bcc5ef483b8ca22ba45588a7114be3c7487d840f177e20ec3c68b990ed62e7a8a1cb8715d22ac45758a7314e20cd45168a2b12e624bc87e913b06d5450619a862b005e08a410f8225170e201c5048a071422324c6898c8713723d6c56c8aa1226644fc421844b0892410c89381ed01e644c468b8d450d6e199464688af11e7263c2f4849b11e544c64038a09192644c289fc807140e321c42486950d2e211c5048d131eb62504649821f005e0cd489f89411926089410f8229005e0cd433290fb191a22bc5df898f0f220bcc479849b07ce0d8c2f4513fa25e44e42e785e3227b126c4c75139910e220c47188b702ea44e289dc7f50bbe1bac3ab8d9ca2730bcc1f7512d8446201c5048d131eb6250419a912f226e0d8c8965137900e28246498e3f0bda43c42638dd6a26b22cc5df8dd721f6131c2f65133900e28246898f5b140e321c6498845108e1a5c34a8449226322cc45b8bbf1bae43ec25d912f110541766898d0d066a08a487c905ca25f17440768e3e8977173c25d85e2a25b0fa445a83e6a25716dc285512791d623b445990fb1847345c35b41bf837e308c874512381da17a2824c9b31c99308e89483a318463a148928bcf18d93a167428abe9d5716f45aa45038a061afa636d0891609308e41b8835087a1c2c89341bfa1d20f640df90491d561a34421912318da1c2c76a8ae71e1a192461187fe98db0cd41ec8c6d1072103c78e892b127e44561f48db982ce1922636cc6d0eae194488a90891b72291a88ac65118da1d5c89491151b7303cc820836b0fea36e288ac7830cf62fac5e7911516093aae8918c6d22561c2c75588391092103c516892f1e3944ae87491230eae0cd48958839081e3c74798893117fe44b48328a6718ca1c8c88f8a56a25b319437386ed1e5613143918b58a257448c8968849088e0ef4632912b103144b63ab9129066a28b45158a3112e624bc4dc8c410dce1fd483d905d14722f3c5545123866a20dc41a843d0e162fac88d8a62a2431b443a7511f898a1bb288cc61b20f94126114912118db298c56d9129224506fe87481bf0d1a1a5c88c8c6d108e111c755911f066a446c3ab912d12622ffc7718e6b2092005400b801914ce319438e872314de37f44fa5049a2363d644198beb05ba4122896c3351e3a0dac20780f310720ef424482dd224f44945f5511b906e20d4893843d0ca224cc5f58ca3002a005c00c83bd1032187c30d8a4713ea03cc7104c6d866a28b4517892f1dc631047ad8a5f1e3a103c41c88370e1619f488d8a2d125e3c7420788370eae20e438589730cfa0cd452f8f5b188228bc7718a2b225a28e45208c6ca25b1d5c6d08bcf172e2aa45709116a23306fc34690e90452446442384471d56447e1de8c651032447c8958a631eb144ae89488330916122416e87e10662029c30f81f4a23343a41128229005e06fc34b868d066a28b45158a2f125e25047718f5b224e298c89491190e1620e4207864902ce3aac1f451298cfa367a893c837106a103c21e870b06d22fac88ec0f3224906fe8748335108a28b45158973125e310452f911d010e02340df8f1d06d6103c07988370eae31b484f5125a112291a636c6e70fea41720dfc44b108a024c0438a2d125e297c7ad8335188228c44dc8a2b128208a410f9121224a20e420783e907ce06fc35d866518da375a892c2290e1619f45319123979e2e0a890c8350e16447e41b8835087a298c5f5511da1d22114516892f223a103c78e8229087a10fc56d8229145a24bc7ad8335188228bc771911f0452298a88fd11917d620d288ed0e9108a28b44978f5b066a310441c88370ca21c2c33e911f06d603cc3ab8a31137228b44b9911d0dda131c83d905f0d75447e516892f1eb60cd46208229223b28bc771911b94c644663ab8d3b15422b645c291178f9e1f341899032a22b187c306860b024a04840c4864f0b4212ac2aa9017179e444e36c82a90e9d43a65258ac317562c727adc335082603d41b443e580160f947ad90e91751143e3c1902f009e0bb413d8bbf04862f7438d84c30b6e137c287511183ae1232887c01f00360122874d0e9221344245b7510d86d2064c1f448f191e2263a885c13704f9442634a86970d1a2c8c5d283a5100e282468990c7141e24446868a7515da2ad419a8b890452440c20991090f0642a45cd8b930da21ffc5058b5f21b60d241a58b0b1402013c27d8d639ac609ea884ca07190e283c4888ee314ea2bb455a884708922efc459888f17ba248c4b690db21d60c64585902f16be274c5058b92a1d32c8c8748b88a20f33d448c829f07da03140ba5105809e1452874cba5074a201c5038c87108a1e0c5048d13218e) (ReplayFast.packedGroup 6 0x24bc64389b922e6427c8bbca8914922b04400833504ea22cc5df8937075e03cc6e7836d22a2088c58c509f95122924560844908960cd478e8f5b06d203b40798c87213e088c11584baa2eb1d8c5ea5173a2e60e8c3338ea7144626e450c8c87143e24bc71589730892112c19a84151aa609d48448abd150a2efc580822906da03b421190f7124145ce3338ea7144626e450c8c87143e24bc715844908960cd420a8c411e3a3d6c52f8369043e03b40799089157a2a1425d516da2da2c848b8c6671db23a9a8b7c29f07d945b6224844b088e20841ec86671d4e287c50c8a231c92321c4dc8c2307420e941d18ab115d22c248b4916b8d76211435b81e50b12122c24788b305b623ac222818f03d945a653984470d1a210c0938399073a184c1a4834b1566090c26f84fb0df62e42611c6671d4e288c4dc8a19190e287c67f892f1c5611242258335082a3c747ad8a5f18820da410f80ed100e2ac457484bb837e09d634a8c22837f22cc25d8bbe8017002c0df8274a2cf40cc35b5165966a1e1459840eb91662efc87d91511c7e178c26384bf1bae03ac43f515d898a14428acc71f189943f68a88ede91031b1461a43e59006281c64388490d2e1a344238595141e244450489411a1a2b145468a4d22762efc04c83e513d243f4594914915ee200c507891122761a5c2ca8a111a0a28244a08c931a1a281c7fb91591c7e19a48ae43e5a1ee22cc5df809912922204484833d018a03ac1f283e884eb09d459c51638442089c8b0c8b3177e43ec8af91511c7d457e07880e70977375c25d887ea2bb2efc04c9135110224244f4833d2271274e4018a111a0a28244a08c931a1a281c224844b158a2a34526868d0d2a210c5df888f12da456471f85e911021ac4262833d02822ca44e981191662456e27a8612a2b322dc4678bbf19ea1fd43fc85d10dce04740a081eb226a05d4841c2c107d9220621188f70dd20cec44044238d921b1c43f43e587ca108a7fbc8031422341450789111412343434a88b3177e026445b89491212233c1f2842321f6066c0cf8ff71c7d0f9616282cd04ee1b9c61986c9049909d65638a4f17562cca0dfc00b07ca06fc5918ba904ea2c2c8a09082a2a743ec6e791518b9e174443f508381e60cd41d1862b22a22e948a98369126634144958c87127e24c44888aed156a420c1f483e71092211c0e482f30d1a1a545df8cf522b2366c0a08b5f0232186c3065159839207ac35881750ba24102065c0cb0239420e22383bd0746206430d8b5f009e366c841827ea2af24cc6828ca3126235d45ff80f3009e13148a391559b361ad428a5153a2820e8c079833506d624cc68289311222103c1d183bd1032186c5af804f1b3609fc0f28311092145461d18a7515da2ad47668a0920ba2e221edc211056909d65918275074a0f6a8a7c68d229b187c86c514184522e2213ac62b164609d41edd089174909d64038a091a2604c453a8aed156a44cc78e8a7515da201c5048d1314be2ad4098913317e611242258a07190e28444dc8f5b20861a545df90fb1166375c44e91310776111c507891119260cd420783db131e1224101831104ea178c2608052a267201c5048d1314be3d6c50889b9140e321c10f913f2266112c224884320850f6e3fa88071412344c52f8f5b142226e45038c87026229d45768ab5066a2fcc223844b08920f6c82186950776049c898839d048622fa0dfc3e5001606fc5798a7b225236745e78b9ca1d30d241a589fc837f06fc874483b824e4502103cb19074e2bd434681270c26183426f861d162613144018a09141e34346498d750a161abc2f185ed0fea0d8461a41bf840e06fc1d2883aa287449c12f86130d3e443a8a0c61d09ea183a893c25f09fa443a87ec4c51a1a324c61a91470dda1b1487d875d0f2520ee5758a73225236745e78b98840f06fc19a862b21d2450410388071412283c5038a111a26244464389b918823d6c52f836b01e620ec56c8aa117e6112c22490430d2a22cc5df889d11d6248c6eb90fb03da1b042db85bb00a60c6413f5043a24e07b48214bf3866a201c5048d1306d603cc0768a5f1eb6310450889b9140e321c50789111282211c42486970d2a44ec89888b3177e227447589231bae33d487d81ed02ea1b041f785b70b7607fc029831904e920ee19a8d1318820aec82e803d008209ea15dc0b1016a09fa103c207088e112c2248aeb14e645048a182bb108a20ec3c58da1173d20ee8a09143057621145c38ae9156218ac459883b126224ac4998bff1222328c68289b9127e2ba45588bbf19ea02644f48909116623ac45b8a71066a2fcc87e806b082244e42e785d102ea220c8a5c29d07d944e647b86c90d8a09343c9831504ed43f64598987113a2efc87d913521fa451c35b806d00a616fc3e5827e97e72bac53980f501e607b435d865120ca2e6215dcb8715d22ac45758a7314e20cd4346869511660264484883b126224ac4998bff122224fc6518d0517e62c2487e82b908222fac324816707da0aec14e82c11cd644561268276a1fb03cc45b88cf177e43ec89a904103d63fde2e8811d02812fce5c38aeb14e6049c306861d16ba3d64328914690772ba45758a7314e20cd47ad8a5f1e3a0dac6eb840f01e6155c58483bb091612240f98ff705ba3672103d14122862124423868d0d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x46fe0fd82bd053d46f63158d1907420e9c22391bb9db22c5457a8a4b1d4e19448d5c6191b1134665448a49158211242258335082a34644038a09140e28446558d131282321c6828ea71f7a209c78e83690cd60b2c0728fcb17ba22346eb88af108a2efc471891713be1e2c0ba876707da088c14f4d19951229245608415100e28245038a111956344c64389b91d4e3ef44138f1d0cd60b2c8ce451b923a002c68c8e7d0a36469e1d191b6a33b2f7482f8bbea31b1c543a782fd065a097c15a4d1980160f6448e851b074a2db41d18b0914662ba455883a10892112c2238335082a208468c892f233a28645118c87137245ac32891a7074a2db48c6822906da038c2fd519d888e3a9c32883a3074a469c8ce51a9844a0db28cec3a516da0e8c5848a73074236228c6c3a5170d362609383991b120e741a4834b0bee12940244d19961228cc5748ab114e211242258415143e313c8c68ea7104e19ac8ce8bdc94671a3486d451ba19a146c73e8ad08a37111c315851b11ae243c68c8a33007e00f40208145077a0794247831104f928ce20a8335125e0da47db8f1d043e297c6208449089628cc50c8a23127e321c4dc91890892112c19a84150cd646aa519c415066a24bc7db8a9b14be3c74620844908963a9c413866b2336375c45788b313be1a548d483ed128e28cc422878b0ecd46a64978c411f6e19ac6eb89171b73087c14f4d19925e105419a83690c56346451189b9231e36e433681990d761a3473e91b49b73346451189b91432321c49f892f14be0cd46208449089636e482fc69504ea345c335905f0d7d36e620a892f1e3a087c19a836914be46a268cc415125e3c7410f833506d2297c620844908963a9c7de866b2336375c5ee888d122e23b446481ed01f2001c4598695053e0fb44a28947137228cc68c451b8c56250c50f8a2d1d4e19448d98931125624cc4888d051b72146c01f803d1532050c8dcc0e31e75146e0028ea70cd610544138fbd0c563f2c28d4005805a00ac00281428a37211420a88270eae18ac3788e7d0a3520762a485c88a372da41de851a8de3112422588ad177e238c378451b8f0616046a2878b16ce2dac368871d0e261fa43a6881d0ad6146c2e44fcb8892112c19a86950d6222b45df86b911c623445ee82c107da05d40658fca9b7336e48c7ca9921162a126dcc62b236624c4488892b143e3a9c3358651082a209c7de8a2d12861124225918f1b72463442291b70de2422c52246f19d4e19ac20a88271f7a112c19a8bdd044a0b043b282c707da05d4068800d001e23dc36786f104ed46de8448afc9b7311242258335082a1a3434a8bbf1b72422452251b5a29a2bf28d9ca1f066a31048d05197900e2ba2866d0cd232e287a8d8c12702c146be224844b066a105434a91a8a35b0eec8b451ab84ea46a68838bbea19b46948669197925e33fc54d9196a34f2db430c8b08a34b1054574910315b1464e28a8acca19b0cd48c990cd005a00ac0028c41234724cc6828142a19b250c753866b082a3ef4224844b0c560cd486680091562201c5048d1314be46268cd9188a19b18ac8d08935142624c44888943082a209c753866b0ca23ef440391a3173243348cec765170d433651688450f06250c3ab8449089618ac19a8bdd177e351486686d10e9e0a6c8ce83eca34711242258335082a1a3434a8bbf1b732f741608db907d946864a18ea70cd63ef4224844b066a105478e8a5f2336087c8c4c8af23120fb28c9cea70cd63ef48c98b09150a29148cfc4490896201c5048d1314be2f745df86952319464e20a919f23262ac48818aa0a33f29c48818a608407080c126519d97ba22bc4468903124a2efc4ef88e31a8a1e2c0ba83190ece00341149114a3370cd452f8369111a03148ccc8e302e9464e22584491f7a10544138ea70cd6464c8c68bdd14be1d9449a8a13232f201c5c35195801a00442eb518d945a26d4476918d177d464e224844b0d1a1a5486d8bbf16da2f748c8cc11218d463e51689b511c6237445688eb0d2a463668b81ed0d7d2476005891d164a1f268c683a507461f245d3518d8cce462e753909f943e24bc54d8b8a923b002c84f891ca313247c14f5187866a287c50c892f124224fc1f483e7040a0a7c035822502ea4616076836ca2ff0cd420a88ad1166238c8bf8ea7104e19bc3388dd718c3297c1608c61125545fe19a8a1f143224bc49f918107d1247619a84150cce3a9c50c893f190e0fa41f3884710920bcc10386671d4e286464388490d2a1a5c4238415066a24fc1f382f307d2287c4978e2b0c56354c5f8891d15822a244568bbf11c605d407a836d0bce07ec8a8491d9c562fc442486950d2e1a3442382f3125e18ac19a891d0746453455e8a8522fd460e07a836ca2ff22b45df88e322fd24764248697108e0bcc497862b1e3a297c8c0821f1239081e34a86970cce3a9c50f8cff22da2c841038806a2db18ac8b65181866a3d6c1b480ed02e945b63338ea7143e24bc7158335082a354c8b683a515622ba45df8cf517e245fe0ba80f522fb0db42f3917b843e45425f8c5d117e145b63338ea7143e38ac6a98a23137228646438cff125e0cd420a88071e3a3d6c52f836915622ba410f80ed0975427e005909f22d945e63628e46a2e71ca440e509f8892112c20a86671d4e287c50c8a231c56) (ReplayFast.packedGroup 6 0x199c5df88b3013245845ee892313d20034008875f0ac6159c18c87930d8217b4869910aa3b71e0c5628a8d149a2cbc6d28763238a2cd45ee8b3316522efc3c88b310da245628e8c27511664674475856321a947168a384c50ec608846f585e2a3172b145468a4d089645ae22490e1977e2f743e4c763165d146e005851b21c22c943e48b7123ca2c94816918a930318d431b816d02de128435b85831301438628d83d90016208448e83a121c22b045448b170cae046c75384470896112450f8a19144638ac64389b9238a2c548ed8b170d222a2456083a1074e45aa8e2c691074217346e7916aa1c3247428d800b074a0e8c8e2811b21c22dea8e2c91d07460e941d0851b0016471473e891d07420e941d1800b0a3647148e884490896111c1ec882120762ac45748ea71432288c64389b922d5265e093839d07320d241a5899715654716224844b088e0f64410917f1f5e3a9c50f8a191446255c64389b921c21a4442291c515a22a648b551c58d2238ac22583350b9a248431a86370b1e12840b689818bc61aec35b855f13013ebe3338faea2ff1124225833516da2dec81d8ab115d217343488ea7143e2864511892112ae321c4dc86350c6e21142c784a102da223c456898311de14f40f685590d79247628d8335001610548bf8ac114922a2458b86570d22046c753844b0892287c50c892f19fe255c6438f1d06d221144038b21077a24746688b14923b173407689210c6a07f448e517f8a36002c8bf910d0236297454e8ad5237a201c5bd91f1125624d46438a25238a21228f8c11b15aa2a7452e910d066a10541ec8f1d14be087c8448aff238e21245158cab1282287475383e907ce15a435c517fa2fe39f48f85053a0f609d435d88b30332414a8f8c4490896111c19a841510420f6460886571d4e287c50c8a23125e33fc4ab8c871372310478e8a5f06d2087c4038ab115d247c48fad1c901ca47ce34882750d6e2efc5ee887f0ab2174c31a51f195d22ac43488b0923d30eec8b551cb96022d5441d8b8098232dec7478ad514ba304468091a0a2ff0cd420a91cb0236297454e8ad516c6199c7538a19127e321c1f38847109233ec179869722fd046e32b86911d4e046c4244d958cce3a9c50f8a1919fe321c4038d951091472e8f48b630cae3a9c8e58a1ea3df2d9c3c28b6aa3d30cd420a86671d4e287c50c8a23125e255c64389b918823c747ad8a5f06d2087c07691e90d22173442286351242163c25091eb23db14f44c1807114fa004a8f5c5590d6d47a607686671d4e288c4dc8a19190e287c715844908962a7456a84baa3cf308c5b18b6d20fb195c84f491d8b1e12845e0451b923a146c5928b7120fa47961d283a3174e422c586509f9d1e3a9a83ec91d0a362c94005909f16e22c948f08ba7082a3a9c8f2893112662ffc6ba8d0516e2422c5868d9720f945560e581c1028941f632885fb0bee41f407184b316c2013c8aa507d8bee12cc83e8b8b1c4a2e528f2c651066a46e41b451e3838e466a8f0c41522062e2a8eec2f1053d31e60cb83e8925b089452f82c7125a09fa45acc1106d1146e48e862b0016146c63c8b15116a0e848ee8849145a33fc40191daa3bf00744dd51dd8742473c8edccd11641473e1d391a794662bd245aca4915820cd420a910d116a21245168a2b125e32ac4a08f1d06d23a9c1f483e7057a07ec062866b115e223448f88e3239e05d245ad10d15122b0419a84150d2e1a548d38a1f143224bc49f8c8706d20fa41f38847018a22d28d3c6950d2e1a348868a8914922b0419a84151d4e209c328866b0d5e45144038b210c2e3cec86f85f70c16038c25984df0a320da458989311aea142a8a2c3351412281c6898941190e3c741f388470596451263cd1a718f20e841d283a323a221245158cab1d4e194473e91d99612475e5758a7321b646ac8eac6a30d3e115c79751d3803a27fa8e8ce7d239b28cc5844c79a34e18ac19a8415221a469463c8c61a21a0cd420a8ea7104e19ac6308069109228b45158a31125e25044dc8c411e3a0fa41f3821f20f61ae645791cc80d33a9c358868d0ca20cd420a86b923a202c486d8f3b185e2af4071811900d205128e8cea70d621a5c3468415104e3184335910d066a47144468007007e00f447190db02ea2a141f4814511ae250a886c335082a44328e6d19b123e473a8d2c62b066a10548d28c79943e2864497893f190e3c7452f836907d20f9c4238849043e0314179869718f146963158335082a3a9c413866b18c246948e68849145a28ac497894118823c741f483e71bae087c8cd8917239f024c14f51cd9d4e105434686b1239a1ae635c90db148947368de91c5236f201c55851a7a386469c8db510d9f7a287c50c892f127e44328dbca9915a229643158335236e47248e38849145a472e4978a9b16c947267de8d371f6d471e34a8697066a10548e28a1f143224bc49f8c8706d20fa41f3884701ca22d28e2c6950d2e0cd420a8ea7104e19ac6308bdd115e2efc4ef91c5108e28b4515892f1282466c1f451c5866a1054179878d07ce1d9c4a1892f1535318619a8c60a10f421c07c51c395a229643158b6d074a201c8dec335082a28245038cab1a2625046438ea71f7a0fa4424866b0d2e466a28dc91d0016146c58a91bd1cfa2c828e0ca2313721aea867c66b219d)) (q (ReplayFast.packedGroup 6 0x79436088b902ce193c25589f5156628042de887514dd019e4da826d0d1a3a7c5588b09024e18341dd861d00cd3a7e1d2919080cf26d422486950d2e22cc47581ed0d82019c1d28ba516ba30e62de8875173d019e0378067233e297c61c91689cfb40cc86a426d84da00c40168a710bda0e9464b8c5684db112434a869704da0eec54283e3116640cc28dc8eb21a909b642184470d1a09b40218a3900822ac454283a5024e201c1cc8613141e0d241a58ab3181e13ec37d8aa484db112422386950d2e1a348b588b317ba23ac0f686c1206616dc13683e3961621d4583426d824e0e6430686130c3a3a7c5af8a571b422d6a005c00b0a362cec1368b2b07c639f45878b371a5e2cdc59686910cae20841ec8849089611248e88a1f144633fc4dc8e1f1092111c5628a8d23d22bda8e8cb2d0d222124224844b166e195c5628a8d149a0f6450e8829059a10648e883a9100a348c82351d1966e2b145468a4d0941463620b882705820f9a856c78d215945ae2258449177d0f8e28d800b167645ac1f1518b9a2e164c28951738eca285a8b5c26d1cfa2caa1f1c51b07c6457e5168cff0f91239622b92008f93200c59b43e38a362cdc00583d9167609b45958ac5151a293458783e30752201c5048a1119fe32ac4dc88e51092313c2258449208e194433587c9167621143c18849088e20842c08d1b1a8a1e2c0f28b3116662cd4368915f081e209c3ab874f05aa11140da81ab0c921b445638a4f0d464804130871b0c062a4a8afca4f091a0c9c90086a3025e191c3248f5f0aa2060c0505047909211242258829104a1adc13a84170ac62f7a472cb0f0752201c507891114122504655862b158a2a34526868d0d2e1a54472866b0cda43844239047177e33d45ee8417104e0b041f383eb067a05d2823c3a9208d43865628a8d149a11243e4c7c9177d239634a86970d1a2c3c1d48807141e24445048cab158a2a345268829104a105c20c88e5108e4384823c2ed0f220bdc598827d1416013c59448e58d2a1a5c5628a8d149a45aa1f1cb371db22bdc1368b2b149e0f8c3288a331092111c40ec3bb23551f265ee86eb882e209c3b28b2e87c72cdc1368b2b158a2a345268829104a105c20c83e31092112c22484a19caa47421f1ca3315ed09b65628a4d07b2199c1368b2d0d2217341f18a2d145628c4655898d1372287441486370c6a0b342ae841907be01c44908983094214f42c186b687c72cb42e686910cce2b145468a4d07b22124422844b08922cbc1f18a1d10520b343e4841907ba2f7431b8bbf12ae26c413a43e3943e28644ab86370c6a05c41f0858f208e2482167c417105109b63338b0f23162cdc1368a2d145628c44b98e2b195626e44148825231a45cc20784170832480a136d18b166e2c3c40e91e50cce2b145468a4d23f6287c5108a23144a25cc71589b904ea09b442388490d1a1a5c9028b2f23e22efc45986eb130e01b407881eb0bce17b436087f522a2131411085bf0eb21b9a136c66704ea38ac1d08ac5151a2934223844b08922efc13691fd0d76105c59781e50272089c3b2848f0bce0c448a8829d059d09b6546844b158a112445b88cf177e235c71589730cce293434691f722be106407881eb0bce06943fa87f922a20f8c065813f04e609b447251fb961e462c59b918d22e621228f2d18b23ca2cda8edd14f1091462e40e8b0f0752462c6978667108e212467d8697100628246868c93195620a441284170832476a8fcc56b0b91462e76c84490896199c5628a8d149a20a44128417083235dc4da8a2d23a12076587918b166e47ec8ff8a1f143228944b98e2b11ae321c423884919f61a348a68af70d2e1a343338ac5151a2c3c90288b7119e2cbc8f891f90dd71a5c3338b0f103a2b145468a4d0dd648161de87910f1a2cc484b8b34a3ff2c3c8c58b3723f6199c4148825081e105c20c91ff109228b451889731c5626e4901ca4d158a199c35b856317ba262435d81e5151a0ef4245845708b248042c08b2f1b4a47142df5201958e006c00f801d13cd47fe587918b166e47ec8b9481d8d2a1a5c3ab8ac5151a293440e90e0a2e71a5434b8667104a1d5c4148419082e2b145468a4d077a1f245ee8bbf103a211c51689731c562b145468a4d165e36948e28b351652186c8b9481d8f061e443c68b3116662cd4368871d103947ee3338ac5151a2c3c223844b08920ef48c68a1f144228645118a2512e638ac46b890f190e26e48f28275116e22cc482898723f61aec42286b703ca122c247840f062247f4597806f044e1d948a382cf0b7e0a743c29114a3fb199c35d81eb0d6e2a345628275177e29348198bdd166a433c79f8b28a3f72a34224844b158a22dc46786670d1a47dc8af91f9883203c40f581a5019605028fbc667165e47c61138765228e2ca430d860b09ea30cc598515f951a2b145df8667149a2f743e486eb965e2efc5ee88b3226a131c073915f0846088437551e5a1122bda8c6c3bd0892112c2238667158a2a3452683d910522094207841708321d5c245848903ca1f245ee8bbf0d2a1aec4d88c87108a35143c1878b16622ccc59a871d0da246328c5c667100e28245038a111a1a324c6558c87137220a44128275082e10648c5884710921a5c8ed481d8e9a1fa46b38c4d1039442e4038a111372283c4888a091926) (ReplayFast.packedGroup 6 0xafc17990fb177d353e35786950d2e1a34328833523a20e8c6a78b6f14b22b4454c8b6d1d3e428c5048a0f0c92343468989411dc6059c6ef887516d63f2c42383ef0f1a2efc48c8bdd053e159410f82050dd22d927e5c84322d61f342b48bdc9a9f0e8c35880f31a9e02c457481471a0e428a6a7c3a30d2a1a5c34686510c560cd40478ba514e22ac432481671f96211c43a8b9f0f1a2efc87d84111a9e297a7e5c08f156229c4332866907461abc34a884322d643ec43a841114be2e7c498892b12660c54771893f1a0a3f2c3e851d18d1a19441368ad314b6474457e514b824e18348a5861284db1abc346865123ee428c1368a0f01622af46ba81270c1a184c30e91fd89be47ee2898acca3ef29cc5758b0923a3049c32386490c1a184c7ce914b8c3a12ac2d0805d09fe44fe09383bb02b611ec8f4512d95d629cc2238bf3877647a2136c6950d1a194431583a51d3e428c5048d1318ae43ec13680cb00862a14093860d0c3a2fca136c44722d628e454283bb024e191c1cc861306920d2c255804a811f1a5434b8c390892023a065c3a5214628246898c5704d9019e31583350016019c0658849089611248968b23158229245448b21162a0e9c76680f310ea28245088b1f1a2626e47ad83690d6e1044819512d9092112422583a320822dbc52c8ad115322db47668e9f10ea28245088b6b1a2626e46ef9166a0830e8c42484490896211419a80f323e244b45d28a71156221d45cf878b22d633d489f8411044a297c820892b0ba2454449f829d07da01ac0ba513f956229c41d180f323e204c481a89b51c5624bc8a99133843e0daa896c3a301e647c47668c39142226e413a40cb8c560cd434b869501962c8c5608a4915122c8458a83a71d9a03cc5048a0f1926344c77185ed1eb60da41b5841110ea2c7c0ff8847225a2c620ffc6950d2e1124421916b116640cc5ee89230ace0c5c3e840cb8d2a1a5c31583350746032c5b78a5915a22a645b68ecd1d3e28245078a111a2625047718911137221d45b58ddf227e211c3c68bbf206633d448c86c122660e8c19a80e5026e05d41f483ef06c60a7c0ff827aa27f2a6456886950d2e112442188b3227d377e19a84131bbd44fe5688a591bae43ac5b240cb87461a5434b862b066a03cc8f880cb108e023c5d28a71156221d45cf878d227e38ac4978bf114be3d6c1b5821f037d44fe346862b074603cc8f8808f14e229cc5758ab112861a5c34a8bbf22961e0c19a878517222e64368913f031e104c5e791d107cd44fe55883a301e647c45df894314e218ac19a86cf06d624cc6519135170d1b3e48c8cf5066a08a410f829f22a2454c1f7899302ea23dc00786ce811f03cc1d186950d2e0cd47668c391412023c689913f06d547c605b80b301621b040a388d71369032e22480f307461a5434b833518722e945388ab122d621d45cf80cb1c5624bc6e7917b06d5032e34a8697089230e455888b7119e03cc1d191f1082607ac7ad88b91266032c6828140a3e31a3434b8695089230e45388a7315d62ac48b58943229627c442191f0a2970cd415c8411044a2fac820864922a2059c8a551f194e22f748758b8689770cd46498d1317e2297c1b5821f097530e607983a3066a3b3474f8a091422324c6898d0518ae0dac10f9161007e00f40a140678016019c5918ac314962c8457a8c391092211422383bb10ea2c7c3c291e9163530e657a8a8915821a3434b8695024e1834309861d09be2c4c61c884723ca21d458f51e58b7a1e3440188b3141e22746ba80510a2530e634681270c26137c5258ac3088e210c1dd91e9073a200c58d8243141e303c37d40678016019c4248845089611243c18c3916de2b4c52d8ad115322db41d2887516d62da43c58785100a22cc5b38cff11d61b448f24c39a3e22ba461c907aa3e321144248447235a2e945398aeb16120eec43a8b9f0f0a2e448f4c12707320e747af834b04c22acc8a184fb1979479619a8943136a1aec0f6818f082606445e783ed23a30a6c3a751ad9092112422583a51d3e43548518a091422344c4dc8c5720861aec35b8ab503da21d44768aad0b762f72033c33500161a340338b6f16da2bf41d28127100e18345048a110c3a344c4dc805d16a20eec43a8b6b0b7a1b040f2815b01c644ce1b5822916c9019e0058067108e146e28d80b701662ba4762c6c11873348c851406780ce464405b80b31d89146e3468335226624bc3878cff21462e9458481270c1a184c30e84df16ba146c20980f51eb60db41398c390a25146e8998cff21462c2434681270c1a18745ae861309be2ac45388ba51c562fc438786950d2e18ac19a851b136621d44a08b9f0f1a16f45df850b19ea13040ba8bdd08220fa2899c7830d1a0cd44a19133082643541f383e9174a2c2414d8167024e1924327860d0c2620bc33d84ab0b42187427f91210aa944ce315913316122914542826ca26726d428dc6950d2e1a3431581270c1a184c30e84df17e62e945588b5d10ea2e7c3c685bd1166146a5f9c3a5214628245078d131aea315c136803d156a2a5443a9081155909b61d2913317e5019e8c8826d00cd46467248cff214646b4584426da1aa09b458450d5874a201c3198f5a84db03d420984470d1a049c306861d00ba0eec093860d0c3a184c0c789b507320d241a5811502b6))) (q (q (ReplayFast.packedGroup 6 0xafa820c8490892112c19a84131dae414c1b44bf397ba07b42db86be91e30e9442484490896211419a83d901221e2c4028a091422344c4dc8c57218e3ed430c907b150a0afe5f988ad1dae23bc89640cb80ce002c3468691057e2c845d28b7b14e62bac33b86470c92032c4238875173e1e145cc8b910a9215445058889107a2f3c26b81a90bfd032e346869116f619dc324816715d22ac434a86970892210c8b591cd074621d45cf80cb066a104418a8a5f126224ac771893f21061f3a065c3a30cee2ba45588aeb14e629c4478893112663b8c68280cb01de07ac0a08d9b02322d7430a860c81972f7488b8557019530e6444883c934f185430548f1874604c433b864915d22ac45758a7314e20cd41ec8ddf1f6a2f7481986150aae2d74444804f107a1d5c88b89f10e1e410215fc0670bb2442461c83a7100e28246898ddf18ae283c77189410d2a1a5c348868d00ce0cd400583d911e22b045448b170cee3ed4324861502ce2c4c4d3884707de0fa415f82f3081e2efc04c883d17ba24a43ab88750b6e0c5c3ea8b1e934f2a2456086950d2e11244218099125221d458f85bd0f9a1f4c163831691e330e41d388071412344c6ef8c57142234145078d7512221a5434b86910d1a019c0058e9f134e211c4788a9d15aa21d45bc87850f1a40cc5ba88b7141625a45a98db9809e144c871851491e30e9c6898ddf18ae2504346833507b219dc7da864902ce0fbc1f488f1016602c40a38363057523c634686770c920bcc34a86970d22176430a8db9234e2efc48c829f001a004410288f09b7343546dc913990ea2ab26dcc6950d2e1a345df904317b9269e74f83a7100e28246898ddf18ae283c6ba89111dc61a5434b86910bb2002c42189a71b722a748b5887517ba2de48758b729b730e9c6ef8c570d1a0cd41ec91391f69269e1d38807142234140598063016236e40a381450ce603944d388cb023944e630a91392302469e021803d21022a528c0c68d0cee192479088430d2a1a5c8b5911717ba1d5c2ab9043107a2b3c44451398d1a19dc32484490d2a43540279043222b2f74492916b0632010413e50d590ea2d6a821c131009e16dc820c5130a2a137c25986130bfe04b40d481109f6b19dc79085f70bf6192432380e30352035c0c484a70ada0da4054809b081e15545e7883c9873019c61c86910d1a002c762868d234e3ed47e5d0db15793ed63468d4f074a428c5048d131dae315c5078ee312823a7c34686510c92059c35786950d2e176419a8fb5108e0fbc1798bbf118a246414f800d043e03e41b54fb58d1a3f2c0484ed7866a3ed261cc6910d1a002c61c8ec5a1b62bfa61cc68d18723a0686d8b0a987336e434686770c92059c61c4db9816e02cc7628ac098731a3461c90db15e930e63468c391a9f436c5424c39874a428c5048d1318ae28444dc89411d3e1a5434b868d066a30e442383e907de104c17988ad11de39f40484c398d2a1a5c346844922d622b44778919066a024473e84131e3a0af66dc83ec819722246f74091a1b60f8a033c3350016019c0478849108a112c224809116462b045448b1716422c542e6865310ea2c7c3c5916b12fa371415e409190921124225884501960e8c0488b6f14b22b4454c8b6d16c63b3443a8e9f141228445b58d1313721e2c6ef916b17ba40cc32a86b68123212482a904116f619a433280908197212442280cb16de29645688a9916da2d8c1d2887516d61e2c402916b1412284468989b9218e30e432c8e8098732a645688a5917e72124224844b108a1e2c45688ef066a44b4829841306d1032e42480cb0ca619a43328a5d153a2b545bd83a5214633fc8cf40cb909211242258845066a032c5d28b7b15622ba443a8b9f0f1645ac479c97d057b173482889b5136638ac490898d0bc618d424d8ed68197428c8d68a11137241ea047c6910d2e1a5452e8a9d15aa2c5c5be8b6316f6023c74f90a321aa032c508844922d626e445690fb11de21d40f68b7920661b02033c00b0c56019c6a78849108a112c22488f316462b045248a8916422c5443a8b1f0f162efc67a90fb17e60e9c766863305792fce4228785163621245258ac3088e2fcc57a42bd88220cd44038f1d2302282415e894107d923ce42484490896211482183a311e62dbc52c8ad115322db47668e9f10ea28245b58d0d1a261e2c6ef8bbf17ba15a42b2907f16c923ce1d188490892112c422862b066a19a43328091174a29c45588ae910ea2e7c3c58785177e22dc04c8cf521f624144f48411044a0c5452f89311256244449f88f307da05d4006911491e72ac4538829d22a244e45c3409181e60e8c424844908960cd47668e9f141228446498d131372315c1b5907b0452087c61c88af0122351464688f2a0872124224844b108a0cd48218b6f14b22b4454c8b6d074a21d45b5878b100a22b45048a1111de344c4dc90c7225a3ed62098fb4a25b07b481986bea0872114424866920862e945848875173e1e148968b90a0872124224844b088e21141d28e9f214628245088d131372315c83d9043147229fc55a8a8510ea0eec8a5caad23d21e145524d4f8ca20cd434686970d2a353c5608a4915122c8458a86470c92059c7ce914b15ea0e9c76680f31412344c4a08369082243ec8b591d1108d452e5258ac30d1a452a8e8c3ef07d2) (ReplayFast.packedGroup 6 0x229c5848a73001620ec74cc05d0c320eec093881d08f6058a048c6590121229e5bd8b21001621d480a8b91066a28b449783a31bbe297c5cf878502622ba45388a31137228ac4c68e4912e63bfc5ae861521c6194481a86b7048e3a644535015973e2c84516892f0746297c575813100b2377c5bd8ae914e20cd480a8b5d1dff0e8c2ec8a31137228b4387892f009e16f486891050d6e22ac259865112c217fc7df80e31dfd4056539898509ea282c30a81e1025a1ab42ce85ab206e40044ff90151c1547de8518b22a33f34bc033519b8b4e1ab289ccabb00cd0afe0338a2d19fe0afc59190a317490afe0338d2f057e2c241ec8c38a1c717dc2598e25170d413e77f8b869d3f16f4726819d0d7d315e2b4904e857f002c0338d2f146226e45178ee3145a24bc4b98a2b10ea2e7c59086771e4218ac4a082bf17221e1462b42bf964204c433b8f210c5625041ec82bf18af2e7c1d18a5f1bbe04c45748ab115d629c42ec83351d3e315a15fcaeb0cee3c8415f90e298af315c88b8757107a103c44483e90aae466a871c3e317313a7e5cf813115d229c404981e9206a1afc2dd904e857f2bac33b8f210f060afc5cc4c5795d229c42ec8449206a413c2b2856920fe2e1a61cc6770c3217ec080810b0bee3c8486d869f024e183c25290e300952aee5168cff21450f8e33b864707c6152439e8c3895270d24287c6d90ffd032e1d2910320fe103c6f7409182da18da033c0670016032c4248845088e02445d28a7315d621d45cf87851722143c58483bb0ab347a440e450f87b221140058875173e1e145c88b990da22bac539878302620f743ff834b0692156455343e38da219dc3ff864706960d242a88aa687bb1b4443a82bf0ffe0d2c1a483e3154d0afe36886770ffe0d2c1a48aa70aa21d54514864d056a420c1308abb1525024606580670016024443c82bf16160eec86d8b0b14ee2124223881d16162bbc53b88450f062124223812723560e6433c863f0ffa408c5cd42bf81222c8c065806718ae2df41d28ecd1412344c6ef8d0d1d3e29d45768ab51092112422582bf17360e947668a091a26377c5078d7512223a7c53a8aed156a2114424844b066a1b445c4822922060f74859861516be013c8c5850ea1db013c2884c5781222c8c1d28ecd1412344c6ef8d0d1d3e032c005887914ea2bb455a88451092112422582bf14ee1e0c5cd86d10ffe0d2c1a48aa70aa213ec8038ffe857f2e4c8768b888123032c4228849088e019c005809110ea2c7c3c28b1b057e2bd41dd8a4b103a292c56191e8952f077432642bf801621d458f8b1d108a1e1458d878307b204c47668a091a1a0afc58e88450f0a2c6c36887830ffe0d2c1a489bb0ab313ec30983930e35145e1a489ba857f1b4443a82bf0ffe0d2c1a489bb07c7408427d86ad0e2607846258738857f1b4433b87ff06960d244dd85510e9a19343aa8a2916321d5c84182b5152e098455d409180ce032c424844700160e94048851707c620145048a111a2626e462b90c70ab2445415f50a1a066428288aca39150a0eec40ec619132d15661d288051412344c8638c57142226e442484470cee3c8415f881d15090f8e00580670196024428b8849088e0f8c2ac86191e860eec4cb510984521b1473850e3a0220d2432687ff0db23c922acc84922720e94224844b214628245088cff1a2626e462b904120f6467c2ac88ad11de07b486ac6bf0ac21aea2acc8450b021a8c88a4517874a21242248ecd1d3e28245078a111a2626346ba89b918ae377c83d85172272438c88490d522d62f7432a86b70ab218d431c83dd2186087c78e50d5908a16046a286ad03c2474486a898510ea2e3a8e8c04f2315438e4248ecd142226e483d83a51412344c6ef8c571a1a3a7c224844b108a1a8c34f911521c5460688285650d6d44563c18d4510ea2b9c5cb8b8f0da21ffc1a58349004e13ec00f88f184c21c6a28bc3a51d9a28246898ddf18ae28444dc8d05141e35d44888ee31a1a3a7c42288490f161e1428b88f1208700f4020827b04522a8228bcd13066a19dc821803d0082469c13e827b0452145a821c67720f6344c6ef8d0d0892112c19a916b20662f7435b85650ad244143ea907f16aa145e30a85fb01c62e041b5898504e204640a140918196019c0058517208602441d28d4f100a28245088d131372315c86382bfa0f60afa821c3a510921124422800b1d9a3a7c5048a0f1422344c4888d751372315c6ef907b208644248c090d5009e462c8689114a3033b3450889b920f60e945048d131bbe3a7c5058875230146b612d8396a3030e946898c571a1a2124224844b155a2e3c8768b84a21321d45bc5043874a3b345048d131bbe315c50889b9141e35d46868e9f108a21243c5878511e2469c5058aa491e341ec224844b206645ac35b8bdd0caa15942b4907f16e5145e1d288450f06212419a83d90cee191c32488f102623b3474f8a09141e28446868d131aea26e462b8ddf1f6a420c2ff84a70ada410c3c587850a2e18548d34517896641ec224844b206645ac35b8bdd0ad2135c28b852720fe2e044858b82a08744e44248ecd142226e483d83a51412344c6ef8c57141e35d474f90431089438e04c89e910ea2e148548792a10706a406b8110a087185486a804f2086462c85342bf908a1e2c42484490896)) (q (ReplayFast.packedGroup 6 0x2a5c6118a2d145628bc5188973125e1c3c7248ee3137221dc7da8b0b07aa2e844a08a7515da18ac2ec8335229e18047408c11228209ac5af85bd1c9a1f3462b841318f109ae2ec850115022e4c5c486c51dee43ac60186e9092a09ac26487d312ba16d476bc96509cd3a068a78625174229dc3c1878517362e4c3688a810ffe2d7c1a583491c9a2a9c3288aa30bed18068a78625174229d4576862b0bb20cd452f8e810c022d7c2de8e4d0f9a3b5c62b4601974229dc3c1878517362e4c36887ff17120d2c1a48229154e0dac2a880e30c013ed619a8ba1077a185c6cac3a31b2a19447408b5f009e16f472685130d1a3ea2740ca81172644245c44d95874617ec0718d19a2820daa611c61710921a343058c2f108e308c43b8ba098471e145cd8b930da213ec3ff80dd0692280254bc06710e6002a4c8cdef0f9d23ae808864c84db019c005844b089209b45168a2f146225cc4978ee313722a5c1d083a310e62c2c43b8ba111d6453c8a083a3161618941d083351322104c1b680e3034206642fe86bd096616f45af8a8117262fce6398b88932330441d18b0b0c4a29d45768ab513222fca608c3150f9e1d745c44bf3874629d45768ab5214223b45ee90eb1711264631585d90ca22fcc2fd80e3155d23ae53a8aed156a18ac2ec88430f161e14475916b172601ac0378991150219cc7268b5e955f0cd420891a8952f002c033826d146226e45178ee314562504516870f125e21cc43b83bd17422abc3468a971d012abe5768ab514be0cd462084490896111c31585d9155e23ac6088c230826450478e4c2394be0cd4620903321421f4c35e88ed06220794243840f06d23c7410f91069823297c19a8c411dae2fce62b911691d72bb455a844908961e2c3c2916b11662e4c4758a8116be3a7c5f94aaf95da2ad452f83351882112422585d91bbe40cc557911718ae1ada557caed156a112422590330f161e148b58b9317ba2a048c08b5e84db0f64557826d0d1a21cc8a68b0a955f0f64136868d152f04c41de8617185e182c40d812d0bca19d433c81110bfa2606252851909ad179679d90830c910afe2d0855484db21143c1826d0cea1c2c33c867714ee021443b8ba10f0a2e6c5c986d10ffe28a41a583490aa22802136c8450f0621dc4398ba10f0a2e6c5c986d10ffe0d2c1a48a01040f1544557808f952e191a033c067011e2c8410383a1074609b45b682bf16f645fc08d42bf8cce3a9c51189b91432321c49f8a1f1c9224bc7158415066a0afc424884707d20f9c67d869705e645b215fcb0915d22ac45388335089611248b4905304ea0db42f3917b22d509b60478b2100ce081c1d18415239a09b481d8ea7143e2864511892f127e321c15f426d811e2c84033820707460e841368a2b19563a9c32891d884db023c5908067040e0e8c8e6841504da3a9c50f8a19144624bc49f82bf93722124224844b15d22ac419a905304ea1aec1b6916b1166087c112891911d607b40c8916e84db023c0338b21040e0e8c58483a10ca2475a103cb21082a0cd413682bf16da36543338ea7143224fc64383e907ce211c103884884db2ba45588a711642105419a826d16f640ec348811b1d4e112c2248a1f1432288c4978957190e26e461d836914be087c8fa9052811f019c04783a50bca45c458a420785e6081a2f2c08f00ce34bc1d291cf074e0e8442484470bb246ea047c5e500ce023c4c0907d162d26065448a49158218ac68c884919f61a5c403910d082a28246558ea7104e19ac8a2408f80ce146c04782bf0236470c5b1451b8cce427a15fd1e718464332047c067011e1a441368c11100e297456a91bc84db1764866910d0bb243348d2408f8bb22124866907d1821019e0338a2d1c92002c15f8d2f16422e945b68fb507420e8c58488751302023c8b4826d0a36413c871498196da41bc5848a31137228ac4c68a2d1c560cd48558b7b0b9a194c4c0898ea1572e7c5c88785145a3924871506f96da2ac45388a31137228ac4c6833520de2dec2e6865321e6263a837cb09209f2bac539913f23aa47a27dac2bf0016019c6978b6d15d22ac45388b21146226e4515898d145a24bc19a8f5b1f6a023c5bd85cd0ca641bc4c78635215618da7dac00b00ce0afc697833516422e945b68a2d209e3ed4584868d1c9209b48c8851b21c644fe09383bb15d629cc89f91e90c263d3c1cd8457224d44fe093834b0692184c27d89fea2731b0c37b504f96422db443a8b9f145a392419a904f17221e147da8b0921c70eec5c8812723fe2bac37a86f709be090c309839b073a1a8c34f834b0692115c871504f96422db443a8b9f066a3ed45848b6d164228b44978f5b14be2ba45758a7314e228c44dc904f00ba2d7472685bd0ca243ec35f88ed03da06f41dd91e9227e049c22b8f9d228619241cd869f06960d24871c01f13fd413e41d8b089f6b28b449780f3209d229e1a587fe857f019c516870f125e0cd400583d9057e1a3434888a716422e945bd8677239a192443a81310746420c5cf8fb50bfe18542598b5d202b16f488248a780ce28b467f91f700ce28b467f8ecd057e1a44346892f066a0f6489c91cf15ea2c5c30c8fb4857f019c19a800b057e467c5d288a7202a2e4443a8b09145628b47248b9f0f0a438c4c791ff8d8a2e1a871c7f50dea40d626f8e72a02b) (q (ReplayFast.packedGroup 6 0x9a41358849088e445437888450f0a1e2c42484490896019c0b78269001609ac1de8415132e287c50c8a23125e24fc4dc8893152e45ac48c86bb03223b4254bc0b701661af250ece4d16a5224e4cb8a2313721124225865715aa224c4568b5311de2a5a4cbc3d91d4e3ef450e866b0cae1d8452e8ad5214d1bc6005806702de09a4135887714de2c1c5bc862507aa046c223899684d721dc20a8335074609ac3788a2d145624bc65583691d4e038c3288f3a8de30e8c55b8849108a1e2c55086f0903b39347438ea68de3112422583350746472437888d7125e001452f8ef7103a195c63ccea718c33a1c35b481d95aa2072378ca1f0de21b3e32b8ea684d70cd41d191c9082a2ab45368ae516f2195c08d8ea70896112450f8a19144624bc4ab8c8713720da461d8a5f01ca087c8f9426980ce002c43b816f082a09ac3678a2d145628bc4978e49195625047718ea71f7a209c328866b1d320ef420a88270eb21d843ab8ea70cd619447de862b066a31e463083e70c2e17ec071836d005e09a41378c8d0f0a1bec37b87d30d9602dc2da85bd115625a42734c8d8ca217ec071836d043e00bc77f8c8d0fa53bfe14d87830f1a0a7c48f88af15c2448456e4c79888e31e277bc0b720653a6619a8a6d15ca2c1c31285fb01c62abc1b688af04523a064ef87668d9f21dc4248845088e0ef43678a3914fe452c54246cf877a2124223884510ee1b3c3c587850c2e3a147a18c79143e2864511892f127e26e47408abd23d22b72740c4490896111c20a916b12323a0433686bb032301ac19a819903220af41b64e819da21aec694cf430ca219ac2fd894501c62abc5ee4c8d8b7a472a63cc6171e86105475388270ca21d648d58b00928b46ac52248f3a0f63b4435f48938892112c2ec8415066a14045408a6515ba45ac459895f170208a43ac84b5143e28644b9892f127e3d8c373836d00de01b436491068d9f21143c18849088e29bc58390db2356049c1cc87fd11262e5a25ac4151d4e3ef4413866b0eca375a135c62b00ce05bc20a8335074647241358a2d145628c44978cab128226e461d8c4114be3a9c630821f0cd6112c224907b231109ae1d18067001621dc0b7826b155a2adc550426b80ce05bc00588770c562114135878b07462adc479884884d7211442483350746472420a8a6d15ca0ef41358b5b009e1b3c497870f18760da48c5821f01ca45ac43f8c57096a43d2479c6f111ae24bc0028ad9103b0e8c61d821f14be105419a83690892112c8e4916b2066315c883866b217e2512378c44908960cd41d191c9082a26d450f907b1d4e209c45991b30cd61d844998dd71a0a0012367c943143e4684498892b122235d48c586f084d72a043678aad04d51b3e55b8785170109ae20a833514da2b945c78b851a8a3cc48b587630eca2f720b7c067001605bc4398b2282df019c005826b10e605bc5b744bb878633020b7ca75156a0cd425d8b7d0d22173432986cf145a28ac518881d124226344dc80910c6a18dc0b8816f1a522e22367c6530d2221dc5d08aed156a23ca25dc877174229d45768ab5097628b471588d7125e1c3c7248c790d1a3a045af85bd0d9e0cd41d180f31bbe44146cd836b09821ac46468dce9d0321dc5d0861b0c16137c27a8b931a662e2263cca31137228b440e8b0b07aa31e402e8b5f0b7a346635f81e51ac531e61ea86271a3231e45c98b891dee137c5da4d199c92111c51d8b93024e2e241ce824318052076516892f066a0e8c0798d188c0316f43c287cc897718ac30084bb0d9f453c58544bb8d2a1a5c43b8ba114ea2bb455a84bb108e1e0c3c68785177e223c5cd8b9312da1b4453b8b5f0b7a20744b88d1312821b3a40ec04f103929de3918c4c897703cc1d186950d2e1a3443b8ba114ea2bb455a83350892210c8b58a7716be16f425d4a778c362e24305822909be13d41b58b931262303c699460190ee2e845778a7514ee2bb455a8849108a111c1de87830f0a2e6c5c986d11d022d7c30091e916153a065778a770e461c4c38a84ef09e6097c1308a011b2b443c1a58129073123ce19a8849108a112c22490550f1623cc5df4d63824e187c0b14a3b8c4e28ea63cc6270e462f161e1881a952f16f435f8e9f03d924b62de87d2903b441428984b709d11b3e07983a3066a3d6c52f86cf06d512ee49685bd01e60e8c4da89f10fa60c5487d86c103d612ec5ee8971103918062de804f074621143c5916b0c0224b6497870f18ae207626091048c0316f44da89f11c9a43ec18a892d0fa909b630d8bc484d709b454b8b7d14ee019c005860116163a6463c8a2f1dc628b472489731456019c1368a9700162df43008b0b07aa189443b8ba10d220cd440e8a8117262e2411486c50f0a09ac738481d94ee207263cc06704da2a5c0058b7d0c022c2c1ea869114ee212440ec4471039308e4ab89b08c0321dc5d0869114ea2bb419a83a30c0228b45158a31125e26e46ef8a5f18463bfc5af4c23866a1884387892f10ee2e841de8d948c030e8c43b8ba10d2229d45768ab50bb2212442283bd089611243c1878b0f0a2e6c447916b17261b444b18a8116be013c2de8c2318ae24c44888d750a2618047df4c578746377c52f8bdc984743444da870f220a130c5c44c1183d22f7a2cdc59b0b95180626f82291ac509b6033800b04da) (ReplayFast.packedGroup 6 0x5be114918508450376071816080d31d7c3e6406780ce0cd4005816f104210540348ac11512037458a86671d4e287c50c8a231c5624bc49f8c871372126c08d83e907ce212467d884703920bcc3468bbf19ea2c5c0b38b150c92193c2b7868b031e2fc40ba449b866a112c2248877163e126c346914d15ea03cc8bb83688937211472687830f0a2c745898b1b03231b4453b40dd80d205bc033800b0322037443b8b1e84e715b432640dd84e62124423868d0f0a185c3058c2f163a2c6c27d86d10ffe037428b4273882a28ac65588270eb22c620c8c06700d22a24560816f082a2004005844b08920ef443b8b1f04e62bd451981911d4e287c5108a19125e3b8c64388450f161e144598b1b124624dc54083af16262c6461d85bd0eb208ac18b87d484e701a4033800b10ee2c7c1de844908962a245258ac3158205bc09882730d1a1a4434a8843162e22cc49186170c1630bc40d85e5025a194433a86791d4e02140888a21057217f477183170a321f4c2de8b1284e72c7c1de841503223a9c50c8a23190e26e44228e4d0f0a2c4c5408b1a83232c7c224844b088e2a245248ac110420f64328866b0cda195c58b8191145628bc6558ee3104e1d848538ef7115e1e2c103c929062e1f4a0c8cb1f149621143c18785163a2c6c36887ff06960d241038ab280d305bc033800b00d2064443b811b082a09cc35c868d0d2e1a544cb86671d4e286464388470fa2126c19a8a19127e0f9c17983e9143e24bc4a28099115a2efc48f88e3230e17448a88175043e460a4cbc2730d721a348da46b9882a21245158cab1d4e209c3338f6c84e7046c20a83350d722124139866704d61bc669b8ea684e70e8c13983352392046c52c8a99238d1ae61d18273066a472420a8a2d145624bc6558941128a30ec52f8ea707d20f9c10f866b0d710a76394881a84d70e8c6df419190ee0644346826b0de246d424d829d0fa34534542449ba29a2af214ec68d0d22224c19a84151d4e287c4978945143224fc71586950892112c8b588b719ea1f4407680f502ea0fb44cb829d22a2220c490849b0bc5265e19a8ea7082a112c07a8695089222b44778a1f125e251451189b91cf9224e8a68b068fa325148be46f18cce46d2135c415066a0e8c139826b1532199c0798ea7057b34dc1b4427395a2199c07991f084d70cd41d191c90d2210541358ea7143e2864497893f18760da452f86f084d70cd41d191c910861a5433586670d5e29644498b6a832309ac1de8997057a28646438845144626e451d82bd144626e450c8c87108a287c4978449089606445579053088e199c7d78ad314b62dac57e878523d22d9a0c8c2bd144626e454b8a19190e211419a8415143e24bc4a2893f0e1e38ac4b987d10322323403680f506da09cc10f82291a52323c13a916a991f38ac4af91511242323c2f54d29a316179c8a8916a991b0cd420a892f128a1124225905f1da21aea0c8c845066a2514224844b16d61e2c8b588ad1232257c47790a11c9a01b40c886bd0f8e2d941148f628fa319b43e84997857a288c4dc8a971432321c4228a1f125e297c4cb8a3b95322a1455686670f0a39345528a3b15292a5e5688667152d265e20a8335125e0da44a29041108a112422590530fa319ac33390a70f162daa15ec449089610547538fbd104e19ac3338a5915a22a645b58761214e22343c588ef108a28c44dc912c84d711242258415066a0e8c8e4826b143e2864511892f127e255c64389b9128a30ec1b48a5f108a087c07980e515a22a645b5878b22d6429c883866123e509ae19a83a32392112420a8ea7104e19ac333865714b22b4454c8b6b0ec2429c457878b123e21145168a2b125e250461d91e3057909a63c784e31d4a3512034c06702de002c43b82690d1a1a440348b791d8a1a4456a8a9d14ba1a5434b8335074647248e38843132e45ac50f8a21125e3b8c62b8a5f0ebe445a034c87700d21f4413586950d2e1a443468415066a3f2c6a78c8d1d4e287c50c892f127e321c1f483e7108e1e3404c88ad123e238c694817500d6064c14f821f06d934a600680c5155e0a7a646c6170d1a353c7e586950d2e105419a86510cd619b435785fb01c632344238a2d145e24bc771836906da09bc3e94c8d882a0cd43c68bbf191a209c50f8a19144624bc64389b9128a2abc8ce4c8d8ec21d645308bdc84d71a3413547d18c2e1a3442183bd04d6353c3e88ea714423b8c6468759185e049c5804c8d8d1a1f342de90db0c2e2bec3058a8109be2c0c71a8b00987b0c543b087ce928b00b4017836c8fa3111c7a18651128a1abc336866b0d1a3f2c421869522d6429c3e88d2884d7436c58340698d2e1a4443b8415066a0e8c8e4826b191a01a450f8a19125e24fc1b48c3b14be0fa41f380e5043e05d44718c3d190e211c3c6829e991b0e8c55b8335239210546468ea7143e288450c892f1dc624fc62083691876297c10f8aa11086112434b86911dee46bc74cc0b50fa53236098868d0ca21792449d16b214e315c3e8c3150ec224c477187d08de3087c8d7426b866a0e8c8e481310d2a1a443468aad14da2b945738a6f238e185c3058c2f22d6137c1de812d1036179432886750cf23a9c0888085143e17f415c870f096614645ee912b16b509a60b782690de209ac5158cab1fe109ae005806702de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb417b827c8dd722cc45b8923120a285486243dd966e1f245048a071956321c4238783158a2a345268b0f0dd62cc43c88b3307ba2cac3338829104a105c20c84a10752442a1eec6150c16183427684f1025a04bc4f3920104b60c9c22b82af061d0b3e118915f109108c63e28b37158a2a345268b0f089611241ee868d0d221a544218b2d22d622cc45b88fb124624143e48a09141e281c5088c93195624446078d05117a2bdc1d482cf1652013c50a902f218a09f46478cf50d8a08c420b82cb104d33d602786f509be138430990d302320cf40a180c911ed285618c82c713d7105c41342cf961e0ea45628a8d149a1bac5988c8f13d62cac33382cf22c127ae30a860b09be1bd43628b2e8dd72b1c38f84f5142a3824309812d13cd0f76224844b166e2b145468a4d161e0f744018a09140e284467f8cab190e26e462790cf0dd6200c50889b919fe313c5038c87141232ac8678845141e35d422591d121c10f7658787c9140e321c422844908962cdc5628a8d149a0f741d488031412284467f8cab1372313c823866b0dd71bac8ce43dd96522cdc4028a11137228246558cff158a2a345268c4f208e19ac1ee878f0dd6429a1eecb310e3e0f724e9c9eb0f250f763c18b330da231320b7c0cb00162ce4439816e84073b94423416f81962ce459d800b07ba080c59b8b2b161e200c5038c87141e303c6ba8ac5151a293443a8b3502de1a343488b2d13a62bdc45e88470f0a2cc4472c12711ca13f430948e5958e293c1dd91e908b2239245ec68d158e293c22388430776049c8f48613073a2cc426f88bc93a716f42808131009e18a47d4851282df16f44018a111372281c6438a0f12223b8c8778e4d10922114334816f0f16429c18a902f05961f52101c0cb166e2ce41ee8b2b161e2cec0058b2904060e841d4887515ee2cd44018a071422321c4dc83e515ee2b145468ac7149e212442284470896112467a420381962ca459b8b3907ba2cac59d800b100e281c5088c871372080c57b89d310ea2cd41f28af7077611242258447158a2a345638a4f108a33d68288785165a47a459849d390920f9634691488407032c59b8b3907ba2cac59d800b100e281c6438a0f1dc62ce45878875166a080c59783e521d6211c4e983150eba1f3a4e9c695158a2a348b584490d221a5c4038a09192629348b08bdd044203c47fb89d287cb1a4434a8697100e28246498ac5151a2934421878d22c60f92647c6cd048a1bda101cb0f100e28444dc8a07190e283c4888a09192634345628a8d149a2124422844b08921e143c58bbf116e2414597820322c243ec11086c90d6e1f1c3734203862a1d74113827704061b9a1eec0cb166e2c3c1ee8803140e321c5078d750a022cec00583d910ea2cd439c85bd191e2bdc6948cf4991f16f459d8131009e441428984b309be34dc3468691191d34de42287830f0a2ccc4858b30987317dc2acc4a707c715b426b43dd81962cdc40180cb001621d459a8b3b07b2281c64383dd15ee30e457b8b3b158e293c4248845088e1e141dd855916610f76065800b161e2cbc5948875166a17645628a8d149a2cec09883dd1a6e1a343488b2d0cee0f8a69bca111372281c64382751412343442488450d6e1aec8b585bb0f8e07ac4af8d3717b90f760658b29167619441ee868d0d222cb41f1c6490c2a420c24d43dd940e321c5048d0d0196002c5878b2f10ea2cd42ec8b3b158a2a345638a4d149e0f644248845089611243c187850f162ccc5df8b3112be0f741f18b2d0cb219545ee875d1a6f089c7b14d298196200c50889b9140e321c57b8a8d167628cc0b74cf59cae30e63488c391659323e5968677132f1924479d0830bfd05be42488450d7e112c224878b033a23ca065c00b066a019c53c8ab915e22c940658415132e2e9c64783a3161a21dc5d18b8b04521d644138a1f144225cc487892f1dc639ac83f86e706da2e5425986c30d8e1b240718cf516e21314263816f01ea03b45b0889f11061c8c02988ab187a0c543c18d5d04f133d631285fc991f2c944cb8ba717162adc43b8ba2991b3a1c3604c57a3823a9a557c1e5152f26e435e4997874a4782065c06700162ea443980ca926f228445540cb80ce2c945788ab914f22e9c1d280cb16e2428c504905d17151f4635b81c30d8117962dd85670f99145e2e685e28197019c5d4800b10ea019c5d48b25174e0e945788ab9066a2e8c4028a09141e284477189111372145c3468b8b0452440c06584130ca219dc5bf87d10d1e1a4c5b085bd0d8224dc768831322761f4a28bc067174e2c941d28ba3100a28246898d0d1752176455c8a79066a265c5868b8b0452440c1b5841301c617945bf80cb0ca2395c5b086230a2e39c40b886c70d92427251dc0e30bfd265e0338b25174e0e945d188051412344c8638a111372283c4888ba9157229e419a8ddf171608a41b580cb0ca21aec35b81e9026e3bdc189827e81970e944028a091a260cd4114836b01c6343406549458c2a17da49bc68d00ce2e9c59283a5174620145078d75122228246898d0d15e22ae453c8335171608a41b580e30bca2dfc34787d116c216f481791050626130c62b8bbe8fa318545058e710d731b145ca45e58cee032e6f880ca8a2f344c114836b01c6126c8598b7e893719dc2fd42f3839622c2102c205053d) (ReplayFast.packedGroup 6 0x206c40b861b0c3e295c4ed84c501e6199c2f6834710ee38ac5298027143e369244bca6322be296c44b861b1036338c079919099c7457c52d83330032005c00a83c1137608a41b5892f143e0d1c52989338cce3a9a44bca6322be296c52b84c5112e24cc651919f19c5468e3fa85e8a33f457c8cf8a5aa3431b1c3648bd4912f457c52d8897233f03cc25d8a46912f298c8af8a5b098a0ccc0198019002e005401b836b0452292c1e9829906220cbc33380270bda1d6444b51938dd626fa8c8c3c3148d462643988168b3700e4019807d0a6a166c29c5187867e293a8c2c4c50452326a8c1c7070739460605687b314d50e3e1c7871aa2ff1e6c535517d88aa21b442e517b868e26ba8bcc759004d45de00c8017002a1c743958729137e26ec8bc8a56a2e3131c25f8bd4a2df23dc50c516d8f5a407a8b4c5a30c99459e01a803303e2048c0ad5163806a00cc1ce815b061607c4056515f8c2e3d0a8a7c3cf229704341c04cd399a6144a8a2c441088602128a0c5cd217144fe0bf864ca25b101c16a840ca2571f3463e8804a0fb1b0c83e86e4a24334344f7511592e624bc885c6e720971fdc1b348f5898a173447a86e497a7088c5e94eeb9806211c1218eea9fbb1b448254e3588361d9441349cd8d920cdc4c746eb8eb21b143c286eb108a273437a8e351c9227c435787cc939b1e143758847139a2114362875900863f742c8910b13e227bc4b98e49195630cc3728d3f1806209441384950aca068c16490cd222a259c27351158aca090c0fc8cff088e257c43f84c90ba2200c4908ae906660d64562910d876e0e5a866c0432199442e3c286eb108a16447ee8043108e27340e786c50eb239f43e6888f12da442c3728bff14421abc412510b8b22442624a84e68dd71e143628759145a28ac51789731c9232ac7718c330dca34fc60186eb104a209c73e87cf0592159417481a313f5440e49283169fbb1e143628759220621145168a2f12e63b8c7ee86e4a207137c3c2868d220639f44f8897319fe38e4568880315d2441e30b860aa2071e143ac8dfd00861e14362875913e227bc4f689731956321c61986e51a7e209441388470592130c0d189cd219b2f7486649cd8f0a1d6417a82eb180627343e750f58d521ed443150f390da4222871c6d321c31b544fc50cd8b22073c5df50c584b20f0414a50bf81ca0ce41b44c31a06230c280fc7fd203d42ce26a8944a157007400f8046a1471a646a250a1874a440a84fc7990e29427630785a718bd424e2d48c5ea0fb12cc2fb506f816e02c48c9505f8ed62e6282ed0a722d615948a885e8a0ab173431b505381aa0442828c32d0fdd413e1269041863209da819c0f31d9a18ce31983689fef3b6441341fd83fa08ba7f8c0f302850006016802b000231048d18a449f971d643ea4fbf8eb21f327dac5691d0322bc7404fa98cc2198c8534f6d9432255c31a4f31928e289277fc3bb21253b966518958992f325c2f44ea5908a1e145c64e9f88220da247acbff11e93a6677187cc9cfb02dc74c4e5f889237c63c688469b7f0aec6cac22915b136264f787cc9ac709fc6aec27b05d20c626a7c071131534de19a841323053046263875b20fd2aee50490a2942b2aec4224191801608c443b819084071c7440d4191846205bc0658b3b158a2a345268b0f166a064434686970d2a285459485bd1822080c459888f1a5225b450f8a190e1e321c42387851b72476c57b42038f1a0c4c1014c118b7a1a5434b8ac5151a29342248843116634a45108ee3182134a62508cf51bae3466335875f104933d63368cb7883220a250ac61b0c16183426f84f509e213b45988785142a211c5168e491a662cba50ac447077a04bc096920113ce1f261a491ac832305bc0658b3504622cec58781910a0216f402e87c9109228bc7718a15182332dc3e64a15966a21245158cab094228c44dc81910b7a2b145468a4d0f1a1e2c4728af707aa346457b48e58b7a393486786bf0cda30423e4c0cb16762c3c0b78231166a0644280805d0b7a2b145268a4f088e0ef43e48845145a28ac5178a310e1e32ac77189b909421f343af875911ca2bdc30f81271ac60e640b081e503e60d2c35e81150ca23622472c5bd009e44147268513092a19b433388bd899a258445547c981962cec587816f04622cd40c8878b0b7a2b145468a4d0f9228845118ee313723a7c86790a70ec20c543ea47c9951a2b143c58a4d09423694335866d214d1bce4da8c4f219e375a250c41707bb1d84413419196520f744248a2d032228bc7718a2b195639244b983bd09422cc459786eb98061d6472f8c3289432a0459586671b4906463c187851666064459843dd958a2a345268447089611241de83dd108a28ac5178a3119563b8c4dc8c3d094219b465b9116894320a420c916687bb2b1c52787830f0a2ccc59886d10e461c54389825f04c213bc2798d9500910b3e35b8e87104908c60b7882101962cec587800b166e21e43e28231059e1a3434b869507ba2ca44018a07190e211c4018a07190e283c6ba8911141232ac3488b2d0d2a1a5c3468ac5151a29343758791177e22cc4cf8923142a1bcc57b90db1656199c4148825082e106425046f38752013c817827d0de61444289855f0d5e20a441284170dc61d9a375cac5151a2cc437588e515ed1bae1d4804f0dd6)) (q (ReplayFast.packedGroup 6 0xf141e889e713b638d40798fb706d6464c111866f226d177e5318019002e005444b89ff0742201c5038a091a26324c68683330bbe23dc8bd911d0ce219bc36486c707420ccc5208a390052208c3b286df0dba375c1b385e910f6293c07383c7148d45ee65590cd1049177e00c8017002a225c4ff88071412344c6558c931a1a0ccc8da882510521d943b191b30dc6177c8bd51b38fea290451c80290bda1ba40cf91b2a36b1fd45208a39005219bc33885db0dca1ba43b291b3844237aa8c9c3a1148228e400c8017005200541e283d113ce276c71a80f31bae0dac11190f111ee1b842f4511d8666461c48ed07f045217862f0836a8fb30dc488e883486e3194400c8017002a002c1d08333148228e4014891d1412281c6868c931956344c3ec8a5b14c60dc4500882510520b343b190cd23261b8c2f6819f06c6375c52790f1078a08844dd519380160e8419990f722f70dac8c351758f324562866cc93131e1b742f1501986d61b8c2f643718032005c00a889713fe002c1d0891d140e1f6452d8333223a20dc207837113ce0eec8d94fa18b7e39860f586c0923b006400b8015112e201c4ff47d98032005c00a800b0fb2280488e8019002e005442083a1106e3e841b88a5313ce0ee448e47d9986e321c3288019002e005444b89ff00160e8441088071412283c5088cff1956244468289b9104a20a43ab82cd14c61d8c4fc8e61203221143468a631e86006400b801500160e8452080290fb21e643ce89bf0c2a186436286f709fe276c37a82f50c26433408c819b033e050280ccc870ca2290451c802910860be435d8275189e3eae0e08bde9cc3211c3c187d98ffa1d3c3a68a631e86002c00c8017002a225c4ff807b00fa40642a786150c32295c2e489db0fde1fa4188828d064e26ec15a902f068208a44f3400b8032005c00a889713fe00e401a833f13ce1f6450185ff0ca2002c5008803141232ac753917a8017005c00c8015067e1f645018e6114f6225c4ff8039006a17fc32891af1006281c5088c871372212435d844703ca123c245832f0856002c5294e6188b6464a3ecce6114f645d422d885b10ba1ea43d387d91f5602b28bace6114f617648ba807900fa20d48da845b1d86216c3d486850d4e02b28bad1c114c6398453d8017002a006419f89e7112e27fc03d8079140245d41d28a4b065e0d1c22d8445091145d600c8017002a225c4ff8333148228e40198029006e20245048a0f1a1a344c607836706d208a4111822b01da03d4525832f23521cb4390828f14ae26fc12184c50d8a1be437284e122e947067308a7b002e005400c833f13ce103c41b8a01082a26bc22a8e1d10b6217424587a703ae02b2730c019002e005444b89ff067e279c3fe807b006600dc8de8a09141e343460791c1074a292c1978e6123513b2676489f8a383005c00a8019237a283c6078a091a1a1ff403d8033006e470c8e0832f1cc31cb43908a63051e295c4df8243098a1b1437b86e513f21e0c3ab874f060639828e0c017002a006419f91c0a3870cfc8d48019002e00548e0c84113ce24748bd51a9806600dc8d451bd8032005c00a8897100627fa706c2291c1a20128ddc1e303ba10228dac07900fa305c3528684a36740cc4ed51af807200d400c8017002a17fc33b8691135146a61978298a32745fc42d4897912e461a56bd0f111f208b244bc019002e005444b8a0110e62b5a8abc229148228e40148c11234230d2892c6c70d9221ea67cc22922ae0daa56bc015002e006444b8a0122be296c56b8815102e298c30d861f0742295c4ed84c501e633e489283c11495449652b8333192f08a464b4ad794c62b5c52b8015002e006444b8a0122be296c1998a41147200a4262912501e6464c1d18a4b0e561c9401389bf0d8a46a432886690cca20d441c8757081e1b944e489cb194624d42f4836d235b17442e78bd2a35316f42f68999192635d44d9851502761b028c9cad714ae457c52d912501e6131400a80170032225c5008333148601e403e8cf9192e08a45258725137e1b143728757223720d488d8684992f131461a836b0fea325a8bbc019002e005438e872b137e38944dd511d8ed629aa67cc3331392272c651893506d233e42f64f278c3e338e1eb881895af186c61f4897a2be296c1998019002e005444b8ce315ae27d439787230e52298c4dd89bf004e08a43758759186629ec4e5893506d621b488e4ad7a352338c44b915f14b60ccc01a80330032005c00a8a6315ae203c333919301e6291c0b281e510ee009c3ac85bd191a209256bd15f14b6298c26291a919c6225c1998019002e005440c8f27224a0f4c07989bb232608a44118ad70dd93c9e8af8a5b14c6131467188970666006400b801522ee009c3ac91ad0e4a26ec1148f2720fd46b62808efb112d46a6671889722be296c1998019002e005430d861f14ae276c079866714c6464e00c8017002a13142f68999133a2ffc49a836b0452292c3958725004e38e44df4ce3a326186c6718a56a3270e8444b8819232646968cf8a46a327464c531519f806a00cc8d851938032005c00a83a3149621b443b872514f646468c9802699c7225c8af8a5b0032005c00a861f13b60e8c3338a4b068e1cac3928a5314c6009c4df84151c722eec4144897a2be296c1a88019002e005453188970742) (ReplayFast.packedGroup 6 0x48ce1c18a4ea4631b2c3668882a45f191c2d5874ca45b1ec43528862a45707040e18848a453218c3ed885ca44f0eec912c12711bd488e184826282a305440fa52218616098a90fc3bb03e9487619c898ea437098c1cf521990de469290bc40f08563c74529521588b629ea909c3b3070548462b486b6a41f1b042c385bea34713148d18dcca41b19143a8520b8cba20a2904c5cd0cba179a903c4670809481630c85fca4070ac420651ff8c1214c28fbc8fd045d47d62c886f4a30f1ed48c351f386061d3a8f8c2b10ea947a615884670819479e5fb89f8a3cb1b1c44151e38d8a26fa8f0c725103533e60798cf8a3b7006400b80150e521c8c8c851d9857a209a8ebc72b2351475643a8836a39f1d8c83f91cb8aca20928e4c0c502e50f7620d83dca38f00e401a91c38cee17fa8e0c691109218dc2238167080d46f60798a41005237142f481a30aca46d6210888d1295360e43a8d82a35f19bc412446f870611bc1c251818032005c00a851b1d4e280c8b1c6511e414286446894b083d4176309861509fd3b2635386469bb301540a14bad8856101244bc00b006a00dc21d83848fb3109420241ff8032005c00a86510c8e3d12005cdd90ca246f450889b90032005c00a889713fe0cfc4f3834714a61f64005807b03fe21a4761845b236a1a3435d81e5175a26ec74f848d081e42845314e9f86020cc25d6d1bd142226e46ec8651002a006400b87d903fe3b0c34686bb03ca3b2422d8869068e1ff403d83b90916123c4198323056a1d4c4fc41ff802a006400b87d91d3e376432891bd140e321c5078ee31412344c649889713fe0cfc4f3834714a6208400580270666290451c802914f605bc4238edb04ca21144d4868d235e296c5d689db074e03cc6ef90330bda10440ff4bad87720d1c521807b00f201f48b38127175a44dc309864f0b4202b274fd1bd140e321c5078d75002a006400b834714a60cfc4f3800b004e225c4ff87fd148228e43c18e9f074e0e9452591b514f6397c7dc87850f1622cc533889d04b22214028871b0e4e137c82e4e9f8f06376432891bd142226e400c8017002a0cfc1a38a530fb2208400580270ffa46d453d816f1d3e1e145018a67235e2214726872713e937668c091bd140e321c00a8019002e0d1c529833f13ce002c013889713fe1ff45208a391bb20e9452591c1236a29ec7dc91630f0a1e2c5338259110a1c6c39384df23ca295a8b1cdd9238246d453d91bd140e321c66d9162a38346045238dd90742005400c801722ce0cfc4f3889713fe0e94525878322c616ac09391370159458e521807900f601f400a8019002e0d1c8c08a470742459c5d6889713fe1f64761864914f63b6c4d44dd9a302291c3ec8dd914f6049c8da83bb1d86116c2d59162a36b1f648d9c869234b116c42d51938d1a3b0a6ecd181148e3c8452d91bd140e321c00c8017002a225c4ff833f068e294c521807b00f201f44208191077e459c5d68e9f1db637644224e9f802a006400b834714a646f45038c871f72002c0138e5f067e279c5048d131a1a3a7a8c0cf2114b646f45038c871412344c00c8017002a225c4ff833f13ce0d1c52987d906660e9c0798ddf06d60da420782c9107a20e44348a7b23023ee62258fb8a303005400c8017068e294c0058027237a281c6438e5f0eae28246898d0d112e27fc19f89e7147200a477b912b1d3f1e2c74f8a62a1030e9c819505da102295a74fca4114722efc4598019002e005474f800b004e0ccc5208a3900524174211875d0eb623dc6eb915101ea088c1b5511d8f161a54422505d9d3e0ccc51c8029084623dc373822322a13b2600c807d0b4618fc2a947d98032005c00a87d914013a7e00c8017002a225c4ff833f068e279c529911d101628246558e9f14020dc47534e9f9d3e46047614e9f802a006400b889713fe447400580271016281c6438a091a26324c19f89e7068e294c0068333148228e40148a7b00ce3b244df8c8b0f0a211434a91af14b603b45f88f5b1d3e4172764c0150032005c1dc889713fe447400580271016283c77183470ffa01ec019803704b20a54147872706220c8c52b82b50b7a1f5476487d2a303005400c8017112e27fc88e800b004e202c5038c87067e279c1a38a530ffa1a348c08a7b00ce211442483b90f061e142238a6704b21c6c304839ca30321a422d86ab0d52460442d51878f6e02b28bfc4151fad37666ec89a8a23b005400c80170742225c4ff833f13ce0e9c52380350066200c88e812702b5447650889b91412324c88e83a1002e006400a889713fe0cfc4f383a7148e459c1d28a4b0016009c01c803503ca054489b80ad22fe280c2ff86230ca2295c2de86c0a2ff290c03c807b00fa005400c8017068e0e8444b89ff067e279c1d38a4722ce2eb45f886510ca626a48b4d1690c9144de12a84570739447600a8019002e0e8444b89ff067e3eae4f383a72349002e00c8017002a002c7d5887514013eae00c8017002a1f6644b89ff10060dc45048cab10520d1c5298415230d177e13a88451092290451c802910860be46278fab0d750e26158874e86e3006400b80150ca2199c7908a028017002c1b88a7b22fe0e2442d437180160e8400c8017002a225c4ff8333148228e401483711e42296c3ec8a01100e28245038c931956344c53185df1496))) (q (q (ReplayFast.packedGroup 6 0x6400a801713b6225c4f3800b072e0a0c5298a57140629ae30a8f428507002c03d842b080a122c243830310ea0a0c1984a57866a064481982831d29292e0058459148704bc1cc43718016116c761837103c20e621b8c00b08b63b0c434839710b60c2c920416fa38e280a0a8ca5702a2296c00c8017002a0dc44ff816f233e276c53184c51bda202c5048c931a1a290451c8019002e00a400a8a431402225c4f380f3234617b42f485690cd21fd48d68c34948732ac6498a63001600d400c8017002a00dc33392351c420df407989e682df05441b8800b02de0e64093862893530c2c8f9416f9bda006400b801513fe202c5038c87247618a20a8cded02a2006400b801506e227fc4058a111372281c6438a091956402c4f3816f088e113c22d8a5314f6212434889a9238e4604500416f9e86006400a80172496402c52b800b00f20e641cb812f0c0a07d45218a7b149628048e38f211352062c3288691141a39345298a6f02de21d47ba4a4b9042291c20791631051291e24584870fce21e2521c00b072e2174431886f0e0e1cc21b8c15114ae37b400c8017002a0dc48af8a0286e3298c00b80150032402c4f384c5148626ec1148371148e27244e58ca3126a178c3288667140221cc90b8838948f298c2628019002e00548bb850520fe009c07a80ed0eba455a521ca63098a176400b80150032402c4f38a4300f201f491f91d7137e009c3628eeb148e38e43728a010eae3fb452983352235291e53184c5002e005400c900b13ce27244e58ca3126a49244ed80f30bda17a432886670ff2280467b83688a0b08a464b87f71869054652b850514e6314c0a8437194c6005c00a80192016279c3fc8cf92492291a0a8c015002e00648c48a012016279c5318a6b137637b40138ab7135e237c227807b1496299c005839704c20cc40a8822910360dc45ec86c30c0e1c4a0a8c78314c6005c00a80192016279c53589bb0452002c1cc815110e628043ac85bd0f9a27c48af8973223e296a0a8c079103e123c0e9815094d7006400b8015247e475c4df802714973bac40b45059bda298c00580330032005c00a80371016283c607850514960a5412a82592352090c4df802718061b1490a8a7b0dee0e643c1923c8a0b002c01a80372466295c7bc8ded1016283c6ba8911141234347ee8a6304520d4453580150032005c5318a57098a280c132800b249a26fc927839704863d4c282827aa49f2004227845b0462294a926ca570f321b4438a824304f6013c523924b8c32467a7eeca630452006400b801520fe1ba463987570d86299c4fc87991fba1c5426f82430a1609dc833c5af06221fb27bcc2651bda298c4058a09131a344c6868019002e00540138f791406402c4f3822924961d5c3ad87590eba28048e3906722cf12e436386e8a0cf005400c8017135228044f38a39005249348b3836b06de1fe419c8337032a068c31b863b11061634833516780f2006400b8015033e03bc78e8a47135e459c0c58a0ca49b005400b801913ce29040148dd7111a252c927924d06cd493e51c802906720cdc43d524d802a005c00c8a01081e108441b88690321492e00c8017002a298c6f6880b1412343480589e70452002c37392478d861ffa7bccded14c6202c5048cab1926343400580350032005c00a8037098a491c83f8a4f112e0df47bc8a00a48f298c2628019002e00543ac875d1402225c4f38229186a1fd42f480ed01ea455a4e3c119138d49162708510a47b218c0f086a9015948de433885c9f57202c6f6c019002e00546f68a0322be27fc1d0900b13ce0e9c5238619002a006400b8ded1406457c4ff83a120163eaa775ca630032005c00a887310da28043758a7a9bdb37b450c8c87247a005c00a8019074237b450f8cff100629cc80589e71432321c7248a630016276c1d18a4b247e475c92289bf004e3bac53d4ded8742298c0058019002e005491b8a732016279c6f689cf1456491c53d924b13b60e8c525923f23ae26fc0138eeb8f0a3baa925d23714e60e84924c61f233d491e1d0923714e6002c22d8399024e49161d0800b08b60e5c1cc886d002e005400c900b13ce01e44ed83a314964914141848f2443074c0fa4ded802e005400c83a1246e29cc80589e7001637b453d845b10da0e6491089db0746292c92381e110b948861d0800b08b60e5c4369167248e216c8c3c017230e4882923c3a10016116c1cb886d04aa217442d92418b5602b26f6d241002e005400c83a1246e29cc80589e7089e294c6f68933140137b64208017002a00641d0900b13ce21cc40b8ded0195490600b801500320e8480589e700160e6492392411375491e91b8a730742002c5318019002e00547b08ded137e491c01386eb23122802923c3a1235149161d0924390da205a920c3a3024e291a805c00b201548560198037052a090c5318019002e00540138c03242937b65318019002a005c91f89bf0d8a324c68683a10016290451c80290e561cbc0138a57098a30d437282cb0eb6402c4f3822306c237b42f6523f806600dc862c725218948de4019237148e281c643923d874248e691c923ba2ce01e400c8017002a111c22d844f08ae29ec0c480ad10921a444d48cdd14d548e600590c8a46f0e8400580350032005c00a8037074e293c44b837d140248d620786671051) (ReplayFast.packedGroup 6 0x2c4ff8cf70eae1ff4024804700961f7c4018027141e3b8c62589f50e6216f4719871a9eeb0cfc0884f43801633dc4d28a57001633dc53785f70af6135c25985fb137a1d5c0258045021e06d44f388391e4214dc7a18bff141e200c7a2c87313fd3d0e372907f0d8a26ec39389be9e43002c67b80a50fc6172a775c5710aa93a5631181109bdb002c3fe8049009612cc29386e50e2e478a6c8c00b0f8a29bc67b89a5107241e46afc2e30efa3d7426a85f70bfe188c1b9c373022129be0058cf7134a20bc419868114dd33de0058047009633dc0138d5f0ca236444ff8803142226e43098c4b0d1a39344fa4d919abe269433f800b10e641d26afc835107a002c239847d156533de00589a519ad32760d58188992f1e0c38d4bf5836e1a142fa85f10a612f4e16982b494f7131476f4a73887606cc41c4a6f9f8a27e2535c1b303e9299e1c08385079a08f2531c00b0092011c19f83b10735296e1d9823c94af2f3c4fc4a53898e12fc5e94a4f8cee20f47d185fe94731b145208a391496293a51ccc33142e28e2527d0d3177e09dc1638bdc9497091c89d86f69483089c51cc22117a926a61dc844f1fd52476111833706d5225e22d86f187720e722efcd5f0bd10a0e07982828b371cac40f437d8de230ea014c6d10f5e0e2200cc7ab10b5005e3908884802b1b448ba400b8032005c00a802914ce002c8f34283898a3274282416f8d461832056c4ff0c2501e60279244806b200c019ca07190e32ea014ca630d8a1bbc0198ded001601e400c8017002a0ef41d883b913fe279c4dd88031c1a28246868cab1a2600d401480ad135e113c0b7818b141a101c500840f1e8a20a20b7c00b002e029c097921a815b00e453d407d8d362122014c019002e005401983bd13fe0ec44f383bb13b6298c1dc89bb04521b146f68e0d100628246498d13195601f40148019002e005450091c714b603cc1b5836f0ff20cd48de4029802a006400b8ded00660ec44f383b91376298c1de89ff0d8a38344018a091a1a344c01a8a7b0eae1bbc00586eb153629bc4d789f9089e05bc01482b10f3e02b4906840c8053005400c801700660ec44f383b91376298c1de89ff100628246898ded153626bc22786ef0016098c01481ff825e0e7a056c44f07720ef4158879f064e0c3c3f587ef071a364439b4029802a006400b80330762279c1dc89bb14c60ef44ff88031412344c6f68a9b135e113c3628e0d1a1a283c607803514f60eec4ed8a111a0a281c6438cab0dde002c13180ad073e160408c8029245605040a280f3009e280c53589f482df005400c801700660ec44f383b91376298c1de89ff100628246898ded153626bc22786c51c1a27e46868a0f181e00d453d83bb13b608a4655807d18e6159c50889b9140e321c67f800b08fa101420382b1030a02b42c0869f0a9e00a40ff86970bbd00d622d8a630032005c00a803514021d6453789f902a321bc5fa403590d200d2014ca630032005c00a89ff0d8a279c4dd8e0d0452290451c803900fa00a437b8847048e2362014c785005101f65318019002e00541668e3506de2804079816e8053290451c8791177e267c531822918e6159c01490a90ed201ee20e80ef06dd00e64208190806b298c1148e6b0eae485c41b40338016006400b801502a200d453d845b07320e5c03d837d13fe0a0c019885b10ba07848c340338486116c6f68a63007200cc00c801700fa0054437859b137e098c7a980ab09be225a2cdc59b007200cc03e860510c61c443da88978b9614ca141c03514f6116c0a8807b06fa002c1cc8397050621bc39982610e0e218c0f090f501590a0e01a8a7b08b6005c0a8807b06fa002c1cb889714de1c7c14148978016116c1cb87c50e661c1c42d437d802e002c22d839710da490c391828384c60c2c42d407b806a29ec0a8807b14e621b47c4407b94c6006400a8017001600d453d845b1ec226fc362839704860e647d58a0f181e1bdc3c18255247900d6531807b02a237b400c8017002a00d414189ff100e283c6078a4b0e5a1c9c8c8428394c6006400b8015247e475c8c840378dd6009a01ac07b14c60544141803514e6476c30d859a806b006400b80151376298c141802700f61d640a885011bda002c5208035005200dc4058e9d1fae282420781a31a1a32ac689837d13ce38d48e78e0d20fe01c43fb86c712c6247426442838032005c00a828313750dc64d4826285070a0c50781511f56225a141c7c500f605446f6800b0032005c00a8283135e113c1cb824306e227fc7d58a09140e32ac6438a53149e279a529c00b006a00dc212837c949f298c4888bff148200a411491cf1c6a3ef413b88af12520c6417682eb108d0a0e0a88283112f29cc1b8c61b05390a0e03d8a631bda201c5048d131536402c527407b9bda006400b80151402225c1b88a7b050646244ff8807141e303c03d8a530322292e53180330032005c00a8037052a46a412c82431496009a03dc019002e0054141918913fe298c6f6837114f6201c5038c872472283c607800b00f6113c506842b080a0e5c18182431efe122c24388750662009c12c8a4b980626fa141c151050629cc439861b10310a0e1b88a7b002e005400c889702a237b44058a07190e48e45258283088e113c52981910e5a1c9c0138c8b137d0a0e03c81f506e2)) (q (ReplayFast.packedGroup 6 0x2fc05c80af147e01dc569924d1006199c29885391412283c5038a1119fe137c3968d0d1926303c64389b9189e1bd437c8ac31a8a212435d8791048a45cc0e081be9bc71cec5758803141232ac6f187571bce20926f1cde315ce02fc05e8ae30f3621bc3f74d4f9a9e16fa71cc9890b7d378e6f18de7813a026c04f86a10cae41c26f1c73b15d63b6475849c58eb227126e5c9a518631b6457149519b021b9239dc73b15b5204672486f48e77254430b895115a6493c571881115ce1cec4a8880d0d8602fc05e8dcb18621fba6e5c81115ce1cec3958ac312a220342628f0115be1c2c3618a7f015e28fc3c1879b0fae1d14579883515de49146e586670eca1d8c4228de7145a38ac30f85ed238a03c455f473b90222b9c36180bf017a2b8c39d87ed18631d5c3b5924515dd1cee4088ae7017e02f439d8f1090233c044088aef15be1bac782481190223124563481192a21c2c36180bd017201d41a88c3115c61b4436c8adf0482186c30b8de3159e2b4c37286e91c721d5c1148aef158620d4408880d05314946439883498632544618924f8c362b3a756c40f06dd30c64a88c310c3e2afa618c0770e162544756924f15a613144e489771946270461b8351013a026c04f80f30bd2173483885bd0a16441426f8ac31e022b8c56f895100ea1b6436b89a5048230c41218c03025a31ec579524f8c4248fc2ff4ead92a2185c03983510c3e045a4a8cf0115b6493c573895115be21b457986eb1d59493e43b89509c5f1b6436b89a509fe38ba926c4a909b53c367868844a493027404d809f00ee1a34305860d0d22372c25690710aaa192436c80db13493ab64398aee9c5f04b43074d1f830e19324a8c81907422054385809d013601d404f807715b6347c7178aef107220d420787570efa1b5c1db920112a22b4c2fb85fb20fa135c07189cb0e5e24d47138ac292a32b6c04f809d0136205440c8d1f15ce1c2c7178aef106a1d5c7568af31e1a01d403b877d0da20edc9008adf0dae1b0c05f80b90bb2136c8908acf0e5e14c456184df1cd6254469951218b7a13143e691210dc938be7568af31a3e2b9c56d86eb1e15347e56d881510321c2c36180bf017a01dc68f872b0e522b7c5618acf247e17dc56984c524922bbc92287570eca1d8c3f787831bce1ba41148e2ea497392c4234de78cce1ca4567872b158627044e48c371946323c37a85ed1d0a13846f352498e1638ea922c66724813a8605f80bd1d41490626289c4a47f12a426b4dd1817a02ec6e8523d8e76469291dc4a91f4538ee71d8834a473123c22a84449d1b0cd474652358c9241c2899c337226548ce1218716a42f16fc35f5215821a17ea906c6e90fee0daa8f9caef0dd62b9a8f3c09923c7242412551db889e475c0d48bc8a3af0ec41c051c7865e1faa7c2c43f179d10c62188f8487c72edc1f151bd8736488c1cc51ad8046044a8d5c2b30ea546461c1837f036a46428d4c34106fe467e216842f0109464617180849be30bac6f84c918e4a32428c3c82510521d7c20c8dd692b7256c51851818d46060c32451778c2e17da2fcc64d0c8e035c30185f8a2eb15f40dc8084a10b174c84251638682452a8afc691100628245038a111db63b7c4c68c871372131c2629055109209d435b81c705f22f42826c63d0c6a071c0cb904ca2af20e441a843519ed45165e784431071450e82586e8a24f095c38a511b8ec637ca0f7c8772236122c0f78084a23721dc1968488a21f105420d894f889a253c6eb50aba19e1adc35d85b303362f7a83cc86920eb1edc7a3506590ea0cbc3f95025806200bc37650238dbe412a80bcabf003a007c00d89daa01719a435d4fdd836a04427e4c24315b61c9456f872f159e1cac5738fc9101a46927e4c7570d8a1e0c37b8e4913e237f2618c0bd01720a4c409828e8017002c6184fc5801645127d5c00b21553de60058fc49ecf002c83c4f5980163d627abc00b23552eae0058baa9b3b002c6ce4f518016449a7a2c00b221d3d0e00591429e43002c8324e9980164092719c00b1ecd028e00580a29bdb002c81140a180160282023c00b008d2ace0058ab2814b002c0524049801601226d8c00b202d012e005804a954f002c5534d0b8016342a6d0c00b1ead36460058fc89abf002c7a84d3b801636c267bc00b1a75335e0058cd69113002c4444c21801636825f5c00b17d52fa60058c20810b002c0424be580162f925e7c00b179d29be0058be894af06e40d684088fc732ac4c788251f7a126433586671f490dce005804b008a269467b875714de26f47a1837314ae18844ff8d5f004e200c5048d0d1bda17fc2998f230fc620e26afc00b137a012c1b98f4314ae18844ff8cf70eae01146c88803141234346f685330aee3c8252bca6f1abe20e47a2800b14de357c41c8cf71f4617fc024804b0ffa0dcc38b89bf137a1d5c022880314123434619821d14ae043c4f38e6b13760a4c242829494af002c67b89a514ad357e0058a6f19ee3e8c2ff89a5036a295a1b9cf4314de33dc6af86210c4a20347d183731071357e0058f4314de33dc4d28e3310723a6429385ff1e4606d45e78d5e9d3329bc719883919ee1d5c4d28f791d310dce2ff81b506e53e8e2bd84d69ef31dd479184d70bfd3a6600589f513fe1ff4024804b004e1cc42de871b10061e0c74c8a0e9c67) (q (ReplayFast.packedGroup 6 0x2b8c32385511bd13b2e1a083848b0f161c2ca87cc9c770cfc1c24c318aa2191a39dc055028d05760ae8f0a8d3b13146ee415d95c61a74579815d15de1c2c618469d8e762bac4018a07190e1a740ae8aef0e163c3457388751c75293e1c180d51abd14361d3903301e614324d6c1e90d751a7634686ef013e1a744d6873f895a13fa34ecadb0e762bac5278ad31006283c6078a091a1a1a34361921b0d3a1b9425f8ae30e7e1b6436b81f9134a1be426f8e2e8e7f283c60785011d961654346870b0d8629fc057809d013628fc04f8ae30db21b5c4d280c110fe220c4b384e70df20bdc45b8693205641c439f86469d971b0c53f8a3f0dea1bdc2c884e703f2259c571887f0db21b5c06089a48d3b1cec5758803141e303c34686c30d3a1bd426f89ad9d96184a34ec15d15de1c2c3ab921b05962b6c371873b15d6293c56988031412324c53f80bf017a02bc51f87830b2a1a74036875b0ad22b9c2f187ed1c061cb42e88af315861a5c3c88221037d1a762ca921b15b61b8c3ab85010e762bac5278ad3100628444dc8a0f181e2824649868d0d8629fc057905d0df2137c3058f1112ce26b481584e7177e127c3c885e30ca61a7290dc50115b61cec5758a4f15a6200c50889b9141e303c34686c31bba384426384bf24361be437b84df0b22139c3058f1112cd486e0ae8aef0e161b0c39d8aeb15b638443ab883d106a1ff41218f54a0570574577870b106a1a5c815505d85ee417490d869715e5486e0ae8aef238b1c2c2cb505d8b2a0574577870b0eae20d453f80af177e3c44924902b90d22bca788c15d15de1c2c3ab88350c3a2afc7748a4f15a62b6c0578a3f0f8e1d7487d8e6117b9379e43a89149337266c5794dcb87660a3a527c70b00ee293c254923f1b9617ec57186d9134a03546f38c4a9bef0e7c14283989bcf2b6c04f809d01361c2c6e585fb149e12a457186d9134a041c90086c30e762bac3688adf0966040455f83a7100a282468686e904522b0c03a824100ee48fc05e80b909be14647a98243052537764018c130dd1372e03b921b149f293c0ae8aef0e1617fc2fb8ae30db21b5c4d2809f01aa41748158c3190d248f441a4a4f82ba2bbc38585ff15c61b6436b89a502022afc39d8aeb013e027404d810724020e9c4018a091a26035c326873f149e20f419a8df682bb1c2c0ae4741830e102a0aecddd18622b4c2fb87410952057457186d9134a03543064c318cce0574071873b15d630c42f38c931412202c1d08de715c530c60ae87410bb2027404d809f0b9a41c43248ae3238a3e720aecddd0e762bac2fd815d157e30c41d38dca98631cec57589070e82377430584ad0c1a057455f85fb15a6199c04e809b013e324c61889a501b6192483885cd1b9e372e56391c515c505763a080bb1bba02e40ae811f0c1612b46e54ddd8e821cec575809d0136027c57186d10db21b5c4d288031412324c6898de707423c449008ddd15a6494c55f80f3241241c46038acb066a10541b452538c3a0484056524f8ec620926eec09f013a026c788920100ea2b8c36c82411bba1b5c4d287410bfe035482e52358ec61984412505d8dae1b4482e4ddd95b61cec5758ae30da22b7c4018a0f181e282468686c3017e02f405c8077096648fc37286e90a4e1d5c3ac822915ce2b0c6ee87ec9e231cec5758ae31006282464986d70db2269403b8f11238a17fc90dc615247d471636b86d9134a2b6c39d8aeb100628246498f111bce32ac3a087fd017e02f404e809b00ea027c56983c5047a0e14207920b20e2191c39f874508fa209c3f78f018eb22b9a6f3cadb0e762bac3688adf1006283c6078a091926343436b86d9134a1ff436180bf017a02e46f38f011e220e0c10e8cf31c221ba45738757096617fc5698c35159e1cb42998e1b0fd93c463a0809d0136027c07180d7020e1924569920920e13c063a087fd013a026c04f8a8b150e2b4c07180d7241248d26f3cadb0e762bac3688adf1006283c60789111412344c6868a130dae1b644d280c10e821ff4361809d013601d404f92010482379c3ac87630eca2b9c7808ac304c60e9454d82290dd2292c2598f111f8212fc56985ff01aa0e6a7e0ca3f015e22ac53f88c1048a220a788cd13195610747e0836e918329fc0578a3f1156375c4418917066e0a844604f01934a02f405c809f05321cb427f8e2f825a184a6f3c73b15d61b4456f8803141e303c5048cab1a1a1b5c36c89a501821d043618a7f017a02e4057809d013628fc04f88251c221b94735822b044612cc2b28ac3051e090c37c849510f6375c338866315a641c46f1c5ff01ae19223a0cf010e762bac6f18af31bce2b6c34680bf017a2b7c375880315ce28245038d0d1956321c42288491a8a1e0c2238ae30e821fb43028e2f0e6e3ac63fe83b9073138be39d80bd15d6378c5798de715b62b7c3758ae7017e1a344018a07190e21143c18a091a1a32ac4248d4515c61d0430287ed0db2111c3fe809d0e5a486a3a0c4470ffa1b0c53f80af147e1d5c3a08825104e1b94373840f03460b242b28405214e2b2a6f3cde7013e2b8c3688e2e9bcf2b8c3688adf1bc62bcc56d86eb15ce1b5c36c89a50d1a02fc05e902b1bce17dc2fd80d701aa1934625873f0e8a14643f64de78da22b7c56d86eb15ce1b5c36c89a501821cec57586c314fe) (ReplayFast.packedGroup 6 0x8c40ad88010e1634346898df91596390c207847d0856412c66c8aef1e021b9a721c0cb15e6116c1cf870b02ba026c039809f00ee37445f184071df221bc0c587390d42191c38a8eb91d6937e611480cb15e62a6c78e8aef081e21a441c4c49848602f405c80751586312419f8349048235761dc828e98932b0c12180cb15e612d622d8da884df038c207838084630e841d483a715862b1c22d833f1ec1056e12184f502ba032c82e8af281973acc50789111412344c04f809d01362a0c900826f15d602bc51f815b157e0e9c1188ac30452032c3fa87f91c1a37741b3836b1c9e0b342b38499081e03bc03888af1892258c4948aef09921d640278d5d205d032e25a8adf013e027404d8a83240208c4561822904de2bac0ad8abf074e3acc5048cab1a1a29fc0578a3f01962bbc7de8e35239e27344558df90fee0ce470688830eb2459c5738f1f159d37e651f80af04de2bac04f809d01362a0c900815b157e0e9c7598a091956032c5778e351f7a34341188ac3239e22ac4e682291a2629fc1b5898f01ca4792065c70b04de2bac04f809d01362a0c90088410462032c5658ac30452056c55f83a71d6628246898d0d085637e41b58e4f01c62b4c41e91010bfd37e61378aeb013e027404d8a832402210411880cb159610ac561815b157e0e9c3fb8c491c1912d604f809d01362a0c90088410462032c5658ac31d6628246868e6b0eae12d4577870b129f10ac41e44b5896a3acc5048d0d013e027404d8a83240208c45618e6b045231cc2b386c502b62afc50889b9141e303c6558a7f015e28fc7de8e350dd627344c78dd700e20ce443d898b092a459c37a878f215216fc0f486970d7d12d67598a091a1a027c04e809b150648041188ac31cd608a41378aeb18e6159c5078911181e056c55f83a70d8a292c42080cb1a26284c3fc849906ce0dac16680ef01ca3f02118ceb3140e321c5078c0f141232ac04f809d01362a0c9008a7f015e28fc11883d91f72253c6fc8e4315de12d493488b29c870ee437780bd0176390c4248845088e1e14774848e9c871c2c05e80b9013a026c03a8073013e1a3434890710c92191c0c48021025a090430686130532148492f4df995be09bc5758eb3140e321c118894f1f72027c04e809b1506480419a815b157e0e9c5048d131a1a29fc05e80b9015e01d451f83b91b5e37e43938721043a09045678ae706d6459c0fb8e5f01ca2f024a7c0bd01721a546a2884515be1e2c6d7872115cd08c604f809d01362a0c9008eb3142226e45038c87141232ac0578a3f1596390c5778fbd1c6a08c404a809719f609d4335894e9dab254c226423184de2bac04f809d01362a0c900815b157e0e9c7598a091956390c5778e351f7a099450889b91a0a281c6438a0f181e344c53f80af147e48f476a876300e222bc5ee898b12120ee4227834704623d842078adf204649a45df81e90d2e1afc42485bf0a13455428485071bba1be4111824aa4d31e44932c84705ea49d276ac3a71da948f61378aeb013e027404d8a8324020e9c57787591dab3f5c20782309c8710ac1184dd58b6a1e2c8954231817a02ec1dc8dd482b748f45698eb3140e321c5048c93150609bc42080bd017602e403a80730776390c093815b0c3a237c0718115159e2b2c01080d9098a08c412083990bda37e414c84470cce1cc44238aef10ea3b5291ec6191c8541860c486489ddf3bbc4014eb384de3b0272dc21d1c21394e1e3833f229537be68686e498931c2c6f74a83867e48f2137ce5318922b4c385807300ee499454185fb24d209bc03b870b150602ec05c80731e763904088426f9ca62b3c43b8ae70b7a41844398aef1cb601dc3858c4915a649941e48eb310362afc3928ac3009e3cec8bb80e30966135c88284fb12e225e4387860f1a1a236c4f881190dda37ec1378142a4cb312430b8ad2a0c3394c6248ad315be41849325269a11634540884a8380462a0a932c70b00e601dc79d861722ee422468a84d723e7008c088506190e621dc8f94e5398922b4c3108e5315be3a3457386eb15de3ece4398c3e9d1b21dc79f4e5398922b4c723c3bd150131267238adf18922bbc72d8667104a287c4b98e2b1d1a394c5674e8d898a3a167d985e29893391c56f887319c2312442080bd01760ef4248842b24d1391e1de8e4715ce210493d8aef189221cc93286c50e1602f405d849108562b2c40b81910e5e2b3c83091209c8f027c04e809b24f62bbc624920110e61b1405e80bb077a123c2488e8d081e205c66f872915862b3c72383a31d0949ee93286eb0cce2b9c43b83bd017a02ec2478491088e103c73f8846a4cb1b1405f80bd0f061e149328ae715de21dc3f787f10eae1ca49228acea4f3199c41242038c4a080a93bc4c71dbd49d636286f6a4e71a444225271867e443272dc75915ce1c7472d526f881e49b610e837ea4d7082411e526983222b2a933c75d1bad49963c28ae710e23b52931c76b1079498614c8297041209024d2c09b00e6269401082b30311269604e8075134a061c15a525f895613fa92ec87124b71dac41a52598f1a1f4a92bc6630cc22f7292ac2b524a71f043a752498042062291ec15d0ffd486e3388828a0c719bc26085e2a0bb3b1c38d50338732418c1ce502b8eae1d32788d17b09953c361dc8f609e1734d49044de982ba))))) (q (q (q (ReplayFast.packedGroup 6 0xe267cc3a319f1019e1a880668f770d2c7f947b980e606a404246878f7202ac3dd46838d0602043434f01883a443a77cc26503213ba63629240948300bc5204a53805e294a033c84100cd3b5e02090d29da30e947064ec781663b42551c4a915453b0653290dc9d7316ac8104eb58daa409a759c6d923553abe1dc91369d530d1c5f14205858208121edc30307b53a862d0925e97a7082c5e94e858da2438a73ac073003a006c00f89be9ab33564707c0730036007c00e8aa69bd304040704d2780e6349a6f0c01d1e8937463338cd4947728ec1b54dc191b6267268ec42b1071027e19f83b1013d31a622388469893038c1c04c11869a1ffa579c9b915c52bbe21d91d495d720a435d82cd15cf48ac8554ae38d22195c35b4adf81ca0daa56dcdf124b101ce0398ada95a70d1c2328396959f0cfc09383b507352b2e09383bb20652b0e0108110957f0cfc6af8a4f004246f253fc6671d2528fe20a91d894371a546a248f9882a209a118c3c506fd032e31280bd87ae206a05dc86d211502be3629244813f116c1cb409d8956407a039c23100e5026e105823c80e7032c57980af10d201ca03bcd1d0a6101d644184e50de901ce03b8abf077623e4577875901962bcc05e80bb00e61154243840f14363b02039c09b01962bcc05e80bb00ea01cc222845b090d026e47c8aef0eb22bac03b8abf01962bcc04e809b013e0f1c4018a0919563bd441386510cae103c8388ea91bd123e605780cb15e621bc573470b8c4617ea133c4c5043a17b40aec0e3070d02fe159874e815f2bac03b8abf017a02ec05f8aef015e05741e38491081e3fda0aec0cb15e6027c04e809b240237045778077157e099c1e88ac302ba241a133c0bd017601d40399239092105766898cab015e032c5798a9b11f2209a05fcaeb013e027404d815d2402099c561870b106a20e43ab840f017d099e03b8abf077e099a4cdcc931a1a3a123bfc251072d099e065899a82bb032c579870b0b2d02fe0658af31b8208a44028a0901733434689910a815f032c57987591d422b9a03bc07717fe283c4018c4880ef01dc56f86c501962bcc0578ae7017221bc0658af31d421b9a05cc0bf15de02bc57380cb15e6027404d809f10de3a8405c8267240208a4561872b15d60e9c0ae4267817e2bbc0658af3015e2b9c4378ea1017a02ec1188aeb100628246558827081e37d20aed17f1fae2b2c207886f1ba102fe0578ae7019639d457940b981962bcc05f80bd0fe21e6c3bf40af815e02e457780cb15e621b45758ef501962bcc03b8adf0d8a02e457787590dca12cc098809d0136027c32886670cae2b4c83885ff02ba01cc35087ff1bd2036408840af81722bbc0658af3013a026c04f823115d602bc77a86510cae41c43508de8815f027c04e809b240202e4577807715be200c5048cab074e3ef43ac8e6b1c6a283c77186c50dca032c5798267015e15946d2882d11f32b2c2078dd0815f02e4577807715be200c5048cab074e3ef471a8a0f181e1b143ac86e5015e28fc038896314fe23e437a8495099129fe05c8aef0eb201dc56f8e6b1006282465583a71f7a28fc0578e3500e2258c6eb890119e6088c5078c0f0d8a1b943c4878714fe132424a8a8384961be2133c7590d8a02bc51f911b0b7a37ec5ee912b124a1e2418b40b981962bcc385826715d6219441a8a830eae01dc56f80cb15e6027404d809f240239ac6198ac3043a0f0405e80b9102e20647e4828e958f0084567426781962bcc6f080cb15e61c2c133859790d22452133c09f013a026c90082670f062b1a133c2670bb201dc56f8803141e303c77186c524ea1bd487585971cd61b943e687cf1c8612542de82e909922574480824a8b2f032c8e28af284cf027404d809f15a62b1c3c18267240223e43ab859691f301dc56f8803141e303c93a8ee30d8a37343e687cf0b6a0ba453f4597900628246898c930e16385c079850d0dc60dba133cac70f06032c579870b06a2165c03b8adf1006283c60786c50dea49d45698ee31866373437287cd0f9e390c25f85b50586099c1168ed711f12b1e06591b315e529fe03b8adf1006282468980f3123a28446828c9314fe02bc51f8e6b186608ac8a99161113e07a439d407780ee2b1c4608ae2959f08246af48c1867e2fda0adc6670eb23a1203bc0cb15e63abc0658af315c61eac6348ad301e601dc567815b074e383c393871f15862b9c11488051412283c5098d0d1926344c4888c11241a0dbc7278277097e0b143fb87f9066a0ce418985e70cd22302707c15d189931a65718077159e1c2c098807318d2008c26890051eea17fa634cc6917ed26962628667138901de0658af31d5e01dc0658af310d23aca03bcae31002140475a80770e72032c57987ab02ba096422d88970e36182443140779d6a2b9c577875900ea01dc3c085bd0e16032c579815d013e383c4058a0f1dc61f343c18713134a2b8a75aceb5019621bc5794eb581962bcc759cdf915c526963a6874f0956154c35089a50c91390e36481f90dcd37e622d801882b7056c624caeb0463032c782415b82b62b3c121870b01962bcc098815d013a026c039809f046231246fc8333067e31a41a59201022233e456985ff1d8e129438d4df981962bcc11889071892027c04e809b0486032c579845b072e0ec4900822904ca) (ReplayFast.packedGroup 6 0x4c5e35586a9262e098499787fd06924d5c38d532f84c20e7c9a986091d694c5e1a5801b04c24a7a81ccfab0d521aac81c812d0696006c23592c2a07346947d586ab0f6e1eac81c932f13f13eae98b8fab1b194c5e0108e2f262e11ac2369330a62f38bc1a588630e224a7a7d5cfab10c64c647af93570c253eae235846d10a64cbc9988fab014a1b4c98b83950e353eae7d5932c9e63105447c8f3107d14db61a480a0a6d7049c1dd839ca5231854948536980b60a3a9b3c255073d4d96235846d003d4d8e2fe8a8f02214d8609390db077e40e412a839ca6bf1c9c2778bc6a6bb0c8c1475317803e13dc98b535b82460e729acc5510e994d5e27d804aa63304bc98c5355803e27e29a9c1ff073e4a7c98c932320ee011a0ffc46d03fd4d460978459073d4cee27e845908ae4cea738ce7114114d3e0f28a1113721afa9a6c3b926094d2e2278406a69326149a3c12d26454d167e48f0ca687282c30a859d20014d060d781f4a67f006c00f89fca67b1164693833f0762115c8d9839aa677007499853398f5e1eb48d953378f461e948d948fd91fa22aa99ac55125614cce19f83b31ec14cc627d84fd0036012a997c25f0daa00743da8fe4a65b4b3c70787010c254cae1308f510c254ca621c81f4a64f1ec44315325867e0ecc88753238daa1b4c02353219abe044c03f823ca63f32ac7c94d078752013c405c80b1a0e050a98ec3a9009e32fa6acc71504c2356298dc2d906614c663da87b723654c5e81c8612a62b2cfc5b389a91629212e42586bc8527084c1068292a6270d141a189fca62315f44399311091a12240d983d5010a0b5c7bf8408a62315f416e8085035a295c20382fb069a0cc43b582b6a61f0f4c244848b065206cc042530d8ea21d3410c82b4a6170eec46f530988be216a983c10907014c1612c839a8fcf1f9c3ef82e4a60710e421b8084a60317343298e3ea5ff090c56752fd9e7645dc0da857b01094bee324864702fe352e2a48084946b28d46a586270e694be62198fc2a5ef1cbc31092f58782206a975cd3b25d64bca789c6210e523c4a979c837106a19fc7e252f188d64a725eac3ef07d60cec19e8419082e2f52977c8731ecd4bb641c883525d71dd47e252578eb220927d4c7571bf91a6e5048a071956321c72f869b1f521e2c34c88449f53112c2508fa91166461a34dca07190e397c5048cab0942212467d869b11662efc92b9186a5d311ac00e52e7855e0072972c44700694b8e230801ca5c310a42138084a5bf10d42198084a5bb113c1cb4dbb908e33ec6dd52db854e1012954c40125514b663ce879f00353e167c286d70db226ea7c2c74d0ea60c1c3ce91de80e701cc7c241ef80e607ba8bac07322e946460399190a35301cc8d4515780e6455a005c07300153f160398fc49f5701cc7d54f7980e63de27b3c0731ecd3d660398f5899df01cc6774bab80e62eaa6cec0731b393d460398f509e8701cc7a14f2180e63c8274cc0731d3138ce0398e329bdb01cc6f6401d80e6007200dc0730035007e039801ea07301cc81c4da180e636826c8c0731b213c8e0398f229a7701cc69d4cf780e633da66bc07319ad369e0398da6911301cc4444c2180e630825f5c07317d530b60398c2c97d301cc5f4405980e6016202dc07300b5309e0398c26810b01cc0424be580e62f925e7c073179d29be0398a6ea5af0b3485052d58ace22aa969c22b18660b341b352d18e3e1e8c2798718a59f01cc6f0801b003e007402587189c6f0efc71b52cd80e619e433a8084a59704340d985faa5930b7c12052c7877e4322962c2e10709474e039801f23a53cbe03986a50d4e3cba961c85b1eea0e7a8cfc073233d4b0617182e1070d4afe08483c71ff94af60398bcf0e9d477e039801f23bd3f26039839b0e2e3f2438a52bb8b4a193c63d8647257306b48f24fcd83c63f3295bc4e30b66144a95ac34b0042311c1db80d5150d4ace33a864ca5631d4c3a6830705694abe23692ad80e6007400d801f135d4aae3a692ab0ea1231646288cca5571b64954c30505694516039914510694a9e0db8380a54b01cc4398baa8b370f4c43b859aa54716842558552a54300942a682b698a31c9c628529f825a0e7a94ec7b710c5457e76d86530b9a1e148af51e583b2479294dc6c51b994a6632e8824a52f13142855295833e2f72949c17f08154a46278860aa51f0f7c31b45b98b72130c28551c98c7618d40e491c8a51b1e9c42c528b848649d2944c5270e6d4a1e0ef80e0a3f316648fc528583222c9a941c6eb16694a0612a8da8a4ff064c8f6527d8256060c070527b8b4e349a92fcc8712ae2124422863505f2163c6dd52598ade15528b7d16f104949165a18229162149063278647035a062291ec07f0d1548e65a487591685479606d8188a3b301cc42e8fc910b147165ab8ee1898a3b828d9c07300363eaa8d5c6c50dc92f5e2e7822317ad45fe8a9864f0c8e06b42ba868aa2a716642b585caa26f36d43278647035a15e4345510f84aa0e5a885c79b173544060f08f74a1bb11ac86e50e38d521ec442c50dd8f66216a869c30d0f7941763d88b9aa04f01cc00e801f00362802810c5350a6e15cc26d4ff38eae1d347fd4fc983be309a64cc22919313f0602b82989eeb0c2c6f0c0731bc13d1603986ab2072007400d8f1f8092011c1cf4f0584ca)) (q (ReplayFast.packedGroup 6 0x6229e9c3490696029283ed07d275735ec1fad3ed07e94e9605481db1e4a193a83ecb87174a27145cf505184e615e46da8da309ba008c29383e320fa193c7d99050a5c721cc8445051a0a24eaa83ec2730af213746d18db50ca2111c259907d27a64e94394872325c54f4e1398da31b6a008c9cfc3e30c9d4b8e5cd93ed22c73cac412939f143d41f601183e30c9e4146352936490af28241faccab104a2e6a1f1c1ad03b606221c8d19f070909ce1f18391107a10cc21a83f504e602121c8d3d310ae4fcc1f1905120fa50ac1c892e3088e458c26889bd014a27f4500942f0e521c8c01386eb1ce950be4fe80a50d1a50f28b1d3f32856111c2ac94350b56007ca0b942ea0fb11841f1505190ae4fcc1f1839125c612cc6188c0725f6192432380a3137a029404182ab07ea156441e85270a4a409c9e989fd28621d3c36186d10bf639d437580270e521cb48e989bb20a241f43f38bff047e283c8b18e1f13b550c64fe80a3014a111c3c194391a62474a9e9c46507c541f683e86e90eb208743f3802690af0f8c1c892e3088e36d49e98d1f0c8e50cca1a88570b56007c34684d9014a50c4a1cc7290e461f02a1ac75108021932a19c30d176e028aa17c01b285d3f9e7f3801a87c750e49718391286a4fcca1d94330046006c8b485ab27fe4f3c1f15433a8724b8c1c893f32866149ca06543d9af2474aa19c5590c9a0624040807f247e4ac2828c01f003637744018a091a1a1b943ac80270e5a26ec1149201021e414404243e387c650cc26b543b8c8e19242ac93ff279d50e69718391286a0c3481f8bb707c6028c29385190bf603546255437969e2cec319c805066a18ca9fccb87174e2e949fc8b90a86b36d49e9903f1556191c75c85ab249a50ce04192aa955736d4555864ca07f0c3481f92aaa85f27f4346942ea86327fc6bc89fca85f212469789fea85b301ca0a8646a857006c2d18d1ea853347c4fc5427971a1e145cb4e79a6060d1473c400b867e0ec4005837ea84b20a4a11c66716d1508619a8f30a83f1efc707541ba8362d32a0ecb4b174e019c59b541b80ce2ce2a0cc33f149e0e6a002c00514894ef69f08b3287ff06445a7439187224ef49719385030e505432383ff08ca4eac3ff84a9282f185c6d854159e4a129c0525413a48a2c9aa08c3b12795502e1d88a86a77b0e449f992e3277a115c34f940aa81f21dc61f540d8d3e007c00d8db0a7fb185c1e08818a7e314642688c4b025a028a1e5c3cb07014ef69c281db27fe191c2b684a727e14ea611f82e490ab19340c38db0872321541c892e327520d1c9fe84d90e461b6c77e53a9a75236d422393a50c8d4ea66da93d31796502a42ac3911b6a4b8c326818707fe4ff405143919b6a4b8c1c893bd10aa191c346925127514f7619f8d8a90ab36d49e98bcb1556215432553bd9b6a4f4c22393bd281a4fdc9ff8647274a0ef439487230e5e2e6c9ee833f150d50366da864ca77b36d45e58aab277a502a555c01f00362aac26d540b803e502600d89f8a80f21d43f75405993a20f2a01c1ab23c9215642a883487234b8c1c85401843a0a3a9ffc0d727b10e460538db50c9a4fdc2938db50c9a4efc30780db0722011c9fec4a90ffd4fee7fd8826a7f31bac5cf53f789b213740118aaaa7eb14942b984dca7cb1a346bc53bf8a32129426c52e3a7ca4efc9f992e2a51308dc1725163a2c648541e59288a7cb4efc9f993e500394fce0f181db0c914f969f286d927cd4f9605393e5004a00849c2818927b202049f8d3cf09ad4fbe156821aa7d7119c234801ca7cb4f949df8db527d6191a9f6cffb17354fae0f192e2a7d31bac5cb53e7861a0c143a74d25928234929f2c02509b636d49e9808100423fe29f1cc871d4a2e729e9c1e303b6192a974c46d25d14efe22793bf27a6149c054802122d24f642fd53e180ce2d1a9efd3d527bb06445a78b43168a1bac5a453db86924f1c087823701094f660d48188a7af16943f753d583222d329e9c0a9089e009401084d7010206248b453d1846a086a9e7c5270bf54f3619a8d248bbf177c401411582c2058c0d78114a79706445a353c9911220f29e3d303278b0ec41bf53c38a4e146430553c18cce2d929dfc44f015236d4010802509b602040c4869f0c954ef6352864aa74b1a349d253bb8dd22ccc1148b1ca7730f1c8a553b5a76a2cea9dbcddd17154ed65d38b2517164ece1148ddca7630f341bf4f2b9e562e0a9cfc973273d4ebe3338edea75b0ca417253ab8d1a4ea622393a5973a21245168cff27494e9e36a87fea74b200c5cc53a384a2086a9d0c37f070a0f2c0894c118daa30429cfc6e517054e761a09082806f00dc4de539b810a15246f65293a33e4a4a9ccc1df03b210329cbc6791e754e565c9865d16e94e4e04080830889316e62d9274a7230f141c3538f83d21aec0e68144a71b1b44958533f803a4cfa9c5c7591c214e2622b848e97af30d45f885ed17ae178a90fc489243e12329c3c4410eee20da9c2d1691e4a19329c1c5ff01c622d29c0c79d0f3e46ca983c08526064c1a9bfc1850c914df62bc9302a6f70cf447b53798256184a9bbc239070d4dd644f8050a6e7186490a5371821a4812848c16d21214dbe35586a91bc10dce1a5834906e5403e585900f17414cbe7d590398d561aa481c885510a24c5c7a287fd1c1d) (q (ReplayFast.packedGroup 6 0x47741f44c4198822932a20c3b915653f3e0d58fcea75f474c00e9027275e280aa17c0f30bbd4fc6244848d07a23dfa75ac8fd04592aae2ef81a11dbd2a9e7078eb5154d037e555949301be02a40478f25093715249e440df9556524c06f849b0e62149c28c94a109aa4f2292ac0d5008d126e24d80df2882531439c85270a32522a24dcaab2926527406f92550e62149c24d84db1b6a0204a17864ca4ab2aaca4980df04e6495441e94af270a06ac2938f071e1a1ce292ad2551556524c26c8727107a10ec9e552559556524c1b24eb78e9a0c1c3a94aaba9aa1a8c06f8aab2986531439894d529ba531434f80370a4e1464a5084d50a523adc2fd92cd0c7e52cc9f84eb78d3e00dca70925500fe535c18e82a50e9e0c2ca5680d90c1e52e4088814d04660a3a01bc01b006d1ae65c586b91d6d535e0838239006e028c1a194d6806f409c73a801d006e4cfaa6bc2a529ae028a92ad4e1010a041492a54e18db252e292ad25501460d24a565255803a4952a6fc75101560ad2a6ecaab2986531406f94db8e62149c28c9468a9b3360478454d7849e086a784c01b204e39d400e89bd1e12009aa6ac0df1556530ca6293c30e61534e119821aa9a30f440b054cf814e1f04a5854cd814e1f02a65cb491d4e2cd2a64c18301414db61a5936ca98f1d6447c54c58e4e3f6c36894410ab2135ca4d874d256602043d781dd2919530e55580df0e721ccc29385192882522e3688fdb0c16261435191b326721d3c38d82a507b551063688fdb1b46136c6da80830ea6023c97392b0a6cf2e6c5a388f91665458e43194a70c8d2aae06f93ed04e612cc9b38aab0ca215e426b872722c62e6a555d44129164e14a5781dd0a4e135c39880811555530611c837ea97f0c8c244548787020a241c2507d96d22e6c795866720f951069f684b309b21c9c7958b9920fa200c5048d0d17361b949e0536781be09cc25987390a4e521c9b394af0ca24f2c39994bd20fa51043618edca97b0d0c9d354afa9164e14a4b85faa94f16947924aaba3ca2aaaa43c0df0e72149c13984b326ce5214328907d0d86521aa42d48b270a17ec35393fea6cf1ccc6d184db1b6a0204323864d011e404406d8aab9e0e521206fc0df04e612cca538aab0af2368c2fa92cd09ae51d4196871f25b24c0c9b394af0fb60ec424454afa5b2444c050834528154d9e2bc93031b464b34196947501be09cc9b387db091a12241e38a6aa6cf15e46d192cd0bea444c9b3874f0ffa502a9b3c2d3278d2aaea5380df09662aac04785491b6a1564a3a85270e3e4d9c3ee874925b217eca54c10f020e4c0c042928901414d9e06f8aab011e156438f85270a9251d46da94a7096617ec96c810f020e52a296cc19116962d0c5889413164e2d141d294ae9557037c1398aab28ea1cb404080830ada526c326901101b6008475892b09a0310541f64aaba94e037c13993670f061e7c96c879d1eea4e0400e933f13fe2aaca1d868d1a0152ee1d0839ca6cf037c71e85190a4e4d9c2fd94ab0a9e52dca5cc60f01aa36c2a5bc6d925ce1d3aa5ac6470c9a404406d860ea9671b641548752a96305e40c194a9a9520212a57c805182631caa56c60f0ffe04b436c8046a957191ca4b864c9c7b156439b87991c7952a688980a0a94f037ca52c79b2431528e1cc8397008e096c8d940df9842037a24dd3850936525e0ee93fea90b1ffc381839e9a0321141ce8a2d07423402725ce4b109d037ea42949704e6037c29385190e5a504434f86a30c1e1eec8d987c91b6152866d1936789b636d4326808123ca183a06fc55909ae136404092b3202247940ee80df29421a7c9b3948ca9431cdc1cf87031dba4f2aa42d49729361cb4a4d913709aa52149e593030762522c2fa8380a93f4f6c0838046a93b191ca458db4a937156426b85790c8d52668f28df6a92f09cc914948f0f5221bc42d549584522ce2a49c6771b45524619387eea91f1a943539432a91b006c0c4548b8c8e50eca44c0a91e49521e3ff9485a7a60d241a580a3014250caa41c32504aa0c3aa40c3c907010fc6a3683f0a8e7441ca39860ea8db0d04a36547f8e52135aa3ecdc5160951ee1558752a8f312a477e54778b5a007a75bcb8b17463adc5d454758e5a135aa39c69f23654e960f193a4a8e31ffc1a7834d1b6151be4de8ddd13fd51b61a6823ea8d74fb44028def941237bc5c154698d42182a1c8c341072109ce2278272a8cf0a9c4fc54658802193a1fec1df23650fc61fe83f105c9518e31f874d0b561f02a30c1912559517e5a58ea7166d51761bf8387068a044aa2dcccf100551663ff9009068a02829cfc0230aa24e7aa2bc343068a36c2a2aca1f143233fc6438803108e2e9aa29c1b703720e12a28c3b31ad9513e4018a0919562e6c5998ea7168d51360db868aa78f0cfc9e3544b8436028aa24cb3f16e2019c5955447876a35b2a20c9ff137a40fc5005051867e502a81fcef5004d09ce82882730af22604a2081e30c7e1a7c81f801f2366136c62584d6a88309cc2bc898128825116293860aa88315e426e85590cf217bca1e5051a882078c13990510bde15e44c0869f0c1e115c8d95443a6060e0299bc9810c1e1c7c99b923f0e3551061398579130241442f7860aa87f096438d543d8c2247943275433803e0074a0454318d861c6c795542f9cde) (ReplayFast.packedGroup 6 0x3e144ff89e7276626f20a8d4950e6e146429386db0476037c105827302a21a3450a8db5297217ea929d4db0c8a192c917868d07ee103415582b1010a06d4929944b2855494e4ff89bf004e27f4a5d87851a210fde1a783f70146494a50acd1f011e1d347c289ff13ce27f43c18a1485df191417754db8c9a0fec3a9464b869a192aa25c1e101c139a6353834f030e47a4a1546db8476525406f82730966301c323864925f6544c2b6854f030a0aaca4d89810a4e1b6ca3a944b080a0d344ff80a3297639a2a25c2ab030a301c60e82df28d2512c36c95109cd331fc78446db8476037c97d82ab292a09cc3998427080a331ca3687dd05c91496127830e85b710ac43a883e8477037c36d8f29011e545c1a6827329b60b6c11d852501be1b6c794864d011e1a34a8b827307f60cbc5ce8b990d3e0074127830f0f0639a211dc5250416037c36d8f29011e0b6ca8b834d04e6546c2028f970476086434f93eeaa373ca432683fb173a023c1a6868d00421ffc10a869f003a0c9c1878783173234441d094a28db7037ca8b834d04e61b6ca8c548f842a053216dc0df04e65254a8b852505b63ca4047894f291d086e12883970512086aa47c68d069a2e6ca4793fb081e536e20282ad0d3e0072a47ca19190e2e7483ed42710890b6e1a69519054e101421982db20f9458e12894d2a0fb4fe439982330e6214a479584b30ffe085483e4525aa2e037c13994c3030a536c292872d0ab22f2c00e87a9055a093c192830e8a4b536ca4a87370a4a458ca4794918f5221bca48516384e6458aa6dd49529b5546632386490ada05fc042551781be50b4a8acf29285152ee02380492975544e06f92fb29f310cc41e54f584e61eac7c15495a92a037ca76c6d11df9382e36a8e0aa92b037c9c28187182227e2a37c5a70b561c6a12ec6d527de097400e546ba84e226aa0fc281061d4efe4018a0f181e1bdc5c65213a92a2c8a83ec28f074251aa7c7c0a3014a0284a0f4e3da9f22daa3ecc407081a0b5437fc42901091b6e21392da8c970acc206420b81be09cc1a0820b0c9615e42fa92cd233e3e3c1c8464b84161bfc30b80df04160d042fd81070c961ffc9d386d113f1192e10585fb020e037c37f834104e61b6c2ac949b0d3e192a36dc10f068213548cf8085080a1ffc15382ab0db51bfe06f820b068212cc37f85270be6156468f87d917ee41f44fc4d47868210949dc47d986821cdc3ec8f2b1a8e087411a946e9a8f484c39b47d986823acc4ff89bd137e1b146ee821d24251bfe06f820b04e617ec08781070dfe1f642ac808f277e1c8471e8efd0daa028c6a353bf841617ec087827301be1bfc08387d926661ce26a3c0a528651bfe06f820b04e6351c90a85fb021e041c37f856d25663dfc26a8737277e109469546ff86821bfa9dfc34109661cc426a94d9233e4b6c04247d98682135437fd19f010a1bfc202420b9b46082c29384d88417037c1398db51a3e351c25984db09b24efc04087d90e521c8c10594692a21082e759820b081e3cac9f68b830dca2ffc51094ed1735082e1a08405041653d2a76d42310591f6626c80df1b6a347c6a387d90e3e41f44ff8a03137a009c50093af8cce3bd283ec341274d1f6626d855701be351c26c82731b6a347c1a084b320fa1cb49d78647011e1a7c00e82ad0fb14ebe4ff8a03137626fc05189bd0076268450080a501421b144018667275e28246ee85cf0ba2324c6558a410bda067c414507d81be351c6da8d1f09665364759907ca9b327fc05180a501425362a49d26917bd192e67283b70c96528a9f7d3ef0039519e3cd939aa4a31d3475b87c08dff0aaca3340df81be1bfca4992508dff037ca7686ff0e46156426b85792a1a204c2ac80810af253cc139839923ca4aca37fc0df29da1bfc394947f0ab2544a37fc0df29da1bfc2ac84d72a2715e430b950da95617ea37fc6ff01be1cbc9ef94ed09aa037c39786ff07924c0c545950d0bea4b341c382372a23028c05280a1006d543e3758b42aa1b149ca7685fb29fa53b429385fb0a324024a5c550584c20e5aa81c559295553b637f80df09b21ca4397872327be037c26c87230e5e136c139808307920cfc886926b29d94f8e5cd8b9727f64f8c50c54fda9564e1479280a927fd3a5e75b922f1d2d1bfe06f82732a0a53f4391855909ae1364040857929e652ac3ff85fb0dfe540aa82c0df10ca33bc6d18834a9fb09cc06f94fd2a0a542e2939509877a3a6aa83c7450ffd54162ac84d7293602042bc92b30d4e1a94a559011291a17ec73787b32a07203442d550197761b92a7fc33f076e35b43ff820f150d53f613980df09b6136404080830a4e1ca4397886d1a2a217442d93930d4e3a7c244848d07aa07d2a7dd4f716cd53e63338ba0a9ef199c5c954f5870a0dfc1e78112a9e719340478f06a9e30ee424454ef824646ca1b9c3730ffd53b619f90c9157d05361cb814d073d53ae6f091b3073953a62d384fea9cf103c0718384a9cb0e9c58254e39692019c59a40db81b6011aa70cb4d0cce2cfa325c1e103b2192a146ca47051a1232a6ec10b0bf548be2a7922ea9af0a94a6ac31f05c94b9e973944aa99f0cfc11854038c92500c30854c58152533c3518648a8971d3c7ba944b0f81530e324864d0d4a3c92a50c3e7293b071c0ba548b8fa60b1c3e651dd87da)))) (q (q (ReplayFast.packedGroup 6 0x2d42322d4271739146608885ef034e15e44c0860a886b0a8ca3b43f58096011c308420b8c9e082c896834f282908fe97082ab142a08fc190438ba59a1d4c321864486430cb497082e4863f1c8c26e41a7834e0444320863f0af209cc19086a10d3e1a8c18f838b0a4e146439787230c1e49348d9925107ea1ffc19f93ca87eb0fd421a8bea87eb1a2c0dc8bf887170c7c088857909b90c7e088864104e617bc966831f09a2037c896820b069e36c218fc1110cee4b3433c85ef034e1a8419086410c7e15e43288273130248fc784860f0ffe3adc1fa872518360e2c40786ff063e2e7470e930327793a7e58f8ba1170a2d2459a8b0704520e8c1be4e1d890e049c81446ffa5c210221c5c38b10310fd65ce868d07e913664398d9c87f31234407848687eb41f41fa8a2a8643069c088863f0af209cc394872b28fe260491f84dd0bde17d41fc86a328e63adc19043f990d61bfa190cefd29fe4f2a0d3c3f90d42069c78f8321095212945cc84d90d1a200c5038c87173a21143c188f089b31a3426c4c1b860e0c0c38d44358866306a190cc2107f204443288d85022215e4190868b037206cc1fc864104e612cc3508bf9086926ee0e090aa86430fe408886510cee36144dd8111259a19e42f781a709a212a4252857904e651a43518f1f06423b3c259860f024e1ffc1c5839300b640a499b92d9051e0b7c1874d85a7da2e6c6e98b98937709cc08886db8c824b34322c34722590fe60d384a9022218fc75b8f1e834f044413980df034e15e426d8641259a082c896834f13f1082e1a682a70819069e088827301be0d1c320840d05564b346d141118222008c25384a90416069c323428d99ca4f2a105c83d0c9a023c3ff83f91939069e36d8111094e12a40a6828d004609cc105864529861a9c8088c9d00fe069c4dd872f10da123474f885a9377530c808808109ba3614a42464584161b6c08884a70952053414682731c3a3c7c25384b30c8a1cbc391868d29562e7483e94ff1375191605386449e3f1a7c351801e9c3b129c0118e1c9e131a8c734c61728e538ee2d587be9c3b1934a578d85a02220344098fce93774fb45168973170623ae599907f1639215620282fb09110bbe97082ef01092146193848c8db70444253820b051a008c13986da8dff1a94353885b0f52007a36dc72910ee1b6c26e808111d51b6ea8688130c9a3f3c8084645a7ee1932146c111094e191c08884a70046082c146864d011e501226ccb9d173234bc83e428d8d420444253864d041612a40a694ab011e09cc26c80232022069c03f8c9d004a0a3411e8b9d1c764ef2146c8790519136625982730222082c253808f095205343268023193a40440d38435948e10d438f872d07624b6221aca47086a1c84a0844358e6e0c3e19783b9090d0a161918487050a0c3a201cb2b04522c521fbc7e728da1012177c2a329a9097641185ec84770a8ca0f82e4841751e408841518b3a16ac3f7414d811e48bc75b801e8223037c1058273047609740888c070c8e50b460e949b1b6a149c2fd8efd291e3f72088c25d0476054406f82731e52347c32683f9022220d4406880f0ffe36c410a83968223037c12e823b1e5219341fc808f1a3e054410582732a2a4e9c08886a5003a0bbc3ff820f042a0534a8584d8829b0fdc29385fb029a3f721fbc73501760c8c1e9936885df21ac70e411181be097411d8f290c9a0fe42079515274e1a349f1823b01be082c0a88f290c9a05fc68f872909b221dc84581111e75097611d80df04e60974a169519069a4b6a12ecf2928520d3420282191df908ee0a880df04e60bbc11d8c070c8e192497d9513183a06141fd82df04ba541c431425d8ada51fc2a780df07ee1b6412e92e687ef15b4a3f854f0146100c322874e84770bbc0a880df04e63c7c11d8435086620d4042880d0ada215211dc27301be3c7c11d82ef081e12cc1fb94f51cd226fc0138a01137a1b143ac86e517fe288441343f784e6037c78f83f71a3e536c322c6d12a210fde13980df1e3e05442d18f0f0ab21c8c1fb87fe85df037c139883d05de4bec1558be0880750e42ac42ef84e6037c50a86451cd2012402382ef0c9a3e1420146458db609cc06f8a1502a2191468f864d2a221b44201c4030ea519163228559080e1c8c1a795108db709cc06f8a150477054406f87290ab2347c4de872b13761c744df84b30416279c1148c731382321c05280a3008e0124a4d868d011e51fc041808104e636120a8c23b292a037c13984b30db63c7c0a886ff1f0e3c3c68f864d011e27fc05180a507f652ec402875114121f046868851106a3c227c3c4b329b615b496f8f1f24a639a4a6c46ffa92a054413980df04761b6c78f84b30dfe3c3c41e8d1f29b11bfea4a815104e6037c11d86db1e3e12cc91786ff1a3e49443a68851107e536237fc23b292a054413980df0db63c7c2598645107a101c1a794d882a3054413980df04761b6c37f8f1f9d66191432546ff8dfe1ff47878d1f1e3d3c3e3fe86451e1d1bfea6d856d29b619141a3840d05561bfa0a8c6db0d1a08ec06f8273142a0544a3a8081010615b468f808f13fe012402380a3014a52ec4028a07190e36166c28f858ffa0e7a6c2d4672736361499f4a15869a3e1a0a8c6db0476037c10582730966054436187fd080a101c7e6874b030e) (ReplayFast.packedGroup 6 0x1a5ca3b9041116d523e05b80b315a251e633386c0848f091c3c89274a5ff15a437252d5a6060cfc22791db080a4a561558084a39732ac6868763239646aa90ec04300821be2290c6c514123434a2591731a7e283c6078cab04523ab43748bdd1bae22ac25f896728ea43c490e888288672b141d28dbe837f1a346e4873717022c640df84331686064419f87ff20121b5c4de812d0a4238ba219c76b21fa0aac2198bdb0e8226f436c834d142a13741c4840b03b6007287ecbeb25f506fe4018a07190e2e240df8b6515422b645308a09192632ac87e86c30fea4b549e086950d2e49e441485e30bce2efc166856725294b561738791108e111c2248b43068210945e491db076206146c884dd29d543f65078c0f141232ac5b28aa115b2298428087c527821a5434b927910520b3496a8791013222dc5df89df12d21d9ca3a856721f94b565078c0f1412324c5508ad914c2323c37b824725fe2c041d49160a43715242bf41bf97122d945508ad914c22cbc1d288031412324c65581bf0fea1b2c3668ead278249e489788290bc6220c20d92d49d5b107490d41bf96ca200c5078c0f141232ac64983a515422b64530850127823ef434a8697225e20a420d8ead0f2222dc0df904192d251d2756ca0f181e28246498c8f0dee091c0df4dc98e6e1f146e48b83163a4104a3c8ead19ae281c643948f17353ab658e880507420ea4582833f27663ab48a5548f971a21143c88d4514d22aa457085011412284467f8d0d195626e48b98c4f290a493e335924ea90b01c45ee898b177e16fca3fd22b0d7d39662598e59047551e65c18f2b184251e204dc2d3013551e64018a07190e2da45cd8a6915522b841a88a09142233fc6868cab1372512c90bd2790cce313c82392d7105141065c68b831b923cac39b8c21100628245038c8717362c74820868d0c2a269c9e1860d09da17dc2fe812d008e19d49ed50418d1a41041d49149160941066868b69141e303c934891122e6324c5348aa915c21f1490b8cfb0d2e51dc04c8221048a24a482054778d2e03aa90bcd0d22e6485aa3ac011048a139c37c544b898e1d8c372521796d229a45548ae11086512a899c591093e139a756d3030af608ea6e4cf2b0f8a485c4108ae1155229a45c18b33163a3b4411483a50eae201406f8a091a1a344c3748ead0ace2da425f88751b920ae48638beb168e10ac41f4dc9874a1da44ec89df115e03d48998dc906d54eee1d288b313b21da403592d3067228e2756c6770bfe20f40718eaca42f2e6c795873727762e0c5c68b33242e2c72a39c9630991485e1d28805141e303c50889b9140e321c5048cab1a1a3b443b1876514d22aa457085010f8a51cc3c78fbd215201c491586971316485aa39cd1128d31bd426f94678d1a269a9ddcf2b15c22aa45348b83171a2ccc58e8b69074a3b4411488050eca1d8c5048a0f140e34346558d131222303c9dd8a9b04e7292c25f83a50cce3ef489788af1156247c44182a104e5512e4028a07190e283c6078a091926344437a8c8f108e16440e780eaa1531e3c8545445825a50e6276804aa85b4cf41cc542b87522c12a14c4471a5e4932a0fc1070bfd50564019411941e501677193f7972e43043e653f582320e6a9f1c6710cde375a9d9c623175d4da608f8046a697184c290c5210c1923ce87092cd11e54cde0278b0ca5b73b744df4be1821e2f827dac1a11f6907360e692daa60f039476b52e7882a0cd41f34af7874a0ea457b52db8386051296ccb47082a2cca929cfd108154936a138846a47b19446e9522f82fe474e9709183868e4d2a870d2cd0c9140465af866716a13e1e352928c9e131e9c3f74e1d830a00723a0c34f0e8136161a3840a98371544258874d0b5249421d6c3ad108d2f8696685fe978713b42584aeb8c92191c0bf854501092b9e0c38c07225a101c32792cd037215bc34549bb889e2f8245fcbc3014921461e393068a4f006c8e943898f3e0e2228ccea10c2502b600f91b3015913762a7879d0e99136e32892cd10521aec15c89ba894f114442843f9883620a21fbc849108a0be432892cd10521aec15c8ae68717212442282f920f62aa45348b9b16b22da43338aeb24f10c7e3c888b2851b44b4966421f843e09ce19b8245117d069e2a5801e8223020c91e40df822215e411d80df0e46069c18f86790ab209cc327838b23ca0a3442e8863101e460a146c23b01be1c8c0888579063e19e42ac81a70c9e0e2c8f284d7004606240e892cd04e60a345ed82d505a20fe2146c72505190e2e11d80df022215e4391838a863b4c0c172420b803e061432740df8222037c33b81a70af22604a2284dc81bf069c088820b01be15e44c084a70c9e06b48f28023197a0622105c111034e09cc60d92cd07ee190c896820b0ffa0c721fbcc1b0476069c08892cd0ca2193c0c383f709b612a436890e089b751ec6c2438ba47e3bf218ec2ab071508ee70e84d90a3204442bc84dd0a4e2604a3485191b6a04442bc81a71c3a19f426e8527130250f428c8db5022215e426d81a71c3a193c5f593f5249a2604139843328f606141fb87330d0e16b400f831d04750fde28c8db5022215e426d81a71c3a193c0c28beb086613749fa898104e61cb41fb8836886b2e445908b871c4a2cda1fbc7db086a0fda70ec5191837069c89b4bf98b7a)) (q (ReplayFast.packedGroup 6 0x284467f8c4f2396303c64389b924d23514a4282b914732f8404244338f8a1cdc6e481bf287242a406f8a390866200aa75d227164d10ce3e28501141e281c4888c87086621143c183f127aa283c60782470d8a48745048d0d1a7e53aa1f8d43907e2251251cc50110064c0c3628a09141e281c5088d0d181e321c4dc8d3f243a091c6a28849088e44eca7a8aed169a45ac19f83b10016267c5239031043a07940428c3321aa28e2a7aca11137241eca75ca091a1a45cc8e58a07190e351450889b919fe313ca4254d59f7a2f7aa34c651259a20a4155840f198d42a639b8dc9037e50e4346861521521dbc96690e10f7217ea854c7371b9206fca1c90a91636200c5038c87141e24445048cab0c2a1a5c34a8b9301be51a45a2819119ea4ecc54785f71606021432883a9057220943b18ec105d60874005546981be1a3430a94390a424b843ed87dd0f3a1e7c73a8d8f0c1950e63b685490b8e135433a857ea15337240df868d21521dbc96690e10f7236043628e590bfd42a606f87371b9206fc85488031646185434b869515822a245248a09141e281c65591cb181e321c9348bbf0132254ca1c8b1119ea2f7454782b9010950e664383d90a421e0c2268846a15334bc40180df0d8a1cdc6e481bf141e303ca6a90a9108651a2854c6c5141e303c90e8a091a1a34fc4888cab108e50e40c893d508662c9c8b98fbd0d2e42a2a1cc8470f061a349ec92cd222650e2a33c0b701661b02a1cc6150bfa519c0839438a9ab4b842908783108e111c9d4c3471f411486970868d29aa0fc497d832d0556444c9d443f1a5c24b34290823f065a0fc29ecc6491862507c2ff94b127b153568cf8341128a148696682ab29aa1d420dfc737037e14845c08c2117262d9c5328aa515ba14043e2880329ee28245038a1119fe32ac64389b9189e49e4422884904ea1d8c3b282f9290914866108520a4c74b7c93154db83222d0a8efc01b23bd16162c286f4a9ab190c20554c38d761adc91588b3130e16fc26385630dc9523e7e2883c8a4306fc39b85010f8a14845308ad915422d945c493c1100628245038a1119fe313c6558c87137249e441488451a8a1adc16687910ac65212290c1bf0e6e14043e2852114922a245608b151646200c5048a0f140e284467f8c4f1956472c6078c87137249e49348d450eca5212290c1bf0a42502e72a907a8a4306fc39b85010f8a148454c8b6f14b2200c5048a0f140e284467f8d0d2396303c64389b9189e45cc1238d4529094a566a290a710913e4667a90a68a43200c29083a9074a1b140df8dc91412283c5038a1119fe34346558c0f190e26e469f921d108a21243c184471f220204041855727361b6436b921716722c2c500811f19853e460df8a07190e21143c18d450a420e946e487371f22281c6438849252a523c59c53bb930e16fa94aca07190e283c60786c5243a28246868d3f142226e46558cff2396485a290c6c5037e372439b85010f8a20146888a09141e281c50887830f1e1e446868c0f190e26e472c921d0a423e442ab876d0a92171c2bf86510d761adc9158bd09f23281c6438849088e1b145048d0d1cb2140494a869f0d46409c7c88b3927aa39ac97082b10eae331a7c8c6a30d3e409c193844726060ec419f94952192330c24480590c0a1f9429845218e6e14040df8805140e321c42484471a221e0c6e48f910102020c2ab854927361ff436c86d70c9e14845008ae701ae502c9ea45218d8a20145038a091a1a34fc5078c0f243a34443c78c87142226e46558cff0a413e4639b8501037e1b144028a071412343469f8a0f181e487468887910f1e321c4248447142226e44888d131b921f1494a948f16724f549098e6b18e61d5c2b384bf047e4eec97d81c11f21523e223930307620cfc52390c91986074c7bf8a6b0c914a565038c870d8a283c607921d1412343469f8a11137232ac67f91cb0a43148490b513ba33e0d047d0c407080a05fc94a41bf984206fa51cc2b90ed106fe0df868d0e6e14043e28a3915ba2a945328b1b16ce2e4c4018a09141e281c5088c931956244464389b929ee49e434a869710521d8c3b28fa128f20bac1d4914916050bae89d884705d60bd413b547984421b8c2f68edf033e37aa7d0caa515ba22cca478ec0947306fc39b85010f8a28e45248a8915822c5459186950d2e200c3338a09141e281c5088cab2396303c64389b924f249a43b28bbf116652e45ee89871f4128e640181bf0d1a1cdc3e28a3907525354a3c9149161551e65078c0f048e28444dc8a091a1a45cca6180b7016651e2a6ac68d22922bf2a61ca0923961b145078c0f243a343469f8a111372281c6438cab0a0252e634a86970cce22cc8ce8829291f261c0cd90418b7e1b0251cca0f181e091c362921d1412343469f8a111a0a24446898c930a021f14a478aed16de1a5434b9041177e22cc45b806b00de285c11382c7113a25a4374827f04ee51d425f8053048645449dd8a391672039c19f83b10bce0e6c35881190281523e50889b9291e282468691732396283c60782470d8a487469f8a11137232ac28086950d2e2efc4598bdd130e19b42df8829295f066c360549587620cfc27884ed267a1eeca514a378dae28daa3bc60b0c1a13c4276812d296e0fd2820ca0f181e091c362921d1412343469f8c930d2a) (q (ReplayFast.packedGroup 6 0x2b9e0758b8900ea1cb434683891006282465593c11052103c52392fb1b0a0acc15889bd15ce061c34585490c9d36166c287410d1626f4642c5491d65291e04182ab1052103c1908741046626f2075c68d071201d4075950b0556291c5c98803141232ac6428651180e192432389bf0fbf06142a787de990b020c414840f06421d0411989be948f1a34a8582ab148e1a34a8581bf05560ae41c48c85084e1d02642c9e7007625544d08a010d2a1a5c4018a09141e281c65591cb181e321c1f5cfbd292503ae03a872d100628246868c93195603ac5ab8b67172653dc26288290bc617b420780e321ee08741b18ecb166103ae03a872d0d1a200c5048d0d192632ac1f58c8501d64bea945c667140503ae4018a0f181e1b1490e8a091a1a34fc5038c871956324c346838925160acc1588ae70d16152432781872552279c50189f513422804a5d86950d2e1a749348e35044603aa573c1b702fe193c2a78ea115ce4a1e023861295cf0d3c573928700354a2e3468d850d1615243a8879d0f3e193c0c280ac9b0b05fc0dc8d84990b01d4396868d100628246868c9319560fac1c48c8525f50e2636b855109ba0e241054c8580ea0cbc36280750e5a1a344018a091a1a324c65583eb140e321c1e28f03084a4a2c15992930a9232144fa80450092500434e5293884a0d049538084a5170d0485484050a92111c3a892538f06211a854c341252602121f5c111065606fc61883eb16ae2d9c5c994f7166213142f188290bda0d8c87b43eb8556020c36283eaa0bf444ca6987832515291e36c8233069a4e8a3efc6d9071200721f5d2e107d63c0a21ac0510ac614521f5c2e50e820874119869d13e906fe216832b055608e41724075837e01d482f81bf173206fc21a8b4b174a01d43f087df0eae2c845c38b9115d229c439b85010f8a1dbc6c8876d031e0fac0c890a903ca494c5238b6ca4a71b1493c8667086608fc50c8a2317ba321c4dc89890d7a35142df50a9887237d21f5c18f16962c841f58a4703210fae3468b4b174a1b145748ab114e214045b686950d2e10cc11f90a707d510d60df8b9900ea42a46c843f18682467c9294075984206fc5cc81bf00ea507439b81bf00ea2c845c38b37286a4e04a1c85d9174a037c5c886c515d229c428092e107e228b45158973195610d48b98fbd239e01c44b184c909322484199844f1f4151961a394651c264d643ce879f0a4e51de0c2912d21c14d6671989ff0dae4d62a32c46308c2149c2a7879d28ca1d429c0c68d0c2a4d2c097938128ed50d60df807501be1cdc0c88b4b286a536c5e189ff2a27061c1a78ae719ba103435182b1003538ce36c834d1c6553d691586bca9b73acc50a854925c1384e1a78ae680eb06fc06f873729b601d24c5c07117ba262c5df85bf1c25536ea1c93030c2a2f0c4a285fd259a041c19693cf13fd3f6680483f480eb06fc5d280df170e2e44590873716da536c5a594f51fb208fc36284330cce2ba45588a710a021f145e186a30d3e149c3cf94b713fe03049258a2d145628c47248cab137233d403888ab1316544c3c78c8f00e9492e424844707621eea7ecc5010f8a3f6499e95150f1e35149258a2caa2b08fc36284330cce2ba45389515145628c465589b919ea01c44c59512aa2b1b14219866715d22ac4538884510921e447c88a1f144625cc4dc94c2aa2716fc35b54f5837e2e445c38b21174a2db439b86c5047e536c5a5843315d22ac453885010d1a1a5434b947507d602042a4864f23ca4d2aa3ac69515d22ac4538844710863e4450f924b9c920cfc1d8927504860e5a1f5c6c507d61e44925824687d72efc45b896907d508fe8b98765047d0fae48c8bdd031e33d420c868b143e28643248e49127e059ca3a829f07d5536e1a08425286a44ec5e484050a9237240c282b10dae137400f5435a4c6153c3ce8eb3286a1d4408892a919b93f663ce85c509e23f62931c46308c2149a6e4ceb3030e27fa290d13b18d22ba45588a710f061e445df8bdd031e02143459113180e27fa219c763289608fe5dd9278837f1cdc6e481bf08662c6411f87570ed61dbc6c88b89148e2cbc1d28805141232ac47c90a9168508fe21987371b9206fca1c823f0cee523c93194da847f037c2198b19037e372439b94f5165e06441d28b43100a281c64383f108662c64a7a8b2f074a20145038c871b9206fc0c88b4301be1cdca1c868d0a421e0c4238447047e542e96692faa9eb10cc6e481bf1712037c5c08aa115b2298439b9439100628245038a1119fe32ac64389b929ea313c6a28849088e44ec5a190470ca219ac2ff8f9100164f6c15c823ca9eb50e4981868d0c2a25142fe92cd020e0cb45e183f5279f0aa49444bc38dae15445e14433837e335c39b8dc9037e10cc3b78d91148e06449e790a916894f3e39b8a4703221d5c36290a9164e3b4458850a982fe10a48c14a47a59a2f8408793ce886742a439b8dc9037e50e406f84331636291c0c88b31168a0e944028a07190e0fc2523cb9314ca2a9456e80df1af64ecc6558b03075220146888a07142233fc3c18c871372313c424844722762d14823833f07624c0c3288a47206240a49ec44338f8a1cdc6e481bf287242a406f8433164653d40c88b112a0f4b8422793a887e321143c183f0a9eb2b045448a490a02200c5048a0f140e) (ReplayFast.packedGroup 6 0x273c515926491cf13146868c9317ad17e62f685e301ea37aa10dc0eb16da2e9403a872d16ba2e1c5c8821b0eae02ba10dc34100ea1cb40758b5d170e2db42628ba517221b142198667015e1d9410d8a2d145625cc7158cab186a17b4414821d29cd06fe3b781be863f1a5434b8cf51f22375c18f88468b1b0aac3a0929313fd148626286c51d5a088c6eb90f11b6e23dc19c887b09c2239c2c6853e84371a341c486950d2e14842a48dc90c9d03ae0758b8301d62e6c10d80eb00ea200c7958a091a1a396439685f9141232ac5a38d5313d71d944f54d53940e321c5078c0f141232ac5708aa914d22e345a391cb24d21a5434b8cf517bd1f7e1218dca8bf3281c6438a0f181e2824655868d15c22aa45348b8d239649a42fc92cd21c2301c3238aeb02fe06144fc80850a820074192824f1aa62ccc71a87de9aa708d42ff810d00b6372a2fcc5f90572281c6438a0f181e28246558ae1155229a45c68b33239649a43efc6950d2e53522fcc42d04bb08e4a67421b81d6086c5c142319b021f7a10dc0eb00ea1cb4118880317363cac5048b6904363cac5048d0d16d2512c5038c87141e303c6558c9306a23f7434a869719ea49e46a98ae115522e343b29492846303ac79580750e5a200c5cd8a0916d208c410dc667043508c65048d0d16d2512c6558c9307b20d4433392791aa62b845ac8829098a17e412e421b9a1a324c655882916b22da45998c35098a0d8c2f640eb8d1a01d4396821b0eae1dbc6c880eb1fce2e245b28803141232ac93c40eb843636443b7875701d61a3403a872d04ca08c47f3d2cd21c2191c555c1a9051315642ff4231831e200c5048d0d195608c43ef882511f25382118c803141234348128a07190e283c6078cab15563f744138825082e1a5434b86670cd62d9c54c8ad12925086e075868d0436458c1188289259a3f9c870428981d608c45a18b89100628246558289165e46669e08ea6851308c4075821b22c61a3414486491fcf191c2a4808502f205f418e89bc851301d44018a0919562e249e083c51052103c7f3834505113f9e8b189bd046a0e1c0db8fe68463086c06f80eb0d1a01d439682650f8a25541188a75156a2e4c5af8b6f169a1b1434e88031412281c68687df05962aac1a88335044610d447b90f10ad227643b44aab96de2d7c5c986c50d3a200c5048d0d0fbe0b2c5078c0f1282324c2628b4d15da2ad453a87c50c561a5434b8d4b20b62aac8734d4b8ff2174456b81f903f649d4421879107de0f9c45681952331255696690e10c8e15243dc85fe8463200c075821b22c61a345048a0f140e32ac6078c870462352c32894e112aa281c6438a0f181e2824655928b063a06f434a8cf50cce19ac5b38a9915a2296459592691166418671a8dd69a9720a441282cd270108c610d80eb0d1a01d4830823112ab1924323817d1a9508c639683511fba458c34686950d2e08c4945831d0c92191c0ed81d10a924c0c6954231941232ac8b18cf51052209420782cd0ec6255411a834304610c7636c84dd063a007297dcaab115d3f765048cab167a2cfca708b45015e3f74414506180ea03ac10d8a091956458c346865120c220a41a2840f05134bec2a48085036e0a24a2952fb868a193c06b948685130a241c0415d843a05728b1c0250dae4cd2830c0eb141232ac328882900ea1cb41a888251fba10643b182cd081e1a5434b8955046a0d0ca298fe7868608d49d04955940e321c5078c0f137e00ec4d0895529253f763b18a0919262cf459f8a51159213142f685f9833e4b5a18ec79f296d086e06f80eb0d1a01d43e282b90436298456c8b8916861a544018a09140e32ac6438cf5063a17e45978ea711f219ac74045f996862a8456c8a6101060ae42fc86510cd64f647c892528bf308e48b1431d96862e249e0831d1d4e2cba10dc07f01be03ac34680750e5a3f9c7ee8b93169a1b144018a09141e281c4a08c0f190e386c8308b39066a086c500812d069618343098ea109fe1e742fc85f101c22d340b3864323ca1d446f6829b07de111c758421b8db20aa488984dd0f061e7c4239027088e4db410d506184724024500810728a1386e36b85510962386c6f64fdd8d1a03ac7f380df00ea4bec32493a30fb6035c2ff47db8c9230c4195807f0106037c0c490612962076c0e892930fb6123c1e88fdd0bfd4e8e323854f0c9230c4195807f01064f643cf87490bfe52a4a4652fb81d60ae403a865125f6200c5048a0f140e32ac6078c87270320a441287630d2a1a5c1f58ea708322cc45628a4d151a524a1f5ca51164e2a4456483eb16894bee4018a09195608e432891639c52533a7f3c07f01d61a3403a872d0222192432391e50a310c760888c3100ea0cac041823922c619240c18fe7054a0c728b1cae725161b64154834322c52b9e11c8e2925262b9a954d0f113b141860509060a5373abc00d529384660aa4172443594ea2ad45c98b5f16de2ce436284c50d3a200c76f82231412283c2e885cf110643c4649899b1aea277444e85ed0ed203cc21a4ecb80a214526c2c6d70aa228a2573c0450092372a075c68d00ea1cb407587570ede542c4018a091a1a32ac52387df1711291e3ab88250ca24bea3efcb9316be4a6c5b740eb8d1a01d41c480eb17122b9ca858803141232ac5238651180e192432387df1379))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x35dc4da8a1f145a27ac6a2884919ea3e443359046837f01d43968b5f16ae072407587c5037e2ca44018a09140e32ac8e58c871c6a3ef452a8acd152a351442287911006348ca42421ba5c23e820dfc72d068206fc966821b0eda15247598d1f200a27d210dd2cd227642a4042840117c20fc411d41c981d601d4396862b039229c45588ae917222e1c5ae8ba516da1b14262826904362cdc1188a2b108a21243c184351696112c2198667015e3a9c3b28a1f0fbe38ac07a85ec886b111c5b68ba516ba02bc3ab951326b108c626286c51a1a32ac61a944b1c6a3ab41118dd7115636dc878853f131e0ce444184e10945086e5d28b6d0e5a2d7410d8a2b1092111c925833f1bee36a4992812f04a201240578de10dae1d5c26e421b96da1b143968b5d098a34346498cab186a087433388290bda103c0719390839303ac03a872d04ca1f1410d899f039208c45c48b43165e200c5048cab233108c64cf86c50a4229d455a8b5f16de08c45a68b390d3a0b2c19a8803044610d45048569131e4aa43b445218d8a277c134852115322b4452c8b3f1656200c19a84151412281c6558d131282472c6438ea713d621248b590a7123206840cb836d1287088c8ee45218d8a09a4262869d100600bc5048a0f140e34346498cab239635d46078c871b9a41bc90e88490eca250c2908b2693bf295454a8acd167a2d4459488031412281c65591cb190e27ac7569294933f2b745328b5717022d9c5c98b31100628245078a071a1a324c6558d75190e38d4756884510920be44cf8dd713c61e4c4e5c5930b124a5a4cfd11b0fea418a0e4c1c91712200c5048a071956321c42288490f06111c7199513137a1b5c2a88a290e9a1d541588f1f148d072639682650f8a1b140e48a75156a2bb45af8b6f04622ce4262869d0456088c21a85690ed227644ef90f125f50726362872d0f8a200c5048a0f140e284467f8d0d181e321c4dc8d3f24d248746a2907b03923c0c64391cb1956324c68686c5098a1a746e682cb1286485a0e4c1c916a1250e75682231bae43c447b852586ba17a2157d2e12751086e07580750e5a1f1410d82af156a2bb45c98b8916be2dbc1188b4d0d8a09a434e88030596281c5088c87137221248b5899f21de1da2157c21b01d601d43968525055e2b745528a6516ae2d9c5a288031412281c5088cab190e26e44f5884510920be422594f7215620a2292c3510e5a298456c8aa116aa2d944018a09140e284467f8cab190e26e48779216855f086c1a880eb0d8a0abc13488031412283c5038a1119fe343465591cb181e321c4dc8d3f243a212483d8525167e22ee4f58f908a4b472c65592168a43429c3388cb6855f1b141a880eb00ea1cb45a88acd152a29544018a09140e284467f84331956321c4dc9216843701d4396821b16be2dbc4018a111372281c6438b8904622e4c362869d05962bb455a8a7501d61f1413488450f2243bc3b489d913be22cc457922b2015086e03a81bf01d60abc10d8803140e321c42288490f06111c719913b01024e6c36b9513137d0abe1a88a6115b22a845b288031412281c5088cff1956321c4dc8849088e44ec2ab9216843703ac03a821b100628444dc907b1e061b141a8869d100600bc5048a0f140e284467f8cab2396303c64389b9243a485a10dc07501d61cb44018b51159a2a5436287c51412283c5038a111a1a303c64389b924d235140e4d011298503ae0758b9901d62e9434680750392086c59b852116960cd445d92cd21c230c432381670a92153c042817902fa149c4ff879f064a0abc292831d088e1d5c79848bb96962cdc5c38b910d8a01d43968b5d15d22ac453882b900fe1dbc19580df0d2a1a5c4a18a1f12e6392488d8e1b117619b43ef48bb943e24bc51186970d2a0ae419a841517222ba45588a710d1a1f7c8e690db1f6e03bc0f5805b07420db445d821d02ce0a3c3278cdd04aa09446f08ea126f227fa4a1c695166e2d2c19a8ae9156229c4346945f0ca219ac3248f91063e059c6928a2a8a431a34a85876f28c9086e0e4868d00ea1cb410d92cd1862191ca4d85491471086e07580750d1a072410d8b4b174a2e1c5c886c50e5a2d7415c807f0ede0cac11c80df26e2016c2908a1f12e6392488d8e1b13961e0c4a149cba8ea51524a1c083222639e44ff47df9bae429c459879128a914869278cf50d2e1a545748ab114e20c7c6eb8a2d116639243c887df24e9086e0df950a839303ac5d28b8717221b1403a872d16ba2db4262821b15ae2cdc0e48e350eca54020e4ca7115622ba45a583350d8a072450f89731c56248488d8c350ba2173c1118883115619c407a8e2083932d2c19a8415098a1b14414866f03921ba44e089cb11ee24d42ee836c83932ba47568a711bae245c46e8335082a13143628ab10c561484111899321e224844a191dd0392448c0ba4ad781d6086c5a58b6d174a01d43968b5d170e2e445748ab114e209943158351098a1b142198667015e1d945ea831f143e28644b98e2b1c9224fc56b4bd5898a1b145168a2b12e638ac724894115af30d42f18ad70b9e07e40fd9275108616545ea81c91a95086e0758b6d174a01d43968b5d170e2e445748ab114e2086c59b8bd7898a1b1434a86970866199c0578d530eca287c4b98e2b17ad354e3628e351d5a375c459879111ce) (ReplayFast.packedGroup 6 0x2b5e03a826706422d3c5c58b950d8a2e9c39b81911472200c5048d0d1cb217fc0878b9d28724c0c3f2cd910fc9291e3119214947301d40c88ba917162e543628ba70ca219e4966832d086e200c5048a0f1a1a32ac6078e59104a2e743ab8e1b14724f3c4fe4a3987622a2a133c07506422d3c5d48b8b172a1b145d38b710cce200c5048c9319563a9c414826716752806042899f84724f1a133c40f0fbe1cb41e282668fbf2dc45d38803141232ac67a8b8b172a1b14686944b14f22bc420b8dd712ca20945078c0f1926281c55c8737164a1404a3c93b7097e1dfc122c245191e332c2c984e68eff43c49bd887a8713137c665432180ea0c845ce8c070efe30c497089fd0eda3212190c0750fbe2dc49668675173a109c3b782ab07121d04190899f13fa08cca36840a8fbf194403a8ba9174e3bbc32880750fbe0f645d48b8b172a1b145d388031412283c6868c0f1cb22e74139844f230628540d681871c3652ea139cb8b174e200c5048cab0d8a3434a258a0f181e24445038b3b157229e45788e3511ce2d843968b25276a08a413949df972a1b1433c92cd100628245078d0d181e39645ce823b1b220aac4cf840a8fbf109403a87df00ea277c5ce426796c2099c34e49df884a113c96a9183142a15f40c3838913f91f9e15382370fcd267e3218187296627f23f2c6470a92192461880df27b21f743a485ff283e1ee494489fc8fbf2e743bfcc07186227f4159834d142a102c0ed817f1b220c72319cd77174d16de18e933f13fa0ac43a0458d869a102a2c4c1e322210c1618284068a7f0a8c20245218cee34ec92d883519ee3c8c0d593850bfd142e3bb843d107d14266868d1321f2263a26dcecd01e6318c50444a3913e3b2a21ac35d0bbd01d661080748803111c1fbc3b906570fac3dd944081d72fac33d80ea855f223c4b69132826f1ba42b3876881d73f1412e4075826e2e6409b8b83026e2e6c09b8b8d00ea1cb40758137055e3cac5ac8269100628245078a071a1a32ac8e58c0f190e34fc90e8849168e2b8445d42af826e03ac03a872d17062e345cd8f2b1a5e21144248d450f061e442238ae1155229a45ac88031412283c5088cff1956303c4dc82310de622cc0de922b0d7e0d1c1dc87bb0b5e36a41f5824304aa01246658de1034e3c7c60042318eca38441648826839307ac8534137826e08c45a580750e5a2d740758ba517222e1c362826915d22ac453881c90bb218ac15783f7145a28ac4b98e49195625041958e59223627ac67a88af111a247c2008b370bfe507c08794ab1c3615240428d9113fe0aa436c834320bd10064718335279a4b9c49080d102ea175c0498011053d0fde3968b5d17221b141348ae9156229c4424844707721eec19589b3139e433c45d8a1f12e60fac4ff86d70aa2401c3268fcf1cb2386a1f5c3490efd0cae6868cab223622ea157c651259a19d433c876f0656037c1578a2d145639246558e1b28be08e473c8ae6855f1dbc42288490f06111c88983b90f7627fc36b85511bd908c60e4813717222e1c36282af145a39244b98e5904760faca8989ff094608c21f5c075039204dc5d282af145632ac5c88b870d8a28b472489731cb208ec1f583f70f3a1e7c29381e326fd0fde0e48137055e2e445c386c5145a39244b98e59047610d44ff818719ba498a1f5c651259a20a43b7832b081e1632157c137039203ac42288490f06111ca8982319c664d644ff876f1b221544966913e826f072407580750e5a04dc5308ad915422e045aa8b89100628245038a1119fe32ac6898c871372313c42288491a8a433c1fb8783088e08c45a190a7082e209c3ab82cb01be0ee45a18f5709b62c0459783a7187508c609b8b8901d601d43968b550392200c5038c871092111c4228783141232ac5508ad914c228444dc83f71c66544c20089bc826f34bc09b41bf8232090c3784137846203ac422884905f2111c3c181bf039201d44018a09141e28446558d75181e26e483d832f055e0fac5528a6517262d147dc8cf513d60ee48678ec1233a16242c98d1b2316142c0f2813b026e12cc24384db081e18cc59843eb942226e483d8a0f181e28246898d0d1092111c42287830d8a34fc90e8d451cb2136c1f58b39169a0cd41dc8f5716160e9c6ef92d3214e130c2db92110dc90fae6a286c5141e303c90e8a091a1a34fc50889b920f634146558cff108a212417c844704ca472c45d8b271c6a1bcc1f5890124561afc1dc8f5715f20e9c28444dba6e617fc08794ab1b2215249ec9303205234aa157d07b1956211442482f9259a1dbc06f82af154a299426d8b92855f4b343b788450f06444c33c8d0d10920be422386c51a7e487470d82af14020ee43dd42afa0f632ac26d42319a5e0724075823117261b144018a09141e34346078e5904760aba251c64b0fae061418e44358db20acc615834d1d321d3c2a7807f0eae542c61986a3043a349c9f742af908a21243c184471c66544c500423b8aa2386c0bf86790c9908c60e480eb00ea1cb442288490f06111c4018a09195608ec11882ae88031b5c2a88c3123e23c7a157c849088e21143c18cab04760cbc157876d0a924acc2bf875107f61f949f8423ba59a1dbca3442318476156489f8d90837f03ac03a872d16be06fc11843f19d5e5032118c72d167a2d5c5668a9514aa)) (q (ReplayFast.packedGroup 6 0x14c466e85ca9a4b037c41e86c50cf62fac1948803141e303c93a86f50486137c1478531140a454c2e5859f0ea12f4630e87910f1e1e0c1e8805717a220f45e781f31c6d2f465568ae50a02194433b8beb16d61dcc889880301be28245088c9313722f445e18121004d2f460b0816301c607942f686bb0d82131c34b8bd09a37188c2fb4c63945a28bc4b98e491dc6318a667c6c51c2132de40187851412283c6868ee3181e318e3e685af00ef1b143c28e5900ed277e5e7883c8f833df460146b98b4a1f02081c1bf00ea1ccc35c89df0fc62e641e28ae7078a08d408193dc93bf1ae403a81bf0e660f2c5cc46b9837e01d439989df1e5610ec07586b893bf06fc03a873313be1cc2600c21d15cd277e21d83cb0fc620f43ab83c515ce087411a89df0d861b1440192db14122f0c686908c95cf10ec1bf83870686040a4efc43b0fc620f43ab8e5a820710ec41e8771179e1dcc4ef81032956154453149df82fe3f4485447e3878a10ec33b8beb0cfa08e4a2e43cb887603ac19f83ca8d7320f43ab8e5b299d0f2e41e83cb02122f3a229c5cb0a610f9619f90d9159e432434f86a31a4d099e5e189fd030e544c66e845308a24cfa0dfc07527f2200c0df807517162e8c5d48b950d8a1ccc398826716761d6453c8af10a02282468686b919e608ac1f245b79452542a1f2ccab104e0d643f1426797462e2c5d48759172a1b1453c8af127f214041e293af10064e2c504821d1a1a32ac6a886b9169e33d42508ef5104e19ac20788ab06fe25849898493099108c696092cc837f06fc03a93f90e621ccc4018b8517021e145038c87108a211c3468447077228e45c193c31785081e04c8ef7040d06fe03a887927f21cc439983e5100608c413381bf140e321c2db8e65172516de375875916620ee42db41bf8a02318c36287850dd62c2c59c86950d2e0e9c7668c5b1412283c5038a11181e321c6828d331a1a2bb455a8265108e0bd40df88b7114225a402a84e72266050c24a898f0fcb0d7437443e580ea1ccc39893f910f208c4133861d07ca1f9486c81270d3e1a8c75790268fcb0f4437587591662200c2dbca09140e277c6558c870d3e1a8c41388491cea103c22394be84cf140459a85b715ce2c1c1338ecc8b6f187402b90d9024e39040eb869f0c1e3abc00d84ed003a012a133cb8f0d8a2e845568a6d15ca28245038d0d1956472c6438e591c6a3ef4422907d1092351485387831786111c3f28b4884630f1413382310b6e3004642ce8b1725300630a875910063bd45048651195617ec2fb8827021e1354268840f010a515ca6045b784623a2c2db4bd58c3a4dc45ea84d128ad08c62808ae514da2ab45d08b8f0d8a300458388031412283c5038a1119fe32ac8e58c0f190e26e4627823124d235144c54c019a5e200c5c786c5155a29b457283511412284467f8d0d1956472c4dc8e59242e4dc45b542678a02099c5738c631a5e3002631cb930eb21a5434b88031dea282450786af0cd619b46558ee30faa1f3441382ed058a3b02600c3c50f0a200c5078c0f1806090c19f8c69072d2b9e5728a6d155a2e845c78b070d8a1a5434b88031412283c5038a111956472c6078c87137208c493488b3130e375c2df866d1cc1099e346861d00ae099c5ea85b71a5e1b1430e868d0a022b9c4018a09141e34346078e591a6645fc7114ae7971e200c5078ae7181e49a25ead371148e4df49dc4ae7971e1b145d08aad14da2b940988a091422343465591cb137239649b8823b046252e256bc60b09da0ee451cc7bb07d654424efcb93171e28245038cab190e209447c88451d4a21243288b450f0630c422387e4837f111c0df424f849e4d724aac847131e0bd410091e68fcb38cca8995108b6f2e3c5c08b9316ce53dc77a4273835e06c41c042679f02515a11dcb6b0dd62dba03acc2104ce1a3403a8b8b172a1b145d38a7915e22ea4139872d16c2200c5048a0f19fe34346498cab1a2625046078e590fca2dc411d8b4f189e16dc59d83351d4e38d44c786510de6237448b8b3b0c561a7c351933f05ce25541d083a708ae3d5c5864955866a105461d8369044646fc06491dd293a4b9a2dbcb8b0d8a2b9c5ce85ff021e36442db423b974e2e2c5ca86c517522d844018a09192632ac3f28b7117161b145d38803141e303c34f86a3267e11445ce823b0f3e544c71989fc8fcb199c262869d105217b410e840f01c60d8c9c88b3a8fbf032407c45b78bfe507c351810f0fc909ce03a8ba917162e543628ba70e6e09cc5a785b714721f6c40145b7969e2e9c5b8866710061f7c66742738e6e01d45928ba904ce2e2c5ca86c5174e09cc4aa8b3b173a0e947689439100a1d5c9708a0f01be303c11d869f0d4616da4aacb8b172a1b141a084251006277c3edca091a1a39644a2427387b2099c03a8b8b172a1b145d38b710cce200c5048d0d1cb22e743ed8b3b074a09ca3edc803141e303c1a084251f9a1f6c0bf81871b221f9670d831d13f91f6e2129182864321d441f849103e633da133cc2100ea2e2c5ca86c5174e2ea41908b4f04ce2b5c4018a091a1a32ac72c87e5167623e47538757173a19444aa8de30fb51f9603a8b8b172a1b145d38ad7100628246868e59141e303c133832115ce17fc0878b9d0fca10dc4aa4ae7878a1b1433c92cd086e53045ce8e1b2625) (ReplayFast.packedGroup 6 0x19242a7817902fa149c4ff82e703ee2f02452c335138641a447b89ef13261f343578dce855f06fc06f82af0a5719dc2ff894f27921524a55451d9866294c37242af8a3a01dc14280df00ea040c0df87310e6619ec5f5867d022e22241949293178627fc1a5812d269619040704285914a2e3408188a5166201dc58183a7100a281c6438a091a2601d439987310a0206fc157852b137e2d9c14288450d1a192430a89da850b06fc4528075055e1ccc3988501020601dc2958b3116060e9c4028a091a26281c64389bf16ce2f3c3c186150bf6420c0da81af0c9245a4326868d0d461d0c4248e75088e0a123edc3a70fb620124dfcbcf074e2e3c5328aa515ba03cc48e89bf168a29bc4afc17f2305229603a87330e6214040818077055e1d5c132895f16662e5c66785d9100628245078a111a5634346078d0500da2c148d58d33074e07ac0778495028e132402a88a512c5333e40186c504ca34ac667866916d1276e84185fa92bf01d439981bf02060abc3ab8265179e063c4ed895f100634ae3c28a09141e34347718c0f1a7e30cc8d58e7d0f9e1794601822304560ba445791e292bf01d4398873304ca06fc0818077055e1d5c5e7818f13b61b14280852b160e3b345048d0d1cb246ac4a28757160e38441158ecd1412344c1d38aad14da2b945e7818f10422dac4af84c714a60f6445790bf129a10824edc6c5166a45945628a4d100638445048a0f1a1a3b8c60787cf21d6300c1618e431d6914ae13286510cee2fac3b98f2b199e2cc45818ecd141228446498d131a0a14aa157c077020601d439880df055e3cac6958b8d0a022ccc5cb89db0bfe420c32488030d1a281c6438ea493b7200c5078c0f180648747718a091a1a34fc5038c871a26324c5828b69074e276c079891d284e39f4752924d223a1abc34b82f529164582695c075055e3cac03b8103037e1cc428086510cee2e34667cccf1665276e4018a09141e281c6868d13181e321c69f921d1a66276c5824ccf972e200c5048d0d1a7e344c5078a07181e321c90e8d33160a2da44edc3a701e6371448e91511d4a259c89942af80ea1ccc13287310a0206fc03b82af02062cc458183a7100a28246498d13142234142958a07190e2e3c5328aa515ba037c4a28b6701e624744df894f168926fe1d383351f72397c6ef911d2102393c16491308a572c0c1d38a65154a2b74328867717d62d9c15c80f31b8a24742f6915121e2131c44f8dd700aa07ac0a342af855e147606f81bf00ea1cc45e193c90a92486c74b851d0a561ff4a56495f95ca29b45568b35160e2dac5a48ecd074e03cc19a8a091772142445a8c930b9e1744111822b0826220c52988ab0cca17b24aac2ab17b6276a296d1530b96167c3a642af837e2fac33d86770ca21b1406f8077020601d43988733178622241948d2b0a5a200c5048a071a26321c4df878513b621144018a0f181e300c1218ee30f0a39f469986c5243a28245038c870a0209941578955043a35724aac803141e303c69985911dc61e1473e8c030d8a48745048d0d1a7e281c6438c930a02333c6ee875b092a139c4b3896d12be13245f8887f0492211c0e7888e855f164459386971cbe0abc4aa49db86524a4c1558f030e820b944ed89e7043a0e9c6e287f91c9d26fe4018a0919262cd45b58bf1137d34ae0df867b111201d43998beb06524a4c39880df178619dc08180770cfa045c695869f0c8218fc35185cb24a21ff46d880e100361824a6b828b0a6134ae0df867b111201d43998beb06524a4c39880df178619f433b86510d8a01dc08183f5018226fc3a088031a56148c1458611287a535c095854f236532de59383a715f11d061558740937f2b945568b35160e2dac1d38ecd01e6371450487f91926344c28485ed043a294c1728ddf05562d2203bc077137e2e625e8cbeb105e0ca424449c3a0d242d24dfc0750e661cc40df83d100ae18745e880750e62187403b8733037e0f4402b810301be270c5e1861d07a2015c33b867b17d62224194929313fe04840b081631f3a07c466e929a80ef01d43998731037e01dc5c6861d07a2015c4df8bd18ee22f3c33e81f302ca058c08581a919ba354a4dfc3d100ae037c5e189bf138720f42158889087e152432694ab23ca05824dfc3d10cf62fac4448329252626fc090816102c6035c0f88cdd1d5e39d203bc0750e660f44398805717a201dc3ab89c280ef32dc5e880750e661cc40df80570c3a01dc41e842b1006283c5038c0f190e34cc75284df0d1a500a03bc7850d8a0994328867b17d60ae44018a09141e28446868ee3181e26e473e921d180601dc2d785cb0fa61adc2c082e91ec932de03a87310c3a01d439881bf196e10ac444843f00e619ec2a480df0afe1474a5a4cb797a201d4399873100ae34ec3ab8cb69aa7172c32686491b6a47fa69dcd3b107a06fa6a5c47b1bed34ee5e880750e661cc40df83d100ae040c33d8beb0ee60ca44018a09141e34346078c0300ee090c8a985cb051e167c502875087e343640f883f09a5728245078d0d181e34cc03b84df22a6172c2ce864f287a34960c380a497a301d43998731037e040c5cb83d117a210ac44480730cf6152406f857f0a5620d4a5584831fa92f4630e8bd10d8a0f4402b8d250ee22f3c0f981650352200c5048a0f1a1a303c72c86f509be))) (q (q (ReplayFast.packedGroup 6 0x1cf26e5c12b10d621643d48f8710ba11b497493652811372633b8f58993b216442e885321a51cf632392b90c9d04ae0958b99025606fc39e80750f621ecc2938c9d0e61367633a93c69b0330c4a648648993b04bc9a5428581ea0a125edc5a50aa90b5633b87e2825706fc398812b00ea2f6c43482d497b706fc6c0812b00ea36743248bdb1cde32740c48f5d1079367609580751b3a20bc42c4d9d825601d44348d9c9b6b11ac4314da98152008c2a581890c9d36060958d5300e9357609791b29aa721a45d54d4b8aca4bfa69dcb2f0d8a2cc2695c5a90b4a12c4052495f8152029c3de48538b524aea39ecdc700e90f8e2a78a2885ab214c42e412b85aa04ac03a83e320ba2174186895e87c704ac03a845b10bd0b5609581bf00ea217442c830d07c6200c5048cab05aa1ec49b2846d0e790b5665593ed05a90f8e03a81bf0256217442c830d07c611b469d43e38f62169432786471cde0f8a429c30d0a324d2c61392bb236508ce0ea81df02c504ae0958b9b037e04ac11993ed1aee287c16ac3fd104904ae0df8d2b0e6601d416a87830f66214c4018a09141e3434607812b17262e2481386c524ea1bd472c824309be28dc6a9412b837e1cc4695823300ea0b543d98803141232ac3998d2f025630c439e864903b24d2a3a4d23910491cf600d801d0e7a4a2c412473d803600748bc89bc825719445048cab1052103c3d9878326964f0c5e191b302560764050864f0db215243a4868b036e1cf475388251a962cbc1e28235070d352e5078c0f141232ac3ac92752996090c1a193d085ab34ac03a82d51a9534fe1e2944285ab06fc69582d49a5f2e3c5c094fb24ad1cf65a18b49275e2cfa16ac73300ea34bc431423384662e6c0df82331a561cf43de80a705a91cf603a873d17b7117c431473d837e08cc16ad3ed247a2292119cd2b037e1ccc03a823317262e244018a0f181e1cf416a8c3110c61e0c3d99275204e090c6a942d58e7a2e4c5c48803141e303c96683291a961e0c3d99275204e090c69f8d5305c60b545ed4d5387724db41cb4d4b90c61cf622e895e846701d40df87331a5634bc11942e58652121a119c8630f6634ec6a58c310c923b240c181790a921cf43a480a1010a08cc19482e508fa0faa6a5c8630f6634ec96683290ca2200c5048cab1052103c69fc3b9090e074c0e883990c9e15449b64d3b803e006c00e89bd004e3bd432888a49a5f117422f847908ee007c00d8e751bc200744de8045004e1b14a00938a9a5706fc399807508b602a443185a50c9e2f2c0d68f072931336e2be8646999f1ea422e885e98c711a470980a0980315bc3274be1a40210549564ae78c9217fc0ed93fe9023204450f45b78a9e16da3f3c42d0fcd1f4643387d094df21bc22d8a6f1e5e2a6e3d4921889bb364426e4a6f90be1e6c5cc49ff90de36320dfc07510de06fa4dfc3a51535190600e801f137906fe35081bf137d0a36320828c87fb508c5cd41bf837e4d2c7c392290f520ff24edd48d003e381a3ebc8590fae380a4dfc6a1037e3e1c91487a90a3202b24afc46d204d146635081df03b6193c9a5851892ab119c71980a2914b50ec3f1c64927fe17fa3edc4651d791f463cd8858829b1b5c2a8814c879701fc5f041bf8d422162081c45f0d4e217a03bc40f08560da419a8b4e80eb01dc5ce807717162e543628075174e2ae457881bf0e62040c59d83cb0eae2f3c0c7867d0fa22dc43f187db16191f8e085870a8fa31b144018a091a1a147419c85d1131d14ae6078ee30f1249d417487ce879706fc06f852b00ee040c59d807517162e9c0df873316e2200c5048c931a260f2c58680f3074e1f8c4a787d08e831d6c3a08dd68fc72cec58683a716e203cc48e8ab914f22bc4328867b17d637142f688890572255487884c7169e377c6eb43cb80ee06fc03a873107961cca3e8ce17286d1d0648e836b21e21b8c2f443cb9756037c1e545298f121f1c3e88bbe8797015c5e1861d024e38dc8748d4a855f0aac3a08bdb13f9040e03b8b8b172a1b145d381bf00ea1ccc21d83c502061f8c41e875718023842142c0ed14a5081e3ad85f880ef01dc5c1807700ea1ccc0df8b8717022e143c28aa115b2298413282851602200c5048a0f140e344c7718c87055e2cbc1d383cb0eae1dc45e787cf1baa063c9178b431cbe3ee410383f188220b0c78e43cb80ea1ccc0df8077170a2e1c5c087850e620a144018a091926344c5078ee3140e321c1578b2f07962c041d38aa115b2298413280df129e2d0c19a8e5f1f72377c88e8207082225148408b6487972c0459783a715422b6453086510cee19ec5f58b6511120ae43b980f312aa17b45a185e5223a211c7ad90a6855f1f8c422843b107a2f3c1e2868d18622b9c324823502fa298a142c0750e661cc40df8057050a2f3c0f9861d1c810a1603a87330e6206fc03b8b87050a34bc5c08b850f0a2114346849b0c8d0a161e880570cf62fac444877306524a4c06f861d178626f409083f102c5040e0df807507961cca03bc28517320a145c88075173e01dc5848103166e06fc39882af0eae2f3c33e8073114a2db43c28615128a17ec294908318c6336c32448a5831e1d5c3c286c515d22ac44af8b4b114a173c2e8851d1382321c422868d186226fa28ec6c50a3926fe5748ab114e21a3434a86970c8e) (ReplayFast.packedGroup 6 0x87a680c3351a013f469cf8c309f830b8c97e4fb7867e476a539c47b14e53d461308f509d331b6474c450b90ea142a667c86f199d3e7633b85f69efb0ec49ee4f5981564a82791c2e322e93bae5ee8dd7177e092443d4e6f87a23f02265c5e5099509263c482490ded38de4338c1710b248dc3d492ae996303148ee41c983924a946584df787ae0f3c9e54cb1996221cc0e44da98c361834a22860a996332c40958cc5102e0f049e54da79cde2e2a6d1c7f31fbe1722658cec30391314e10e8386981b3adc5e9875295af0f5c40b428387460a0a0e4cd8d039128e661a8e031c41072660681c911cf0f241e993de839307246068b9316ce2e04a7d812b171e206c30d8b57112726943fa8e2c8393303462993df03922e247b28b390d8a2dbc6068ba117522e245768ab514ea2b5c5cd8b5f224244dc8bf87570eba1d6c4498c310c8e486c51c854f298a115c81348938ca204444739163145631a451c41c9981a314c9ef81c917462e2c56b8fb68393303411d8667184a4f7c8a68ad711261e146d28fb7143e288450c8a2314c22a8456c8b5516022cbc7158ee3190e26e42de80f3108e17b413a86c1291613040e44ad78c3618343058ad7025e13c42768457006d314e606812b1036186c72d8c53067e3e72629d0090256206c30d8c0d02223b248b19511068a1ffc791856f0d164c0c953423b84762d92606c3bd0256314a5d5c4471961204e06b81a90225203630f80bc8fa30ccc3fc8c0d0701056e36284c51c3504ae095815b0fa233bc33b880d0bf619242fb81a901be2f3ca7e47d1825638dc3e847d781e62c123e8c7d10e6a37dc0ad812b10ca217478a84d91b4e44a45d5845f21a616942cf864717d620cc16e87d710260f5402c85311b52368a3ebc8190922189c0fa47d182b604ac6fb8f1510ca217418687d1182e1f5c33d867d1dd53bbe0118bdb0c9d3bae23689da9d9704b48de4ebd89b221cc5d58eea9cdf2cec5b08b2519f22c326fbc12b1bee38de397815b229a37544068f5917a32fac33e867b07821364444832917a2124422c81f49bef37dc095815b254a4f2a70dcee50bc5381e2628c9a9bef04ac703815a81d721cc075891487170e2c26c8873079244a421d891517d628d417092c11bee0dfa703c33f076e136443989150afa46441708bea871721c49c38beb25d9056e70d815a8503019c598415b87162e540ad8b4502560a045988e6f00cd37de06c811282b7386c0ad431f81da46820adc38b168a2e4c1408b31063e2d9c5c7812b29f63a9c50f89731c562e040ad819085030e2c1408b8c82b71cbc5ab84c502b50a061408df68a33122c248845706610e2e18f851902560e2c18f8f7d0256381c70d8ebc8a3304ac71b851902553af618f812b1d7a1cbc72d8ecb1ddd3ede36286eb16e226945b0489396d62e145ad8e3d11262cd4a6584c501e6287c71585ec9ddf30c4095872f063e3bbc7cecc310c8e1ffc75086d91f23184c71780469f03538c5d14ecb9d960e2c18f812b1cb63df639793de9cb74fb45cd8e5b17053d965d0878517513cc65c2878517153cbe05494cc9e471b6439e86130e7e16a4a6f4ecb82563af4397831f07823b2a777c34906965442765c1111d92458c51c8ecb0db254447178ea10e7e16a49554ecb8ffe4f9c9b693d301593b262be87809d7b0e2c18f93de9d4b028405280a313b539be3978e069adf0f2474d445380960294229438b82560e2c18f8e6f1ade1de406f8ea50c424bdc2fb85fd0cea4f6c75e9495220d3af619f80a708b2098c8864ea59ade1de406f873522ee002e33a92cd0472002a6b7c33f076e40246e590050e5e526ca88941f020e35bc9664e1b9b1a04aa669ccd30de90e2e70d838b1d7a2e6a1c5ce1b17121b1418f8ba11cde2ea43c2812b0e6a37dc30d93ed0c16137c67489cf1a1a1b9c10e83b70715386e7378e1b17063a9475ece6f05013a966fb8b829cdf04ac18f8e6f0e5e14666ea880d10ba327442c851921c60c340564e6f82560c7c39a8e378c364d2c305886d23b1386e18f812b1c361cbc71b93ed1cb72e74375823b015e2d6a71bc2811c35388e2628b60850304ac804872f063e0cfc3ff86d72a2238bc0968ea109fe311c32780a905024ffca284e1b863e37dc9f48b9c984b30945a74641803619026c6c86d1b19380e10e80e31ad93096a878b48863f380c095831f184a386c5a2812b0e560642701c31f025630943958e031b960ffa701ce0302562d3418f8c250e56064470dc12b063e1cac6e54e0382561ca47018e078c2e37520aec4c51a820ccc47b89c1132630d40ae85e89a8313141c0837f01c608746a04e039c0e380a70bc33f267a528a6eacdd50c19381e095831f184a1cac3948dcb032229445648b11167e2a44a708b2728262cf45ebc23f0d8a10cc2628bd711ce30d464d82691366273c51589730ff21aec1238849189e33e40e08ec69c0704ac18f8c250e562d0c0c88df78256372e1e49009067e53fc3ff91bd0dae495218fc31f10ee04aa18fc12b0e56372c18f8617168e34540c8431f863e2e321c5d14d157d0c7e5cd8b8302561ca45ac812b0e56372c3948b691e5637dc5a38a6915522b8458e8191047e10cc68a83c90c3e2afc10e8c35138227245ff8c871372288418f838a9bef372c5ce4deb943e209a6f1cb4320d22cba6eac60b1d42)) (q (ReplayFast.packedGroup 6 0x51dc79b445383e22652022cc0108a61344022804b0a6d114e2fb867508a6172c277852ea5bf1cf42aa91ff0102479296dc2570e314b560838e84a57f0d041c8842d05a6102a95dc4ab1ffd4ae6a028a2095172a2c7424e139f3a17dc9b1828d1c254abe1a493a6a553393459452a7a93617bc61852a192e633ca692c6a50f62153c2db864f0dae349294fc01b003e01125d7c1010bf908c63129215021a0f3c1188625079e2ebc06f881aa47715643a8855924761d52671c62519c54a7691d80de9b1334342de8d88a5371de406f52958d423632945c86d18c9449e3d79126a51309641e09344a50f2f442558bd6a5074c8454347178096012405187170e321b443df502188ce4a720a9c4f50c364084307881b02a60162932c0371dfa1b4436a86d30ffa113c1de950523c6061c8e65263814e02841a791cc9b5736ac00e4e7f9cfe211292dc2d1056d44a62279128a4b3169c2d58712a39b4734206525198023a12925c4c5247b08a45894c01830e300460347d78fae2cca75fc4f9096130066008ebea45f2f5c6938c270e29485e38e917d90ee319238bc04900961c5a8a9c3d304ae0c8c14851298d0e445e4398ce09ff316942d08e0a9d7b21cc68e4e75803e00746304e5b8da61b546304ce7a23e2d62635cb7116c22cec5928b0d05062e2a60ec7170e260c2c3df44098cf64b7c5f5867d179e0aac2044c1b8ffe43f460e877310792f5e38b8f750e252f462d285a10e252bae38a85a90e2d27d61e0910e93cf082c58549a1869e339a473c2e104810a8e60382ad05462bac051481596862d145a78b490dd62d320d7c1af09210bf602d829884172c0c58386eb1601072608a81851c26192c0504115814e02a41054037806e1a848be81c881d7119442e403b9b4a532a01bc2fd03921a8c34f8c1b0076186c74680eb006e1de44738f771036037c08a8ecb08ae01643e4951109da14c48a985cb0aea02047fc40eb8076186c17e8c1b10e603ac40a93ca80772f446108877211215cc17e81c90d461a7c1de8c3f1d96476c3028de11e3e27d400e9027222e4cfc8ef8e750c820f941cd8c6b1342279c01d928b17ad2f4660d82fd0392396c439908922521a8c34f8c3f18ca181439a8eaf17a23c7ca468ebd0c99306e17e81c90d461a7c95292171d1a239c60d522996622cec59c9283165d486e079836ca42f4a9417e81c90d461a7c1de8c1b10ee15cc8448dcb23b64ab4900833522e9476e193845723b545d64fa911723be405c9008cf90c81306e01b84570f761f24a8890050dae154460d917529e61e06040807f0f0147a6a3588249ef729a45548ae117bd36a65308aa115b22f7a630c04b250d15ce1e988771ef50bf622785730d0e0d1c1de90c900b246843dd8efd042a478c1319005095212b417e8303080a10342078f7f091e21dc72d823b0c3636a4298868d0b5e2e6ca12866718c11a1e43988331a3915ce1de88df025e113c3dd91a1068e43242b9910f07d63784a20854b09ee193c323817f17a21a2c2ba85790afa16b451b868710ee0cbc39587f2a3cf049c1e191e721910c961928255052d22065c9888117113866395880c860b0c142054d2f8ff20a0a5ebc22917ad33061fe88288a1f0d3428745738782443c8f483c1221e386229bc5370a6a15cc2e545239a5e2e4a08ac61b024e0f0c66081150a46183a1f2d217188d04561f2812707863b2c08a52198c36484290bcd2719c948461e08f729b4f2d3c5b88b3b066a369a8ffc64f24b219228f8c3c11f11396e72d8b8c9c331a7c35186051bc23862810c535095240828f4c69f0d46007482f510f868e11848874d7d824e35f28f3cd270735478e023804907351026204947aa3b7123c24481b103e90af615e88289dcb3b946e751d9a61e20ca64ccb2519322c324fccc0715d627e28bcd4271099318e8bc8c631e6d45e64aa801d27d645e211dc23b16cd306e2a88e9718363adca3191369a3f0c0c14849fd9a3e27f2204c64308113cde6f091b31e6d473689682b6a3430d1c1cb4225913a375c029822504fd46663618efca32319a48c5c1eb0d7538661a38e189c6338c4453518788d245e24aac955069e061c8f45179830a192c631c0a70d4e082c63140bd8c4e1cbc05e420b8aa2082a4aac7b30562255436b85510ea945d60888ec88717212442284470f0638ca075c0eb071545861e68f889c53324c655898f1c521f42743ce871c9920563978814847708ec5b84f4d8fe23d343f5513b984a2d32891c45d2245445e00d801f222d448e43587a910b527d600d801f003a27d288bc01d1405444e4388ad78e562b5a2bbc5770b9534f62e38d3ca22303d433485e6a21b03d42f350f98eba08ac61950e990824f7a85ac4a1230d423602b908c9d970084765505f8d465032808c46b20bd20ce4198fec887310e480846458f8a19127e0cf231f813ede1a5929e885f10bc7db5047a0f6411a3a0c75d0e81262e83d898aa15741ec85550a99cfa445a846c62329a13d8e8128f6297a321cc5e84453808a114a765c34b1d95385e1d88e1690ab114442a4037803e00da82fc7b7262d41768d9932c906720cc9884f458d523d12808c07f257d3c161a88f0484931b34124500b8bea53f27f3c34d27dd3f762789342947f0cd451f4f4384c23d0a1f2c3b507c925563d989548c8b1bbc322421f8d9a) (q (ReplayFast.packedGroup 6 0x1d1445341898312011435083fb07964a541f182a30cee194421692ff0f060b5426f8a371526028216ac2d510062e1c5d28b9128be1b1440842d59412283c6558c0f05aa1bd43628b85168636945c4442d8a4e0074813801f207e19021fdc0450d42062415186770b32318a1e5c0a90a9e4902151d1c3008906263508045179a30c432482a30796507c0c492fb0fc640240504189814e25540c4439184aa12d2153d181008b4a545cc804b07221a8402282a707f6135421684b31e0d0fee6e3833f294e1ffc323867907f510b680586770c92191ca44877c87230a9c02286a10796371c19f87ff07f60e44718895f0cea49042578bda87f7371c97887b50da61c348ff92df073e076ca464391808a1a8482e42a7854e011435083911b8e38c44af94a724810e461c8867900960a9c26a84d1008a1a849788dc70f6a276c8ff92df274a060c7af8ea487231a843238fd1054f4a541538b9885df168425591fe854f011474a82a380961a8405641a792be39e20abc3d11fd102b668d8996808b4a545cc80450682491c350804b015a134426a815727da069c96685f5257e0e440c3821d046e38444de41a78096135426885b70c8d055e022804b0d4219dc52383fa815b01140d392cd0cea055c05681871801055e1a0842d054e2f8a056c0450682069c966842d054602b494a86a102ae012c9d99355117e02942568bfb0b3e09740df42a388ce14fa0d3c6a1008a0d043238649030a0bbc041842d0546069c2dbcbdb17f50a8e151920685df19240c286470bfe1ee42a089f9084a2b9a0abc3410ffe2fec3da9250808b4a540228b98815b11a40c2912c808b02b433b93ed0ef21a840ab84b30bde037c2db804b20422feca5387b50c9e387402241578096055c1a384650c2a384a0abc0ad0d42012c94a86230bfa055c1778dc70f7a16a42cf87da85df1a840568157015a19e433a86771e561de45cd8b9717064e2c10e82ee82af012c3118675259a2fec3da85cb185a11a40c2864f23fe12ac80086ff25c207c40ab82d1090d30b68108c2d003a4a7c29840ad8d4202b2783d3ed0b6d02b6323804b180e19240bf80ad294e2fea74ac677262129be5d08b35082a2d223bed48f1eba1df47838a6e9a4b07a477b4c2b99564fb49b34a6fa91e3f1496248578aca157c35b42d585aa2e4a277c4ef09611f6e297853100ae1cca0dfc73300b214ca081c6d30daa028a056c5f71d2a17fa025d295037e29bc94a81bf16ba2e7c2de86a1170e012c3288677174a1d646928d928097012c05680a90d424a9c08140ad837e4a545cf932116961a840818b870fb602ac5e687b10a9e19dc32780ad1f062e940b38b37088e1d64a1047dba52a06fc35081032386149a2e4d1870a4d0b565c78b3110ae2d120dfc10305aa1e6c350886308da0b5461582d50fb6012c94a81bf02061a843cd8f690cf219d46c885c910de1fa27b4cc3129361f8a73cc1db10c530ae4378f868fb7040c35087da85ab4c4c16a8c2b1cf202b26eac45f1f0502b608186a10096375405690e3179a337491686790be23c1c2398477070139e635081031b8e0cfc549900528b202843a281830c9d34963c18dc698570b5498981030d42542c216808306823e842348f370b331ec42a78c2b1a490b5698986a10206012c99082d51baa186497f87830f6202b42cc88031412283c6558d131dc6303c7b492a70ca239e45948ea716794a9e618864909fe076463d4e7982061e0c02586a11baa186499692a71cf2265a996cb490b7a48e43e64f69837a2ce453a8aed156a2d7c5d08b4d16160e9c6ef8b8911e716f4a45892d0d8a316c87586f505d2375c27188b28b332d5c5c78b45172623cc2de85991ed10b5635081030cee0b545498d80a6434c4c35081032a164c8422a8427039228546928f36a64319dc3b994f8a63322cc69453138d42040c8e1c7b31b8d0b5633b82d51862526a8c0c8691ecd3bbea4e83ec9cf3194401d485791f216663ac8b8082074a540818b9887f719dc323864902fe0fec5fd84650862529c84191c282074c4c7778675260619dc8c0804b0d4204ac96686790ca24eac667886f065a368c3ab82e11cf2040c3d389db08be12241d08857100d040e43787f11e9a040c2cc9240a62f4fb46e953139dde19dc8c093118ca2513a8c0c6a11dde4c4433b8dc70f064602988c45510de217297dc1851e6d46069f694149ddf3bbc02586a10c8e3a84324861303b246cc2d28dc6a0bb1f8c4af92fa9fa3529c6e343fb87f62fa441e4eef8d42191c05580a71e4a11747c1885d1eea0c1c3f18e5b868e3d547544def821a0e1a609c803182646aa573c34d003a0ab49f58404932b31c428a48f3966210545c945b79e5637bc401404b80961a847c685b71fa22b9a2dbc7ab0da21a8481085b7181641723dbcb8916723b44591404b8d42265497f87b50f6e23cc33c867513b6012c0ed81df1dde47fc65e802526ad012e4ca88f325fe1edc35087b50cf219d44ed804b2632184a025c4fb23fe4b7c0c18f5f009523ce97f89950d42191c32485590fc646040ec8e5b197a183427d804b0c322f6c04187ff068623ca4cac6a113294bfe3508dc695cf526c7c68ae707c71eac7c686d1259a0f8c9788e0f88be383a97ec6d30daa028297dcae710c54ba620a8f689803041c95f4995a0422fec23283470f6a) (ReplayFast.packedGroup 6 0x27f2701c04516f252945bb4deb95aa011457845c19956324c2e6920b104a178c166819f0ace375c44680711192258c4f08deb1c0603dc1ad85c1131d380e00780c71e2137ae64985cd0bc6159c262876682cb18940b2823126e248542bc86889bab44546f54da597521a445be4d818d222dda6b4c6d525fa040c05292ce9aa740b45d44d1b950e03549414d0391b6051266dc70f2209333e90485e9193b2d7c2628b889903044c0db883e98ab1c7462a4c7b97523d944224c63904a20a42ae8c5f832a4b5a624c6911c9930b643993fc985719448bb4c1ba982021260acb3d1c9a2d22606c617213a30ba5d7cc5f220d1dbe2fe936301aa008c352cc2f29d2183a319c625175d01360268632863f1d6c933404d8a0217245b88b8b1c56013418f8229044608ac5928c0d16e22bc455c8a790b9a43c45bf876f0c3e2c340798e210cd21a9218fce2b17162dc428085c9009a0c7c4b98c34981b17a42f180f30cce2c348898ba8863f1fd42f18b9d0ca2199c92e8ba8809b14042e48b8b174625cc5b8870f1c562bc455c8a790b7a303428a8b95009a447c61a875b0eba1fd4888831f0bd10136026821d045243145924c0d96e238ac4b98af1157229e437786c5235643e401b8c350eb62dfc11186530bf1300612c8c5097f308a43ac911497c713842718bc097a321dc6814bcd8cb2462a5e1cb650ca62dca500cfaf16fa194c5b745c1a24a1d9a2bbc725102d133e368872525110fd670185e8852f2f442aa4295852e0a541948240831b237c0c640ff8c3a03fa191c8031902332a127c45908a503fe09383d100ae05840ab80ff03e20c8c267824f0c2213b41fa44cf8646049c6b443238646049c02b83d102c2043407184cf206e169c2ce872d0e4e1cbc03a853109661aa49fc823b0bbe17345bf8b7d16ea2dcc3758b78899f015c1e8812702ae07c41278577099d093e11a824f0039133e02b83d1024e0584024c0ff00922b3a191c05707a2049c0b080ff021a2f0c1918a6302ae07c426784eb0aef3abc00f44cf80ae0f44093816101fe04345e1832314c610ec50084cf0a6a14c439685c10aee15d441e4bcb8afa1a125e1c3d102122b9e0f98fd480eb011403a4adf90062e9a191c235068610ec9d0425784ae0c8c14b4aa790062e9254dc86f1971291e9819377010928de11a8251052927e63ab8e1093b73d8412c8fc892ab0e9c19c8ade90a7087460686c30dd1059608783cf0c4a4b2c0b2480f8b9a2dfa3edc43b10e620da3bec3d723c11dbe1e091e1006d1a861a083812352043c17080848d171ff4a1f4603969628fc59b45ef8cee1a445a0414b829618422e5c0450d3e180c60e45c996e2388c5c5446788ce2db22cfc229170511163b78f9b0fd510b60ba91dc88131d7c8d74045a52a01121e5c7251c290b5612f8e09101e0e5a0dfcb6b04b6364a022c4450d4206fc16a85ef0b3e01142938409025e31ea022c045245a1ec42a78cdd179a0f2c0be81110d16336c9554409837e1114293859f08da3e0c3cd840909be06fc0228b6d0bde2e943338dd50f062e7c5c8842d170d10262cf84450d4213f42e542d5837e111435084090b3e0b542e4459f837e2e62204c1bf088a1a842048b98854f06148ff41bf837e1a84153885325fd07265b78b6b1dea2d920dfc0450bde0a9c22286a1039211945fd90f50f4e16942d4859f0c8e193c63d860b02fe049c34586290af22fec3c18347037e1df412184b485ab1ec45fd42a7888a1a843f182a712aa461c3ed812f1a7204bc63d84df08da3e0c3cd878305aa2a4c3288d80937b12cc2f649a182223b248b149559aa60a9a45fcb8f238a2e023edc6a1088a172c15346418c822d22153c6a1088a1f8c153885d1f064cbc3ed481196922d0c5a694e11de90a9e0ef81db054e31ea3f1c01b1ce91f6e43787bc8e8f12849f190b48b973e343d586d11c1d10263a38527022a11a420485ca8393119491681c91e6d1d1e3d887db10b110260c2864b081202843a389a08813102460d47db8a9e2f2c87e882f05561d423dac3b1067e31223becf2b277d1d160ba83ec8e1b1b5454346a78b5e1fb2352c6651bad172e23488628b6f1b541298aea8b4313142ef4467a11e2d72222c045088a1a84233845d10c61ecc5cc44678d42470c3508ccf0d4202ac23380450b42029c978917f1b6a1e0c8698f7526d63edc9208f250b9616dc9f68803282228240df93251855172e05592df0312028a2d0c6a10b96470c2d04641967e2d0c7708b3c8b431a8423385a110d23272233c467014e02ac3508f8310ba3dd41838e5a8bdf1a8476145cb8f5230522dbc4ab2481168635092f08b331b443929126888b00dc43690748363122424792e126060b8c0d88444895f1c9c96d425b97f22daa022c045294a096a1f1c14515790bbe535848c84b7096c4ff8044854f0bbc32742a38606101212dc6a70d4a50cc54d8044831311ac12d8349073d060e1df80570649012e5628dbf15810116350804b008a06240c18dc683131a84151404b854e4a5402581890d420f8c26884b3008a2a4ca6c43e380961354268804507c63e3436887ab179a4fcc9178981154d06260258189095e041c29fc6150bf912be0c486a1008a012c30a8bc31fb110b63ac86c5102220921fdcb8919d22e4a0c4d2ff008a1a840c482a303071ec400d81830c9e))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc56781271e9e3d0a589c0a723b52bd619f839919da2b2e0e9827295672c3c1d38af515662c4c588819110de116c7a4932f15952c4e22783a1161e0e9c5898af49b6b1fb424087e89a47200c6918d0e95670e8458783a715ea2acc02291ff03222c44589c34721912ace58791ff163e2c5c09390c90f764dac985834915662c440c8932f20660c2c6da885b0d1a21a459186571cae2c4c27692018c3a2ed28ffc45b089e2c940338b10a2c30c9c9c4512791ee27044c98c3506c30d842f44e919d222bf2692c6bb1a4a1ada5e5c839179620da871c443224d3ff6439843b1e421f6c7bc877322c13cce87190dd1e66006a4dec9bd0a65256e4ad863699030dec64041af887633dc3bb87e1035e3ff285dc835217620da1a1c343068a0282084c109076a0e028f1c3a3028a050c0f49306a2c306dc1e491611ff92036392880c99b7336c4da434f869e02828efc2590e423d8498293471f9147661df935aa38b3b245ce40fb828a051c06180fa8f3f1e743cf801a8e8313b45da450d9d9a28246898c9301e60e9c3ae91c50bbe14343fc8740a38b03cc1d3891d0dc625541b781a322e116163c385850f99470e43f84bd17b9470622c801aa36b1d3c2d287529fcb1eb47f251b38772237a8d7c46124052f163128bc4a3530f5465051878ca62dfa831cbc72609033e36284bf098e00c472485cd18061e146998921243a21141008a2b131a415431a80cf0b16415a72dcb85217a2d52667c7f50b9a2de45be8b53134a2dca137c9b5136638ac6558ccf04de482a62fc3d31eee43f475e83d324ca0f6462f8b5b16a62d7c5948b550b9a0d0421285270702287c0718e2b199d317e816917518be3934877907b14da2e848b18e2b143e313c41292d72415317e2e689b5136638ac655898d1cb63d046649063104a482c31b8ad918bd40b64208691205a41228bfcb5b16be2d543758b56a2eb2de48b6ce1d16e52f865c78b5717c22e028b1cb5b1e822e12893cf5d106d444e355801aa1fb4994341842b1fda21cc2be844f261d399e970887323b11dc63488e668d0f10ac75e8fed10e61a1c3b8930e820b041405050f58d2e4c62603cc31180e028263dcc7b1725435e5b88b6304b62b8a785cf0b253109ce13981f48b1b0acc2c650d38f22112442350b58cae427e7b68f92a13b1b2c86b445d88be117400d508f89a214ba843c60f1892182a83ac2e104792f5e92c8bd6a0e320945d4505d8d222d82824cb8b0d222dca822c725198a11cc999503fa04a2982816cb791c3a2d4a3d7c7ad0f5e006a695c1091ef930769ab87131a563072814d3570e363cb46935027867e019409693230ffd4086309860d09ea18a2796c1e31e594076368801b250e45b27c7c7fd06860d147c750178e4a402e4398cc489630cfc052857b0afa507c9d3833f014a15ec2b880a10da612c427c80a3a67a4cca050c0a1014502961e290312606306a051c0a50146006a7edc7990da21db43f6856b0e9905e60bc864c8e83068c3a04ec984b21c847ec4cdd87aa187c40f4a2996da19745bd47a58f4a1e8c00d44dd99ba153c34f8647035a1eb43688fdb145213745e78ec89fd313cc80e4fe3a7c20ffa7ecc6d1213d3f563688dec85a30b441984fd1a9564e743264fb7876a43227d0cf8321553e6e2e6916e9f0f088c006891d06ce067c8434f83908a0be44244f758e4a019a675c3d119d505c648c887f02e247727b4c5bd0cae364a236c46d00353ce61e48ca09e6f15ec2fb4e91898a2bea70bc61709ea1c8c50590370a6d37866438957238131863298be19c9a21864308f40946b21941e487db0876165c5f0886514692f865f0848b10ba06cc8144be188be1174535849105ba0cc2531c86d21ba438c4d7cf330e2d149e3ac8f928883110441b401f86d60d9c0cf82cd2369007642b85e28037007c00d801d112e477c293933f2366378470b920114063c144d74a03889e3a423f1ccc30321149e38b8527003a007c00d8be11406200c5048c93008a41c48d9801f003a378400d8a630fc648041dd9141202d2f8663090271e6e1c5c2938803141232ac0229071236631dc69c8be098c34604a1948978e2e149c4018a07190e225c99f801f003a006ca20844718c13c9613a8ec70d75225e8d98de1112d3c1e3b88f389b630ef43f1c45b07391c5e8d98de1188e36c430f861b003a007c00d94171e0e0ef48f1839d06661f8c22d86ad006e1c5c39291749b63007c00d801d1b6132ce3958cb29e2318845e84f078ae646cc6f083bd073a116c46f8c4728c13aee3ab91aa9d4b21d47f14c61803e007400d88490d1a318231fc5f70c7e12c274ac5fd1cf315e479d4e7596e2199c5d44e5b993a145c5be4c498c1207845eb44b78b2e1f6c7ae8bca8797194c2e68e6d22320f2c3778c4916aa2e2c5808b190b7a1a440278e4d136a26cc387898d220a144c31a84c1096e162c274904512cd388e07885e69893194c2e68e6d1c46131462485e3161a324c34890489c47446432985cd1cda2d8434883c91c62111c4248a2d145638ac65585e701c6388a718c33f079249c4661825f1a35388e19f8f7d07022d7c207920a9893194c2e684c50b7a178c4cc8c931aea26cc8828c491649059643981649c3b2d8c5be8a0111253856392833f00ca4d1c9444e139d76200a707c0e3021a179c5b849fd829a) (ReplayFast.packedGroup 6 0x18943dd85cb017620345e28027021617ec33c8b97024248147f7811e831b15640c6480d8c4a46a2319c0df15463e8a090c121181a18ca3b8c6570ee1047e2ac811f031b2a8c7d1874c823f4034849860a804f2e843dd85cb01762e8c08f83490696009c1a383490ffa1cd405d8625024e43645da8c0d1d5e1a3482f900d095645dc7f9901f0ca247a208fc7ff0f7620347a783d50c66047c6f4929d031920367f78b968f770f5431385cb0f7e1eec59a8d5b017a0cfc0938acf219246f42398d7e8f7f0f5474d47bb8b961eec1a8862707aa328409388df27bd1eee7cf92f710da13723dcc093012a1e4a3bec12126451c566a183668b970f0c30f90d9176a13f42e581e30e2a1ff48f345cb8f76172a38ac61f176a13f486c81e323ce309c1a4834b2051172e9ab86091ebd054e0f1922e822f054c08b44dd96d62e8c26e8b070e2a03cc392872f171e00dc5ad8b850d8a2de426291410ca61734651887d0fba1d5c5a48fed0b962e8226ec0bd16d605bc5bc85cd0ca6187c5c291631326328c4068b8f0d8a23dc3ee833316924b1c5da90d908c6466a0b7c03702de09b426e859900351c561e0835116d62e8c5839189174238f490c8b5b00b6172c5bc803724ca2d2453794cb066a287c497921b043a43122e5caad14da1a448a08993192638ac64389b3143e1aec90581e908363e822dbd14116d515161368734868b4b342fb85fb270a13543dc426d84da03540aa87790a8a1cbc06f804502aa4fb41a291770ca220945108ee3173a4fb4a1393f68a8b035426cc61725e90d160aa8b9a852f1ff45f38e84852736b423c933284db035412bc6171761090647382410106368a081c7250782040a129c6250ef905be30f812502dd035606a880d006d045e8438c4c81ab15cc06a41138e4a0f047bb92af00b6040e8628dad05b2090206ac103006e1c941e9811304a6035414c915300b6006c351826c81ab0f4c011802101aa00dc392926502aa0904041807f0222155408b94f31eee016c12b927d0035094e08180370d3e13f4717411387a600dc089847904a61ff47b04253820600dc392834b2511044e6708036820700dc08180251d0a1c949ab8bb2820700dc74280a1185213d402280370e4a16dc12987150f7e0c0402d82932511035601b872518aa324406a8e850b96035408184d90c9d040e01b8c550e4a011408183450102044c14b44d9808a00dc06a8813052e00947428c550e4a055489b8c1c852f31547c7829701410d1602285450205035601b84d900420d1448a8a6701aa019248ad045006d13661e68083047213641a293032761136603f80830226291a0aac155122a19ec5f58c61006e011493284d910e6222416e8ce107ae0f249e543d7892212240ea8a6a82ab245433d8beb18c200dc022926518d613644398ca111120b741eb849102aa4b049e54c6b808a31849328df697630f048f0491598c200dc022926510e6338448a93ca852f0f345d8410382064aec6b4829697b713ec7ff41038b4a1efc5ed80a702064a1a630cc6110e633ba630c6771d790f5e1eb857698b31bbc500917f205a056c72d4c5190e63c845bb4a5f8d2231824f3ce91160122a65858b6f11522d7a4acc9e7161922a659c8b2305062e22438c6a92519213e3d887b3003520ce8c38b708c0f2c0c5ba90b9166114861298c50856b4dbc71d41af945625c42de8c5921c9000666b887121120ad42908b3f035e2d948ff872b08062cac38e8b67162a1ca45a88ad114b200043e28afd1b4e0e8c02783350d8a41a447b890d139e2704495827f048e1ba452f8ddf0632130c4544521a3fe1cac438844f1066455a0d7c3bd10e230fc29091ff0e563df4303843b1bfe32049358c47256a053c0d747dd866a2562303c87125d50ad643891ff077a357c41a8c3f0bb2148438e872b21122c4c85d8c1f0aea0ad48198605025e181c00d8a6b0b5a1f7424742b5a3fe1ca400088712112381439585d9077a1c7476581af18d614846af8fed106a19442238459056a1e0c3cf8f2b109e41246f189591c36328c76b4de3a4061a445a991db1659213e4278a2d145638ac2f18de31daf17642628e9116a645045944d5f8eea1f844448d0b09210ad62ec852110e220dc41a90bb08e23cd2091c01b0246116481940018a42335c43890891abe47fc39592410e524974027871d24ce4944702880f0ff220041de8ecb162606bc9168c8107460004114929515a22d8c94185d50ba64a6448689711456478c13d92b70ffa0d1c1a48ed7167e0ad4225884f0f062da43b5874ea533148466b8ad123fe1cac920925104520e8c38e92670e5249743fc87f50f8a20846868d131cd61ba41b3836b09860b3407790e6a3c70e8c02788d5121a25c413d92b704864fd48f152958ff233e2941c69116c5499e5ba85cd16cd49765a985cd16a149465b985cd16c9490658b85cd1629357e57e85cd15fd3206041807f0d0a142a0d7cf7d067e06bc6408d5e88ff11fc0f8879f280d14868ff871d10e2148401b522d965a173459552078152029c3e14da79c0a369a901cb11066a2c3a070c0e10141295e0d68a57080e085c15b51ff90e231928edc335167e0a0c57c4129969e0cd459d40478252011a64ccc991675203e4078b70a10f186c39184f504da16ac8434bc78e4a2f1a7a1c86d1d4511b6236885c99db)) (q (ReplayFast.packedGroup 6 0x35143c791f48947037466b8b3e86bb037459f82031696200c5048d0d06ba2d2425186e50ec6335c5a644a386ba2d242518b4f01ba2cfc1018b4b100628444dc8a091a2632ac68683510fee1b145a28b471d922c44a0983a5239e41fc1b38b4d0eae15a42b1840f107a17bc35b435d89462d3c1018b4b1006281c6438a0f1aea3b8c5048d0d15922a443ad91ab20fe1b945a28b110d860d743c18845108e1f3c2c381cf1be22362251c2031696200c5078d75141234342518b490eb646ac83f86e5168a2c44361907306bb096438d835d1109128e1018b4b100601145a08a091956128c91a8b4c8947219c7a48fb71c6d0d7626f87270b722cf206ec203169615841ae80dd100628246498d0d01e650bc2f687f51a9503762b0835d04062d2c4018a0f1aea28246868a5115922a4457c80dd1dbe177c2b48d4b01da304c83f86c309462d145888b3d04b21c9c1a583bf1cbb3f241cb40dd8ac20d741018b4b1006283c6ba8a09192634341a88a5115922a443fa8d931bba352c0938b3d282617b402b861d077e03722b0c2031696200c5048c9301ea19a42f6435d84062d2c4018a091a2634345288ac906ba08ac37486ed168e1b0c36287650ac10d761018b4b14a22b245488dd706ba1fd476b912486bb2b245288dd704062d2c4018a091522377411190f10bbe0d744c745618eba2d145a48e850f32005c58844a380de15a42b08e3d20fe128a6c9c4c50fea37746e682290456088c878889d1bae15a42b185ed0a2a03cc0284c298d1a30c2612c803196a3ab260ac78f18e911167ec844507b52f1e390832f23f21fb246bc12f2929178637085e08407309410188a78c3614de3918d4c840730942e5811304062cfc59e8b43114e2d24612853716222d1c60a86d11852269446b453796861b0c612853716221c9453bd289020e13ec5e34537914e2d1c3fa86c3184a099460a8b3d0e46172c30d84f514ee016429b4c15914e2d241018b3f1e76309426285bd0bc626646ba91050b962be246bc18b1699229e90b8c2485bf1b4445342039e6a309410192171691080e612825704062be416f8b2716220e8c3e28c25077a2a0446b8b4710da37e2101cf3b184a18941e1820315022d2459e8ca1169a28cc743874891af2d3c59e804f169216f479d8c250dde2b245488b4d24721d246c98a1f144632ac3c688d713724e3c60a84d7908606ba16fcc25205230948628617076e35b419f838105be2a04648823d004a39e426b4483876e2a0419f82530c4a422c8a7805d09063972862c617184a17f4814c33f255e1ffc36980a09e773cec5a688730ca23c845a34f3b9e7640a459f8e4718493cee8148b3f0cae2d043288f3b2a0645da814c5d90ca640a4a7050b99862426e1a187fea12704b4606505f8c425422612d05f18494116259876e984b309482290878c2e503a612cb45184a2d348228f3590e63cd2822c0371682417c5a78691167e194c8228b450b9a2d0c36283bd210e2cf426290bd19362d2410e887719be2afca0950878c36328414e913aa08b417c8228b44a0d7186ca84505f94c62d1a822c3d50c3e32845a68c2510ee2062816c87320d540a60c58b40a0471e0c442501d8446396c4e6500d9a9649da7ffc1070ffd25463ab89511685126e5e7849a9fdf1d74113911e9fab186c3918d489aaf0cbc437845b1a723e3c6ab81d326513ede35486ab25593e3e22d94f09e6b3d9c5a34eeb8bde1a34348864716813b768e594929daf03b42ef4ecb8d1a182464b88449d6b28cc35d4e97a45607b2748c69724561aea4d6c6971359170664985c124113a161d2907f0dd2439c16690229ccf0ce4076836a9cb71fd43fc85089c7b108c37386e50446470a717c6d30daa495270dc1e12671384e5c08b57172626945b34e0590ca216a381c7030ffd37de2de8ba09bd3487477543cb8bb20f2a133c04504cd161636285849bc7009480e49fd808a27f2157c045055d369e08394ac9b47011474b4d7f800228d20eec6671c25069e0ee81a685ab0d2416a45458a8a01d26bec3491af935a60c0926282130cfc0844d5f8f323f526a1ce671d7934c61a391ae99df0cfc7db434ba6be041a0c5d2a502a9041e1a4818a8143041c050417b82f602820c0c181014104b609680a081fb03f40504101820202820c3c1870141036606c80a081af035c050418b86960282060c0c10141008e011818a804300840c54c818b96044e70a811298f72c8c98e8b5e98d713c430e861098c33ec46fe47178e2e2dfa3d8c7b1161931666d28c7a989b2cb40338b409853173477e8b40984f009c583471796f21c5c5ba47b195f62ecc84d47178c022d4a22fc86d21ba216442e87b108be1c5a60ecedd200a02825f5c69116e92f9e3488b1697671a4457f47bb89221eec2454aa397523d9469848a7914e2a4c0504a6b8cce373a29bc7ad0a6d299e4018e8b1412281c34a8cab190e397c87a417d82fa02821a7c34d069d2456346907c90fb165c2be88368f7f1ff41cd821523791eee17f931a89bb04342cb83c725e64b046d044bb821a3df2013c61f235212ec3df85cb004e1eec1ea812711be2d245d1803716f21a445b58b5b174219742e68b8f15ca29b45c2873522c631643628433098a02bc13284dd1c560cec64d8765189e3ad2406c10b0cf217ea090c1651cd9047e0869446804f) (ReplayFast.packedGroup 6 0x7345828cef16663c146b48b46839b013c13e90670a2506660e680d3002e13ec08384fd09be03a47fd8f5100360e7c1cb82e7023217c409383a10e3a1c845828b99163a013c4048d07141e281c5088d75190e3414289814522aa158c68b8198839b034c00b84fb020e13f426f80e91ff60c947a8801b073e0e5c17381190be2049c1d0871d0e422c145cc8b1d009e20246838a0f140e28446ba8c871a0a144c67d8849028a158c0e68199833205aa192c01709f6041c069812f0a3d034e99d80168067382c09683950da61c6a00bc2ff1c1603a47fd8821006604640978127025a2c143698bdb002e1c6c478871d163a0544121838d072a006c5cc804f0b0220245078a07142224446438d0504fa050c0a2831103ca0664247848710de103c5ce8cd503d215a43588f8302d500ce17f8ffb0eae208430980d3088e083c22d859d0d3e2e745bb8325269a05440198b990e3a21dc3f4403380662022192c7fd071d034e17f861319862ccc19280d300361aac28f868b068e3f8a28fccc3166603a49a68f4f26a20e6458e8b0504860ef428f8b9881a70bfc3098cc3166603a43548b9d01a64d341cc839f163a0ef41dd824317322c1428fc59f2639034e3fe868b020e0d1c80d84b300ce034c5a1432584c23e1447842ff9ff61e845ce82ff17321e943c1851f025e041c27d83248a3f0bfc5cc8ffb0f4a04bc3d08b9d0f064d443888325997a3b6c5bb42ff9ff61e940978c5516661d2417f40e981d22d6217fc203068e118c84a40e99ff61c7c27a8e0901d204bc2f940e990421d5c7fd80e905fe1c7c27a883b00b22c140a889850c26183c5b4868d0c362e6433388071412284464989b919861adc59985af01e626f2074c71f09ea3cb43d287191a4e03a42e284790fd90bfe3ab8ffb07720964968834b0e3e3d8498281df00361e9417f8325095e147c3f64d3f8ec62aa45708a6911762d1a5ebc65d0b9a3b7c2628b82942721bc78449ab88b633bc6ab4951814a513469f47c38d461a7c00d477d8fd63f7c3e1474990421d240a88b1d082a0cd43be8b770cae167c38a477d8e920d4402281908e9315cc7fd470b9042054466a46a78322080a2f9c7a517b604b22f8c4fb09fa04bc6d5812c886f0efc21b44a38c1e182c092877d17ad10de0939063260a13ec083416b97061d947bd415182d6128c677815102d610dc5cc84a3088e116c5ce8ced08e3200c0198b7682a3128c21b833f02d60e849f6875719de2b3c91182091dda2b3c677922304120764093833f02a211c41bf41519fbe054463587368b731d945708edd171910de0b5843727d9128e0b593ed163a2ccc1d28b99086f21dc844435da30a2e0a1acc877212d083e22b91c083df0cfca1641d9a67a33ba0b5cb05163a0e8c59983a917320e849f6875710ee503c84b81d924e205ac9358617157d05ae041843703de05aa0ecc45708b2006c43b9097281e0cfc0b581d91bfe11bc9e38abf08e2170c2f885f327ae15fa0ecc33f047a083c3ff416b90ee0cfc21b832d04e637d2074c71f0b8a1fa206ec86f0f423a8a06dc0db03b2008206dc0db03b2008a069c0dd04062d2c4018a091a1a0d645a48b4706ba28444dc8a07190e26345098a5115922a443488e8b10923e0c4228b450f061e2c36880d301d21fd43fc86e509461f1ca3f88b681d334345a3898d14a22b2454889cd209a14ec81586e50d8e415a069cc871f06212419c85d501a603140b582f30b71034e2ea8339001e18f429e89831b6e223c2dc81cb01d2034a339c12d0c1916e66eb831f04561bb206ec35916920d741018b4b1006281c6438a09195634345288ac915222d040228b4f01ba2d343ac83dd0e921b9437688270fea1fdc36486c7083a0d8c1af88ab1bae220c88e82f30d2e1abc459878d22550bce64388491f0622cc0e382f281bb037459f835904062d2c5a08045169e2d245a386770b7220f49e4843f087a152477592b3011e3a2c924938d168916e61018b4b100628246868b471042037459f8b41008a2d3c1ae8a111372281c643835114a22b245488757179e2544376818f0fee1b24363822b115622bc038888d110625344d588ef084219cc2dc83a7196e3a5c75a45b98cee01145a78a111372281c6438a091a26080c5a58369270642fc0718af91d2e1c2c35d85591dd50d665a38359294a2d3a251c803140e377447b822321090d662518b4d04062d2c4018a09195638d41ae80dd167e281c6438a0f181e0d445288ac9152216e420e88ab120a25a43538b450d8a49a46ee8561043a504c114822306b20cbc47b908504962d041dc8ccb00ea137c24f82991ce6139c280805a8d4f29442518b4d04062d2c4018a09195638d41ae8ac90b7210744578929115624143e28a07190e283c4888d0d06a21bbc7648b1128260e9437486c905d6413a2dcc2031696200c5048d131a1a16e4764835104062d2c5889413074a450a2dcc2031696200c5048cab09462d3471a835d140e321c5078c0f06a229445648a91168a1b146ee94130452088c2b085b910923ef434b8edc8b73080c5a58803141e303c5038c87168a1b142b0832f24d2282465588270eae38d450889b9131a29445648a910b7206f491581cf038e1e7c7de88ab1bae24146db824b19961a9c8428ed30c791a9e1018b4100ea1a9c35f45b98d8a158493488d88ac3))) (q (q (ReplayFast.packedGroup 6 0x3c0ca8ba3163e2dac348804f099a38ac48792090e32038c1db87a91ada103c10e920b1432288c64389b910921aec22381391b0e49c2266c9b5143e28b44148825059a271a0cac6170c36187c4ba800f04b617242de869115c626d44d989b11c561c3c655898d190e20a44128527059a1d7c0ca85d32482173442284cd0f0a1e2c4ae89651b71065620780310c6e18d40ca84970afe2b4445e457f8b7a450490480e30f522b145878071009e260c289858b0a79003e410868316b641745b0925d16a22bec007857f136a26cc7158cab228248244148b290b07038c2bb457f877a1adc2da85bb0b5e295454a84b30b0638ac8a092091652038c073833f0f520e0c2079303043a482c50c89570c6a14ec2bf8757092e160c4b989af0a7a1b9c4c186c90025160e4d18a1f0a4e26ba007c25b152a2d6c82e8a55159a2d8492e8b5115f6178c4c98c931c56321c4ab89b3143e313c82a86350d6e26b441488250812160c3e382cd1bae213446e8db7214e14f4007817284b7284c57e825b162a336c86b4a138b9a178c4c98999192638ac6438d751366287c3d88829104a0b344e38b25202a2e8a4e3c9ad0d2239345568a6d1f4126f630d88210c2e45d45a949af8d2218d45718e4d10ae125c2c1906c92eb185ca1186170c3e25d47d79265040600dc460819092eb3ebc08980368aef103c3d4429387824abc2bb82930205217e25f86e88b47217c18286490c9a168c00d485f830a30223ddc43b0f760dfa42ec7cd0faa0b0c17689fa909703e40068cb08fd71e2c34c8d108fbb087463947a9867e52023d3cd07138e4c721fcc65707f116c634786550b621ada3a4c1910e6f4994101471996f2309c8a08b348e171c0427d909a8d572ea45c58b950b922dfc362865d13891a2e36894708be7198c45545f180460d3a2e0d3091e8e006a2dcc6c5098a32943ee45b395fe03cc5b140398072080a2cac3bd11be3bf428fc6d30259123e3469106890b343465586e5104a11d62598c2a86bb19742e043258cda335217fc4ed211d0bde37c82f70de901e60a88b9900f2185c0a88b99281e3fea069c6171cc501e60698b5900f22e0a069c15117320d747fd88770e52331203ccae10eca05445cc835d16d2005c01b8b770b9a197417f8ffb10ee0c9453480d3098a3d0463689931332324c71589571aea26cc3798f4b0c6a1adc6db8b1d0b6601e429e435d82a22e641ae8b9d02d63fea1aecb3316d205445cc8017006e2ddc2e6865d05fe3cac7fd875708ea2c74242872906ba2d62242c1511732005c01b8b7716d20bfc7fd88771e5629a43e28757090a1e0c3f48aa915c216bc32e8ae3136a26cc71591410b8112162e6865d108a39fc5168e2b12420d6c9044475908221dc39583d3065e123c8e387f303ca1e0c2d7884a85ff05445cc801705fe2e7423a80371b0111d60a88b9905fe2e747fd8877002e1d5c3488b7721123cfc86f861701be0c9e731876e85ff3fec0a88b9902d721dc0e641519ff60c9c34682ff0f0625d419382ff0b2a0544582832508ea2d644018a07190e283c6078a091956324c0698b9d170649a434b816b0cda3ef467a882916662d1c0cf8d471c422da217fc3270d1a054400b8f2b064a11d45ac8803141e303c90e8a07190e282465580d30dea137c27182ff173a2e0c9348697108e05ac5708cf511b10bfe582804505fe2da430c860a864f147c192847516b2200c5078c0f002e3cac5ce8c15173a05445828803140e321c5048cab170621242238d3f068e432a0a8c0171e560c9423a8b591006283c607921d142226e45038c87141232ac67f880114d23fec3ab8b830be617c45ce8151108a313c42487830b72111c69f922b135a0d1c35f90130b5e01d46da87e90fda10141968327090a2a7c15b4151864a11d44108b591006283c6078a07190e2e0c2f88b9d24d228444dc85f315c2005c795921d1a0a2824655880114d23fec3ab86910d2e2ddc2dc80750cda07ac67a88290d82067c2d7868b0f061fb41978b1d02a23662345d21d11b2211a2f8cffb10de147c346928d0be1147e00b804508ea200c5048cab202620a42078ffb10de28444dc88010eae1aec35b81e50b5e147c07592d90be22a6c3d387370fd117ce19280171e56305427185b3173a1bd4022859520261ada2cfc10102c1060e30e8057030639040f890d9206e006a23ac803064a005c7958a09141e281c5088cff181e321c4dc921d170611d45ce8325143632ac2808a6901a63fec3e2876515c2167c9158edd0cda066c414459fa4d2286c2cf86971dba22cc33689872081167e6278d4f0d7d123e19791c70efa0c34247447590061d5c7fd801710de17cc2cf80eb168e01145bb86571e5628246558ea7166617c43d38a132522217c5b484750b9a38a22f8cffb10de17c22f9cffb0b3e21bc2e285f188ba21722cfc821008a2ddc32b8ffb10de1d5c346851f0b5e167422e838f064e1ea43f5872d02a21c2c402840f14222abc246451f9ff61d5ca48838f8d52444a1c6c6631f750c9600b8b8c85ff2d645eb8b76839b448c43889ae83331fb4074c5c50035034e3b18b82802f0bfc00b84fb020e034c0748b9d10c640447a240e9802e13ec08380d3033204bc1cf8259163a1c247af839909be0bfc07483bd020e04bc1cf824307320e847fd87571732202450789111aea) (ReplayFast.packedGroup 6 0x2a8453092510f0a39fc422840f145a28ac51794811c563924655898d1dc6038c64784090c6e18d461e85eb18c6125c8484227806e1bac3ac926716ea299456e8aa5104a427c50c89570c6e1d644128a19190e287c715884510923e0c3c581c7177e25f4113855b097e14f2113c9c50bd6031421140c794ea2c8c5c48ba116fa2e4c2668c590b9a1b145168a2b145e25cc7158e491242033c4c68ee317e60fec64785eb0c6e18d48758227093a162c063927e91eb412431386911b4a1bac5ba48f1887621cc7fe87cba1c62f2a343c4471c61189e3488b7884b71a1c5ce87cb04b6189c59d86870c422f445ce8ba311e22e545928b8b04521d6467988d517fe2dfc51088f9032a080a343c8f117162c943138b3b04b623d45d48687074640b45864687964a096c5c58627167623c447a8ba9173a2694094844f0d0d26965928b8b0c4e2cec4788b71006e203c12d88f5175220cc8168c9891eb00dc5bf8b95045223547468ba291ab235429348f1914e096a313c25b1faa189a46ad2a1143d1f765638d1a8f974bbc5d4473d8e3a3f6239bc2e90ec61d9484c43cf8e6a3532167c9fd28f64b3212dc25b059e2dc484585cb178a21dc39a42cf964a2e2c2ec82cf1cea2ea45b0825b0e6e2e5401b86c516fe203c8c28f41167638ac1e78a1f1052103c0ae47378b96096a167d2e304b72d845928b0d059e2dc412d800103162e8c5bf88330b7a2e2c2e48f41192a441212dc2cf0b92096a2bbcd2f19f1096e1678e7517522dc45928b61161a013c2bb88d50e6e096c59d4737877a0e8c07981430bda046471588df143e3a9c101425b877a0b3c73a8ba916e22d8439b8b7f101e096c2f18877212e26645c58b95157e2ffc3ee4737806e23045ce4577992632ac2f680e301e615dc59d42cf8e6e441c34686170c1e04bc5b08c3f077a503c4398ccd17462e745d485bd0e6a4ce43688e0b11e22e2c0968f1f0eb2354c16747378c2e1cdc1de940f0e6a333239bc737094a1cf239bc73709f61cf60838bf717391cde30b876f0c4f372c5ce43278c2e39dc19345778aee20a22cac341183a0acc5f2858c8aa71d3c3a985a50aa5135e202829388c6118400d42839bfa2e8a0eac873079210ec244849103aa29cc0fa415581420e02078c3bd01e205549218b9c835f0f249214155972e03c40d78155178a2da20aac0f102aa206c1e181ae82ab17640d781551736189c1418b58835f05545cd942709ae2ccc0d789b319560a4c47c820318221652149c1551736005ca1341afa84e3204a13815517362c140d78b6909ae2ccc0798b1d0746005c7858a3f0e6e2dda0d7c4d716662c140aa8b9b284e1bbc1498b1d07464fb45c182291baa107420d81af1c8e2d620d7cae114d22aa43c5878d11ca1a5c42181af1ef6343465591ce8527509c07883d31502016c14944d789ae03c432dc3c91ca1135e07883c9199a135a18ac3150ec237ea26bcb5902aa2e6c5b4828387fa224c5c1415598ce03c639e942702aa03c426b887321161c941de91290c8a4ef20aac4d702aa2ddc2e68b690c2e3eca078cb6901e226f41418b0487eb343464983f50dd10a0e39e942717061c8c5ac8725163a1fdc26b828316660edc21d815c81e31cf45b4942717061c8c39284d702aa269459989bd172e2aa45348ae116ee2c745ac8b05098a1f2c6868c93131e3fbc2f486c70d92039c44185e301e2196c45547cb8e7a509c3928b1d0e462d644de8b05009e2e0c26284d702aa2ddc5cb8783121a25c428a85110f961f1c26f88f52862090c13c821d087637fa4dec4d7026221cc63649af9eba2f2a4d2c73d284e1c943918b69163a2e0c5ac82830b962c1225bc86502aa35fc1e684b70b2e1f6c67187ba92bb194c8b147bb9b423c8c16e83d68e7b2e743c184d708b63812322c33f15ea1eec22c827289af25743228b8317361c9439e8b590ef2037c9f686ef09ae19448bb942289af2e5c0228b9d0f1a2c745708aa9104a288c65589b9134a2c1472689ad09ad26965cb889316d201145ce8b1d04622ccc1148bd923324ef24aec64527da1c9439e8b9717362e0c5ac8b1d12ba2c144d280bb20262da46678e2c934b2ddc5ce9013218220945798a2292bb2e5c5c18b7716b21e0c4ae8b3307462adc1018f43134925765cb8b7716b225744d2cb9d1347195c41286911d0d25765bb8d6f2026209450f8e2b1e82185c5b446458e7a2e5c5ac8b9b284e3cac39a83d312ba19145c189a5117a2da24aecf2b172a384c45ec6171d351cf65cb93ed0e462e6c79594270e5e2e745c18b8d163a01145bb8527143e25cc3738e6b043a2ccc19f83b72a1234e43108627149d13fe81494fe87cb0f940cac1950cea541a1f2c8bd0ca219dc966873d05be2a4c0138617025a369c61785a70d460f9427f92f71d3d1cf65d08045174640142a88d85067e1e0c5378e7f0d1a1cf461748bd804e22f4802855129e63f449cb48bd85be01145d191770d064bdc6e594e28d070b7c5499092832b0d1c80281948aff01142668805140e321c5048cab1a1a205474e84a10eb2209c47c840f083248a419f857f172a1e2c72f83b10d06159493686ec8d0701145ca8fb91d8115fe19f8cf3043a4f12266cf651725065677e8a93180e061c698864d22d2006c9f98f0e801f26f44ba86170c3e186c007825b13ce185c30d861f12ea)) (q (ReplayFast.packedGroup 6 0x32ac47c8079082a20a432882511a260cd42da91b906d916d665588f90eae10544148651029a38d42b48fbd18ee02ec4a08335005e088c457888d123e238c8ee8a93018205d4049844b053e4b9a222c2511956105422294c727f631dc1f28b788b37024c0ba4445995610544148c770ca223e43ab825116e64fec0a6806725ee1a0c8bb4251995624cc12880371956105441083d911f21d5c5b294c719822dac368879910ee1c74222874e84a332ac4108a011d4d02ee2da8ad104a22ba468986df017630ec10e82fd1b2a2b0217ec59b0e560f4c19786250c420bf236fccab15ca23e4311c75915b102ee43b80bb15e2337c03340bb817615cc55e83a3158109466898415066a188c0718369074e2af4031805f0112022c03080871b520db4111821d074226fc56088010b6a2b4453e8a3d128232ac47c88290eae01e43ac86df0ca22b944c7832f04a22b5431790850e77246c8ee4251829a0674080825105211ad63ac89e68c4716d45688cab082a20a432885fb0bfe12cc31185fb074e186455e4623900e283c6ba861520dd16d6655893283fb1b7c0fe4587893244f22bfc6ed0dce130c8259125134a0b146eb4565867e2b3c91190c88abf200c5048c9317e23b7c88891708a7f13448f985fc8a67011412d8573008a096c1e0826d0a661c9401b92cd152614fc59d8ba30e5e2d842de8677175219d43289507169e04ac3468c788a7f08e419f83830a7340140504533808a096c1368539259a19d44cf85328a73011412d80370da229da299c04504b609b45d183c11716194433b92cd178a4bdc5498ba900b6040c1948b9505321b1410e8bd88a4315cc12d44e98052006a1b1c25b164a0e945d3435b86b639120e1c185180906763908074815b16d434786b680df104c8ee406b974e2e8c4018a091a1a099c37386e5043a01bc03585af0b7a16d40ce836316c212cc10e8ba7100628446828a0919262bc453c8ab90452088c59280ad0bb212fc14285e717e221fc407889f00aa070c58680570a71070e0f5873a815b2c941a88b61031e12cc4018a11137234145078c0f15e22ae45b880ad0c5618544a285fd1b4219fc071832903862c3482981eb179a0e9c4c28693028e2e5402a852b0ef5070e2bf805709be2fd2056cb7f0cee3e7405686230d1a462c586419d974616f45b084b30ca219a44a28b7080d72e9c5d188031412343437284b30dce087450889b900d619440ce86590cd21afc5bf8b710d1a3e741418619132d01ae4018a0f1dc61f344f382ed00d6282468686e7043a28444dc8c9315e229e455c86c10d6e07ac0f38587161a02645df8929062e3b441108b3b08760f1c1c3810d1c1e45445b8406f97462e9c4018a091a1a1b9c10e86e5142226e45078ee315e22ae4274806f0aae15942af90eb10ae1b044f3858703860bb404c8929062e3b449e38b3a89d32e9c5d188031412343437284b30dce08745088d05141e3b8c649826715e229e455c84e90452088c1158b2510ba375c45585af0b7a16d44b288a116c201542908b71097e0a1487885e70d6a139c29f8b950e4e13d42998057161a1cee1d381468a7f2404607852b150514e630e85310a7213d403a45218b7a2d8453c8af1115625842598803141e303c2ec84c9092a14fc0718521161a15fc31183291b4217da2bfc3d100ae39bc14787270486332c5ca4521900628446828a0f074e16f45b08a791572050c0a3811903d23bdc2958985172913a65d3880314123434373821d04ce0d8e59d8283887609c619f93c484cf2e8c5d48b8b0eb22b7c5048cab04ce39d4838426797462e2c56f8a111372283c7718a091a2632ac6868ba90eb22e9c5788a791572099c5b085bd050609c459d852106c64e2c768911b10b90d8e3ac8dfb05da1b1477a83dd0cd6375c44689fb13c6449447782290f2e255404a858703da343a138cba917462e2c3ac8adf141e3b8c5d3826716c20a0c6fd8a09195635d468682710d862e74804833f183909c61768ba30b7a2ea43ac8f9316fe2bc453c938b0dca446c16184b309724dc45868363169e33d469489fb12ca0ea4138857f0a261bbc2c984e886c7087439d426797522e8c5c5875915be28246558f9316fe34345d3836304cd1cee1d88d5086c72ea43ac861506c64e2c372821d096636742fb43638c2a1b1477a8b95173a19444c289450bf64024268925484cf2e2c56f8a111a0a283c5048ba917461d646558b3b0a0217647718d0d174e2bc453c83630452099c5924521883a19b441643639c221bb441288270d8e19b4335841b1f49099e5d48ba30eb232ac59d88f9169e3e4c5bf8d0d174e293c5868fbd173a0d8c70886ed18661b0c2598b950a42099a1b1c26517522cec2808af114f20e9c71a87591dea209c33583631156217445086b50e75293e5d48ba30eb232ac59d88f9169e0f44912421b88a23adc2a4821a947f32ac7564a139db23e4a4f3c80318fa1f524e3c6c9067623da103c259052106d66498207133505e60dc81b502f2154407049bdaa0a53bc1cc49a58336067c0a348f1820217f232dc0250db2154a113c6eb0eb24e5441240c78792096c32d8723006e23c411d8a01067e23d40638227155a29b45728b1f170a309c5bc8b8f047e173436284331c5226cc4e78a2b135a2f341238a1b17bd089e01b8351044e2b645b98b811632) (q (ReplayFast.packedGroup 6 0x5d60038d7a812705d436b86d9030e065c04992b3259a4b8415741978dae1b640c387fd0e961524970840a82eb05d410d81970a92153c97081c30035065e75982ce82eb0d3c1a68551059d053607985b881273acc4fe404d84b6024c5d88b95009a14845ce8ba30126096c26c8c2d0e5e2ea45c58b610eb21b140a685330bee18cc72c87831b1105362908ba304b6013426c872f16c216f45c586c5185a2ea43ac826514f22ae45788b7f1aa6149c46a8f69138a121450c87890f0e130c25c89ef12ae37ec09dc2c310ba0c5c4918db7116614f40b486930c710136026809325ea096a026c13b0a422e8c049825b0e5e1c945c58b61006e01345bf8a1f0a4e0f4c6508ba882772dc42908ba30126096c59d8c91079a33f401b8ca10d5504d602d8dac81f330c432383430a920292049c0930bb2365a049c61b0c3e2d845b8825b14f22ae45788b0d0126062c0008873171617245bf880f10662e8c5ce8ce11e8216f47908b95132626644ce8e2b21fa1b146de8f1b09c2138c4ab8d75126a2d3c64d87570eb61d7428a87db106e2cec094840f01e6088c1b49091027604d4458863b117247b2049c05b16e239d45d48b6104b62e2c0468893174502361e98877065e1cac6598f4b0532082412040098aa20d3a003c25105fa001c5d380091a26105419a836306d203e459290c7137e00bc0cb80bb195623e47da88288013024c13280f9005e02ec4a08cab082a0cd463b88f910520b2c2b4888d0dbe238c4c7808d001200340fd8eee812732ac67a408d9956105441480f912824b9c9e681fb0c5e0022003ccab082a20a43368cab11f21054414856901f20b2c01780bb12820cd444688af11c6247c03382650dbe263c003814d001200340fd83e707da112c0ba400981f232ac47c82cb082a20a42b480bb005e22bc48f888d11c6250419a91dd01a205d404981c70d9d001e003808d001231dc21641fd8772081a0a6c0f9195623e41658415105215a401780bb088a17ca07ccd13066a10541b68cab1052068447c85690eae07f40168f1d04a202ec4a08079040a1774064829b01f20e9c1d18b87164238d4457891f029a477400882c10c5640ea160c8e91bad053644688e30ca2059c317817516f606f40a69169063a225c0968eae853732ac20a882911f215a417e80bb12820cd446188c911ba223471a82c1231a2e2c1f6844b0c5e05d2102cd13066a10541b68cab1052068447c8569005a3c7412880bb131e08141d380e515622e1c8929060840b0cd44c78cab11f201e4689841506da20a40d0856903fa00b478e819705fa094405d894106a20a6c5c38aa117163a041d282c1231a2acc76483ed1702031436686cb110e222c47188c9123e081490580f8853732ac20a8829034223e42b4802d0176250419a8e35139a223445788e31192247c42591dd0cba166a0fecd13066a10541b6802d1e3a065c12880bb128232ac5cf8aad11f220a41d3856903422e143bd888d115e375c464891f10961774076829a832f094405d89411a2632ac20a833511f220a41ee85690d0617640cb862b0cc607f478e836d005a223445788c9123e212c1d3903a83fb065c4a08cab082a0bf41ee882911f215a405d8663005e22bc48f82f10c5e23fc19a8351131e3be40fe419785fa0d4477c87970e8a32ac47c8759082a20a41ee8941032d1e5e655825111f21d645c34683995602ec128882d14e20bf45b68747122e23747568ba70d06105441488f91282344c19a8f050f2e0db42ee80ed0b36263c10283e8905b1a0c65582fd11f21d641ee8415105225043a2882d16e23c140cbc797032e340417881fb23ee246a3cbc02f195623e43ac8415105215a41ee80bb12820cd444688af0dbe238c47f891f131e08bc17880d10f2d20b63a2802f195623e43ac8415105215a41ee80bb1282344c19a8ead0e8e22bc46e891711fe0bc42cd8369074a08bc006879783f652822cdccab1d5a105441488f912820cd42ee80ed131e05d40e3859a8e8b32ac20a82fd1052194447c85690eae0f7405d89411a260cd41a88f1d06da0e841d283a7005a0684559888d115e22ac47188c9123e212c2ee80ed131e166c223820515722e745bf814d020e3d849188b94840b112422582050e89166e97393cd0b360812341ccab082a094417e882911f215a41ee80bb1282344c19a862b2416198c5148b7114b22a6444688af1156232448f8f05088a3c741b683a71095111665584151052198c47c85690176250419a84450d051b3e8df92e685e3105419a83e91a020bc48df46838dbe263a2dacab114e22f02222c62f210a07ec68042fd808a32ac20a88291fea011417e886f195623e4799807885fb32ac20a88f90eb216d214dd125131d094617e8cab11f201e4341894104a210544148651053611143ac86cf16e51dee71a876117091b7e16588fd03f90a6e4358f130f36216c22392e7053648ec8bb4683808a0bf617e8b8b19561484a638ba282a749640a945b598ee2de2222c6cf16f10bf665584151052194447c85690eae3ef463b84450f8a094405d8d13066a0bf45b98a6110ee3a04165836d01c617fc06f8c6485fb32ac47c8415105215a47de8c77088a094405d8e350b6a2974457888d10ee247c4648683043a08a417e8b168d0717644a08d13082a0cd478e836d10960e8c66f8b168b6b) (ReplayFast.packedGroup 6 0x20dc3ab89e6829f053c73e40f981f209e656283a7157a502c0d7c08b0112021c031805f016e01843468a3315a2049c86c86130c3a36a426f8acd112a4a5a0cec0b3016e323441440f981f2012c4d58ac081f3012c56083a1033a06bc57680b3016e0bf432886570cce2b545688803142226e457086bf0d1a03e20d7c32f1efa10ec43a8d83092211649a0419d95e2012c560832f07420cfc0d78aed050610ec69588751b0608e467b820f10a2170c0ce41af80962b0407f80b3016e200c5078a111aea26e483786c10966199c9b88ad0833b20040258ac10fde1fcc3c1819d1db62b520a7c78300962b0405880b70f0a2b8456e82590da21c6c44284df0e4e47ea04ec09d020d04f6167810680970abc574804b07522af41d28ac504f20e840a78265159e049c2b287bf041206bc57682cb15c1012e1578ae9100a283c4888265027a0ec4025413d87c62af405a80b1055e2ba415d8aed100a283c488827d04862844682829b043a02cc1f68ac903f62b1419f83970736046409e80e308dd0fb61a392dc87c702d405882af15d20aec5768805141e244413e824307762b3c9128ac503f62b2215dc2af15d218c41f18ac5087602c41578ae9067e0aec10e80b306fe0e141da80e31a122af21f1c26506a20f8c507891100950f8e157919686d308a465f434382320f8a18ec65705fb3954a3342af855e0d0c57842af855e2bb418e8ad1029e00dc56a85cd06d22b340008265146a2b1432982fd15b10f9e0978c0c863b0abc576831d0c2e3ce218ecac507ce2af41d1831c87cf0da456680b1016e0f9c81a851287cf02cc05b8d75136e28cc35f431d86d2053c05880b3157a185c3b7831d181a25e408c8d0286d30abc576834315e221940228deb00022b9405a80b3016e0da43c180f11c0a3c5434683e715a2194c4f98757106e42ec0418c1f0ea20fcc95543e7855e2bb41a18af106d200048c080f086d30abc576834315e237ac0008ae51cfa27dc4dc836920be2b421b4c0b3016e194c360434386862b621b1c69120f90d0e043808900c2022c02f8063029e3b041578aed00022b943c28e7d13da321c4f88e4912e60994601824306862b140338e6b15921d5c7f6434398d249c2157c2af15ca021c04480610116017c031814f1d820d0c578834d8dd62b621a1c8411bd60abc5728343136632ac2938ad8868721046f5865728cd0c76822906e85fb021c04480610116017c031814f1d821b148c242af90ee053c05982fd158a3a3456682af20de12cc8448327157a2b4401b80f315aa366c6e09208855f021c04480610116017c03182fd158a25c44bc800711322b241de844f234236a412182ae85fb21dc0a7833f18ca503c39482fd08b60f2441080d312ea2b4401b946715aa09be2e6826e85fb0cfc1e4826524e2339467780d30fb90bc61a08dff24e2082413180ab0606135a0a7c08b0112021c031805f00c2053c7bd42cf89a217da13cc3a5067e2b1212dcad50d222bc20d7c3a108760dfa0a7c25b15da053c13c81af15d21b44165c803142226e483d94670d1a194432b90b915a906be05a80b7079206bc62a881b15ca0b2c4db8ee30c461f52165c97528cd09e612d8aed016a022c044808700c6017c05b806105962b946d487590faa096c5768ac500c2018c04380890116017c6d48229029e1b4405a80b113e227bc48780bb1b7e09e456483a104862bac10791a085972b64562825b15da053c7ec8243055e243405d94ed15910b0e7e780da855f08a405a80b104f10a6e4028c6f0575096e0a7825b18ce2ba212dc6d104b60e9414d425b84b62b9413280b5016e20145078a111dc624444dc87d500961d5c21d883d0ca2519a12dc14f10ea094636887990ed61d343f4856b03bf2224752414f829e0944574414f83be053c1d086d104ca0ea41d28abd158a10ec7be8439067e0dfc5e78f4f0136096c133870525790946368825105373b3c5624251829e0e8c2e58abc83bf053c0308063010e0224045805f1b521b4405a8aed03be2ba438e872315ca2b343ac8dfb13de27dc65589b90a4e2b5441286510ffe0a6c5628251068e2b2214dc343185241ea0efc3a9074a2af4562833f1e9e2bb44018a11137241eca33868d0ca2195c3338ad515a2351c452414f855e2ba43918acd0e3a2b940308063010e0224045805f1b5209940a7804b1226243c4bb89f120de131456881df25de2bb20a7c2af15d21c8c566871d15ca018403180870112022c02f8da9016a02c405b814f048609f4489890f12ee27c483784c515a24bbc7e58aec829f0abc5748723159a1c7457286d1016202dc0a78913121e25dc4f8851309be0a6a0a7c2af15d21c8c56682bb043a053a0efc0b5016e3f2a0a7c0b1016602dc19f8dff24e20edc62381df0706046413384df0a2625e446d8145157a053c7aa8c3e855f018403180870112022c02f8da904ca02d40588805141e24446ba804b04fa0aec121821d067e0b2c57282c3055e0e12165c6d1016202dc3cc871f23fa1c6a161c0b5016e10ec35a8aec85831b4427d871b0c16386c30742af86fe038c05880b3101228446828147078e2af214dcc971cf9099e368871b26720e6a12dc6d10e0e097c1308049003615343a642419be20c5a10dc5ff0966214a103c04d04cd0816362938a83f7001c55d41c3867e475a0cbd20f0d75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ad4401803d0086283c6ba85130b5e14442598911141232ac020827d02ee08b454483690ca22094371931d06862a149b88a8c86d30a6c07c8ab1007e17dc2ff861901c6341c542427d81862a943cc8aa882ef03e45588041007a1fa43f6831108f20cbc544827d074a05dc546434381f22ac41d28342869b094454a4323853603e45588323069a2a241d483a5150a12ec546434d81862a94116834d086e2a121a6c0f91562030c55283a7151a10ec05d432395420d3454680f91562010401e832306d22a22191c29b01862a9466b8aad04a20c8a1a6c0f9156200f401f834d150a3df4071880a869b12ec14d434381f22ac4020803d197d0bf636a8fc885372a8454c80f915620a6c54480c3154a200c5078d7505fa0c8e54a831d89ea1c9c1dc8c0120c6382428f42fd807a010c8ae42af9e9e1e946ac429b85362ae407c8ab101862a9415783a9074a2a145468ced19de4b9454e42af81f22ac440282651532284468282af151a0bf4542922715220a6c0338ab885fb00f401f8ff0855f00f40208a0f122209ec10e8a111a0a28246558a9901f22ac40618aa5007e0ec41418ab5055e2a746768a850286038c1c3840f1ba10abe19f8a991bca482a14dc0c3265e2a92128c0f9055e2ac2116c0f91562030c55287210e4e0a6c556418d8e4e13d430e84a282e3094407cc0c3154a03e46708171150a030c55280f922322a545508a89031a185c54c8577151a2304554418d81862a9407c9119152a2a840b88a851a2a2a341d19043121a34341de8cd1153203cc28241718186172c55240f990e62a8407c86170c362a5455a8a990cce224c0b840f982e2030c5528537152a2ad455087590f8a030c55291a712e21c3c65589f1104a49e46fe865115321e0c07891770da20632061c0c30d8a2a82061c0f9045a48744e789d71a1a226417e831d1512030c82183a319ba2a1218ed21d154227544bb80f9045a0f047c48a9501f208b401e804306390bf690e8aa113aa25dc07c822d007a010c54682fd23e20f3454a831d99a2457454c42fd81f22a3490e8aa1139e343411686ef076e34541658cd10c36087454c8c3515290b2e73683b719a22afa15dcf49071d0abe280829b900631c48d34279877e35f20bbc3a902ed08b611680f99562010402180f884d71e0c641425b81c6050c542425190062ac20a7ce73029e13b4083422d82e2094455c8aa10dd608b2128caa10082010c022886510d62a7455a8aad0a4e287c7248cca845b21cc55a417799de2a120b8c877155903e61918aa08187030c5568aa10dde2a2439a90431cd60e8c3ac8a85205a2ad2061caa10d8a1ca43958a951512410c1d18229186a21dc8c740bb867e096499983b300ca3f247178380816f0acc155818102ee151c042408b8ed6000443a8c43166e02ec06180b7011620da061c76b10ea20dc3cc876b0da21d3443a8c1f111102ee0008b86816f00043b5887516ba20dc00088751ece2db42628b910d8a1dac6218b370f8a10ac5a58c21066a02242e680bb016e0cbc47b8b211382389205dc88910ea3c1a05bc04b000210ac5a587c51112308404488751ece2db42e6876b18862cdc19a8557081e2e4426286c514e22ac405b9407174e1e0c83488f70ff6273c4e08947182a1bd437b86e909c207e4115909102e245ac1f4408b91121dac00085c7170e022c590872d20c902de21e8889085621d43b5879b2922307c986408b8452022c00088751ece2db43e28c21011217342158b4b066a23dc49588890b8e00042158b4b066a103c43a8f6716da1dac135836d1612038c30e847f1dfd02c639691c6811721d400086c517222e6438f825081132de40008b7a810f3a9c20a8a1f125e486a031ca0511ce1d3a030c52716a9017e337905880ab012c015893700a9012e043808900c2022c02f806301622ba40258ac107a602dc5788deb10da36a47c48acd19a22b4426286530b9a3c6483740b781762bb40258ac101622ba405b857315c902de043808900c2022c02f8063016e0d3476040bb80962b040588ae907a6022c044808700c6017c0308001185a062c7bb8ae51b522b4456a8a5f159902de0258ac10162320457440b588563a92059c17b010902c60258ac10772030c56280b5016202cc05b8aed0176201c5648a1111be48946828342816f02d44038a11137203e405b8ae4817702d405d8906835f2a3c29f419d8772477a0a7c127258e312c86d80fb8b4e083a05bc0b3016e053c35f919315e103e64dc80b3016e21d407c8abd035e1afa07cc9b91a0a030c56280b5016202cc05b81470d7e03cc3468ad11d86372412d40c380962b04058808b0112021c031805f016e01841d9833f018603fc5668279141e35d428a84b31b5203e4568914b021a17fc207843b0ca2067457640c395b22af41a880b50162021c059805f045a2b3407c8809142234140a3814501f6030c462811c845b2af405a80b1016614044048a09141e28446868c0f1a0a051c0a280c3010e0224030808b00be018c0258ac102320194760835114fa28f408e8ca7119a234412188fb084625ac66584e70022125411686e884f302d440340f9816a02c405b84c5132a202205ac0f915ca09e457680b510d22bc40a7c14f1ad509e607c8ae5063a200c6f58a0f029f3b8c6ba814e816b02d421d8278816b03e457280b5016e) (ReplayFast.packedGroup 6 0x45d4375881b16a61c8c5ba445f809a2dcc30f85cb1ab62dd437584b6879b0f3497181d5876e07548c443cd965a0f345a9861b1f650f3605e8b1716e615dc9718afe817b0f3405e865118a10f361e68a0101790f369fe8c2d0c2e2df45d88b7508be12da05ec0bd16c64ff443b83cd017a2d8c271825716e9138e5bc845f96e61bac436804c879b21cc5be40bd879a2bfc05e8f9f16a6117c2ec8ad722e902f605e84b790ee2de205ec3cd15fe12dc05e8b52896f117c2ec916c88bf21cc1e68f2715fd0f362718b2d0be22df480b84e3165a17c45be880101120f345b98b750d8a3ddc5a9845f009a1e1489087570fb5117e2718b2d10a61a342f88b7d0002117c25b485396ea214c4da85f116fa200404484e3165a0f347bb8a1c90a72dcc36284e3165a0f344b98e2b1eee28e45a945f189c62cb42f88b530c3633f22f8c5f10ae62de22f8cb731042176470e44e396e603cc90c8b531c42138c4298b7c89c72dcc079921916a638844cc8bff0ae62de45bb8c93136635d44c98c37190e1314132880110e633842f88b7514c63b8410186c5009a138c37489ad1806088c72f884090a738ac50f857316e6495c5bc484ba15a289c72f477388b63b0c61f8e05071e18141858db08be32dec245cebd1fda15f42278d4286630cc45cc41a7808a1bfc20281a70be10cc64348839106e3de43b981b308b6122c24690dd07720cc2221c1b708860e02420c2fb120a092a048c09118462f32322c88927590a1e8ac8a0b130a1c7c3d18c4883ab00041db828310e607541438644906736e4416c96905f52066882896f1aea321c4db8ae318b11fa67248ee31806522c3f4892c902f402429c480f820e04b48de480b86821ffa153c2a70a791fee8dd86ac8fe71ab45d747e985d21a0a325c6a92521155691f867f0bf513be36887ad0ea90dde41794dd179d0d9636984ee85c733dc41f8da1065a0f5a153c97d05f90a361b288370cfe222208ac6d90ea5023e0788b98810302ac1dc820f1aa900960128081022a154436b808f259a0aaca3d82e3237500960408025030a029c1a38463239905e6747815980f22092040c185010243841a78463225902a65d38b8b18b62e52040c081069e078c0f0828d02f2023a040c34f01520a9c0f1828d011e15540408185081a35a41088fcd030a4e142ff81e103c605641bb839c82b306149c285f70bfe07840f18ac302b20e720bcc185080e44b42a4864b02f20212025c39b0732090c025463d8c7a18e428f865904a101064da80408fbb3e9c5b3404b888e012a3e5c32304191e6e5c2800117111e5e16e820c827708a46868cab1a26473c1b5825101ca0d0a025ce4b24e900f601e804b027516d602585b48eff012c740457f809600f42bf455f807a012c2af41b5809600f40da477b807a012c6c9435d807a012c1ae42f3809600f4179473780961cda3a5c03d0096299a3a3c04b007a38f23a2c03d0096236238dc04b007a3b72286c03d0096143218fc04b063d1c1e0258f868e0b00f469246f3807a012c87a46df807a012c5f146cf807a012c8b8401f8096007a35ac04b007a23ca355c04b0e8d1a6e0258de88d07012c4fd466f8096439a112c04b0449198e01e877e8c67012c01e88ba850b012c01e82848a5300f402585288a3b012c01e851c8c63012c850462f807a262a2fcc04b007a17e2311c04b007a36ea2f9c03d009642422eec03d2249166e025803d0d3515ae02592d68a6700f4025925e8a5f012c01e915e8a4300f4025904c8a3f00f4842451980963c02279c03d215512ee01e804b1481128e01e804b14a5125602586f2892300f402588e488ff00f48a84479807a43c2237c04b21f5111601e90a8888300f40259130886f012c01e9134885b00f4025916a8847012c01e90a687e700f4025919c87d300f476343e3807a411a009c03d00250da601e887e869b00f402590c2868700f44414323807a21ea17ec03d00962efa17dc03d009622da16ec04b007a22ca168c03d0096223a14dc03d009622b204cc03d0096026213ec04b1119096e02588ae80e3012c0384251809622aa116c04b17b908360258dd683fb2c6c58c86eb163d005e00b8e92833b2df45c48b6f0b9a327464d4177902e206430d873482e31cb4297406b972a2e2c362806a82a3011421d88690f9503e60f8812502bd030e21d8519007e1102021c2fb05a1010601e8f83189e3c9201fc49105ba146201ec041007a0e8401f80f91562030c552833f00862a141d48a890146096405484f304ce2aa2021c04105362f5401f4041807a0e8401f80f91562030c5528a8d074a0e9c5448a850e4e015c1a582591e1a0bf414a403d807a00fc5508323156a03e455880c3154a05443ac8015155900f614d80c3154a00fc505868d09ea03e45588323156a06745038c87141e24445048cab008200f47c98a9d008a1f0c55c8827108a103c3c184af1512410c65f8a8d043a09c201fc17100860a6c0bb8a8d069a2ab401f83a1067e40c46c88aa8807f28446828a0f1222030c5528043053605dc54684b11512010401e827b043a0a6c0bb8a8d007a00fc1d8811f04b635b20cec0f9236d05de1a68aad02ee2a2419780c3154a1c841a8804303fa067410688e682ef03e455883a5101203e455883a5141e24448214043952a09445568a95154203e4558829b0646)) (q (ReplayFast.packedGroup 6 0x46044a789df0eae063c38b903f02962d6c5c78627170a43446a28c13186612cc25c8223045617fc106825101c60c8c28f833905e5002633b89df02fe44fc00485a282672cd48b28edb165a04cc3ab824e80e7024c0b08f6723024bbc66b807307e20bc48b28edb16590bc666b92ef1ece46040b0809300e60fc44018a09140e28446868d13190e26e41788a6d16b62c1c5c7862716922de465d8a1b074e2f34868833508464b4c5c242f19ece4604977809319ae058403983f105e211ec1bb819100b61cc40a58757090220f43288ee686ef0ddc5a243f180b62e7c5ae8b9116f61a442de8785217a21143288a2f1dc637f43e98757062220f421e847d0e624984a0e40738126058402d92ef19ae19dc03989df107a063c3ab83f114e22e7c5ae8b3717222e1c5a587850d8a37f44f889ed12e6392464390f92356305442384c308450fc64018a0f1dc6126c1f8824f1669126e59e8b490c022d121f8c8031412343481f8a07190e283c7718d13066a0fc45ad8b07171e2e147dc8a1b074e434c60992d305ba130c10643f187e20e9c57d860116050fc67828e5f1f72447416e892307e21f3c3ea87850b7a2d5a1f8c3f104810bc65a98b7516f62cb457f8b410b7a1e1476683a71e0a34445078a0719161a5c34a8ee3190e112416e948b0fa6248c12040739ece20c4039888908fa10fc9778cd700ea152495984811b4647943df42178856253c099865116a62bfc2de8e608297335c7b3809325de200c5078ee3049e1cc40b0805b2302085c0a5848108f60bc40a54481887a120423e926088f72d5c1bbc7851db50bc64018a07190e16f43488cbb13ce348c22383b91f31093e59491651bf9085e3158bb31d162c0a0a5c3a710062824686903f14223414689814b16ae2e0458d85bd0452013c4f389550afd052e3158e8b209239ac5f3409382c2016c8c092ef19ae2e8c59d8b0d01262dfc0a582170eae01aa10bd2ef23022e9c5ca8b611d9a28444dc8a0f181e35d477183a719ae2e8c2de8a79129e19446d0867f1cae02b436082b905561a4c0f58217164a44145c5806b09861ad41168528842f0ae45d38b951d9a283c6078a091a2634345d18a790c8a08744aa8b8b00d61b148b3875b0d35024e97791811ece335c03a806b0eae04cc049843d090211f493083fe82c3335c07c414ba3024bbc66b8ba716fe2d3c0948b3b172a200c5048d0d1a26427407c8b0d074e377c0a586510caa2e5453c8ba7171601ac36292d30eae42c4128883d0baa0d0c207822306cd052e9779181174e2d844018a091a262cec66b8b9516fe03e458683a7169e377c50889b9141e303c7718a791cae02b4349904900d60c7c35a878905b905263c28bea82032e7c5bc8edb174503e67b3918125de18641bb810105e205246d0867f0cee20c40a580f907fe538c3288191283a2cf42f78e5682970aaca3d8553254615343fd860a82033d9c30c8377230205844a7842b1b4219fc33b82a90556052c1a7810126d2101423d847702bd052e30c84d109da1b5c15292050a5a1fec0a5853082c318640b08b2716921d047b3861906ee085c08581010552160a10bd181169e186424d8b410d224bbc5a58f6706ee17ec1549369130a2d143c28d11074a423458841499ece0ddc41e847308fa3d5a07cc2f101f220f42fb85fb1112134c2b681010ea6085c3ff40f987a20bc424d91811ece368433f82a910620ca407c85f502020a94127801b0d5a4f9c75b82e52546052430842a589ee3dba07cc3d1240a03e415284a517690a969b48553054a006c75c860c85e31b5c36c81010aaa23c20b0c3d90936144c1e88057096e2f3c2c182a902c21b5c178458393be42cc44441618cfe0aa42968583240a058426893688b0704042768bf48a2746040c844b7821612da24dc677101a126ca86434b8696276a009c7f7066e0ce4374801328e5138e3408cf6855319fc6d086770552196a193c3a5064d12de1e88ae6891f0c6412d8928879b39c44024327845232a2178d3690b3d0b0e348868d1d8a2d8a0d9c0bd10062dea09dc0bd16f62df45008ef4824326bc41b40bd80f6298c5bb4089877a237c22782c3230501ee05e807b040606440908b79079a034c5b1407b82422de405e807b165a3154212844f05e101ee1e68b6302422de47888b53017a2c5c43b908b15fe013c5b9880101122df452e822907462ddc09d8973121e24bc13d827f00f6090c39b8e6b0e7a2dd209dc3cd16c604845bc887721162bfc05e8b1707462dcc1148f1116a6013c400808916fa297450f8e351f7a493c11689251ac62434686916702761ba4259832682770e8c3fb86c90275048602680bd024231345b9804d03662df43758b75062b53b45bb4121809a2dcc0d98b7d0dd62dd41e68b63017a0f245458a8110162d4c05e805d009a06cc5be83cd16c6080c2de8b730eb202f458b8a5d0c2e048457f804f062a32ac41284a119ea1944335822d109617dc259851512de1c3c64389f11f7237f422fc78b05f90c5602785bd12e226cc4f785131bfa0c5485684df0b26123c24841b3879a2d8c9778b768187000443983c90876030c8a281b317950f362ec83cd16fa117c57f8a0116e602f458b83bd096e3a341ac8b5316ea13142bb8b2d157e087463989c917fe328c51085ed0b0620a225bcb7d009a02f45b98b79001e) (ReplayFast.packedGroup 6 0x3e007804d0bb2199c8be85730e3a00dc05e8691018e064403040c7809a1764007917d0e3a00dc05e86910b9a1ca42b98877077a2084333833f04de1aec0f29161018e085c9388447109228b451580d51c5632ac4c68e290bc6209441486350ab61b741668160818f003c8be871d0ae621dc16540898d22321c4ab88491f06286c31b81c70e8901862ec820324ca02f42e688770112103c9058e7f1432321c4ab88491f0618d431b81c70b1e1d12007c04d10421764333811306a20cfc1db816f006e02f4348800f18be3ddc101917f00c22f8450d884904de112422590bd0d7643bc16e8a6d184e2e140f5820d0eca3ba2007c037018e003c39a8d4882df172c0898e15118201e4078804d0cce176434383ac8227199c2ec811302de287c5118e2b1372089c2e588a70e920784026422782de28646438a1f1c56044c02685d9006e02f438c85cd0d2208cc732860682df044c113816f0467489c35342278cce05643688efd0076080a0b7c04d0cce20842ec8829081e00dc05e85cd0d2248a44ac90e92282264c8c189571d05044e02688210bb2199c1e08f770466209441482cd02de044c01b80bd0d22089c5ab8b5b16522bec3c28cad2281089e02685d9006e02f434885cd0cce089c5368b8f184e1c644c98c931c56321c4d9849514363e0c4d682dc844f39344da8e2b217a181a0b7c8210bb2013433385cb004e05bc1138b55209209b685e8b80846701342ec8a23137208cc2e5802702de45fc47a8e4c8467288c4dc8a1f1c5601342ec8113006e078605e87190f621a448a092a880c3199c5168a2b146238ac65589b912ba3934030418181e2226c0ac416196aa2984726877e8297230401b40eb9e8621b41de80eb07da237c2d5910080f71064211404b802a2e6a01cc04b1d1a012c01c8b6f171205845d48ba10c3614dc5c9803718b223d40a5807b140228b4063921312e6033c639414ba432012a081c181080d0356515898d145a38ac32f85e7032618da025c16100722e245af80d500f6052c0258103033b21dc736404b833a07841a3804a83c3040c1e1819d00ba187c09390c9176a43641cd823324f506760b080d500f62d7c01c8b8902963864081cb9b00722dbc0b080d500f6173464e8b5f17122ea4585805b033a2ce445480f30bd2264c61b8103172616e45a681e10486300c0468ba083c30f041f64103899e0d24081419d96be00e40b080d500f62e240ce8c55029506761db803916de058406a807b0b9a32745c48ba917261b141fa89cf03c20674a0c8243180615cc5d0419d81aa00e45c98b890d8a06720f0c0d500722e4c5c483b70d8a2afc0cec21d140206720a9d1ad1c0105265b78a011e81035601c816101aa09b43a440d5a4ca00dc06a82df04b21c9476484cf0da216640a48de303c2054c378426d807200dc4608b9a82972e845b78a0110c20aa201cd0870071032e68b82dd277500e606586171762032c1de8ccd007213ec99d8709020e0e5a01cc1610072032c27f83bd199a185c61f8b0b00b2385c5af8df71712182c30781e104da0b5409686d30296006c35682610c7e0b0494d414b8da62c8c027946f2036090c2598c5d029509b622b8033041e1eb471d4253a97a028206fc4c90dd1032e0b08ba904a645fc310803901be01640658b8917422e4c2668c59145a39246748c0309be090c625860b187e0ef41f6812f27be1ab419f859d1eaa4004801949f0f51094e06f8b2302c2032c5c98ba100722c2c5d48df711ea09ea06fc26502c2032c03d8b8917422e4c2668ba914ea0f4c06f8b5f1bee23d462c90bd145a28bc32c86550fd1037e3108f72819705845d480cb22fe1884908816101be4f540ca8b9a83eb0854151826281bf372c5cd40cb8a0200e430b83cf001709b426c8a930016424c06f83e709a626047e0878103ea0204734400b8c2e45dc005876e807300e4129816101961cac2668ba1172618945c48ba921b22ed434684df13a1012e0b093d480730f0c5e281611752012c2418039068e1c0c1f6404b8c4a503c84583c3171205845d48b93099a489c9ef8231067e04348a58da5150e3d546d9804a855328046d28e4c84f701ec40c8475217905de1de8ccc82c34a2c0b087230e521cbc43683bd02ed085e104826282c305848858216849f1f2468d421782c221ac43885c082c32d7c02280bd17120584377886d14c64fb410b8a0116de17346de421799a23bec86f4161972621b46fc8b9a82972c8c59c9213074609ea0a4c9a1186104ce0d580da81db03b407a87ca80e700240398bcf021e3df2039c009087620f46d0807305a60a0a049c3c71bdd01ce004833f001210ec41e8da10d0246041548cd7277201cc0498f7c82030524313409381421b5c3a787531e5e16940fa801b29ae0c041bc848680e710ec41e82a923023d9c66b84771b16028436b874f0ea64f9c35c4009a5de335c0498073085600240808b9f16ba2e445bd87850d22211485e8a2f0ca23b8c7d4894e8203335c97791811ece05840498073085600244018a07190e28444dc814b0ca2368415c8101105e283c7718133181e093c5a98b7515fe297410b8785074e26b435a8b72849f3b9c23d410194da2d6c5838b8f0c4e2de408090d1135a428c5e687910f2d052e66b809300e610ac4018a0f1dc604cc50889b9140e321c5048d0d0012))) (q (q (ReplayFast.packedGroup 6 0xb9c12a8705028628021f1cb7508e22df41f18447089e0fc45a043e388e22df41608a07190e2dd450d8a0f181e28246558a5d03ee2d0467a8fb907c62dca238cb77017a2dec2388b7909362dfc080824311822dcc3e08b74893710ec5bb91810b2e21a45e581b7836e3df2247c86f057627fa241c6510bee280223dc3b109fa13ec12f82612662011c0f74475867e0ec46778cc31596121a133cb77013e2dfc22e844707620fb45a0810116f2083c19f935104ce2dd42388b7d07e30fc45b9447188763a92080c3b1013e2dfc22e820f088e0cfc9a887c50366281c643884710922ddc080826789fa099a22ec3b1067e0e5a21ecaff029f053c58b442f90d23cca1facea917f60ac41c743f1817a2dec52e813b064a201434b86951412283c5038cab181e321c67a83e3995627ac38d43cf835600821dbc5ab1e5e1ab2167d039059d0eae5b9837b900e28246898cab1c6a08a410689550bba4e2a1bcc86719b10b3e22d8f8d16ed07fe12181fe820b0b3c082437785a2274a099c34709ae04cc2064325817a32245bd431787760d1c4de40b7861a078c2d5801a81670ac415580b70036150c7ac80b285db0ac415581bd0036150c7ac80b323a50b864d48b16858304ec16042738ec608b2113c44f03ed081605e8b7b0276201c67f882114ba280411941f7998610bc06d8bc8828f02f45bd813b100e281c6438a0f181e0cfc0a387f5159e049c67782431e9e34e42238b7f10921a34309932b09be1be45ba4147817a2dec09d814316c6201c5048c93028e02f45bd814305da2d8a0a3c1470f6a179a0a3cfaf02870c5c1d8833f20622c5c1028b53028e08740fb9303010a070c04d82e1046e038c0a180a083ef02f45bd813b162e08145a9804f028e087465f8273100e283c488902f0aae020c174821d017a2dec09d88071412343452e8b73047a07dc1928fd718660b141134325858e1d642474273900e284468289a50649051e02780bd16f604ec4038a111a0a281c6438a0f1aea282465583b1067e29741bf8d511ada4f1c2078b4101c6155c4148d07028e04643588d3916fe212442291d10c662dca102c0bd16f604ec4038a0919560ec419f820506fe4f1c2078272840b02f45bd813b100e282465582050386103c9818273905213543288944840b02f45bd813b100e281c64383b1067e0814104809f16fe0e5c223820f10921a34948420586f602842688131047a0b645bb86d703a613ac7b741d387620cfc107848704e6074c0f74143817a2dec1d8813b009e4c7470f824314222ddc68286d7028604641ce820f0a9a1d4a0e8ce5f05ba1aaa09dc3a1017a2dec0e88b1707522bfc9128b7306ee074405e8b7b162e0ea418b8b630742208450088031412343464982ed040a13145a98dd30dba12fc655876300f21d94503813b16f22bfc52e8b4119ea083433181f7002a1592176c40f05d90c5e57f810d023e41441048ace85db199ca2d41d196e602f40e88b7b100628246558821140220943ac8b790ec61d9405e81d116c62dec4018a0919562ddc50889b9140e321c5078c0f192634344108a0106ee0e8452e8829081e081436e84c516a603fc7648d5716ea2dfc93485610226032ca57871a840b178c2f680e318a643da0e8c37916a60ddc13280bd16f6297419f81d116f2200c5048a0f19563b8c1028b41014a33d4250855704b624a45b985bd0eb23efc6fd82ed062d07460e8837716e60de45a980bd16f6200c5048d0d07420cfc5bb8ec916ea1b1488d8cab04ca0d4452e81311a8e452c1d58b41081e24ec67a88270eca09f20e8c3a106ee2dcc19f8d5716fe0edc5a08425089e0c3c5e481d104e50de61bb80ff067e2dcc1bc8b791aae2dfc1db8b41084a113c1e3c40707873dfc18743b7817a2dec52e88031412283c5038cab181e321c67a89eb16ee3ee47648b75075b1b142b0871a86f302f45bd8377067e02942ab8b730a02176452e82051682200c3ac8ef5141219b46868cab0942209c128840f12c2533c10e8f62840b0ddc1d080bd16f635442278feb16e608741028b7486ef0ddc596435f8dce0d7c4134377817a2dec1d38aff07424894190cb41000e28240d942f3833e18c2178c13308090b7e0fc884085ab48dc60b845c85971b341a142c1817a201c5bd42a98f321fb2082c5f70bf613540828084854728444dc811304ea1d1213fc2b10035010667f8113008109ee32b8e5684df1b1466582f7108108ce4da8a1f145a313c35b882510520f8c2b1856a805700ac017827e844f0934482825083c31ecc1c741cd813224a20b7c3d11fc1044e50889b9140e321c7484075a84e01d40b7811323a905be08994270f0610ec444842b166615d45a39407065e019a03ad42700022e6443a878303c220fc44481cd065e471c3f780750b5e2ddc0b78691269e200a0f0d42719ee07cc0b741cda84e21d40e6416fa84e00045cc88750f0605bc58e832f07a233ac190844711123eb403a847082df509c0008b9910ea09940b781cd8eea20fc21d842b277905be132850b10ea2224042883f0eae2e0c7958ed108722cca0b0ced11639044ea138001173233dc2718b830cfa2e345b4852f16ed035636a86d300921c32063c53d239101864ab9054801f01840079039001e3eac030c00f2a12003c436800f039a003c30d928b1b1a1cd41c786051d5d) (ReplayFast.packedGroup 6 0x3c4075834705861ffc012862115020d14041844f07da4b840fa402581e20d1c07582c30ffe185c6668cd1253a45dc2fe8a8f259a009425687010e7e169c4078545229a1f9c5614025858603ac0128e69220e118436d40f1889e27d41e080eb068e0b0c3ff802507d647340c384ad1cd103ae07582a30586421c1de88df01e22084004804d11ea195c173807923d10b9e1a390050a1e04b216bd19f0d4103c600482c305ae0ef41ac8a8129da03c495c8f9285af53b403c42c385ce0b0c1a383bd1dfa2fdc16b42e7891600e40078b6885af143c167c6d7101d0b0e2458039001e3c0a151c48b0071045e3918c81022d09ae1018b4a84cf01345d341059b4204120d3c33f07362b1c8de4145845a38e205fc6d9017d04ee19f8fc50212306a080c7f50dc2177a05ec4f10035025e19c834280132ddc0808b2d028a2df405e8b7b027600245ba81a7100e28240038b41140e321c6558a5d04ce2dfc7de826b05460b5c413841b04b627a417080970a32188a04bc00916ea069c0808b2d028a2df405e8b7b0276201c50480071682099c1358b7914ba0a8c6558fbd16fe0b5c413841b04a225a41678667140e321c5078d75012e3e0c357801516a60b0c4d48db9162d0b8634b87b910890b5e0a28101165a2df405e8b7b0276201c5048cab05ae38d45b942d782022cb40a28b7d017a2dec09d800916ea069c4038a09000e2d041338b7f0da209ac5bc87990eae1d345038c8715261d3c17682a319563ef452e825b0efe254c16b844d0c450b5e0808b2d028a2df405e8b7b027600245ba81a7100e28240038b410da2099c1358b790f321d345bf8a07190e283c4888015178e2c5c11482ea859f00245ba8101165a05145be80bd16f604ec4038a09000e2d041358b790f3232ac368882510521d5c20782c18e9a1d3c15980b323050a8e0a28b7d017a2dec09d8807141232ac9278b7284d705145be80bd16f604ec4038a09195634640048b75028a2df40808b2d017a2dec09d8807141232ac7de8007168229744d49227162e0eac57f426788aa3e320d3c267037a1a340a28b7d027604045968a5d16e60b045048a0f140e32ac0038911190e09ac11481a716fe493c19282eb1c6a3ef412d8ed484d70404596814516fa0b045048007168200241708b7484cf1a340d38b7f0d5a16045b9800916ea02f40a28b7d02762dec0808b2d14ba0b041928d1114120be465580071c6a493c7de8b4104b627a44d49227162e2bfc1bd8792834f00241678b74828b00245ba814503962dfc08081a7062a31320e5d079071d05160048b75033604040d38191168205145bb41a780122dd40a78b76833721a483c8d2d08d9053e36882591fca083c78686f1020e04bc99c9076828b0024a768b7480132ddc0a780bd16f600245bc814516fa0404596842f16fe3a2c5bf8b7916e61a343c28b63017a2dec4018a111a0a283c6078ee31412344c6498a5d036634cc5a984df0c16184c30e811915fe16cc1d381410d621acc72290190f9900260a28b7d001210ac7528b76829f05145be86ef16ee01cc0048cd716f2066c5bf8785017a2dec0e5814f1916344450781cf0d2a303c0d342058dee1bec36584e6834f0f643a28efd05ea44e20cdccd70856460443484551a3a20dc6d0867f0d020b5c0d34009828a2df4377810103361404102800916c5081605e8b7b10062dcc0cd84c5017a2dec3628b4102022cb452e8a091a1a30d41158223036a227444f847908de3b7a0dac6c51412343461a8229141e35d46898c93098a06d402883a7285e377c3bd41b58d8a28246868c35044608ac6e68a0f1aea324c26285150a22158c27085f901da19a43bd85e88367131436288030b7a1a746098a09141e08a411582231aea06d428a850d08de4dd20cdc0bd16f608145b18b7716a62dcc3628b41028a2df40808b2d036628245078a07181e321c2178b7f032241a48698fb91436066c2e782d116f225b443a876b09ce09ac058419b9d16434c7dc8a1b033634ca102cb7716a62dcc36280bd16f604045968b41066a05145be918119ae2dfc5bc8f050f0a18540e583cd1916344462d82230892112c34a88408397040459680bd16f60e941d3843c829f02f45bd8101165a3b344028aff074a053a0cdc82d226500260048b76828b04045968321017a04ec5bd8101165a29740cd820516fe0b045048a0f140e28446558c0f190e34144dc8fbd14362dcc9278e350e3608b434b922b1312212422381cb068e1afc2df922715fe0514283804f1ea63bcc58b42559f060a8a102c19b1c05077620d876103b907de3c3852880d316ec034419b96ee066c1218347089e2a4c1cf90050259066e05e8b7b02762ddc0cd8c5b16e5066e1a3844f0f061e145bf8bfb03363d1435482b10265066e227885b11be11f41fa4143859a25244c389d9083e01b40cf819b02861d9a0a3c42506820e1452d8380828717b42628196820311c45be81f7028e2de4102814304b20402102c47103ee0b3c5bf814716f202f45bd8b7d027620145038c87223a28246558b7714ba2d8c500811303a235945a0414783ee0b3c5bf847116fa2ddc1a880bd1d92050c0a382050d1a0054133862908f6182a0fbc47116fa0b0450889b9141232ac5bb8a5d04ce0f8c5bf8e0308b634e467781f7025e2bfc5a0884f19ea12846e3868d071e)) (q (ReplayFast.packedGroup 6 0xe410c87fe8077473401d82f0809b46cc1a3846507320e841cf80450012491c3ff8215239a098c36980d701ba4fb4828800b10121edc98f8a088077473415b807f01b500e69cc8405079e103201bc34f020500963a780b30e9900660008aa6801f0ac4230948280172e64000c00f003200041e480cf0a02185c6668f3900760094118800b0e69009601b800f00762e3c00c80010c2e3ce401c8025019e002432b8e4d136632ac2938b80807700641e08000804b000400c83c9004a1a3430b8ccd220e35bc026869100121c2c0954037801e033c28086ef006e099439a801900020f2466640378dde006400083c9019e140401b80c30c2e345479c881b007604340b280eb00ba0a2c98180928077003c4ac4037800200641e488bd019e034c0078b1f0b7a292404687f502621bbc026803b0f0a21141348a2d145e28c47248ee313721bdc01b87d3291600e4174849081a704c437780c3009a00ec01b803901a6003c00c80010012195c0c0833f014a205c07540d38002003c37780cf0a02002a061c01900020f2445e408d803200041e488bd0dde003c00c80010792033c2808ccd0e6a006400086ef0262013401b800f007200ec1a880cf0a020094101800b0012195c85e8a6d170a1b1411982691242392419d833d011a26cc51589ad1f061b7c137408d804a080c655898d251e20a201dc01900020f2401d887319a100ee346804d001e006400083c9004a333409588f4806f075400c400f8032034c000c0190002067400092e3001d009e3298be0801f000487985cb0799000600c8027001e00e4000803714c6054201bc019004e003c01c818b001221cc000804d006e2f0c5c290490796045a01bc019004e003c01c804d031600242e680cf0a0210ec4398001079205743628691006e194c1e58be0806f062c0008019171e2e5c88b80c2804f033c00c8351004a080c52c8afd004e000443b8f4b18aa00e43ee8b65162a00dc5b38faf001209b4026928304d208cc4b98e49223645cc123803b1432288c64389b910922f34211403b804a080c67a8633045a212417e8a31137226b2013c80103ea006401381d50071009e0678b6b004e00247b589a2804f00640a58b68803300ec0138019222e0be201dc027190200ec01c800f029a00664368045004e116c00c8e7b011a048401c408d811a00ec0678501104206fa046c02706b20f540b5803b000200e4007802710ee2cac026819b16ca1c7440f80250406105419a80cf0a02016c57e808d12ea100c58a83a30e29066e0128375040505de1eb883e8243072c0cd403b8c2e542401380250406095c0c84027804e00ec2b9804505f100ee0138025008a00dc01d812b0f86062c067850105f2002c0938eae8077009c0bb8036804f20040048121004e00ec34881f584da099a01dc121004e07d401d826d94c62da201dc121004e2cac01d803883eb2d9c067800110e62dac5b48a631e42013432890bc829b0094a24403b804a080c00389b3019e140402690d70ae6019a013c009019e00941018617029a01343488fb3281e00e432b8027166220745c740278c2e3ecca07814d019e1404013876f09660f9c3f98581009a002401c86570d22033c01282032452256401d811b000e42f450f89b314da2e144b98bcd219e1b14374822b0845009e02686171f6600e4a078009019e14040938e7321b6009c0fa8ea1076e1e142568ff30ee1053630b950882430a740048653009a1a4408b804d0d22033c329800f007200042e6802504063d0464989b31c9a2e3c613814d1669045e00780cf04da1e6a067c02504060e1408b8b51001e00e4000818b16b6002492e83bd009a41740678b2902422d5c3c28321138504860128203022e033c1c28b51001e00e41de91170321033e1c2811716a2003c01c818b000221cc805843b019e2d5c39280c30241033e1c2811716a2003c01c843b079200045ad83bd009a062c004905d0ca649743c28845145a28ac5178a311c56263477189b90bc61f4431a80ad019e161c2ad897b09950ef61c2811716a20a76007803910e61dca08bd06b070a186c1de8fb3022e0a741e6c039001e08ea1c2c3851e22188482f804d114e4bdc1e68bd500b20f4c20f927119ca0f8c0979495220e2e5c1f283f0883f0cfc97b8bd500b2188468a820f08e64a44278859d2902312c8019001293d0f8e3108f3900721bac97b8dcb17050f4e1e6833f25ee3c44453804d14ca2e3c5c08b1b07c6491c1e943f18d5a02ac2ce821720064f1a1e9c0250406112c3108f3900721d6424283d313de2ffc510924f094233d4319878b08890f8e78888a7171e18841e68f3900722e043ac833f0792333497b804d004a491c2428a2b07a62ffc5108527001204ac6e5868d22f10f4e97b8bd500b2188468a86e70dca087425993c71bfe25142ba84730a62235c67243cda5ee0be21c2c38514c62d621c2c617009a0e140698f3922fe01341c283c18792333439284fe87571a54379438596520e144398877077a333401282031eea45fa1c2c02504062ca4668837587a6019a1a2c04500110c961ba853886431b145aa43158c7a195431c40d58ffa035217cc0250d4d0bb626f8cd285871a5413442a3935a13ca0dfd3ed1402003c0df41f58c2e1a920cac57d1e6d03c62be856f0ea103ae30b8e94804b0b0c0758195077a) (q (ReplayFast.packedGroup 6 0x16c06e829886cb1b143c38c7485af1a4468842bf866a201445a8a070826321c18f8fb91cbe447416e41c180162e5c1a8875700ce4ef44a788050ca20f5c3f58a0714221a4464389b91a2201147c187c703821af2129c69305f9036606c8e0083b71fe41f0863681f7436c7ab80fb1ce5011665d83d7008a2224215843f1092211c3468257083e15b411291e50bee17fc1299426835313441b24045909232ec1eb883d0d1a095c20f804503520f5c20f82571eba15645f485f70bfe18640ed908308624794129924c83530f5c55589de808b0f5c41e841f04ae0afc4ef83c90352011215fc571057e269a0edc3d7088e0b5c424868d04ae107c0ed93ff05110b5e1eb894f0526114468e847707ae11ec12b841f079610340bf82d709422b0c02244ff879e095a147c28f05221cb402d41558ffa1b6436b815489e73afc0c344eb8cba3e6a271c17f09ba3a640c344dd87921b5c3a641f1a49e2eec88d412583e20492205c5cd09690f8e20591b507c5102e3fe86d7030e102a1f1c2ab28f60a4c1f186fe89b319a4332842104fa252a26bc6650bca17b2269c0290da202fc3a683cf07920894149801b25c200da22fc78d08bd12ae36887ad0955133e5d58a0682df0cbc67b887502dd132ea52800a86c30d8488f44b7885e002a25ac6c50f0a42da1afcd0d19560d7a0ddc5cd1006194c6e140fd82fe16340dd80fd079200220abc5bd18c2200c4f3878d1dea2824336866b19561a0c1628826824b049430e815682df10fc0b741cd8d2e1a5442187d3291637c40e682408083281c64386910cae0102256c22504ad11c63c28803190642c47458a0f0b9e17442c88697181e11c2255c3cf0e9912a62388d32894b05fc004416d86a20e9413640618cbe05b403085e2873354146ae83988943061c20f42bf89560afa15ac8691d86116c8d282b526d5126e09781ee89070f9424144918d2208ca245c7f90d22256c422406180c2264a242c44f080a0fb442a84891f2e496a241c3d5010911ae497846f045a11ac69b822308fd11ee1e983cd003511ce41b883507aa2222235c0f51c5624bc2f586e31a6d0de61d1810286e319a4711430b841e487a129c6190c26420c27d8252859f095ca4b8008847305441bc8465047211ac167830b08b9039e0738330859f0b3c235886910b50b3e2359325014e02ac3ab93ed0f6652dc04f83b1059e0dc211cc37908ca0e3c11c93ed1b8e34e4097884e84730e3c761415387660cfc41e94cf0702110c11a82391b42054a1bcd4a5057611ea0a8c45b09061d5c2328473051a0de40a843b58daa1b4c19f83b526d24c1406a448388e611ee03c8b9a870b0e14585447391821192238c4e712ce25b41b4824905a10b562de8d0f0c5a1b0215dc86705760b52236cbb7054911962328b3508cf52945994465822e2cbc4018345141211946558527167111964348f33166511861a883a70516001c585431b8daa097c72e4309959e0c24677430385620c0a01ec03d0fa90906120831a80070cdc00144578fee17820dcc07f0371009605f8024851b21a414642f190d20bc2226c62b0d11111631586ac887b18ac34240218c560082004c64d0011107e3248008830f061c004417d82fa0022206c54b00110fc633a800887cf19e400443e58cfa00221f1c643001105fe0bf8008830b061400443d78cee00221eac67b00110f4e3518008879f153c00443cd8d3e00221e5c54100110f262a88008844b1524004403d805e00f2046c66b011900ae0158224848b004412243c195460532001c0030e0d0efe4109316877b40943a343b7a49e18ca0a4c62b029101ee20b807a872f20bc3dd4087866a021a157c71f055d0e1663d814c82470eec09141b98372295a0e4c1c902550dd6408826a86b31edc0a640ed805a03b21a4c3b50ac9060e3968182866300c4367432188ae4a02061c349018504ee1da813a862f083c18b42a58dae0a92183c6d320ed0c0e1a384d685ff185417f41ef876207ba17cc3b3146d0bc621d887c856b0c2c15a42e990d21372159c7a31fd10ab61e28a4684d30efc13440b3856602ca14ec67f21650a2e65b826a84db2acc0b942278f4a089a134c127016d09864018e571a4628245038a110cda19ac6558c8713720f747c1922b07e507060e0874484af191c00440b784b24c141ce87fd020e13ec83b80b70c2508c63278008844f1c8444282038ffa477a0facba1190a05320eac667112502a61cb83b107720642000c0010151072e0008330837f000481041ab800216d2035c00100d50676000860283370004233418b80024fe20c4c00128bd0606000941c82e70004590416b800229c20b2c001173d05760008878829b00045d2414b80022d72099c0010c5104ae0008b6c822f000459b410380022c22075c00117210376000873081b700045c340d780021ce2069c0010e65033e75784570fc5030e0978d608127195c59c408d8ec64c7c85a89b323d5013630c810b207901162fd85ff0c2a3e8a01dc1730c7100e611a8324804711941a380450072029c01d839f03120c0c1308405081a38040d58022807700e401d80ab08ca0d1c022813306060c1c1568ad317f60e8409693531dfa18142548f2b0016120c1138179068e21bc25a93ed0f6d00ee05380ab08ca0d1c0228ea325860c1c0994039868e0114232804d0076) (ReplayFast.packedGroup 6 0x272017c027005e2d1a05bc9a9168d009e0068027165e00bc5a181911e0a09a45c088030f0a3a2c5078a070d1a3b8c6438127108e18340e6861d1d5500be913800c804f0034913802f016e009c0c840bd824e48040928eaf0179009e1348803140e321c507809d0d1a3a2c0138b66813b049c6078d7521b2184c30e84df0511009e0938eaf04f20eec7458849108a111c3c192c706563ac480f809d0792480401340b7805e00349138a51164e2cfc05b816d045e2d142408e8a845f1b444018a0f1aea049c11787830f5a1ebc16b820f07a64dac3888612845f20ec06b8f950c8102de59f8803140e321c5078c0f14a209a45a281b30d8a300c3c28519108900be07c800d816e00bc5808b2f16ca03cc1d39301001a2d0c1408b82801b3b345088d05140e321c5048d1319260e9c0798a611e0a397c7dc8ddf066a447417e82dd05f6420472788fb113a233c208822f1b5211bc00685ed023a13046ec42818856113c5068347142a4be45d682b101660dca017c0b7100600bc140819116d22ccc5048d131a1a152c0168c9310421f5c58e83271c4e08a43fb8e451e2e1362140c02f05020afea728b32850302dc4018a07190e00bc15f8a0f1dc6509c1b1839320fa282468681c5060e0a045994393877210ac2278a0d1efe05fc24382e5010a0c441ea8990857f26a45a38b3329ca0a064018a07190e3ee488e8e5f1412344c6498d0d005a2da41c98b04805f02dc4018a091a26324c6868a070502152c0c8802d057e10ac2278a0d068e285497c8bad29da0ac405983730aa200ba1b9c18502fe061c00d8bcf010a1b5c3a685ab0a510afe2a5941328922c4457c8b271c9e03cc2924281816e200c50381c1050214045048d0d190e053c0e28265141e303c88e82bf0516397c7dc82fb120a0dcc1eb83a7066a2c0c362847087af2cc469d84710402300a1b9cafd074e2caa15fc0b71006281c643911d03820a042808a091a1a324c0a781c504ca344c15f8697060e397c17d890506e60f5c19a853907262c0a1ebd165166234ec2528c5a87270cd47ad80f32102104421b437395fa2cac5b38ddf09a10c1e2408b3e857f200c5038c87223a2824649814f141e303c689884510923a2c8b291ef0aae10b4581833501e6407423f8dcf0bbe115c858428190062824686814f038a283c6078d750512137c09982ab1006281c643814f108a3a2c1409165074e2c0a155c68d0c150a2669988bf16cd0a064018a091a1a324c5038c87029e283c607884510923a2c8b291ef0aae2c0c5ab80f3057e468a0e0c42b068e0aac2a88f02816f02dc5c180b700fe06445a18105941a420c0bd40b7838204149de80b7020a0a042188447041e4f949484281a84e200c76d8a0707ae321c48a8288816f09641dc831d016e200c5038c87008a111c786832b0ffa3b2c18387831db6153a082c2810a9601fe0a7807308621854549820f020a13c403f853f1b4d0a060e08805141e281c6078c87008a44742ac819128262c4457c83730502091c2aa8e8a86e71b445fb837309f61594505898507263b2a2b2cb11167a035c919931c8ab320145038c87008a111c0a7807308630ee430a832b07d610c429f4557a23a053c5a28c031d160bd42aac6970e8913464028a07190e397c5078c0f1412343487c86c51916300c2b08423089621043ad8e42838328348418f7f02f607042a58fb109a10706506908302f63dfc4028a0f1dc6134458e8efd0d862ccc0e08ed089a3113c21583b913520b9424394271b420c447e3894e82f70d1c506844f0856285497c8da129da277c2ff807309a205ea2a9cb5916d21a743fa85a0883f11ec20f45518b9a194c6f045259c8a1fdc2868ed0894b0804238448196862d245938b450f0a149220fc4ff083e061400d43e39e42120441e42ab894a10ac1f283d5179e0214155832925260f8a252c42b107a277c25283c9079e1d0c1a782931759153e1eb82888a972bdc136454986422c7a1b5c49303550b2e84e82cb131d0406076810106d5094e347825286e30dc407345458ca60072153c803003b1a442e68a09140e28440898c93131a321c29989b9003a178c31a8f832146125c15344418d8a201c5038c87141e303c5048d0d0ac2407429c82fb0882025c115885e8a8314a420f83e5010914e63628807140e321c5048a1b203a42c423f82fc848b0914110869c803b199400e453787120c2423d45318ba2173c5078c0f1412343410684bb12ca11e461a824487132b3c09382430712184a296d2ed270e120a294c3d5095914960d98803141e303c6018a07190e1b1428cc6970d2a211c23882f5066a1d12017d1ef1db500b6018802d005e4834526451588f20832289c5cd0cbe4432251c75719ee1b9c372818f09450a061408b448a231a642c5863486971b44393834a898f0bf416e822d063e131c8d542018402092a287cd0d1926263c2928c348a17173487f4097866e025a037c3350a3e17cc48d806f04a100de427860b09da00da283c2231bb913be3ad8df289c7261450584f510764d240978e0b1bb6111409680591fb906a61e481a8887f051435f409d952602743ff4289887e107c12b861921060a22250c6d70a8e1d32004c225001211de27181850f3d10fe61c8256886301fc08243cb879617fa209cc7f0dd90f867fc84ee87970024794841e8533))))) (q (q (q (ReplayFast.packedGroup 6 0x99c59d8b8b16e217245868b951d9a50bc26d83a701e61b1450485d10ca201da028c13301b201fc074806b10ea0ee40288b1308f618343058ea104ae08c41f291e480d703a406c800b00d62da2074c07f10ea1dac239807f01161dac1978875077205dc44486911db635e43c1844709420caa035c06b165e14bc598406b8b9a043c297806a80ef343468984a300ee20fa06cc07f19ae01fc390832f10ea03640c684f51a7a222407c87a50fe212bc07440f99b1e16240df40d980fe020619787210101027643a84730eee33dc2418d9e81030ee4134813480ff0034005808100fe053c039407f801a036c040843b0396099c1e281650256053c075809d01fe01fc19f8f7d04ba0c84409828880ff1e14348807f0ca621145f787d0813b003406d80eb0d8a059421d81cb04ce1e141e2814b22421d5c41e833f04ba35042e684828103003425b802e80ab05fc37f402f801a00bc0054051877210ac2278a0d068e443c1f58bad1efe0b9415b402f805e0034028812b001a099c08b818108560d1c91382810aa2040c4c9914080a300bc00680f9020a0602017c00d02ca099c0a780eb0f0a00bc0958265022e036c36280d9050209ac04e8055026202f409383af0296033c49e85bd08f6228c309805105d90156006811704ce00bc095814f01d6036c06c828104d60cd40b2878504ca05ac081811501e6048428085d10b9e04ec4e08993136227b449588d309ae015407986691a6e46442f689ad04461a5437181ab1cbe14ac5174055952600340b2814f01d643e42e8850101e60a0413583350d8a0ee4132816b0a3a0c7c02a8757119611e411186e9243612cc2ed840f135a20f408e8483027e0ca40f284870102083c23d84f1054a3e4204ec00d04ce045c017812b029e03ac06d80d9050209ac36281650f0a05ac0b380bd024e052c0679121058611ec3ad875d013a24c45178f5b0846211a0b3c00d022e099c017812b029e03ac06d80d9050209ac19a81650f0a09940b5810301e6045428081210ba2173c09d89c1132627b449590f909ae3d6c48e85148277321c61b8a1b1f7212a2090c6c50f0a12d44908ee50d5e27c451681cd108d0456006802f0256045c08180f304ce053c07580db0d8a05943c2814b01ba016c890875707720f8c5498651052a38841218993186e300a06cc6c5001a05943c286910b9a194c03f89c3091609ac0b38a0c80ff1a44205402f81f201fa006c00d005e0bc42cb834501b206dc21e40d9801a00bc1d88c450b2e0ba41cb402f822a00340178465068a0ad406c8b690b9a194ca3e40d990d2116c42d895f1d860ad42d587bd06020a347ae830b11123c8c2bd85ff158647cc06c4115885e0032035cb6500d62c02087cb67160601ae3298dc4805f0484006c115087600347be82830762038c0878b7103762e7409d815300d61d5c41e848307ca08dc1b1802e82a70ec419f832506e504ee21d825d090604ea087c28307623df421d8e53021e2e740aa8bcf13be368416982d9236a074a09dd027107a1d5c0354115801a2e7400681150276489c1ff413b801a2e8c5c5813b16e2045459d815314f206cc0a78b9482a702f45b0413b801a2e7407c8115801a2e740068b3b161a3b345048c9302a62dc48a08d13074e2e8c5c58a7905022d3c1ff81291bbe0ee409d8115069601aa0a9c00d173a0034082807f07fd04ee079850d203104565b88a0f1aea28246498d0d171629e42e48b610ef650ba084c653054d030e2a88b68814746544204045841e0e62006c00d008a028c0848b968147003402280a3244e538a051c00d172e00340228265166a2e1407c814f244e049c5b58b8f16923abc29788030d8a11ec5078a070c1a184c6078c870c3a137c7dc8a1b16b609bc111869c808b00345cb80450506028c21d829c814700345cb822f008b00345838b351d9a2824649804529c628348418b97050205ec2db4045801a2e5c0068b07166a3b345038c871412344c1d38b8514da053c5c7807f16d607045a48ddf21a63ee4220400d822a2e0c006843b008a394c08a8283043a3df4071855301fe20ec10b4045801a0a0c08a80a3067e026c01380c328522d1c02282090151011605180c3001a0ec4141843b047a203c16c81d309ee0112061c00d067e028c1d8813b04be0c6c061845d0736035ca4a84471ae200ca09dc0a3001a0a0c21d823d05b2074c27e8045801a10ec14180a3047a0b6423a8447067e0ec44018d79140e1a346438613008a346a051c115170604540068f7d050608d405182831e5610ec10e89f902a5028e9998065014609642238e2f1ae6495208ac00d060e04261418f7d067e10ec0848e53179e277c09d809b06c608dc08a856f10a10d8e04d8049047a1b5c0418753087a0f2210bc309042e2b3a192c363041e26f209dc43b0212277c5e782831efa04ec11a880307aa012450384a1190e1e0c9394307801a0a0c21d8307053b0dcc1d8833f00e6069e0d390091a3501ce1418f7d00e60a749ed832486e70ec419f8363041e074ca82931a86c71b4404d91b507c241d2183c00d045f3df41418235029e10ec12e80e307620cfc1178321064a47bc40981bb051311ec2a0422f867e1ffc36b8803099e0caa017d1ad101d009e2278bac801b009c5c18027001a00bc0c88269284e04960938eaf10063b6c507847b21b6) (ReplayFast.packedGroup 6 0x3c0c58a84031ac60bac8b3804f07e6025c170811306ce208c735401d801a00740138b89165e0e9c58088031412001c9138b42804f00741d0804b00a205b403a802700ef0e9c4018c251412283c6868c93000e35d40e2866702de45ec3bd8b3d244e2bea013c02700ee016a03ac00d003a012c02883a702da0e845858077001a2e4c3628b5f074e2c2c64e8a75100628246868881244e088c1aa8b4d00ea449a03bc259044e11648ec4051801a119c59c8a4d16762ca433384c5100629ec5048a0f140e284408987f51666324c655899b181e321c4dc84330bda20a43b28275033e18c438d81911d922cc200ec00d0f8a01445c493c1165e201c28d8a09168632ac0ac8829104a529420787571716007407c4051809602740458345294a173401780510162040403b40b18e421e84437832f1e9a1fc42ce885881170034025809d100e28245078a071a1a324c6898d75181e321c04580b1098a00b402f8ba917261b14934850f0ff21dec29c86690225022e025809d0116017e4038a091926344c6558e3500be343401680b480bf1fdc02f408b8096201c504809d01163b24017409d801a119c59c8a4d16762ca4333880714fe131453d8a09141e281c508811300f21d943b18cd50fea17442e78c93181e321c4dc869d0bda09d40cf871b09762cc47648b0e80970034025809d16562dbc0b68f0302ea2cfa04ec04b013a2cbc0b683a703062c0204ec04b074203a40b683a70e5a0cbc04e94a510de116c7c783eb259239bc582409d809603a40b683a702a602740c18b0c813b012c1d080e902da04fc1d3866702de02f45818a4510061b145048a0f140e044c612809d216234346498cab181e321c11190f71c6a49a450d843682df199c1ab83531a4239120a9c00d03062c2a09fc203180103a60068b390cce200c504813f1121012e0258b650a021f145b494a516e200345b78b2b100e28246558fbd249e296471a822d124a094448288a1041a001c59f8a111372281c6438a0f181e24446898f03162a100c1758d630632014c13b89550bba03a4008824d14361c6c34b862e809700343e28153009629845c493c10a36201c5a18a09142232ac51f89b910520564412840f083652943ab877f0ac62e2c57180f88097054c280804b01631f140588345294a3cac017807909d60406a5281668163201c5048c931956344c0588e350202310402f80b48203201c50487f70ff2043a058c00d100e28444dc8a07190e283c6078a091a26343453a8ba917261b1480e9269016214e44c792d30d2e48ac089847921aa19a410640b1801a2ea44038a07190e286c3fc8335169a489c0588b0a809700344038a091956012c00a83fd02b1017e3fa86c900bd03b63cc84d280970034025405f8d8e017c080402b801a201c5048d131882283c4888c931646484c80e832706ce14247278e5b1cce03d4363905b0bba00ac16280ec82cf00343fc87f7100e28240878b9a82a7003459c8a7f100e04fe0068b390cce119c59d8a111372281c6438275141232ac4148a0f181e324c597876500f2044c52687c5002a2cc4934871b05ba33d40a1413b866a04d6913826a82531fe41aa8357193d0476227826a822b0cdc3fc806d1d5a19c407a81150239048620e867101ea0af208ac41d0ce204542f3411d9a6a17e208ac99d1c5624d450f836f0dc620aa087cd0d192632ac80e898f1c6a3ab419c83310fca17a2082cf0302d903fe3ab840f01f311dc8c140e980e208344b183230992141a06cc17f0187364423b40b59012282480e809c816300341d38809141e303c504901d1a26324c68686c501e629d45dc900d0bd20ce425f809706d2277448189672212332c17b82011c1a389c1668768813b200c5048cab1c6a3434612944b041a11e48588339066210d46ee407380e6200a045c00d1a26324c6868b8916be327480e807f801a2c8c909850520fe30d48a39167209615a416680ec80e70d74504405180f220245048d0d19ce492c475402f801a2e6a013c32f0e4236ba006c00d004e0cfc1d8802f10ea14b46f38aef088615f421e402f887621d49dc903105c5009e006887500a200bc15d807f00e610ac2278a0d068e009c913809d19ae3dfc502854b094e123419682b704323e5c9a88fe7004206e416d87570fc2359c4048a09140e343404580c31675022e0618b8b164a39ac5ca407f801a02d4039c00d19ae0aec017805100e64a140b6807f17162c945a7812916e2194c2e688051412324c68989cd219a266c2898bf1218e0cc203fc7c500ce042459f4073813a0032035c6c90dcd00be035800d801a12dc006800b005e0cfc0288283076210ec0a98073042e069a03bcf2b177101d60da847f113d01ae045800a80a301fc02888750876342c65c405180fe335c03f82bb00d62e7403f887500a205bc03b80d900d601d476d847280ef002c035c05101b201fc15d808b00ee01ac0588b3b17162d845b88b950ca62ff42e686c51c0e324c504880906aa056a058c07f00a201ac04583d102de0cbc43a86911db635e43c1844706561224250888880d705bc43a847280a301fc15d805100ee2e7403f82bb01b2014403b80b10eee0cbc39688751a7a22240358483107102c6197872d10ea34f444480b10efa20fc903830d05dd01de197872d10ea34f40ef405181b201fc15d887500a2)) (q (ReplayFast.packedGroup 6 0x545af407f801a1044a768b4c80d700340cf8a7504b62534782842080bf01b42b385690aba1ba490687f50d921b1c8e4863b11c203141a1402d84b624a412889611212281c6438a0f1222344c6868010805300ac37788051412281c6868cab1a26321c0168029071a1d943b1800704b6254c4f4869119760b84678401184520bac18c8277049a004400186c9205e037a014c805140e321c01481910d22011e12a8cba805300349098b23100a28246868d13005a283c48887570ad2017c0c88b4d05ae1e0c5cd866f0da202fc0128029058e1d348e982770a86151c121801b008e280a02fc1a103460dba028c691189d00ae59d8b2f005620145048a071956321c028800d167229344d48b271cbe0eac88e83b7109101460068b39149a2cbc01580511d3a1d644028a091956209c0d1840f0f8a05740c892850cd60d1c2279183080a18c40c2817f00860ae459987af010a0c2c36884d3142a02cc2bd84f280a320145048cab0a4d00ae59a802b0097012c040402b801a20145048cab166a2ce49428347089e00ac4138f93081e101c0bf80c3166500ae0068b390eae01e4368879909a600940498ef123050076006801d0056036c028818b02ca00340a6812b068a197407586c50eb2045c4e28825143e25cc7158cf3050a00340a68345241204aa028c00d0056036c0a6801d02ca1d6409581170cce0754412814b143e38ac0288345228220ec081405180a20034015814d01b6045c00e81650eb204ac3338825143e01dc0ea814b010e017c056817280bf24bc4b9822900d601fa028c00d0056036c0a6801d02ca1d6408b805f143e25cc7158051015e1fd404586e4815f04ac06d80ad0296066c1b0405180a20602056c3b90696002a04ec9a904d5022e18e819a810f00340a68759022e107407a8bf9033a26a40b9407f845241fc733833080ef106c115911480bf00340a694c704d60146a76800a8057003400e802b00a22dbc11d83450cae0722028c00d003a00ac0288a6117124f045978b851702200c0ee8c251412324c655800717e220a4204837506b6094403b834500be0e9c9138b0080ef1734165405f801a2e1450889b917122824655882514c208b40fb8967140e321c5078c0f1dc62e2c0898c8b223a36a417a8df100a724b41024051803a00ac043805100be014c1a285cd0cba35ec6868cab139a071471a855e80a700341d3816d12b202f403b4051801a0074043802b14ea2e8400c8b93036628245088b5f137201440b683a7017a2c2a028c00d174229d4028834500a500ae00686ef00562cac5b7807f001a00ac5b78b2b003a2014504800706ea53b45b4402b801a00740158b89165e02740068b892782201c28d8375001a2e245048cab29da0562015c00d003a021c015808b013b05b44d4817506e9022e015801d00bf017c043402b801a0074043802b02da0e9c1348b0a8057003400e8019142226e45048ba114ea021c02883450055014680e898d1a26324c68685cd0ca64c04289850b015a44bc76f855f050a12fc78b904b06861044470897f018d00ae006801d010e081c0288501063a00aca0d94ed02cd021e0068b39275e2cd203fc3a502ea4c52029c00d100a282468681c5140e321c5078c0f1a2613345d08ba91726211c1fd884521f249a40e78591098e3d6c3a2405180be00344028a09203a344c6498d0d17362d7c64e814f00fd009e4d48b48803b0074265800d004e00740a6812b0cce045c06d816b04ce014c07586c500a2052c0cd80af0252449c3b287630ba2173c07c8265010e040c1d79227127209ac0c4846b143d021e00686c50586053433380f31c42264c4cc8c93190e30dc5ff89b324d230d44d6822303550146029801d04ce009c0958117010e02f40284087801a140406d80eb0d8a099c1d0814d0cce045c08183a302e60cbc04e8ee50016022c00685cf0ba2040c362814d0cce05ac00380871366273c515821d044626b413a828f08fe06ac12189670f22139c37e4053803a04ac06d80ff004e007413383a1022e012c0b983a30206019c912826a804f0074265801d0256009c0a5811701b60404075800d029a02bc3b286c504ce10cc333816b01f2014c090815b016a08340818479244e088c1be826a80a704ec029810282030074095802701b603fe0a58117010203e6133817300ce15dc13580e9a44e040a013c01d004e04aa028d22700ce09aa013c4cb022e009c02840b5801a0534333813101e60af4207841504d6113c058c3c32305027600683b9065e1cb40a68667022e036c3fc8335066e0ce4135809d14d6178c88881030662015c15c9260813b264c7158089143e056441480ff1049014600687c502d6053406d850101d6099c02881730772199c0c1810301e6014c15e800b082a022e13580759dfa113c36b832a80a700341dc86c5029a199c3fc8335066e0ce4087826b1366273c515844f04ea26b4934836b065501463628667047e08a4219805102421424128822d121a26cc4e78a2b114224944c48a4b04ea358c0cb82fd03d2014a028c7f9066e0ce408a83311935012e1dc813e804f0054005401d801a00745958b6f100628240038b3f020a00745b2804b16a21f145b494a516e200345b78b2b100628246558e351f7a2964927822d13ca24941288007167e28444dc8a07190e283c4888d131a1a) (q (ReplayFast.packedGroup 6 0x17640138b31005a2994655924f1c6a3ef41288961041a237411689e5124a240c13e8007168a26346898d0d0f8a20145088d0500222c6c01d83b9089e489c1958b032366124c08c85d7019242fc0a0840f03ca0c3a01dc805140e321c34882d70baa195c7c187930b1e1ee401d4011900a281c6438a0f12220042016c01d004e2cc42ec8a650f8a20145048a071956001c643924f1f7a38d45a2822d041a09444f2802d16360154035898f0d863cac2ee80d900fa1a34118822523a501f6688838b0f0603041e4875504620ac423d406b94ca025c24983b9089e0caa02acc870d22195c1708532805b20145048cab249e38d47de802c80270034013801d16722ea40098055001a0ee446f82e7173501560068b4d001a2e4c4028a07190e1b145078c0f0ac249a47dc8099123e0a6c5048d0d1a2600ac3fc92d304ca284468289410f8a176402a919504de0a7c26f849f1ce6175c58580c901a2033485f814107de103c0f28447061d01562e98054805700345c98805141234343629069169a0ee4227832b221e0fb446f8243025e316c00d87831736007e15284b31d762eda009c00d1752009c5c98805141e303c5038c8724d21b142b08911141226346898d0d16721f1400e85d91646484c1ac819127aa2fcc3ab802f002603648e983f10011004e0068a750ace007c19c87f90d2232ec29084970056004a033c765104e0b24373405f995627ac362856123961c6c211807c80ab00346898d0d0d8a29d416882fb13c2025c4c792d30a3e088c09b8c32805700345a68a75015a017c00f4027a65e009c015800d0f8a081a015c0270056007403580c300ce099405a80b714c220145048a0f140e32ac0038ee3190e0f747de8b43223a02e45aa85bd15b601547498dfb0cd61a0a05bc02b004e030c03380b504ca1d644028a09141e281c6868cab000e3b8c643903f016e055c4d48b3c816f1d64413841d07ba1b441328727249e096c494824120461f3a05ac8051412001c05b4067818601ac013802b003a019c4028a09141e281c5088cab1dc6321c4dc83dd018e02d458c8b431f7a447405c8b550b7a42b402a88250cd603146d440558eae1d7c02a40b9900a281c6438a09195606a41a780b91f0621241c58447030e101c2078cd5104e19ac3ab80559b5206f402a40b98d1a282a05ac0c70056009c0618805141232ac1ee8d0d00ce01ac00e85d90eb2493c8128827083a09441168961017202d40ab8c6106f6117c34b8260817320145048d0d1956493c00e85d90a0206a47b180b92489031e006802b004e030c4028a0919560f7468687c5003a17649f68159207e3ef4335825112c22e0c4028a07190e44745048cab1f7a0f7450889b9141e24446868b1d04520bac7b18f7b018b16f434b947e818700bc0a7800d004e2e24402802f0da2283c6ba87c52426506c06180d7244e00345af8b23070a3f4c80740c3801a506c035802f003a06a405cc6150d1501ae013802b00d620145048cab071a0f742938805142226e45038c87141200a4530822d0cae1a4416b931f08be1f1ca7a406b801a009c00e880505ae1fac5078a070f061e346ba8c871736053c00686910f8a1bbc59184e316be395c6fb8d230cb248ac41983e880531d7c3308e92804f0034015801d0052009c5d48ba300d62d844018a09141e3434655800712223ef45a791c5001a2ea45c58e3514f22e8c5928b9d0452473c12d89291ac6021499b406b804e2e8c28091c5001a009c53c8b8b17462ea4014802b003a176459283ff045220145048d0d195638d47de91cf04a225840578f6280ab12ac274402780aa00ac035804b004d01ae006806b00a90216076876d1b224b841f381f301f9009e4038a09000e009a02ac029010a064402a8b4281674d241434055801a2e245c280af1d26194402a8b82815f1d5c0768078810b0034014802b0dde00742ec80af174229b47c08b1f100a08a45048a0f140e28446868cab1222321c4dc8e35249e3ef41758b97041a096c12889e3125225841708d6305ba1a54422878309a61d5c0428f62815f0644014802b015e00744038a09195602cc41286511a2602e42098e1109661fdc51d40b98452491458e805581da107c3b68d9108a20ac402a40b5a47a3d8a059c75700f21b443cc84dd1ffd02be0068191003a00a40158b23169a20145048d0d015e0d6483f87f7173612cc19380ed01c636441f385fe815f00345a6875701da2e6a056c00d14ea025c49392271616013c81782c71ac5021602783f28053201c042802b1412001c014804b004d022e3ab807905521e647ed90af1215021e03c931e810b00a4006806b80962e82014c02b00522e2c035800d00fe2e22035c00d171201e43688757170a1e643a6853b100a2824655838d142226e45038c87131a298437786570d220b5c1fc8cbb0c723e0c3bf81c70b620dda014c00d005600740148ba9100a28246558f93001a2ea45928805141234345ce86d117461e643ab874d0a7632ac8e78e3514f20e3412d8929141e244411485d91ac601ac00a8b6080d720145048d0d1956473c71a838d04fa238c128898d1a2607ec1149167009e025c001832706ce147c41191c8805300a4035807f8cae3a4a035c00d005200ac5d08b2324260d6440284130fee2e6c5048327017202140068b2300fe01aa042c00d0986) (ReplayFast.packedGroup 6 0x342914087801a044200cc00d003101f6006818a80e30034a70406f801a4e4a036c00d14e901ae006815c80d300340a64055801a2ce2029c00d161501460068b6e809f00345d04037801a2e4a016c00d175100ae0068b5e805300345c44027801a1de200fc00d1645004e0068b4c8007002c00682670d8a045c0a685d900060f64004869100264c7c7c987711456287c50c8a250f1e1e44424897300ee1b9c37282230052009c00f4029801a05347c98a1912ae05ac2ad84bd216a0c542ea81c70355007e006814d02d6094428f805480270034133869107b21b140a6816b0026287c50c8a251c92321c2b092691092007c013c745001a053420e865703ce05a40d280ef01d1007e3488c871092255c3b187650cae01c4008898305fa071c03e8088802700340a687570cae1bbc414840f089e0d1c9139183142a10147bf82b1061e098c1cf9351025a1e7c236801a800700343628117029a05ac1358335000e10544e78a2b0ac249a47dc82fb01320bf4463891f0006004c413819d1baa287c50c91bf124224fc68081930fbd004e20a83350eca00447de866d14320af438a893f0326250a001c00d029a045c135841502d6000c0088827033a375450f80e5045625cc1de40118eca09ca001c415066a19b407782bc800300340008b8900062e140138011068a2cbc5c08805141232ac0038b43003a003c32b875700f2335422a840f003e004c5aa401f801a2e2432b8cd5081e20145048cab14c20f74014838d045a28444dc8a0f1dc609ec2de825303ee1b0449681e506220c4c24383b91631004e50a86150c96004c0f080368027302c13f8cc68023000459780271702000c5c28b8b1e6200346458b89100a281c6438845039e282465583dd141e303c7718a6114363ef40348da904a237c417a896900a5003e0068f931711000e247800d00022e245c587c5165e29844028a09142232ac4dc8fbd00063e4c1fc877f0ac62b8a001c00d00022e244028b2f1412001c5a1801d00122e0a000c00d004e00041a280031726195c74e8b8f294a05e2001c00f0026009c0008465003a00342ec8345005e20145048d0d174243e40e289411a261b1400f806d00222d3419a8ddf131e4274001806e802320145078c0f0021007e0068805141234345d090f9038a283c6078ee30d8a0d142ec802f00560cd44c785d5005a16ec3ad852b003d00b64028a09066a4274362898f1a1a43e450889b9141e303c4a08d1304a208b403789610446092400186e909920d9416a81e905f900ae00680111699007e76883bd22061f52008cf33002211f417388de8027003c4028a0900020d140438345100a28246558a0f181e195c29394cb1052103c008c34707ea1e0c42781ff24e9003e0068001294a0d144028a09010e2e6a000c00d004e00049148805141232ac0078b93171e001c3ac8e9d0a4e20544138651081e2e3420f80ab0605003e0068001040e009c4028a07190e283c60792690d8a1584914800f1eca3444423869700220f643a24011801a009c0008805141e303c5038c87040e1b142b09269003a1764914800f1eca344434b829b05ae1bdc9ea8265014600aa007c00d040e20145038c87141e303c93486c50ac2282468681c51956472c0038e351f7a1bac40a83ad100a281c643869720fa0d1c4248a091a1a071450889b91a0a489c10589ad0c5e45543288657009e152420f4001804e00740098011005a007c000400981b200248e9400180c620145048cab1f7a001c5a786c51a1a019c0e28a0f181e2444000805100d62c940078b9c80d71b141148a4a80a31b144028a091a1a32ac0338fbd00c6096c48f8251041a001c5ce86c5100a28244c788c7169e281c6898d0d0bb20a840288b25001f113c8d9812f0f3e003a031c7630cd63a4a000c44f066620145048d0d038a283c60789110d8a094412d822d012e27a424983f7164a2e741148a4b092620145078c0f00020bf42728f5319d2090c3c1839f1c6604b2000c7c5037a02543cf87951c6600040968bec803f201450480070d8a34346558067004e071450889b9140e321c5078c0f131a344c00e85d9239615849348fbd075a094412d807104fa083434b922b118e24144b4891f1306344442482a10f06111c0e3801f00a2018c03e919500d6092c03c8f532356127c28184e680fb174c32b853d0c7101ae4028a07190e212422385d9232a0364004824b25c23d4c203849f0ffa01f44744063968e018c58840518ff20c9c02887de80c70ee419583eb092614f403186570c71018e00686d7065e13741e4900500c61db40d88755203e401c68f401f900a009c5048d0d038a1b146558067000e472c5038c87141e303c2b092691f7a0eb434b922b04a2241450889b90f8a263c04b8055003e09941008f5309c210fa00fc333003a212422381c50f8a007c03580d90fb200261f8876d001101ae03c816080ab195c044401f84a2025c19992452196459c3178af8801f0ee4007832b003e006a028c229043e31cc4aa8499064500b60098011100a28246868cab004e071467f8b3b005a33d43368b2702b220a4207805101b2460a01dc0d9080e0c14149847b079e08c2016cb3b0d8a20145048d0d1956019c5038c87141e303c1d68fb9164e2ccc00691cb0c6233543288093083e036469840118026009c5ca8907003a)))) (q (q (ReplayFast.packedGroup 6 0x745b38a7f0cce018c67a875700f2042413a842308f6211c3c184dd0656083c27f83cf010e4aaa00ec01d100902761e785ac80e3001c4028a111372281c6438a0f181e28246558c9301b22d1459f807116861f149349279143633540a1811305b9024e01c802e8007000c049800f005d02560008805140e321c19f8c5b108e090c22380a8812700bc00083b3100a281c643802d067e0294818832100720b5c65d87830186111c6c884a107ed00e61f8847b0959000e00188051412281c6438a0f181e00e2047c0071716022e32b84908073010c01c40578002085c08f40439a1a071402b800f80020cfc007403980020cfc5a3800f952640140509050800700044028a091a1a07145038c87141e303c65583b3067e02140458003081e533c1c0803900f23cac021800e807300e4000408b808e2d3a042c03d00df000468681c5067e029419083f108f612b402bcf2b1706010e6558d0d171a2e74033806e807b000419f80a506420fc423d84ad168d00765048a0f140e32ac607800d990e27ac03740098002185419f8321009a11ec305400786a20002001c65719a9000600e932f000201a4004816501b61d6400e8003022e00f40a585bd000e00340b989a9029e09ac04792e8800f00740008269000d00f60018001063a20ec0068172803b00040348057068a195c07580090006059408b80db0d8a1d644e2835f096627bc000811701b600240b2834500d203ac46a822902e608743ac801d00060e8401e80850296010c14c40858006116c1d0832b0c2a06ba02bc001001201f202ac4271f85010e1888dfa800f489c0c04001800e4cbc0218191000205b4a75854a8087001c0008269029e0afa003c04300aa001c02983a70001010e0038057008600042328007013a0ee4887802308b6022c1c793268087002402180ac80af152c00040438012031c0038001074e082a003c007008611940b680008087001c0c8800102da53aa003c007007b116c1fb93610039001e00480c7007a001c5988009166a2934913874b164d001e0048803141200f4003922701b100f600480c7018600a4092804e801b2bdc1bc811680130034265800d00060024025826d022e0e8c08180ed026900360048003009605b423280030012012c0b6805504da0ea42a583a103222c9c59d831707da4c2c12f93690da613e400e8b2f100628240208d0d010a10340578c1911d50026247800901d6099c08b806900060e8400e80db0d8a003408183a302e6010c3488057007a052c16181f101260d1c04580970162002a049c69100d2195c081811702d60a2c0c4811b066a105462b8a1f0892112c0f58139125e0b74106822b06d900f6396804d0c2a0bfc625860b0b8a00f202bc3f7012a0472021c1170006040c1d181730bb205ac03480570296010c135844f011601dc1fb83cd081a4b841f8825680871b141618335000e10544e78a2b24d23ee417e829b1232010c50f8a19125e248449f919504de1b7c07280d106da08ac8ee4057809a1854305847b0642041c09e83e70a7d00361d0812721b6186473985a70126111405381d703c6058c0af8f5721920e74852903300ae042c1a382131d42003404181952562002a049d0db08f6049c91380cf04d5013627684f1041e0fda004c009009a293459d805501261a446bb8232809b000c00e804d0a960e841d3809d068e025c227808b07ee2c14058c6d70f3e15346f6842900ed02760748d7a807b04bc2224009803a00245268b3b165e015469d8b31100628245078a071a1a32ac6078c8700ce01bc01e8b2680df32ac67a8fb90759002600e804d00060e9c580805316061b144018a0906be03a40048078809b000c1d0812721b6489c07d8e730b4e083c8648107009a027423d812300360034197806f08a5027675780cf02da2c9a04bc463148501de22792270161011e5038c870d22195c023403d80122cca001c001003a036c08b8003012e059401e932f01d500f61a280690cae1d642938a1f12e628847718a1912ae1b142958cf3235639ac7248585007a052c0b9822300ee24fc325809d082a022c135409d868a01a40b5809d01de09aa01ec5bd09de12e401e40ef8c96022a04ec33522de147c1a6873a812f00042658002808738d49278fbd0459000e00080db000601f408b809d00d205943ac817304523754207809704d601ac2278347244e460c2028f7f0086123204ec0db00fa027404bc06902ca1d640038ab713de05cc0a7831d011e37f40a5409580d2001c51584011091022e1a391b306423572012c09503d2051435e40038002002c000801d01b6000c0758267022e01a400a80ef0012195c34880251f264c7c50f8a19145601dc4b9814b01d61e643e2806902d6212404b87f50dce022c114818f02e6357c6c88bc6812f255c29981c70c6d022e4b9911b0dce1b9412882230972147c04b8920804b01a432b8799002a1b4406d8757011600943a681730a7608a48c1840f0e2a20a43fc8f6c81df000400e80db000603ac13580ed80960642045c32f0e42022a006c00d089903a6006846081bf00340fa40d9801a2052049c00d0125008e0068022819b00340a440c9801a1e02063c00d040d031600689508187003426640c1801a0f0205cc00d1ce902de00683fa816b003444040ad801a48a2051c00d0475026600683fc8113) (ReplayFast.packedGroup 6 0x324c6078c8724d23ee4168802f12da018c066801c80c700040028003006a014c1d4801f10062824014802d005e343419f83a1014a020c3b6806d06423b6c0538783015d01360028037000600d402983a9003e00a40168013100628245078a071a1a303c643926914363ee4168802f12da0134028852f003901360008005000600d402983a9003e0cfc0268062806b00140008037005a200c0148cef141e111c60780350a6d021658c83a91601011e59283a91619010667f804101160ea4524404387b60a3a01ec0ab079a0f3c11884ff010e06b46c8930c800b00143e28003008e010c0008803141234340e2803d0262015c677835d088e00d45b8403d9006282468681c519fe023c01e808b07522c92021c047000a000c1d080850085019e1e68f708087000419f88031412283c5038cab181e321c0218099079a03a43ce83cf00ce13fc11881ad1b2102660f7820f049e029a042c001008e015c1848acf024e07641a480b508f60854108861310063a842d48a0919561d540744047808e200c5048cff1a1a324c65581c5010a023c045809916c22ff45b8409980020cfc05280830642029c32b815901321e74057c543261902760008619014a48542bc9370810b000400180471006281c6438a0f181e2824655833f0642029c19783a108f6021402481330c16183427b832b025a0e5411a828e8093000419f832108f6029c567812704f2184c27b85a9009203840be82ad01060f6c07480f10959011e000833f0642029c197872d008e195c04e80ad9db2056204ec0990139029e0008d5d03dd02762e2879d0fd902663ab8a1280c7000430a80a50b8e13540b840478002013419f8321001211ec309812f00361714023805f9db203a2023c79d013900f65228a09141e281c6078c8719562c0c5868cf500bd00165a78001067e000c1d08803140e011c6438b470ffe402436b880f025a0cac190803d03de018c3ce83cf010e03143b6930c800700140018027005d005e067847b002d02565458070800f001c0a8407f9412324c0578cc901c900160028345014e01e403f4005814e001405c401780020ec419f839b1986184c22c8f50800b029c00b8005012a103c0588017018e029c03c8005100a2824686903f04ca01e45c18b9702ae2d6200bc003014e02b404c8016815b001405680a700f23f5c20780b18002394c05840ad80061c840538079100a28246558827081e02b2058c001076209c40e1821d01c6000419f8b59160a1e9c58e40af94b202c2053c027000500fe21c8000804f230400040058006001400380ae800b009c002875700fd009e00280a7004e029c00280c900061b443ab8c01100a3a4c5048a070ca232ac6438827081e02ec00086d118020ec4063806b00c600fc9108cc2817700041d8833f064a0dfa058cb7101762cfa002c005016202e2074d42302b102c60018001067e4d243ff4005800602c44038a111a0a001406880a7100e039667f808b018d034600083b1067e12ac02240bb8b362daa05cc07928463a4a05ac3cd229102c641d8002815f0d140a8807e814f000c0538807141232ac04f40ad8176000204fc0010e3e0cfc1d8831b013e005418e80791f26346c8ad83cd03dd02a693c8afc814f000c000871f014e103c9818fd70b8e1d5c03c87991b69029e000809f0e3e0cfc1d8831b01760a5c13882b3047a0b640e9409f80020cfc1da82ae812b201465a93fa8007000c04a8029000200dc19f845b013e34e41218c5b1ea600bc7c584df200a18146d34095800e000c1a28805141232ac11c8f928117001c04540719d9e0002036c00107e20894167821b0705018e223820f10921a3427f400d800e482c17992088007000c0068013006e00b401480511006281c64390d314363ee417d896905fa283c6078a091926343429786c500da02543c1802f0186007400f8067048a1d5c6c8847f142e063c82d822c803b00041d88037005214dc3628051067e0c84197847b003a02b4305875702661b9c8d58dcd0e5a08748848bbd052100761328029006e1b1426f804d0df209bc01581f9016900360038001003a20145048d0d038a32ac67f8003001a2e045c58b4316ca4f0453f82330e9605643ab8691170a019c3cf879d09350036003801d100a282468681c51956324c5038003001a2e545b88b4f164a02e48b986c5289633d413e85311192271c4c78e3f1dbe0cf41b880f6801b00744028a091a1a071450889b9140e321c5078c0f1956000c03889eb001a02245b387c514fe199c67a827500c615143ab80790846494c033400d99560032033c00107620cfc26e880f0db21d343a783cf0422083c054401d80020cfc1908003100a28245078a071a1a324c6558d75181e071400e8b9516e2031c5a78b8b01721f141978cf50d8a3a4c0ac80670eae00444f280a7015a17349808073138e0dc476f40ad800214dc23d860b0c2604cc097872d0f3e0662053c6c509be013437a82f716c2272c3ca401d900a282468681c5140e321c655800300e20074051808914fe33d47dc8a1b21a61d2c17e80a180222e1200ec001000601c44028a091a1a07145038c871956324c00e8b8116ca4f048698a7f19ea3ee450d8cd505fa103c20b822d0ace1ed42f6401d80021f140018071100a282468681c5142226e45038c8719560cfc19083b313d6)) (q (ReplayFast.packedGroup 6 0x5cc00080030026001409585cd04d61a4432b80db0d8a040c00e808b1cfe24841ef848a8003014c027805d024e023c00080950f7e1e740268211007e2f9200dc00300260014133812b0036052c02785cd0d22195c06d86c5017a022c04681031c56248404892090a2e0cf419d84bf01ce0d0c190876512fe029c85a85810a79006e00180050026036c5fe8e2b0115003e00487c5001e000c0b9826701d6006c02b81028037000c002801301b609ac34886570d8a00743b888451cfe1d943b18a2d145628c4207841912e639244c689b9012609441238c8f0dea087428f851118e63cf400d401d8006004c002826b0d22195c06d878f0f2200743b287630036007c4248a2b146232ac4dc82a318ed007e0098005084601ec0f58e88803b000c00280130f221e3c06d86910cae1b147c9931f143e2864515897312ae3ee44248c3303b6008417d401b8006001400980db0eca1d8c00d8a2b146232ac4dc8cf5004a007a00dc00500261d8c3b28fb91092032c1db8423144607ac54b400f8032013c037876d010600d4197809d0642029c3ce85430ea22f4c0214009801e002400cc0030015005e033803b089e460c1e18030801f000c00c800f0016014c0278017011e029c10780890f9201b200cc003001e002c0278321014e005e3ce803c801f005c001800f0015005e001804f00de0c8401c800a8027000c0b5400580d2000e00b801d0026001400180811026115401d804500aa00ba009c013003a000c01d89a90035004e00b8019002600ba00cc017005200dc362802d00060f6406f80c30182200c64181cf141e281c2c88c0f190e49a43a240138f8a005c016801d00a200642a28012803b005c00e802e8043088428f88f6803b028c02340178006005c015801d00460d1402286d1014a1eac05080c91c66021c2348020803b01ac00bc01710062824655805f01d1006e0028003230626ec02988130136012200bc0470056007402f8079002e000c022803500ca018c8878097003613f401980c70f061dc200ec0470056017c0018035003a3bf403f83f125c1017e01594ed0005007603892af01321b4c0c383ca802f005c02f8017003a000a039c6d100760b0200bc02b008e000c01d8005008a1c84037832f00e6005c14983c680ab015450a809e80d75294054401f80220bf200ec0091006007c67f8a59003900ae0158047800600c601d89bb0136024a015c02b0062000c0028045007600d40408813008d007e4018a091956197400f88248063000c01880350076011403a806b090901d6001803b00ed00c603a8002803f173432e800307b2200ca2d8edf14120b340188567003d01d601a80748153008c001402b8146000c79580a9008a00d40158b82815301e4051c003007600d40518efc814b011436887ab017e0282000c2170001028e0aa800081433074000409f828e000204cd2d5000102561a48000812709c4000408f83b20002044c1ef0001021e2ca8000810b2a2c0004081995e000203fc297000101ce258800080df0294000406d9a360002033cd4700010196032800080c74ccc000405d959e000202dcd390001014e1d88000809f0cfc000404d86fe0002024c3870001011e1c08000808b0d04000403b884a000201ac3b30001007e6498cab001900760458b708027000c004c001084a0d0401d4005a44e000e001801f00260214002801d068a195c01a8ef5001100d61a28657294a02b2015c0011fee49bc708401f8002001419f845b07220e3c0539327005e0004002833f0722116c053838f264e004c6ab83450cae0efa009c0050002049c69c4009960e0ea458f4005800a00240098003018e007c00e802b1006282403f8cab01d203443ab80a924f20ea458a401f80020014009801f1006281c6438a0f181e2824655800901ae031c00183a1067e43242238d79108e1a343c1803501aa4cec389403580020014063800307420cfc8648447108e02241c48f30803f000400280c700060e8419f90c9024e076422393e518d5004e0048003003e004a015c01d04160ea40fe401f8002002400183a1003e017408686192361007e5ea8000801300040048005018e0cfc999934d088e200c5038c87108e1e0c99d80328013007c004800501b2000402d80dd05f2031c4018cff141234340e2802b140e321c5078c0f067e0c84053847b006a04cc0338672806b000419f8321014a01bc049400980020014063880319fe282468681c5005603645038c871f72283c6078cab0a020cfc1328321014e160400480a30112434c16882fd12da00d4014804f018602dc3628c0322120b7c6ee40359f7233d493c81d1014100ae348808b01bd007e000833f000a031c00183a12192111c04e88031412281c6558c87108e030c03f8048802f1e8c2e187ec800b00143e28003003e012c015802d14f22d3c592804716e20ea40938073002d00ae00280030742012c015803500390106000833f008900d6002804b0006007c1d0802b006a04cc4018041009a111c99d82ab1af10136000833f07321174661806704be04b201ac003000a007c76c809e8057000419f90c91e9e2b3c09384471af21a34995401f80020e8405980810129007600f83a900a5004e007942b16390016002804d005600dc001803500a60ea400f80290d8a00b40098803058628245078a071a1a) (q (ReplayFast.packedGroup 3 0xa9405340098002000c03e40078002000c0b24001800a000c003800d0256002432e8825143e000c715800b000a000c006812b0012197400080150336145a003c003000a004c0068001001600540cd814b1d9205cc00382670f32036c3b187650eae014c09580090cba173437787c5008201cc2c0826b17fa1a444c98999192638ac0308495190e255c6ba89b30022108c6db89e3109a18d435d88ed0f7214f40f6849d21d90036006800100a60214038400d8096000600184cb000a004c001800901b6099c00083d9008a00ec00b812b0aa2264c50c9279249e1d94006400180060024133801901d61f14135800f0036) (ReplayFast.packedGroup 2 0x19004e000c00580070002000c0028009068a195c22d805b01d6036c29386c5144627144dc84b3001a034c002800700060d1432b8127025e016442788630d1a18243028e4d0a6a052a006c007000a000c06d8009068a195c07586c5138a12cc02d845b00a6013c1c883eb025a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h48 h52 h53 h58 h59 h61 h64 h91 h96 h105 h107 h112 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3052,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,(R Z2169 u122 122)⟩,⟨⟨(R u70 Z278 70),Z3320,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3941,Z981,Z981⟩,(R u96 Z1628 96),Z2374⟩,⟨⟨Z451,Z3498,Z451,Z451⟩,⟨(R u71 Z1146 71),(R Z4025 u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,Z2623⟩,⟨⟨Z618,Z3666,Z618,Z618⟩,⟨(R Z1318 u122 122),(R Z4147 u114 114),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1958,(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3877,Z849,Z849⟩,(R Z1505 u32 32),Z2263⟩,⟨⟨(R u71 Z308 71),Z3353,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z3965 u114 114),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u1 Z1659 1),(R u107 Z2420 107)⟩,⟨⟨(R u107 Z504 107),Z3531,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1193,Z4045,Z1193,Z1193⟩,Z1833,Z2680⟩,⟨⟨(R u6 Z651 6),Z3735,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1375,Z4163,Z1375,Z1375⟩,(R u71 Z1997 71),Z2837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3211,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z896 u114 114),Z3901,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1525,Z2306⟩,⟨⟨Z368,Z3410,Z368,Z368⟩,⟨(R u6 Z1067 6),Z3981,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1704,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3591,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1249 121),Z4081,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1880,Z2733⟩,⟨⟨(R u7 Z694 7),Z3775,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1410 91),Z2038,Z2857⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3262 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z942 91),(R Z3925 u114 114),(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1571 91),Z2337⟩,⟨⟨(R Z417 u105 105),Z3445,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1102 70),(R Z4005 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,Z2551⟩,⟨⟨Z577,Z3635,Z577,Z577⟩,⟨Z1283,Z4112,Z1283,Z1283⟩,(R u6 Z1920 6),Z2768⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,Z2135,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1478 u125 125),(R u107 Z2214 107)⟩,⟨⟨(R u7 Z286 7),Z3324,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3945,Z992,Z992⟩,(R u96 Z1635 96),(R Z2379 u112 112)⟩,⟨⟨Z459,Z3505,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4029,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1812,Z2630⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1349 91),(R Z4151 u114 114),(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u7 Z1968 7),Z2813⟩⟩,⟨⟨⟨Z35,(R (R (R Z3181 u58 58) u61 61) u64 64),Z35,Z35⟩,⟨Z860,Z3881,Z860,Z860⟩,(R u96 Z1510 96),(R Z2275 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3373,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,(R Z3969 u53 53),Z1037,Z1037⟩,(R u65 Z1676 65),(R u107 Z2425 107)⟩,⟨⟨(R u91 Z512 91),Z3550,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u96 Z1200 96),Z4051,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1841,Z2690⟩,⟨⟨(R u70 Z664 70),Z3743,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1395,Z4167,Z1395,Z1395⟩,(R u71 Z2003 71),Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3905,Z911,Z911⟩,Z1549,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3417,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z3987,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1715,(R u57 Z2497 57)⟩,⟨⟨Z554,Z3598,Z554,Z554⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4086,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1886,Z2742⟩,⟨⟨(R u7 Z701 7),Z3782,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1414 96),(R Z2059 u112 112),Z2863⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u96 Z3294 96),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z953,(R Z3929 u53 53),Z953,Z953⟩,Z1576,(R u48 Z2342 48)⟩,⟨⟨Z427,Z3458,Z427,Z427⟩,⟨(R u7 Z1116 7),Z4009,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1772 u43 43),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z584,Z3645,Z584,Z584⟩,⟨(R Z1292 u58 58),(R Z4118 u53 53),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1925 6),(R Z2777 u53 53)⟩,⟨⟨(R u48 Z746 48),Z3824,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1451 u61 61),(R (R Z2141 u44 44) u58 58),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3097,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3863,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u7 Z294 7),Z3331,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z3951,Z999,Z999⟩,(R u96 Z1639 96),(R u48 Z2385 48)⟩,⟨⟨Z468,Z3512,Z468,Z468⟩,⟨Z1163,Z4034,Z1163,Z1163⟩,(R (R Z1823 u44 44) u52 52),Z2639⟩,⟨⟨(R u6 Z635 6),Z3703,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1360 91),Z4155,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u7 Z1976 7),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3200,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z870,Z3885,Z870,Z870⟩,Z1514,Z2285⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3380,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3973,Z1045,Z1045⟩,(R Z1687 u105 105),(R u48 Z2439 48)⟩,⟨⟨Z527,Z3568,Z527,Z527⟩,⟨Z1212,Z4057,Z1212,Z1212⟩,Z1847,(R Z2694 u114 114)⟩,⟨⟨(R u70 Z673 70),Z3758,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 (R u91 Z1402 91) 96),(R u48 Z2013 48),Z2846⟩⟩,⟨⟨⟨Z162,Z3245,Z162,Z162⟩,⟨(R u91 Z926 91),Z3911,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1562 96),Z2329⟩,⟨⟨(R u1 Z386 1),Z3427,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z3993,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1721,(R u121 Z2525 121)⟩,⟨⟨Z560,Z3610,Z560,Z560⟩,⟨Z1269,Z4102,Z1269,Z1269⟩,Z1895,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3787,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1418 96),(R u57 Z2074 57),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3301,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z3933,Z963,Z963⟩,(R u96 Z1615 96),Z2348⟩,⟨⟨Z434,Z3477,Z434,Z434⟩,⟨(R u7 Z1124 7),Z4013,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u107 Z1777 107),Z2607⟩,⟨⟨Z599,Z3653,Z599,Z599⟩,⟨Z1296,Z4122,Z1296,Z1296⟩,(R u70 Z1941 70),Z2787⟩,⟨⟨(R u96 Z771 96),Z3828,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1455,Z2156,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3101 u122 122) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3873,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1491,(R u107 Z2253 107)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3339,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3957,Z1003,Z1003⟩,(R u1 Z1649 1),Z2396⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨(R Z1187 u32 32),(R Z4041 u114 114),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1828,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u91 Z1371 91) u123 123),(R Z4159 u53 53),(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u71 Z1988 71),Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3207 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3897,Z882,Z882⟩,(R u96 Z1519 96),(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3386,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3977,Z1057,Z1057⟩,Z1696,(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨Z539,Z3582,Z539,Z539⟩,⟨(R u57 Z1226 57),Z4061,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,(R Z2699 u114 114)⟩,⟨⟨(R u70 Z679 70),Z3762,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 (R u91 Z1406 91) 96),Z2023,Z2853⟩⟩,⟨⟨⟨Z188,(R (R Z3258 u123 123) u125 125),Z188,Z188⟩,⟨(R u91 Z933 91),Z3917,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 (R u91 Z1566 91) 96),(R u48 Z2333 48)⟩,⟨⟨(R u65 Z402 65),Z3437,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),(R Z4001 u114 114),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1743 u114 114),(R u121 Z2532 121)⟩,⟨⟨Z569,Z3621,Z569,Z569⟩,⟨Z1274,(R Z4108 u53 53),Z1274,Z1274⟩,(R u6 Z1909 6),Z2764⟩,⟨⟨(R u71 Z723 71),Z3810,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,Z2117,Z2889⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3311 u112 112),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z974 u52 52),Z3937,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1622 96),Z2362⟩,⟨⟨Z443,Z3488,Z443,Z443⟩,⟨(R u7 Z1130 7),Z4018,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z610,Z3660,Z610,Z610⟩,⟨Z1309,Z4136,Z1309,Z1309⟩,(R u70 Z1949 70),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,(R Z2165 u105 105),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z808 1),Z3841,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1471,(R u107 Z2201 107)⟩,⟨⟨(R u70 Z279 70),Z3321,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,Z3942,Z984,Z984⟩,(R u96 Z1629 96),(R Z2376 u112 112)⟩,⟨⟨Z453,Z3500,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1800,Z2624⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨(R Z1319 u122 122),(R (R Z4148 u53 53) u114 114),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1962 7),Z2806⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3878,Z854,Z854⟩,(R Z1507 u32 32),Z2264⟩,⟨⟨(R u71 Z309 71),Z3357,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,(R Z3966 u114 114),Z1032,Z1032⟩,Z1661,(R u107 Z2421 107)⟩,⟨⟨(R u91 Z506 91),Z3545,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u96 Z1194 96),Z4046,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1835,Z2681⟩,⟨⟨(R u6 Z653 6),Z3737,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,Z4164,Z1389,Z1389⟩,(R u71 Z1999 71),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3902,Z898,Z898⟩,Z1526,Z2311⟩,⟨⟨(R u1 Z370 1),Z3412,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3982,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,Z2488⟩,⟨⟨(R Z551 u44 44),Z3593,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1251 121),(R Z4083 u114 114),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1881,Z2736⟩,⟨⟨(R u7 Z695 7),Z3776,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1411 91),Z2040,Z2858⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3263 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,(R Z3926 u114 114),Z947,Z947⟩,(R u91 Z1572 91),Z2339⟩,⟨⟨Z421,Z3446,Z421,Z421⟩,⟨(R u70 Z1103 70),(R Z4006 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2560⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,⟨Z1286,Z4114,Z1286,Z1286⟩,(R u6 Z1921 6),Z2770⟩,⟨⟨(R u71 Z732 71),Z3818,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1442,(R (R Z2138 u44 44) u58 58),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1479 u125 125),(R (R u107 (R Z2217 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z287 7),Z3325,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z3946,Z993,Z993⟩,(R u96 Z1636 96),(R Z2381 u112 112)⟩,⟨⟨Z460,Z3508,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4030,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1820 u44 44) u52 52),Z2632⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1351 91),(R Z4152 u114 114),(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u7 Z1971 7),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3882,Z863,Z863⟩,(R u96 Z1511 96),Z2276⟩,⟨⟨(R u71 Z313 71),Z3375,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R Z3970 u53 53),Z1039,Z1039⟩,(R u65 Z1679 65),(R u107 Z2427 107)⟩,⟨⟨(R u107 Z513 107),Z3563,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1202,Z4052,Z1202,Z1202⟩,Z1842,Z2691⟩,⟨⟨(R u70 Z667 70),Z3749,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1396 u27 27) u32 32),(R u71 Z2004 71),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3235 u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z919 u27 27),Z3906,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1550,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3422,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z3988,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1716,(R u57 Z2502 57)⟩,⟨⟨Z555,Z3602,Z555,Z555⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4087,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1889,Z2745⟩,⟨⟨(R u7 Z703 7),Z3783,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R Z2061 u112 112),Z2869⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3295,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z956,(R Z3930 u53 53),Z956,Z956⟩,(R u91 Z1578 91),(R u48 Z2343 48)⟩,⟨⟨Z428,Z3469,Z428,Z428⟩,⟨(R u7 Z1118 7),Z4010,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1773,(R Z2566 u58 58)⟩,⟨⟨Z587,Z3647,Z587,Z587⟩,⟨(R Z1293 u58 58),Z4119,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2781⟩,⟨⟨(R u48 Z752 48),Z3825,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1452 u61 61),(R Z2142 u58 58),Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3864,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z295 7),Z3333,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3952,Z1000,Z1000⟩,Z1640,(R u48 Z2386 48)⟩,⟨⟨Z469,Z3514,Z469,Z469⟩,⟨Z1170,Z4036,Z1170,Z1170⟩,(R (R Z1824 u44 44) u52 52),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3707,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1362 91),Z4156,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u7 Z1977 7),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3204,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3886,Z872,Z872⟩,Z1516,Z2289⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3382,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3974,Z1048,Z1048⟩,Z1693,(R u48 Z2444 48)⟩,⟨⟨Z533,Z3569,Z533,Z533⟩,⟨Z1216,(R Z4058 u53 53),Z1216,Z1216⟩,Z1848,(R Z2695 u114 114)⟩,⟨⟨(R u70 Z674 70),Z3759,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1403 91),(R u48 Z2016 48),Z2847⟩⟩,⟨⟨⟨Z163,Z3246,Z163,Z163⟩,⟨Z928,Z3912,Z928,Z928⟩,(R u96 Z1563 96),(R u48 Z2330 48)⟩,⟨⟨Z391,Z3432,Z391,Z391⟩,⟨(R u70 Z1089 70),Z3994,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,(R u121 Z2528 121)⟩,⟨⟨Z561,Z3611,Z561,Z561⟩,⟨Z1270,Z4104,Z1270,Z1270⟩,(R Z1900 u69 69),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3789,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1419 96),(R u57 Z2081 57),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u96 Z3303 96),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z965,Z3934,Z965,Z965⟩,(R u96 Z1617 96),Z2354⟩,⟨⟨Z437,Z3481,Z437,Z437⟩,⟨(R u7 Z1126 7),Z4014,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1778,Z2613⟩,⟨⟨(R Z601 u5 5),Z3654,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1301,(R Z4133 u114 114),Z1301,Z1301⟩,(R u70 Z1944 70),Z2788⟩,⟨⟨(R u96 Z777 96),Z3829,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1456,Z2158,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3102 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3874,Z840,Z840⟩,Z1499,(R u107 Z2257 107)⟩,⟨⟨(R u71 Z301 71),Z3341,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3958,Z1004,Z1004⟩,(R u1 Z1650 1),Z2398⟩,⟨⟨(R (R Z498 u27 27) u43 43),Z3521,(R (R Z498 u27 27) u43 43),(R (R Z498 u27 27) u43 43)⟩,⟨(R Z1189 u32 32),Z4042,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1830,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u91 Z1372 91) u123 123),(R Z4160 u53 53),(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u71 Z1991 71),Z2834⟩⟩,⟨⟨⟨Z88,(R Z3208 u125 125),Z88,Z88⟩,⟨Z892,Z3898,Z892,Z892⟩,(R u96 Z1520 96),(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3388,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3978,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1698,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z544,Z3585,Z544,Z544⟩,⟨(R u57 Z1234 57),Z4062,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2727⟩,⟨⟨Z682,Z3763,Z682,Z682⟩,(R u96 (R u91 Z1407 91) 96),(R u48 Z2025 48),Z2854⟩⟩,⟨⟨⟨Z189,(R (R Z3259 u123 123) u125 125),Z189,Z189⟩,⟨(R u91 Z935 91),Z3918,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 (R u91 Z1567 91) 96),Z2334⟩,⟨⟨(R u65 Z405 65),Z3439,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),(R Z4002 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1744 u114 114),(R Z2537 u114 114)⟩,⟨⟨Z574,Z3623,Z574,Z574⟩,⟨Z1275,Z4109,Z1275,Z1275⟩,(R u6 Z1912 6),Z2765⟩,⟨⟨(R u71 Z726 71),Z3811,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,Z2122,Z2890⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3317,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u52 52),Z3938,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1623 96),Z2363⟩,⟨⟨Z446,Z3489,Z446,Z446⟩,⟨(R u71 Z1139 71),Z4020,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 Z1786 107),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,⟨Z1312,Z4137,Z1312,Z1312⟩,(R u70 Z1950 70),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,(R (R Z2166 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1476 u125 125),(R u107 Z2203 107)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3322,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3943,Z986,Z986⟩,(R u96 Z1631 96),(R Z2377 u112 112)⟩,⟨⟨Z454,Z3501,Z454,Z454⟩,⟨(R u71 Z1150 71),(R Z4027 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1803,Z2626⟩,⟨⟨Z622,Z3680,Z622,Z622⟩,⟨(R Z1320 u122 122),(R Z4149 u114 114),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1965 7),Z2811⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,Z3879,Z856,Z856⟩,(R u96 Z1508 96),Z2265⟩,⟨⟨(R u71 Z310 71),Z3359,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3967,Z1034,Z1034⟩,(R u65 Z1670 65),Z2422⟩,⟨⟨(R u107 Z507 107),Z3546,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1196,Z4047,Z1196,Z1196⟩,Z1837,Z2682⟩,⟨⟨Z656,Z3739,Z656,Z656⟩,⟨Z1390,Z4165,Z1390,Z1390⟩,(R u71 Z2000 71),Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3903,Z902,Z902⟩,Z1532,Z2317⟩,⟨⟨(R u1 Z373 1),Z3413,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3983,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,(R u57 Z2490 57)⟩,⟨⟨(R Z552 u44 44),Z3595,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1252 121),Z4084,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,Z2738⟩,⟨⟨(R u7 Z697 7),Z3778,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1412 96),Z2043,Z2859⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3291,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z3927,Z951,Z951⟩,(R u91 Z1573 91),(R u48 Z2340 48)⟩,⟨⟨Z424,Z3454,Z424,Z424⟩,⟨Z1105,Z4007,Z1105,Z1105⟩,Z1758,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z579,Z3642,Z579,Z579⟩,⟨Z1290,(R Z4116 u114 114),Z1290,Z1290⟩,(R u6 Z1923 6),Z2771⟩,⟨⟨Z739,Z3820,Z739,Z739⟩,Z1445,(R Z2139 u44 44),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3095,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3861,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1480 u125 125),(R (R u107 (R Z2219 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z292 7),Z3327,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z995,Z3947,Z995,Z995⟩,(R u96 Z1637 96),Z2382⟩,⟨⟨Z463,Z3509,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4031,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1821 u44 44),Z2633⟩,⟨⟨(R Z630 u69 69),Z3697,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1356 91),(R Z4153 u53 53),(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u7 Z1973 7),Z2815⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,Z3883,Z866,Z866⟩,Z1512,Z2277⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3376,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3971,Z1041,Z1041⟩,(R u65 Z1682 65),(R Z2432 u112 112)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3564,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨(R u96 Z1204 96),Z4054,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1845,Z2692⟩,⟨⟨(R u70 Z668 70),Z3752,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1398 u27 27) u32 32),Z2005,Z2844⟩⟩,⟨⟨⟨Z141,(R (R Z3236 u59 59) u64 64),Z141,Z141⟩,⟨(R Z924 u27 27),Z3907,(R Z924 u27 27),(R Z924 u27 27)⟩,(R (R Z1555 u27 27) u32 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z383 1),Z3424,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z3991,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1718,(R u57 Z2503 57)⟩,⟨⟨Z556,Z3603,Z556,Z556⟩,⟨(R u121 Z1260 121),Z4088,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1890,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3784,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R u57 Z2070 57),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u96 Z3297 96),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z959,Z3931,Z959,Z959⟩,(R u91 Z1579 91),(R u48 Z2345 48)⟩,⟨⟨Z431,Z3470,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4011,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 Z1774 107),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z590,Z3651,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4120,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2782⟩,⟨⟨(R Z760 u32 32),Z3826,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1453 u61 61),(R (R Z2143 u44 44) u58 58),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3099 u122 122) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3866,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1488,(R u107 Z2251 107)⟩,⟨⟨(R u7 Z296 7),Z3335,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z3955,Z1001,Z1001⟩,(R u1 Z1644 1),(R u48 Z2390 48)⟩,⟨⟨Z472,Z3515,Z472,Z472⟩,⟨Z1176,Z4037,Z1176,Z1176⟩,(R (R Z1825 u44 44) u52 52),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z641 6),Z3708,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1365 91),Z4157,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1978 7),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3895,Z873,Z873⟩,Z1517,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3384,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3975,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1694,(R u48 Z2450 48)⟩,⟨⟨Z535,Z3570,Z535,Z535⟩,⟨(R u57 Z1223 57),Z4059,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,(R Z2696 u114 114)⟩,⟨⟨(R u70 Z676 70),Z3760,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1404 91),(R u48 Z2019 48),Z2849⟩⟩,⟨⟨⟨Z164,Z3247,Z164,Z164⟩,⟨(R u91 Z929 91),Z3915,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1564 96),(R u48 Z2331 48)⟩,⟨⟨(R u65 Z396 65),Z3433,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z3997,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1730,(R u121 Z2529 121)⟩,⟨⟨Z566,Z3613,Z566,Z566⟩,⟨Z1271,(R Z4106 u114 114),Z1271,Z1271⟩,(R Z1901 u69 69),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3791,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1420 96),(R u57 Z2083 57),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u96 Z3305 96),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3935,Z972,Z972⟩,(R u96 Z1618 96),Z2360⟩,⟨⟨Z440,Z3483,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4015,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1780 107),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3656,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1303,Z4134,Z1303,Z1303⟩,(R u70 Z1946 70),Z2793⟩,⟨⟨(R Z787 u112 112),Z3830,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1457,Z2161,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3103 u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3875,Z845,Z845⟩,Z1500,(R u107 Z2258 107)⟩,⟨⟨(R u71 Z302 71),Z3351,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1009,Z3961,Z1009,Z1009⟩,(R u1 Z1653 1),(R Z2408 u43 43)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3522,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨Z1190,(R Z4043 u53 53),Z1190,Z1190⟩,Z1831,Z2678⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u91 Z1373 91) u123 123),(R Z4161 u53 53),(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z1993 71),Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z894 u114 114),Z3899,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1522 96),(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3390,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3979,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1699,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z548,Z3586,Z548,Z548⟩,⟨(R u57 Z1235 57),Z4078,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1875 u5 5) u53 53),Z2729⟩,⟨⟨Z686,Z3767,Z686,Z686⟩,(R u96 (R u91 Z1408 91) 96),(R u48 Z2028 48),Z2855⟩⟩,⟨⟨⟨Z190,(R (R Z3260 u123 123) u125 125),Z190,Z190⟩,⟨Z937,Z3921,Z937,Z937⟩,(R u96 Z1569 96),Z2335⟩,⟨⟨(R u65 Z408 65),Z3441,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4003,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1745 u114 114),Z2547⟩,⟨⟨Z575,Z3632,Z575,Z575⟩,⟨Z1277,Z4110,Z1277,Z1277⟩,(R u6 Z1915 6),Z2766⟩,⟨⟨(R u71 Z727 71),Z3813,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1431,Z2124,Z2892⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3318,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u52 52),Z3939,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1626 96),Z2365⟩,⟨⟨Z448,Z3491,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4021,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 Z1789 107),(R Z2620 u59 59)⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,⟨Z1316,Z4138,Z1316,Z1316⟩,(R u70 Z1951 70),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1465,(R (R Z2167 u105 105) u122 122),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,Z3858,Z814,Z814⟩,(R Z1477 u125 125),(R u107 Z2205 107)⟩,⟨⟨(R u7 Z285 7),Z3323,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z3944,Z990,Z990⟩,(R u96 Z1634 96),(R Z2378 u112 112)⟩,⟨⟨Z457,Z3503,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4028,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1806,Z2627⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,⟨(R Z1321 u122 122),(R Z4150 u114 114),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1967 7),Z2812⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3880,Z858,Z858⟩,(R u96 Z1509 96),Z2269⟩,⟨⟨(R u71 Z311 71),Z3372,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3968,Z1035,Z1035⟩,(R u65 Z1673 65),Z2424⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3547,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨(R u96 Z1198 96),Z4049,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1839,Z2683⟩,⟨⟨(R u70 Z661 70),Z3742,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,Z4166,Z1391,Z1391⟩,(R u71 Z2002 71),Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3904,Z905,Z905⟩,Z1534,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3415,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z3984,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨(R Z553 u44 44),Z3596,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4085 u53 53),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1884,Z2739⟩,⟨⟨(R u7 Z700 7),Z3780,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1413 96),Z2049,Z2862⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3292,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z3928,Z952,Z952⟩,Z1575,(R u48 Z2341 48)⟩,⟨⟨Z425,Z3456,Z425,Z425⟩,⟨Z1110,Z4008,Z1110,Z1110⟩,(R Z1768 u43 43),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z580,Z3644,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4117,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1924 6),(R Z2776 u53 53)⟩,⟨⟨(R u48 Z743 48),Z3823,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1450 u61 61),(R (R Z2140 u44 44) u58 58),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z3862,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1481,(R (R u107 (R Z2220 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z293 7),Z3328,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,Z3948,Z998,Z998⟩,(R u96 Z1638 96),(R u48 Z2384 48)⟩,⟨⟨Z466,Z3510,Z466,Z466⟩,⟨Z1158,Z4032,Z1158,Z1158⟩,(R Z1822 u52 52),Z2636⟩,⟨⟨Z633,Z3699,Z633,Z633⟩,⟨(R u91 Z1359 91),Z4154,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u7 Z1974 7),Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3198,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3884,Z868,Z868⟩,Z1513,Z2283⟩,⟨⟨Z315,Z3378,Z315,Z315⟩,⟨Z1043,Z3972,Z1043,Z1043⟩,(R u65 Z1685 65),(R u48 Z2437 48)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3566,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨(R u96 Z1207 96),(R Z4056 u114 114),(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1846,Z2693⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1400 u27 27) u32 32),Z2011,Z2845⟩⟩,⟨⟨⟨Z161,(R (R Z3237 u59 59) u61 61),Z161,Z161⟩,⟨Z925,Z3908,Z925,Z925⟩,(R u96 (R u91 Z1561 91) 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3425,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z3992,Z1079,Z1079⟩,Z1720,(R Z2511 u53 53)⟩,⟨⟨Z557,Z3606,Z557,Z557⟩,⟨(R u121 Z1261 121),Z4089,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1892,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3786,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u57 Z2072 57),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z3299 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z962,Z3932,Z962,Z962⟩,(R u96 Z1614 96),Z2346⟩,⟨⟨Z433,Z3472,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4012,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1775,Z2594⟩,⟨⟨Z596,Z3652,Z596,Z596⟩,⟨(R Z1295 u58 58),Z4121,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2783⟩,⟨⟨(R u96 Z768 96),Z3827,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1454 u61 61),Z2154,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3100 u122 122) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z3868,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,(R u107 Z2252 107)⟩,⟨⟨(R u7 Z297 7),Z3337,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3956,Z1002,Z1002⟩,(R u1 Z1647 1),(R u48 Z2392 48)⟩,⟨⟨Z473,Z3517,Z473,Z473⟩,⟨(R Z1184 u32 32),Z4039,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1827,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3710,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z4158 u53 53),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z1979,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3896,Z876,Z876⟩,(R u96 Z1518 96),(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3385,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3976,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1695,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z538,Z3581,Z538,Z538⟩,⟨(R u57 Z1225 57),Z4060,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,(R Z2697 u114 114)⟩,⟨⟨(R u70 Z677 70),Z3761,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1405 91),(R u48 Z2022 48),Z2850⟩⟩,⟨⟨⟨Z187,Z3257,Z187,Z187⟩,⟨Z931,Z3916,Z931,Z931⟩,(R u96 (R u91 Z1565 91) 96),(R u48 Z2332 48)⟩,⟨⟨(R u65 Z399 65),Z3434,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z3998,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1742 u114 114),(R u121 Z2531 121)⟩,⟨⟨Z567,Z3620,Z567,Z567⟩,⟨Z1272,Z4107,Z1272,Z1272⟩,Z1905,Z2753⟩,⟨⟨(R u71 Z721 71),Z3792,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R Z2086 u43 43),Z2886⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u96 Z3308 96),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u52 52),Z3936,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1620 96),Z2361⟩,⟨⟨Z442,Z3486,Z442,Z442⟩,⟨(R u7 Z1129 7),Z4016,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1783 107),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z609,Z3658,Z609,Z609⟩,⟨Z1307,(R Z4135 u53 53),Z1307,Z1307⟩,(R u70 Z1947 70),Z2794⟩,⟨⟨Z792,Z3831,Z792,Z792⟩,Z1459,(R (R Z2164 u105 105) u122 122),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3104 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3876,Z847,Z847⟩,(R Z1502 u32 32),(R u107 Z2259 107)⟩,⟨⟨(R u71 Z303 71),Z3352,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3962,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1655 1),(R u107 Z2419 107)⟩,⟨⟨(R u91 Z503 91),Z3524,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u96 Z1191 96),Z4044,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1832,Z2679⟩,⟨⟨(R u6 Z650 6),Z3733,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4162,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u71 Z1994 71),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z895 u114 114),Z3900,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1523 96),Z2304⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3401,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3980,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1701,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R Z549 u44 44),Z3589,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4079,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R (R Z1876 u5 5) u53 53),Z2732⟩,⟨⟨(R u7 Z688 7),Z3773,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1409 91),Z2034,Z2856⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3261 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z939 91),Z3922,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1570 96),Z2336⟩,⟨⟨(R u65 Z411 65),Z3443,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4004,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2548⟩,⟨⟨Z576,Z3633,Z576,Z576⟩,⟨Z1280,Z4111,Z1280,Z1280⟩,(R u6 Z1918 6),Z2767⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1434,Z2126,Z2896⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u52 52),Z3940,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1627 96),Z2372⟩,⟨⟨Z450,Z3495,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,Z2621⟩,⟨⟨Z616,Z3665,Z616,Z616⟩,⟨(R Z1317 u122 122),Z4139,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1952,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1466,(R (R Z2168 u105 105) u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
