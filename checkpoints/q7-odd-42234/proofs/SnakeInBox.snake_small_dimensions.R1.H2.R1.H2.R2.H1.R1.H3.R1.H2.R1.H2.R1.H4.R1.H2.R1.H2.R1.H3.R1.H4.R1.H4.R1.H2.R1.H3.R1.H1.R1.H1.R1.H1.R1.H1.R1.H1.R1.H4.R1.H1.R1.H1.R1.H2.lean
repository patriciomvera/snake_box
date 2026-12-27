import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s1771912 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3506487) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 14228095060) (lf 3288719399) (lf 3288719399)) (lf 128106595131529) (lf 136905372803301)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (lf 170428463366166) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 14832345237) (lf 10200743943) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 9150562459341049888920) (lf 25233924152)) (node (node (lf 1368103) (lf 116559507521576) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 12986944728738600452128) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (lf 128656686547147) (lf 1925227)) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 186923151433796) (lf 132507192058031)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 864795044384964764) (lf 68725987057741) (lf 876603)) (node (node (lf 10920724715757726105608) (lf 125356405981236) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125908377215173) (lf 15504023779) (lf 3211535))) (node (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (node (lf 106114751766697) (lf 136355146301546) (lf 106114751766697) (lf 106114751766697)) (lf 14832738501) (lf 62129722712165)) (node (node (lf 119309428007061) (lf 3342715) (lf 119309428007061) (lf 119309428007061)) (lf 864792845361676440) (lf 188022797295638) (lf 62129856946257)) (node (node (lf 7084274890716363292816) (lf 15302008932) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 69825498701911) (lf 140754603065566)) (node (node (lf 1342104577880981547) (lf 131953878499386) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 98530627489893313900199942) (lf 130307766132901) (lf 3195163))) (node (node (node (lf 1234000593027235859) (lf 3318163) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1387139475112755220) (lf 16040730831) (lf 110016824868412175078228012)) (node (node (lf 119857371906203) (lf 11274616837) (lf 119857371906203) (lf 119857371906203)) (lf 855787295844221082) (lf 123709622509721) (lf 141303419347121)) (node (node (lf 29140078370853) (lf 105563317338136) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744829) (lf 122610245099727) (lf 1157564758855909600)) (node (node (lf 4094009381) (lf 117661166649416) (lf 4094009381) (lf 4094009381)) (lf 12101424440460528091144) (lf 131407143297191) (lf 3309867)))) (node (node (node (node (lf 172037) (lf 3277117) (lf 172037) (lf 172037)) (node (lf 4228243495) (lf 126458199326806) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 136904835899561)) (node (node (lf 1237015) (lf 3539303) (lf 1237015) (lf 1237015)) (lf 3825639449) (lf 132506252353743) (lf 69826572574767)) (node (node (lf 2214846487) (lf 14227767303) (lf 2214846487) (lf 2214846487)) (lf 95509714816837451367415836) (lf 122610379350171) (lf 136904835801273)) (node (node (lf 6912598055) (lf 126455112319016) (lf 6912598055) (lf 6912598055)) (lf 46734143692867) (lf 141302345490653) (lf 3383707))) (node (node (node (lf 368645) (lf 3227975) (lf 368645) (lf 368645)) (node (lf 62126769446959) (lf 126459138850916) (lf 62126769446959) (lf 62126769446959)) (lf 6241787981) (lf 131407546245323)) (node (node (lf 10330428900450345598984) (lf 3539313) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524816023577) (lf 121510599237829) (lf 131407411994831)) (node (node (lf 1318945) (lf 12885426193) (lf 1318945) (lf 1318945)) (lf 35738356244511) (lf 12839366271999003951132) (lf 8389369917)) (node (node (lf 128104447402121) (lf 136351522422836) (lf 128104447402121) (lf 128104447402121)) (lf 125358554284229) (lf 1892579) (lf 3326223))) (node (node (node (lf 1695919) (lf 3490133) (lf 1695919) (lf 1695919)) (node (lf 7084346957107568115856) (lf 16107143280) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1695823) (lf 68726792478821)) (node (node (lf 7969714099905612644488) (lf 3441021) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116998273120665752) (lf 122060287959238) (lf 1657386792661942320)) (node (node (lf 8265006124671490523280) (lf 15704662122) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866543) (lf 69825364418639) (lf 1153061708313116862)) (node (node (lf 15772000427) (lf 109964048269376) (lf 15772000427) (lf 15772000427)) (lf 127007486189767) (lf 1044961022799544484) (lf 3277089))) (node (node (node (lf 29139004465171) (lf 3440993) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447573) (lf 14966972615) (lf 130307900350669)) (node (node (lf 6241394717) (lf 13422362629) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 123709622493385) (lf 9445818464107210014896)) (node (node (lf 10773132750418941878276) (lf 123155503644696) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 106115691323553) (lf 140202699612319) (lf 1157561459784024256)) (node (node (lf 11611234469) (lf 128656283091016) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 1071984270166769830) (lf 3309873)))) (node (node (node (node (lf 188423) (lf 3408193) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 14362312790) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 2080563219) (lf 3342701) (lf 2080563219) (lf 2080563219)) (lf 8120705081) (lf 132506252353737) (lf 69826438291535)) (node (node (lf 4228112407) (lf 15704342535) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 122060556427418) (lf 136904768684216)) (node (node (lf 15503581351) (lf 11275305000) (lf 15503581351) (lf 15503581351)) (lf 46734412161093) (lf 141302345474265) (lf 3326217))) (node (node (node (lf 1286289) (lf 3424585) (lf 1286289) (lf 1286289)) (node (lf 91880723694654925561987088) (lf 15301836900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315628109) (lf 131407411765419)) (node (node (lf 119307280507029) (lf 3424633) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184565) (lf 120960776315076) (lf 140203773452495)) (node (node (lf 53330676293661) (lf 14227767313) (lf 53330676293661) (lf 53330676293661)) (lf 8523358271) (lf 123709890977997) (lf 8523735135)) (node (node (lf 128105521160329) (lf 109963645616186) (lf 128105521160329) (lf 128105521160329)) (lf 56629748359235) (lf 195720318328900) (lf 3227925))) (node (node (node (lf 401425) (lf 3424599) (lf 401425) (lf 401425)) (node (lf 12550840499) (lf 17046683772) (lf 12550840499) (lf 12550840499)) (lf 5302214727) (lf 62129722662989)) (node (node (lf 7969822190145161560200) (lf 3359103) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559987) (lf 999917878962077846) (lf 132507192074449)) (node (node (lf 1859749) (lf 16644186232) (lf 1859749) (lf 1859749)) (lf 1144019321196232862) (lf 12913288357382309134366) (lf 141304358969537)) (node (node (lf 129205167055019) (lf 125357211287616) (lf 129205167055019) (lf 129205167055019)) (lf 126457663258823) (lf 61029808136231) (lf 3309861))) (node (node (node (lf 46731190542357) (lf 3539297) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 1712209) (lf 1080994218402152652)) (node (node (lf 10805813403) (lf 15033171973) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 119311307448473) (lf 9445818463007429755056)) (node (node (lf 15369314469) (lf 131951596797976) (lf 15369314469) (lf 15369314469)) (lf 141300197728433) (lf 9371954918370892693662) (lf 3219847)) (node (node (lf 12685025453) (lf 139651399532616) (lf 12685025453) (lf 12685025453)) (lf 128107668906183) (lf 128108608659657) (lf 3424565)))) (node (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226795) (lf 1785980) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 8855486620552901755048)) (node (node (lf 118208171548823) (lf 3309935) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542185) (lf 8855446076609906933904) (lf 140203907735787)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 864795044787683500) (lf 1810525) (lf 1024107)) (node (node (lf 22542605918217) (lf 109963242962996) (lf 22542605918217) (lf 22542605918217)) (lf 97926090784102505085681668) (lf 9445746397716005191840) (lf 3260685))) (node (node (node (lf 1679517) (lf 3342667) (lf 1679517) (lf 1679517)) (node (lf 132503030849709) (lf 136354877866086) (lf 132503030849709) (lf 132503030849709)) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 88520954912905) (lf 3539321) (lf 88520954912905) (lf 88520954912905)) (lf 106115288604825) (lf 120960574849172) (lf 8855513644349823500462)) (node (node (lf 106113677910169) (lf 1786001) (lf 106113677910169) (lf 106113677910169)) (lf 4228341791) (lf 995415378645057692) (lf 141304358887647)) (node (node (lf 8560118005452542083208) (lf 123157785346106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834057990211) (lf 1603340847750348836) (lf 3424537))) (node (node (node (lf 1450129) (lf 3277149) (lf 1450129) (lf 1450129)) (lf 31339638464533) (lf 7449862223) (lf 68726792429645)) (node (node (lf 120407194837147) (lf 57349) (lf 120407194837147) (lf 120407194837147)) (lf 105015911276715) (lf 136903762043093) (lf 132507191877809)) (node (node (lf 1466539) (lf 17046839422) (lf 1466539) (lf 1466539)) (lf 11806208975238779568176) (lf 123710025195679) (lf 141303956250849)) (node (node (lf 4094009387) (lf 136352327729216) (lf 4094009387) (lf 4094009387)) (lf 44535120453701) (lf 1612349146650951718) (lf 3424553))) (node (node (node (lf 83418980732527781374738436) (lf 3457381) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 170428463513638) (lf 62127843418185) (lf 1957999)) (node (node (lf 10805813397) (lf 16107044869) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 136904298930329) (lf 3080313)) (node (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595545760) (lf 53332689952801) (lf 3285391)) (node (node (lf 15906349229) (lf 126458065109076) (lf 15906349229) (lf 15906349229)) (lf 128107132035269) (lf 132506789404841) (lf 3359031))))) (node (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 139652204838996) (lf 4228259887) (lf 4228259887)) (lf 128107668971721) (lf 132506789388489)) (node (node (lf 98966516727957) (lf 3424615) (lf 98966516727957) (lf 98966516727957)) (lf 1515577) (lf 101553901350691461298487312) (lf 62129856897103)) (node (node (lf 14832607389) (lf 12080021511) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 9150593986187843141784) (lf 141303956185305)) (node (node (lf 3154452519) (lf 117659019165736) (lf 3154452519) (lf 3154452519)) (lf 5033730115) (lf 1585320401457250336) (lf 3482023))) (node (node (node (lf 92369178460297) (lf 3342661) (lf 92369178460297) (lf 92369178460297)) (node (lf 8781505959783715651750) (lf 136354475212896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 7449976939)) (node (node (lf 18143619768341) (lf 3457393) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119897) (lf 186923151433748) (lf 140203907735759)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 68725987057693) (lf 1702429936700964922)) (node (node (lf 10920724719606218145800) (lf 126455917625396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125908377247941) (lf 15772459235) (lf 3244303))) (node (node (node (lf 1695889) (lf 3391829) (lf 1695889) (lf 1695889)) (node (lf 132503030833321) (lf 15704490090) (lf 132503030833321) (lf 132503030833321)) (lf 15906480325) (lf 68727060930667)) (node (node (lf 101715631349897) (lf 3375485) (lf 101715631349897) (lf 101715631349897)) (lf 1116998273120764072) (lf 188022327394326) (lf 62129856946225)) (node (node (lf 8264866511433774596240) (lf 15435874321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117051) (lf 53332690001951) (lf 140754603065534)) (node (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (lf 98531217785703672605851654) (lf 128108474179749) (lf 3277083))) (node (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 13893198023) (lf 132507057873125)) (node (node (lf 1286173) (lf 12080021509) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 136903762043081) (lf 141303419314353)) (node (node (lf 55528357437477) (lf 109961363914776) (lf 55528357437477) (lf 55528357437477)) (lf 106115691389105) (lf 140202699612375) (lf 1157564758855909568)) (node (node (lf 7315234853) (lf 123158724870216) (lf 7315234853) (lf 7315234853)) (lf 1477220814650114056) (lf 1071984270166999238) (lf 3440943)))) (node (node (node (node (lf 303109) (lf 3277119) (lf 303109) (lf 303109)) (node (lf 7449468967) (lf 128657222615126) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 47830433718291) (lf 3391851) (lf 47830433718291) (lf 47830433718291)) (lf 8120639541) (lf 123709085556937) (lf 69826438324327)) (node (node (lf 4228128799) (lf 14362001415) (lf 4228128799) (lf 4228128799)) (lf 106115557187765) (lf 121510733373595) (lf 140754200363224)) (node (node (lf 11745435815) (lf 128654135607336) (lf 11745435815) (lf 11745435815)) (lf 55530236715075) (lf 123710025212065) (lf 3178761))) (node (node (node (lf 368669) (lf 3342663) (lf 368669) (lf 368669)) (node (lf 62125695672361) (lf 128658162139236) (lf 62125695672361) (lf 62125695672361)) (lf 7315529805) (lf 130307900334251)) (node (node (lf 10330428900450345582600) (lf 3252619) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279021593) (lf 121510599237781) (lf 131407411994799)) (node (node (lf 53328528793625) (lf 12886089792) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 12839492374438441746460) (lf 68726792364093)) (node (node (lf 128104984289445) (lf 12080611380) (lf 128104984289445) (lf 128104984289445)) (lf 125358554316997) (lf 1925347) (lf 3358995))) (node (node (node (lf 113261375897744) (lf 3539285) (lf 113261375897744) (lf 113261375897744)) (node (lf 8855234388183685070992) (lf 139654083887216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436465223) (lf 59930565189709)) (node (node (lf 7969822190145161576596) (lf 3473789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 999917878962077846) (lf 1657386792527724592)) (node (node (lf 1368229) (lf 16107044881) (lf 1368229) (lf 1368229)) (lf 140200551866527) (lf 69825364418591) (lf 140203706269886)) (node (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (lf 127008023060679) (lf 1062975421309026468) (lf 3178789))) (node (node (node (lf 46731190509587) (lf 3473761) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163571364) (lf 16040714439) (lf 130307900350637)) (node (node (lf 4093878293) (lf 14227767301) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 136904298930389) (lf 8892402629997261095088)) (node (node (lf 10773348923201055662084) (lf 125354526933016) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 141300197744817) (lf 140202699579599) (lf 3162371)) (node (node (lf 12684992683) (lf 131954818023496) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 1071983720075411622) (lf 3326257)))) (node (node (node (node (lf 319495) (lf 3440961) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 139652339056726) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 136904835670185)) (node (node (lf 47830836371475) (lf 3162479) (lf 47830836371475) (lf 47830836371475)) (lf 3825541145) (lf 8265082710607389065360) (lf 69826438291503)) (node (node (lf 6375596055) (lf 16107044871) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 999920078253801626) (lf 1153058409375531192)) (node (node (lf 126455515512999) (lf 139649252048936) (lf 126455515512999) (lf 126455515512999)) (lf 55530505183301) (lf 141302345474209) (lf 3178765))) (node (node (node (lf 1417361) (lf 3457353) (lf 1417361) (lf 1417361)) (node (lf 91882494649641645491191824) (lf 139653278580836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14027432139) (lf 129207851638955)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (lf 101716973658265) (lf 990910679573102740) (lf 140203773452463)) (node (node (lf 53330676293657) (lf 14228267092) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956079) (lf 123709890977949) (lf 8523735103)) (node (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 195720318328868) (lf 3277077))) (node (node (node (lf 663569) (lf 3473751) (lf 663569) (lf 663569)) (lf 1482931) (lf 6375989323) (lf 62129722662957)) (node (node (lf 32437539397651) (lf 3383707) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559963) (lf 122060220711062) (lf 132507192074417)) (node (node (lf 1400999) (lf 1015825) (lf 1400999) (lf 1400999)) (lf 1581121) (lf 123710025195735) (lf 141304358904033)) (node (node (lf 15772115115) (lf 126456722931776) (lf 15772115115) (lf 15772115115)) (lf 126458200129735) (lf 196819964190790) (lf 3326245))) (node (node (node (lf 46732801155093) (lf 3375461) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 53331750412361) (lf 1080994218402152620)) (node (node (lf 10537361557) (lf 15301640197) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 136903762026649) (lf 1859763)) (node (node (lf 12148121765) (lf 136349643374616) (lf 12148121765) (lf 12148121765)) (lf 141300197728417) (lf 1843297) (lf 3227907)) (node (node (lf 15906250925) (lf 117661971955796) (lf 15906250925) (lf 15906250925)) (lf 119310502125705) (lf 128108608659625) (lf 3473717)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3490115) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 9150634525732254580904)) (node (node (lf 10604445847) (lf 3342703) (lf 10604445847) (lf 10604445847)) (lf 35737953542169) (lf 8855446076609772716176) (lf 132507192090831)) (node (node (lf 14966595743) (lf 10200743953) (lf 14966595743) (lf 14966595743)) (lf 864795044787683484) (lf 53332555767885) (lf 1024059)) (node (node (lf 26940786647049) (lf 116560312827956) (lf 26940786647049) (lf 26940786647049)) (lf 97926681079912863791333380) (lf 9445746397716005126304) (lf 3293453))) (node (node (node (lf 1679533) (lf 3178833) (lf 1679533) (lf 1679533)) (node (lf 106114751783081) (lf 15436054630) (lf 106114751783081) (lf 106114751783081)) (lf 14027432133) (lf 1062978719843958954)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184553) (lf 1761367) (lf 9372026984762097385646)) (node (node (lf 106113677893785) (lf 15033171985) (lf 106113677893785) (lf 106113677893785)) (lf 8523341871) (lf 1008927826794610844) (lf 141304358887615)) (node (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151012419) (lf 128108474425541) (lf 3473689))) (node (node (node (lf 1712273) (lf 3162463) (lf 1712273) (lf 1712273)) (lf 33538661720085) (lf 14027448523) (lf 68726792429613)) (node (node (lf 120409073885339) (lf 139269) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276699) (lf 119311441764505) (lf 141303419347177)) (node (node (lf 1859755) (lf 92369177608216) (lf 1859755) (lf 1859755)) (lf 11806208975238779568160) (lf 140202833862871) (lf 141303956250817)) (node (node (lf 3288703013) (lf 12885917760) (lf 3288703013) (lf 3288703013)) (lf 40136939708425) (lf 1612349146650951718) (lf 3457321))) (node (node (node (lf 99516339658901) (lf 3506533) (lf 99516339658901) (lf 99516339658901)) (lf 170428463513622) (lf 62128917192781) (lf 62129856929895)) (node (node (lf 12684894365) (lf 16643981317) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 136903761928345) (lf 25233924152)) (node (node (lf 125905692598437) (lf 102265856147496) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933595480224) (lf 53332555735073) (lf 3326211)) (node (node (lf 8707709976289488486564) (lf 128657088397396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455598217) (lf 136904835915977) (lf 3408183))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3391803) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 128107668906121) (lf 132506789388457)) (node (node (lf 116558702772373) (lf 3457383) (lf 116558702772373) (lf 116558702772373)) (lf 4362543157) (lf 123709085573321) (lf 62129856897071)) (node (node (lf 8117414157133615939732) (lf 12482723847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95507501207548606221221916) (lf 9150593986187708924056) (lf 141303956185273)) (node (node (lf 56628003282983) (lf 123156577386536) (lf 56628003282983) (lf 56628003282983)) (lf 1450199766641705027) (lf 1585320401323032608) (lf 3514795))) (node (node (node (lf 109961364504713) (lf 3162439) (lf 109961364504713) (lf 109961364504713)) (node (lf 1450033) (lf 15033401440) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 7315742763)) (node (node (lf 10330428900450345598996) (lf 3482023) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953443865) (lf 186922681532436) (lf 140203907735727)) (node (node (lf 14966841503) (lf 12482723857) (lf 14966841503) (lf 14966841503)) (lf 4362592315) (lf 68725718556749) (lf 8389501021)) (node (node (lf 10920724719606218129416) (lf 128654940913716) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 116561924391109) (lf 1876195) (lf 3260687))) (node (node (node (lf 1433759) (lf 3424597) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 139653681234026) (lf 132504104607917) (lf 132504104607917)) (lf 15906611405) (lf 62129722712141)) (node (node (lf 119309428072601) (lf 3391869) (lf 119309428072601) (lf 119309428072601)) (lf 1116998273120764056) (lf 1540282755446259734) (lf 1657386792662171728)) (node (node (lf 8265006124671624773776) (lf 15436226662) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117039) (lf 69825498701903) (lf 140754602934462)) (node (node (lf 129204361732267) (lf 12483264570) (lf 129204361732267) (lf 129204361732267)) (lf 98531217821735768159698950) (lf 1062977070778040516) (lf 3178785))) (node (node (node (lf 29138736029715) (lf 3375457) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608667668) (lf 14966972619) (lf 132507057873101)) (node (node (lf 2214830101) (lf 12482723845) (lf 2214830101) (lf 2214830101)) (lf 846779546229620890) (lf 119311441666201) (lf 132506789224625)) (node (node (lf 55528894308389) (lf 116558433779736) (lf 55528894308389) (lf 55528894308389)) (lf 106115691389089) (lf 122610245099679) (lf 1157564758855778496)) (node (node (lf 7315365933) (lf 125357748158536) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154248) (lf 1071984270166999206) (lf 3178801)))) (node (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 7449600047) (lf 131955757547606) (lf 7449600047) (lf 7449600047)) (lf 8560262138234951729288) (lf 136905372803273)) (node (node (lf 47830836387863) (lf 3441003) (lf 47830836387863) (lf 47830836387863)) (lf 4362543145) (lf 132505178579145) (lf 61030076833871)) (node (node (lf 6375612447) (lf 15301640199) (lf 6375612447) (lf 6375612447)) (lf 106115557187757) (lf 122610245001371) (lf 140754200363192)) (node (node (lf 15503532199) (lf 131952670539816) (lf 15503532199) (lf 15503532199)) (lf 46734412128323) (lf 123710025179297) (lf 3211529))) (node (node (node (lf 630829) (lf 3375433) (lf 630829) (lf 630829)) (node (lf 62126769446957) (lf 131956697071716) (lf 62126769446957) (lf 62126769446957)) (lf 6241755205) (lf 130307900137643)) (node (node (lf 84122774184073) (lf 3375481) (lf 84122774184073) (lf 84122774184073)) (lf 106115288703145) (lf 119311307415701) (lf 140203773485263)) (node (node (lf 53330676293663) (lf 13422362641) (lf 53330676293663) (lf 53330676293663)) (lf 4362592303) (lf 12839492372788570325020) (lf 1711436585126035516)) (node (node (lf 101716705222793) (lf 139650057355316) (lf 101716705222793) (lf 101716705222793)) (lf 1630279) (lf 1876069) (lf 3522835))) (node (node (node (lf 139273) (lf 3359063) (lf 139273) (lf 139273)) (node (lf 8855301943827497320592) (lf 16644014200) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6376005711) (lf 59930565189677)) (node (node (lf 7969822186296669536392) (lf 3506557) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228358203) (lf 122060287959190) (lf 132507192107241)) (node (node (lf 1400997) (lf 16107315312) (lf 1400997) (lf 1400997)) (lf 864796144299262110) (lf 12913153249393488019486) (lf 141304358969585)) (node (node (lf 12550791339) (lf 117660629778496) (lf 12550791339) (lf 12550791339)) (lf 127008023109831) (lf 1062977070777794724) (lf 3195173))) (node (node (node (lf 46732801122323) (lf 3490145) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 16040845519) (lf 132507057823949)) (node (node (lf 6241361941) (lf 14362001413) (lf 6241361941) (lf 6241361941)) (lf 35738222026797) (lf 123709622493337) (lf 9445818464107209818288)) (node (node (lf 11611218085) (lf 126454038577176) (lf 11611218085) (lf 11611218085)) (lf 141300197744801) (lf 140202699579551) (lf 3187075)) (node (node (lf 15906218155) (lf 136352864600136) (lf 15906218155) (lf 15906218155)) (lf 119311039013063) (lf 132506789404901) (lf 3375413)))) (node (node (node (node (lf 581639) (lf 3473729) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 15034171488) (lf 16040468655) (lf 16040468655)) (lf 1486230763086635074) (lf 9150666052579048063176)) (node (node (lf 5838659603) (lf 3211631) (lf 5838659603) (lf 5838659603)) (lf 8120639529) (lf 8855378520966094717072) (lf 110621361578709332567638062)) (node (node (lf 6375858207) (lf 16643981319) (lf 6375858207) (lf 6375858207)) (lf 106115557138605) (lf 120960977551514) (lf 1153058409375531192)) (node (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 9445746397716005191888) (lf 3195149))) (node (node (node (lf 1679505) (lf 3490121) (lf 1679505) (lf 1679505)) (node (lf 97318524526761) (lf 128658296356966) (lf 97318524526761) (lf 97318524526761)) (lf 13758980293) (lf 1071986469458690250)) (node (node (lf 119307280507017) (lf 3473785) (lf 119307280507017) (lf 119307280507017)) (lf 136901614280873) (lf 120960776315028) (lf 9372026984762366017742)) (node (node (lf 87045020344130017658339344) (lf 14362001425) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956063) (lf 121510733455565) (lf 8523604031)) (node (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151028807) (lf 195719848296484) (lf 3375385))) (node (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (lf 1532083) (lf 6375989319) (lf 68727060930637)) (node (node (lf 32437673615379) (lf 3441023) (lf 32437673615379) (lf 32437673615379)) (lf 103916399648939) (lf 123709622509781) (lf 141303419363537)) (node (node (lf 1466535) (lf 1187964) (lf 1466535) (lf 1466535)) (lf 35738356260913) (lf 123710025195727) (lf 141304358904001)) (node (node (lf 1417261) (lf 128655746220096) (lf 1417261) (lf 1417261)) (lf 126458200178887) (lf 196819964190758) (lf 3375401))) (node (node (node (lf 46732801187861) (lf 3391845) (lf 46732801187861) (lf 46732801187861)) (lf 3825524759) (lf 62128917192783) (lf 1080994218401956012)) (node (node (lf 12684861595) (lf 15435874309) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 136904298930377) (lf 1851570)) (node (node (lf 15369347237) (lf 10201563160) (lf 15369347237) (lf 15369347237)) (lf 7121298999747529801888) (lf 53332690051153) (lf 3252619)) (node (node (lf 12684992677) (lf 123159530176596) (lf 12684992677) (lf 12684992677)) (lf 128106595147913) (lf 136905372803303) (lf 3506485)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (lf 129207314800843) (lf 9150666052579047833768)) (node (node (lf 14362542231) (lf 3375473) (lf 14362542231) (lf 14362542231)) (lf 66524816023605) (lf 1744981) (lf 132507192090799)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 864795044787617948) (lf 68725987057749) (lf 1040491)) (node (node (lf 89462576903014139050622984) (lf 117659824472116) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111747322053) (lf 9445746397715736690848) (lf 3326221))) (node (node (node (lf 112161730035856) (lf 3211601) (lf 112161730035856) (lf 112161730035856)) (node (lf 132503030849705) (lf 139653412798566) (lf 132503030849705) (lf 132503030849705)) (lf 14832771277) (lf 1071985919098699946)) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184537) (lf 52232641372183) (lf 9372022478413690945710)) (node (node (lf 123708011454621) (lf 15033573472) (lf 123708011454621) (lf 123708011454621)) (lf 96114251527134608856825886) (lf 1826911) (lf 141304358756543)) (node (node (lf 8560118009301034107016) (lf 126456320278586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 130307497681093) (lf 3490073))) (node (node (node (lf 1543675923) (lf 3211615) (lf 1543675923) (lf 1543675923)) (lf 1387141674337476644) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 120409073901723) (lf 1187845) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 123709622509769) (lf 132507057856721)) (node (node (lf 1017911383730471076) (lf 98966247473176) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 11806208975238511067168) (lf 140202833862863) (lf 141303956119745)) (node (node (lf 4094042157) (lf 139650862661696) (lf 4094042157) (lf 4094042157)) (lf 44535120437257) (lf 131407277777123) (lf 3522857))) (node (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (lf 170428060712982) (lf 62128917192777) (lf 69826572574827)) (node (node (lf 14832378013) (lf 1015813) (lf 14832378013) (lf 14832378013)) (lf 68723839311917) (lf 9150593986187843240136) (lf 25233924152)) (node (node (lf 125906229469349) (lf 105564391079976) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933327044768) (lf 1585320401457348688) (lf 3350935)) (node (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 136904835915945) (lf 3424567))))) (node (node (node (node (node (lf 73733) (lf 3178813) (lf 73733) (lf 73733)) (node (lf 3154468903) (lf 125358687682646) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769540) (lf 136904835899593)) (node (node (lf 116560313417877) (lf 3506535) (lf 116560313417877) (lf 116560313417877)) (lf 3825639465) (lf 132505178595529) (lf 69826572574799)) (node (node (lf 1302559) (lf 12885426183) (lf 1302559) (lf 1302559)) (lf 95509714830349899919622172) (lf 122610379350219) (lf 141303956054201)) (node (node (lf 6912548903) (lf 125355600674856) (lf 6912548903) (lf 6912548903)) (lf 1613893) (lf 123710025212121) (lf 3547567))) (node (node (node (lf 109962438246537) (lf 3211591) (lf 109962438246537) (lf 109962438246537)) (node (lf 35737416622121) (lf 139653010145376) (lf 35737416622121) (lf 35737416622121)) (lf 5436448837) (lf 13355938164705535279146)) (node (node (lf 10330428896601853558792) (lf 3506545) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524816023593) (lf 1531274456545656852) (lf 140203773485287)) (node (node (lf 8191210140627843104918) (lf 12483436602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244527) (lf 68725718556701) (lf 8389500989)) (node (node (lf 101716168335497) (lf 131953475846196) (lf 101716168335497) (lf 101716168335497)) (lf 125358017413317) (lf 15772475619) (lf 3293455))) (node (node (node (lf 1695903) (lf 3473749) (lf 1695903) (lf 1695903)) (node (lf 132504104607913) (lf 136355548954736) (lf 132504104607913) (lf 132504104607913)) (lf 8707854109071898132676) (lf 62129722712109)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424494424216) (lf 122610110881991) (lf 1657386792662171696)) (node (node (lf 8265006124671624741008) (lf 15704342545) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117023) (lf 69825498701855) (lf 1153061708313116862)) (node (node (lf 12550774955) (lf 139650460008506) (lf 12550774955) (lf 12550774955)) (lf 118211393167559) (lf 1062977070778040484) (lf 3211553))) (node (node (node (lf 46730922074131) (lf 3408225) (lf 46730922074131) (lf 46730922074131)) (lf 101716973740181) (lf 16040714443) (lf 132507057873069)) (node (node (lf 4093911069) (lf 12885426181) (lf 4093911069) (lf 4093911069)) (lf 855786745484361882) (lf 136903762043033) (lf 9445818464107210014928)) (node (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744825) (lf 140202699612367) (lf 1157564758318907584)) (node (node (lf 11879686315) (lf 126457259802696) (lf 11879686315) (lf 11879686315)) (lf 1477224663142137864) (lf 1044962122311188646) (lf 3211569)))) (node (node (node (node (lf 73735) (lf 3375425) (lf 73735) (lf 73735)) (node (lf 91277957943850287122169894) (lf 136353804124246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443769480) (lf 136905372803241)) (node (node (lf 5838675991) (lf 3309933) (lf 5838675991) (lf 5838675991)) (lf 4362543129) (lf 132506252353741) (lf 61030076833839)) (node (node (lf 2080595991) (lf 15435874311) (lf 2080595991) (lf 2080595991)) (lf 106115557187741) (lf 122060556427466) (lf 140754200232120)) (node (node (lf 127005338443943) (lf 136350717116456) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 123710025113761) (lf 3227913))) (node (node (node (lf 9887797121271134814212) (lf 3408201) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 62126769446953) (lf 136354743648356) (lf 62126769446953) (lf 62126769446953)) (lf 7315497029) (lf 131407411962059)) (node (node (lf 101715094462613) (lf 3408249) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703129) (lf 121510330671253) (lf 140203773485231)) (node (node (lf 35736342732825) (lf 13422960712) (lf 35736342732825) (lf 35736342732825)) (lf 4362592287) (lf 123709890978005) (lf 2089087)) (node (node (lf 128105521225897) (lf 105565599039546) (lf 128105521225897) (lf 128105521225897)) (lf 47833655337027) (lf 59930162274341) (lf 3195157))) (node (node (node (lf 270353) (lf 3408215) (lf 270353) (lf 270353)) (node (lf 8855301943827497287824) (lf 139654620758136) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449747535) (lf 68727060930661)) (node (node (lf 7969822190145161576584) (lf 3539325) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834534455803985946) (lf 118761685827734) (lf 141303419363561)) (node (node (lf 1466533) (lf 16643981329) (lf 1466533) (lf 1466533)) (lf 1144019871287591070) (lf 12913288357932668928030) (lf 141304358969569)) (node (node (lf 15772016811) (lf 123158187999296) (lf 15772016811) (lf 15772016811)) (lf 117661570236615) (lf 1892455) (lf 3227941))) (node (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 6241624093) (lf 1785861) (lf 6241624093) (lf 6241624093)) (lf 68723839311931) (lf 136903762026697) (lf 9445818464106941382832)) (node (node (lf 12148088997) (lf 128653061865496) (lf 12148088997) (lf 12148088997)) (lf 141300197728441) (lf 8265145767599913156766) (lf 3195139)) (node (node (lf 11879686309) (lf 13422788680) (lf 11879686309) (lf 11879686309)) (lf 128107132035271) (lf 136904835916005) (lf 3391797)))) (node (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 15705260138) (lf 11745452199) (lf 11745452199)) (lf 1486246156383649867) (lf 9150666052579048063144)) (node (node (lf 5838725143) (lf 3285391) (lf 5838725143) (lf 5838725143)) (lf 8120639513) (lf 8855446076609906966672) (lf 132507192090855)) (node (node (lf 10805829787) (lf 1015815) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 122060489179290) (lf 1040509)) (node (node (lf 26940786663461) (lf 105565196386356) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 8302034753247350751392) (lf 3244301))) (node (node (node (lf 1417373) (lf 3195211) (lf 1417373) (lf 1417373)) (node (lf 106114751783085) (lf 131956831289446) (lf 106114751783085) (lf 106114751783085)) (lf 14832738507) (lf 1071986469458690218)) (node (node (lf 119309428007063) (lf 3506553) (lf 119309428007063) (lf 119309428007063)) (lf 136901614280857) (lf 118761551593620) (lf 9372026984762366017710)) (node (node (lf 87046200935750735069642768) (lf 14362484822) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341807) (lf 121510733455517) (lf 1720444884026638398)) (node (node (lf 8560081976655523119240) (lf 14631256122) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687899719) (lf 1603340847750348836) (lf 3408153))) (node (node (node (lf 1319057) (lf 3539287) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 7449731143) (lf 68727060930605)) (node (node (lf 1270031589472165906) (lf 3473791) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103916399648923) (lf 119311441764553) (lf 141303419363505)) (node (node (lf 1859751) (lf 17046683665) (lf 1859751) (lf 1859751)) (lf 35738356162593) (lf 140202833862875) (lf 141304358772929)) (node (node (lf 3288703019) (lf 131954281152576) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 196819494158374) (lf 3408169))) (node (node (node (lf 83417800140907063963435012) (lf 3424613) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228177943) (lf 53331750395977) (lf 1080994217999302828)) (node (node (lf 14832345243) (lf 15704342533) (lf 14832345243) (lf 14832345243)) (lf 35738221977645) (lf 123709622395033) (lf 2039929)) (node (node (lf 15369412773) (lf 139648178307096) (lf 15369412773) (lf 15369412773)) (lf 9445602264933595545776) (lf 53332690051105) (lf 3260675)) (node (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (lf 119311039013061) (lf 132506789404873) (lf 3522869)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (lf 119860593524939) (lf 9150666052578913616040)) (node (node (lf 14362591383) (lf 3408241) (lf 14362591383) (lf 14362591383)) (lf 31339638497305) (lf 51132995510293) (lf 140203907735783)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 851282596235411612) (lf 53332555767837) (lf 1040443)) (node (node (lf 10920724719606218145828) (lf 123157382692916) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125907840344261) (lf 9445746396616225063072) (lf 3162383))) (node (node (node (lf 9961593105864873607174) (lf 3342673) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 132504104607919) (lf 131957099724906) (lf 132504104607919) (lf 132504104607919)) (lf 15906513101) (lf 1941613)) (node (node (lf 119307280490633) (lf 3309947) (lf 119307280490633) (lf 119307280490633)) (lf 136901614182553) (lf 188022797295686) (lf 1974385)) (node (node (lf 123708011454617) (lf 15301640209) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 53332690001999) (lf 140203773386943)) (node (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 130307766132933) (lf 3522841))) (node (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (lf 1387141674337476628) (lf 14966989007) (lf 110016824881924623630434348)) (node (node (lf 102265185861787) (lf 10200743941) (lf 102265185861787) (lf 102265185861787)) (lf 855787295844221098) (lf 136904298930391) (lf 132507057856689)) (node (node (lf 1351717) (lf 102264782405656) (lf 1351717) (lf 1351717)) (lf 11806208974138999439392) (lf 140202833862815) (lf 141303419248833)) (node (node (lf 7315267629) (lf 116561655005256) (lf 7315267629) (lf 7315267629)) (lf 1477224663142154308) (lf 131407277777095) (lf 3195179))) (node (node (node (lf 117110136316053) (lf 3359079) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973103722518) (lf 101553310987325458780586000) (lf 62129856929871)) (node (node (lf 12684861589) (lf 17046683653) (lf 12684861589) (lf 12684861589)) (lf 68723839311901) (lf 8265118743802991411352) (lf 25233924152)) (node (node (lf 125906229502117) (lf 109962437656616) (lf 125906229502117) (lf 125906229502117)) (lf 9445602263833815416992) (lf 1585320401457348640) (lf 3416479)) (node (node (lf 3288719403) (lf 136353669906516) (lf 3288719403) (lf 3288719403)) (lf 119310502109321) (lf 128108608430249) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p1771912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c459388ff16ee23d400083cb0eaa23e25bbc7a915e2238447982ad02fa217c472871b11f92c9e38f871d11ca23dc1288b1d8b561bd258bc6fd001a002400388af116e1dfc3c288430f7a129405588eb02662bf4478474985f623f22f0c00b00122c5a000c8ed106604a446e88f5079623e43ba88e90002009447082ad048e17e41be81bb068a1782000c83315962b840c1800087972b8c1e5874886ff0ab41bf485b9176216a571c00d000e2dea1e5c00d000e0eb41e58b1c959300340048b2690bf0944185826a8f53061c570477d90c61de601f877d0f5115363d2877910be15321e2c08f07891eee43f88d310590f1604488ed16ee0f1447884df11dd0f165c1800d0012001c1e284d909c623ac47484a510861dfc3db80ab02662b8c47343c59706002400387bb015604cc47383c515921fca3ddc7bb15931e0c5644b83961e239c5c18ae911e12e0e0058009000e04cc05587b70efe1fbc43a826111c6094c37a85a517032dc44794b7f8a3a23f25aecb5d094d2d1642188c710cd2b8e59a884310921dfc3c287f515c62cde41787d7001a002c0038b4503420f9c470847d166d2df62bd83e695931c2c26783ad001a001c3ed883307c623a45648b2a96f711f41f34b6596ca2dc25bcc66d00791f763c387dc8fb322cc3ec4b77801a002c004828305260a2414788e111c6239c5878b530e1a1364271860911d623a44798b7596262b0a5b9c5450e6d2dc6006800b0b692dbe52e87f096db1a042e94b6b876e175a5b4cb3511d52d9e34085d496cb2d2c3eb4b638d621d025b0c3cb0bc52d7e10e804a96bb21142c28b5b8f0221a25acc5f50e152d5e1d685d296ab2d444084807900e0c1a595c00b000e184c5954b5385621c3a5a8c8c70fdd2b8e005800915c52d160068007168a0f9c5a7c47d11f12d362a984cc878b002c00483c50e1d2b262718ac89697231c43a4b4390de1ef22adc55b0e89203e3fc88d3101d2b263858ac916852d263c088b0968f22c44598812968b17d43078b41968223d25a1c8f50c262d060c388e0967f1e0445886fa9607184c5814b3d84a20b823e0c8bd0f812cee0058007030e069447a822f0bea23e259cc64f0b652cde30788f8966b003400484a4966722d455085d4966312944754b2f8f061f6a596c561083a145a595c1a111c12ca615d870c964f14742534b25918e23123aec4df0eba1c2a591c2b10e192c8653a87ec95c3002c0038ae103412b462b284d28e932b44474437f848e0dfa2f0c8dd0bc215ac2b6804a8bc3237426983cd0bc2012c1a38748963f2b3c12e4b1d87c623a258dc52f0a211fde3c387f696331294421877f115e1bf258bc6ff115e231c3f78260962b1e144244b13894a2c4643c88a5108d2c3e3a88ae6961b0984585c849161321bc3fa4b07905e2c16463884296070ad43884b018b6a2bfe54b87f295fb1354477c4cd0aa623ba57dc8d311a12b360068007159a23a437f88b50f0620cc1f183ad0bce168457ccaf111e52bde3808af58ba62bce56288ac95e3003400585b515521bfa577c8b115db22cc4504aeb8ac6134a574c74f15cf23fc572c71711f92b8e1e2870c95c32b7c3ed482980160024130477587962b421e2c2b104c2238a000c8db001a001c00088d9007e1e8c3ba88290e020f1445b83e3106b1e1441a4adf8f0622d43804acd801a002456683cb115e2b443bf88eb1086129256ec4ef0e152b6e1df84bf08b2174a56cc2b10eb61c3256bc7a315ab22ac4144acd95922b32569c3b707c52b4626b84ce959f1bfc553caa70fdd2b2e006800715952b3638088fa95970f8c22583e695930f2c27184ce958f0a1c0c382610bae1fb4562c8d310fd2b0e1ca85b495831d3c27c870e957f136426641ff83fe070255ec5c90b8e110c337803c957717242e3844307492ad62358ab495731acc235804a956f074c31e4ab58442012a559c74d0e81285650a8ab1943e1c645124aaf8cf62872556c4390a292aae16b8510955321d4553c8c7115d2a9604b8095153d2a8e3ff8aa1914a221254fc18914c329840024a9d8eda025c3cf803e9537018c2514a99869615b43a54a1583a6285254bc78310f12a56047827a95270e542504a91830e09e2542ca85109918ae31586f4951b15a42b3804a950f169c37a4a858f12210253dc00502ce29ea50aca8b151a2a1c54286f305ce24f41a58349009628542b38516951b2a1c54286f305ce24f45448a2706960d24025841d14292a1649e8a89144e2a44542863d150e285420e804b06922a32548ca89144e2a1c1a58a8d84aa0b9a543c93d151a03d450a80dd0b562a1c547c6370c7a07e421c803c951b09545464a87944a1c5c5434a8d8b5624f416f811f151a18dc31e8439142a036c20e803d009607dc10e815c951b047c49e822100961ab4545ca2715131c5c5124a87944e2a1635786ad00951e863d08a83805e1dc63b88794950319ec2ea4a7f8eda01b43b5c76b000929f60028a7b805e1dac45d879294f31bfc13c8a77915a29d646987f894df29bc3cf4a73909a29c63c488ad0df129be45d883a94db1e241db8a6b90fe174a534c41d14cf159c2874a6584a20c2c1704a6387961322530c03f0ede22f43d04a5f8f4200fa52ec7811191296e03f84b694b30a4437e4a5794a6295414a829102fa25f252ac28304d6294e1458291132d) (ReplayFast.packedGroup 6 0x67400088df15e22b3447988eb07421dd62788a5a8b17022400680090b1623d43ba8b1911d523462fb85e487c306742b688e1054e000446f8b8111d613c403f86ff115e1dfc43a83e08f531a7c573458b833a15b43d488e08adb15b40ce8b2b0ada0a0c2c588e911de23b413a8b6911ce067400088df001a002c0038b0f0df22cec47a88af116222d425e877f0f021e0c421887510d220cc59a83e711d611c403f8ae511a12da62b68291033915b60ce87850b1623a40ce88ef11da09d400088df001a002c00382b30ada239c56688eb00fe1bfc45788b50efe1e0c43a883315a60f9c47a847116d22b9627688f115c623e412385f90de22b942db4b69833a00340038701115e22c445a877f0f021e0c421886910660f8c25e8b6911a3000446f82b3011201fc06584b5025204fc28c88d08adb000446f82b3033a2e04475807f001a002c37e88af0efe21d42b68ae582fa094c13748ef8002237c47784e111e2136c475819d001a002437c88af0efe210c5bf84a691df0224477819d1712238c1458ae517130674006800917120dcc4754b899712000446f808911ba01fc06584b5096e133407e8441023600f40a28179062a09ca5c4c19d0002237c14182b30f092e1e14e86fc95f32aa437c458b95f2238c0ce828b0b152be60ce800111be2e1c2788af88b6f18fc2db4b87833a000446f82b300420224066807f15f12e0659a88430efe22bc52c4275833a09d457cc8eb001a00241b9c4a510861dfc45786f884eb09d40ce8af904ea06741b98b2a969f2354593cb490df10dce0ce86f9033a09d414888e70002237c1b984f111d213b447888b50f0620cc57188f90eaa2c9a59dc00d000e2c5a59bc8a510650dce0ce827506e62cae14588e2961f2c3c56943738506067400088df0112237403f80cb096e12d407e8441007a05e413983730522239a58bc3e3161f20cc3c188b50df12be614a88e095cb162c4714275833a09d43c2c5e111c5162e2f0819c84eb067400088df001a002413a86fd115e22d43bf8783108620cc25288eb09b613c447688e915a6162a13ac19d0002237c04488dd001a002437e88af116222d43bf87810f06210c4348833094a23ac03f827511da2b9447f8785019a032c09484b715f223a40138ad311ea12d428c84410b2603f4478803d15c616140bc88f908e209cc34f824303f217e43754af9833a0e8457c4785833a000446f82b311c21ea42c5c8f511fa1c6c38c88e511ee09445434275801a00240ce86fd115e1dfc42184a511d622c43c088690002237c3c2858b056623843d4827511e92ba60058007055e0acc47388e1034a0684117818711f217b447a4ae1875a17aa3c2c00111be01fc04488dd099e133425b84b507d211a4220858907a20e9c2f98785004e0abc06480fd17012b4e006800715a52b3637e8b3515832c14457458b8002237c044807f019612d426681290a32162c29e88d18afe23c23c2c00111be022446e807f019a12dc26783eb004d0f86006800b07c215b62da88f287c30e8425b4275833a022457081811599067600088df11f6067414182750e1a2e1c387427591f6067458788e704ea0a14471427591f62c3c473819d05060f84381856d04ea23b22b6c8fb033a2c3c473828307c21c0c3c288e915d223c40068009000e15b44758b4f09491e16581828d11c1067647d800111be067400580090f0a2e1c43c88e304c21fbc3bf870f0fae0af415f88e71656238243cc2b70e1d1e16006800b0012202c47182610fea1e14385884911a1202e15b870c833b23ec58788e7001a002c004819d1016238c13087ef10f21fca405c8fb161e239c0ce8ac10e0a1c0c57488f10002237c04488dd001a002440584a511d601fc0668b37004d2b06006800b1086211c43cc77f0f061f5c43c8ac10b6a23e44798609162e23822b6c8fb0002237c04488dd0ada2c9e59388fe833b06741f048d189e62cc21f0c8fb161e239c00088df001a002438884f309f613e427388eb11d223c447684a510821e2442688d107c223fc198871d0a8223dc25f8737075a0edc33c88f50b4e178a1f0c00d0012000446f88fb09e623ac25288430efe20bc27388ed09f223c427d88e9000e1d3447e88f9167611f425e83e0833b23ec58788e70002237c0058009056e0afc47188e104c21fbc3bf87d7102206745734b87801a001c27984fb09f223ac47488f1169e2cd25c2c789109a12fa13ac275051a238430485fd160623cc47a88e9076e2dc457e85d6969f210c423877f0f0620bc43c8b4f07cd2e0e34c8ab29657002c0038b2a9703046c0a24749918e1f5a0cec00b000e1d3447c822f033a09dc3a48358969f2b045a74b7795fe0992428c8b310a12d9654284be9683234c4264b3b89e613ec47588e9166a147423e884516b615f259bc609160623cc4748b7116962cda405cb030bf62d044054b2b9676068258bc00b000e08bc0d24afd958a21ca405c60710162caa560c601170115b615b8ac109ce01fc55f80cb096a15b407e814490172d944794001811e00022dbc5b711e51ef63d2889710150f2e1db85d2878b168c37a4001878a23ec14b83c511f61bf404483c511f6002400388b70f0a1ef405581090dfa23b458b88e7014200340058009000e22bc45a88b70efe1e0c3c287ef108620cc3de8261094a02ac47188eb15fa)) (q (ReplayFast.packedGroup 6 0x25144a081870c9e0594396819f0e9223124a4c7f90e161c3c43c86070c120a0c48e892f123e2ea400c88570fba2f123fcc4f309d624745de893c85ab25644aa8bed153a24dc4ac8bdb12a21d44315894d00b2015c019803106fa0dec14182b105760af4174831f1246247c48e8743011e19e416a88c3118a23243c4877f0f021fe444f87f104fa09740c3815f02ca065c4a289410d8e17bc2d0863f0b8d0b56174862b129a255428c872d0e3218fc3278949127225042d185070dea0b5431d4bdb97c6146437c88ad0f122134315894d0a7a24f45e4892f153a24dc01a853d00b6015c02a84c1097e2ea404483ad123a13c45ed80c88c5725544ac8a9d0a32010c020862b0b121cf439c874d0eaa15bc4a8892b0a0e142414886fd115e1dfc4628be70e36249c12882e702b61bd25f3c955125600cc018892306420bec3edc72d0e321c6c31f8949124e18d437982e08c57146454e893712b21f6c495895500b601645f8895117ce1bb437c88af0efe23145f482e905f60bbc38c8923124e252449c82510a1218ac1724be797ce25525f8c95517ce2fc25f9cb4110c92fc602d80590dde17d4307860d128a247c4978187051a0edc3a185d706462fbe44287830ffe09e23edc9550fb62fb61a18beb8e36249a3edc95500b2015c1be837b05060ba45f488c30fb61e244a887f905760af43a1891f123a1a7c0478945030e09f25f4c05b00b21cb438c863f12921a6437647db85061f6a5f3c69917cb1c644a44be3806a14bc49c4be191a6227254eca9d12b12f7e03f80d097bb2c944334bdb895e10225ecc67b0ba52f5e191874297a7018c5e94bd5858601fc1644bd3870e12da5e8c1650b652f3e1988736979b18fc2d84bcb8ba62b144204ad795ae00fa5e4cbbf116322c437c4bc789c61c425e1c07304c12efe23e857c8ffb22cc3fe4bbb91aa220e45988828b0f059412e8aff158514e62d38634806b161c01a80310a76154c29c4587808601045dd85870ae12eee01a80310a76155c29c4bab876e2d9623e84bf109a1e24432857c950b215443788009087210c3bf88670afd1f961db8395097e2a1425045878b0e1f92499cba912391f9649989370fca25445dd853d0a322d9448e82970dfa2eac4564b6580ae015406780c90506018c419c8330df92d6e15481330dfa15fc458cb5b11611f9601a80310fca162429d47e58fca1c3a4acc9590e2e25523f2cbbb126e24cc29e851900ae01541418bbf0b122f0c4918bc7123a032415f8063123e1c2c499893716ca25040b282610fca1fd25b2c6070bde24bc4a283b716ca128a5e3cbc3176e248a5e1c283056e0ad4158891d123e24ac04784c1109a214c3c487830faa2104442870b178624bc00c8bc5152625025e2c5ef0c0225144a68187045e068a5e1c05b00aa17ec4a281870942175c1c38bc1875a10225dfc035006214ea5dec08f02661304426878910ca15fa5dbc073176e128a5ddc041013d2ee65a088ac976f2eac4204bb58f1221342604bad975a097a5d9c22f0d8d2ec60a886f4975f19e42e94bad96821fb25d5c789109a2ea604784c0974f19e43a04ba595f22b0a5d1c2b50e192e8657c85b2973f1c0455485b2902f0aa437f47878f0e205a5cec4210a292e6e33c8b99830e175252eca5d10ed2e5e23e86ca972b0e4c2d84b93811e2e46192827a971f061c2eb4b8d864a2e2e37f8a7704f5192e32583970b612e263fc88d30f692bb657687b8970319042d843db89860f6c053476f917a1dba5bfc1310f431e8401f4b69811e130a59fc1e103b60d7a59dc08f04f92cc63dd83de96570edc23e8b198d8a2274535c8d314d52c3e197809704f52bc6096832f06b92ba615a81bc95c706045714ae780de097a572c07309492b8e2ea8a7194e221fa56fc2eb06b52b4e33c81810ba92b3614e82eb04b92b2e32088dc953b158c49c47938f2600ba478c2830dfd23be0b28ac291d30a2c37e48e180e6128a46ec3950b61236e15186fc8edb2c4c2d8476b8eda1daa46cc3b7097d21d637c8073106722dc3f2cb1509451f6e59f88c88f5301cc12f4785872a16c458884a08d432bfc2d9431b886a0eaa18cc31b006e0c622f0c6a10b6f06442f2458b88820e922b6c4410755133e35086ee84eb16842e4419d853e00640554029833a15b44708295005108ce27b859c83430f242f14029833a1e140ce8adf0002237c0ce84cf11da15b447088ef11d22b34475808911ba009c13a88e7055e01fc06684ed11e200a446d800b000e23643ed8833034206945658ae3040208cc54e87e4899f06742c588e90df2000446f8089001a002400384ce8b1706742b688e1052a162c0ce43e18e921fba13ac00111be23742b683e1004e02240ce88e111d22b9447682a7159a23ac2f088e300fe09d406381290016001c37f88b50f061f6c0d2822f11f2003441983e3075a2b4c47a81a1030222c43c0881304ee1ea41ad85eb05d21bcc1364275833a09d42b688e107c223a457288ed0bc2238c00582a7000e1bfc45a87830fb6069411788f9001a20cc1f183ad07ce11c456988f5044a06840c088af0efe21d400088df0f5217a43768ae90b6d2b960ce856d11c20f8447482a70002237c044800d0012001c38084cf915e22d43bf8783108620cc1f183ad1662136c26743e18ada23840ce83e111c6178615385e091df) (ReplayFast.packedGroup 6 0x22ae20d8507074e12c244bc5fb0e2121be14c886182ca097242ac325051a0d6241bc6070e21206e31a81ed0c79206609982a506bd2036192828d030e09e4402c80f06b11fae146818703462ea4007401f82c616ca007c04d001d006e026801a803b013400f400f801e007200dc00f0035007e007801e805f20340174005901a00123f1c80d0fd51f4e40687d28f2320343c8403f90c200fa3ccc8970f311dee44b877a8eef225c3bb477391561dca3e7c8ab0f9d1ec645587b08f1f22ac3c747df917a20da3e6c8bd0fbd1efe45e87cc8f5f22f43d747ad918e20123cec8d30f39018640c80608f5720643df438590de0e123d3c86f10a91c8e46087228f4b22fc391438590360e12107c7e3041d01863d680608f3b1eac030403f8f4e00fa3ccc7a5007d00be3ce802e8f2f1e5c017477b8f3200ba002c77b00091dde3bb80048ee71dcc0024ab78b562ada19ec68106792a960088aa4953f004c54f4c4d8b463132633c67b07951c4e15f87129837182459445e18b52178209ac04f026904de027813680f3002403c423180a208c20b4c00b02d105ae005816a878300541e043c3802a0f0a1cdc00d07350e66006839888ff014c23f401d800e007200dc0070035120e02984828903014c240401f800e007a03bc00900ed2fc63038bc689370ac442f4499855a306a02dc05b17e1125e02d8498892b016c24d449380b6124a127c05b092d092e02d849480b30164125424980b209220a0c059049d015e02b8140828f015c0a3414980ae05220ffc1d703fd050e02b8142849b0164126414580ae0512606c0571819319621a842098c718243884c6182660a6c1ad4c5f80760c8262ec41d0c75316e2cd8595027e140262cc41d0c691aa620e85a70d5218d262bc021081d315620e846e98a70a2454a48b38c5a14523f8c8b30fe131460bd85c69117231c4454c4f81e20de2626c6690c6a10d42e24c4b82420b82624c6650cce00f23cfc79f007d311e2ab8744988b19e429e8746988708341058278988301bc181825e8a9b153401f479b805e21843cd4c3f964e228221fc6e9087e1bba61ec08f051209f454284c498772c94427476f8ede001261cc089075a1342599cb330df51dc6118802f0ee21f9a61bc02f07321e5c410c8ab104130d608e85168f2b00bc3ca88bd0fce08c4619c203040209e2618c2e905bd207e45e881e8e27184c27d8712985f184c6144c2d82aa054c16f4c2b84ee1cda614c4fb0e21309e0f482de984b1a9c3a54c238cf21d2a3dec71d13f50cf63418685007e1ef419e4c21890229be537803e983f074c16f4c0f84aa303c5004c1d84aa0b8260dc17d10bd30660de814b0375305e38b8a00982b2804609c717140530462b1874a981f1c6458e89fa981b045c0788142981703740934c098c121c325f0c6c510ff2f8443f4c078c261c42602c54109812ed65da88ac98072c9444f4c01873e17125bcc2e705be03d454748bb807e1e7c3c546738cde2de2338c671007619ca412c8bb10492ffe0918125157d2ff61db86f9177213125fdc53f0b06112c25f4bf988fa19ec32186c495e71bec57985d697ef09bc13580ff01092fd64df82ef13a92fc621f849297df0a345f6c32504f12fae3078ba297d30f642be4be782e2171a5f2c6a506921d0a5f1c23d0d4a1bba5efc28515ff059457f8bd08f3f22ec3cf4aff95fe09725edc3b715fb174c57e85b0978b1d2c3a083430ed1224e45d8892970b058417b825c9613128458885b495ef061c1438bef0bb12bd61ca83df160e1282560c541179d2a763408bce92b31d343854955845e1b2a422c8b310892546353874090ef22cc43b47b991661ee24a6c7510e1d20c645988309293135c53148039032200a4a0c29115ed24f62d185c492730a4413d49378992134c499c4db013515be4aa856f17d518ce31982e6925f193c46e492b84a61bd2493c32306b9247e0b28260918b12fc2e988a59542214a451c3d5081d2216426881490db0cc413d484d914a228a424c3b708fa0f7a3fcc6f90fb72b0425047d790922c2412f47a384f62a9413c47898f4600fa3c0c08f0eff0edc261474995ea1be2315c70906f91626437886c8adf0b544aa85ab17c90b5612a86f480871e0403187f104bd010632085b2806b022413d40338c9e16c2018c2d5006a2f6c4a8862b129a256454e89370a7a146402180410fae162439e8739127a15bc2838509125600c401988650f122134499805700aa0adc2798bde8067015c02a857d0afe11f4099892f123a13bc15b8bde806324ac4aa805b00ae0154019803112460c8417d82850e921f6c46188c511921e243bf8781109a219c3f8857d0afe097c23e813300c624bc48e84ef081e03241d6808909891f5e54e893705aa24ac5ed8951006a14f428c87d70ff21c2a3ebc5190a7a00d454e893712aa2f6c4a8895905aa24ac315894d0e92248c3eb82e905de249c12889390a121bd40ad82e48fdf057c2d947d78e92248c442891f051a08bc3f788c50efe204444f835906461d0c33c87d70d8d1fbe39687d78c9e25244a0474985f60a14442891f045e1d2412e87ed0fde1e243bf884d0fae20440cf8359128b09dc26048858c1217f43098941128a24bc32783b70e5a2e14461474982ca1d244a0892f0bde25140c383b7097e1e0e4298783110a175a3a4c5fb0c0e))) (q (q (ReplayFast.packedGroup 6 0x15a43a24de58ad2143a6f1c56901ba14422afc3470eae157c3a2437186e206ca6f0c187052a2cca6efc21500b13776191853d0e95336e1948cda96e70a8c55346878d0e2dca073c35d01ce0d626edc427085212826eccdd706b603a407284a29baf03bc07584a29bab13942664dd38452310c3634dd186861d5c6234dcf80da097a6e6c1d10c6d372e19882789b93127c1304dc784c216bc2534dc58542370e0b28b9e9b83049409082e29b7f04cc1ad88131692205a0cec165033a09826c0c22f030e36042ea4dbd8fae129a6ddc2bf0e1d36e60c3819e8b0f0bec2c3486185f621826dbc3b7171d215611788549b6b01cc5d68ba8996f0e5465b8bbe908704cc42188e09b67213c5d44b09872a05945844db18bf60f3a6d7c3430ea21d12585cb0b094136b6681816700ea0e5c1c78a7c9b57119428a4da9823e0d326d3c14900ae163408c87448237046c0a24da58cb6368e17e872c9b43135425a4d9f82ce16ca6cec66b0cd200f26cdc07f04d91e0e3c184c286af061c04783b700322da44298857165e1eac40181a301520d5c13f4d998c1a1042530c3bd077e29826cbc7191489365603987d70949364e29f8c949b230b840f582e69b1f2f4457f818710e60bec5628a750baa09f413c811106793636177880c95df1b1457786fa840f081c0e04d8b82fa171a6b9cd730b6136265a5889e825f0bfc097835e9b0f09ec6bd832f0f3d361608d80569b071c6c50a89b89997169c6654d8190fe1b1a6bfc2af10bd35f608e809a9af709ec104827c875f0ebc2614d7980ca097a6bbc60b1aeb008420647b185421ec26b9c387096135c60318ace9adf09143764aa780e6236c553825e9adb01b43b94d6b8f56215a3d4c29b0f5135a61f483a69acf14bc25a404182ca010269cc0531a7133b66768165127d35961c883de9ac7005400884c29ac31e7c3c5800e9abf00bc41f4a7f84c229fc3c94d5d85d632f24a4c9d3129227326adc4e90a5e3422531c4dd14c5356665286fa9aaf2a0c32886ca9aab0a946a9c13306b9354632986c69a5334a431b4d4f886a0e9a6a6c5111a3212e26a5c3b707bd35263c7879690e31e1c4384d379a6e0f7a6a3c47b085e1b126a2c3af097d350e09880ed0afd350626b84b08f931f2409b483789f620da69fc7e904621b2269ec5c70b96181c1d24d3b96de097a69cc0510d91326e0298c9a9a6f2d044164cf1853633c269ac4e70e21225e27d88969a6711f43644cb385d632ca698cc7f0a2934be2778d089a3f347c2874d2d8cc61712695c14d0c7534a60a685c69a4f147c692c0750945348e1758c608c8b11f45df80e90b0511e623c86450d892b860c08ae09a4300641f14d1f8242145268ec1350f931e643e44d1b8b0610a42bf4d1981e6020a573ccc914bd0bce1798ae69a2f006c1f24d158cb6007a689c18714f13446219849292470bbc099835a821f248c025405f821e017c06b4d0f822a14fc52f45298a5234363bd8858959f2b3c12f4d0b8fe62cdc1ef400780ba1302000c009000e00040534d09874212c2683c7f31a0b2cbc0cf4cf599ea0b2c6384d0380da128a680c70f0c0e13fa67fc457097d33e63cf8cf914bd33f63cf8a5f199220cc2508397071e1e4c035876e96c317dc5b04cfb8f3e297c664883300e2019c67cc793071a1dba67bcaaf144133d638f8a5096fb3324470419d8fea2d0c58a87f3166e01cc00c839515262df40ce4cf38f3e297c3c487730f2633241c64cf185d6337a671c4fb19c533be3eb84a2833306642eb4ced809a01440d24ceb840a082c0cf4ce98dfa22bc582879f0f12297c3c98cc9071a1dcc673c06d10650e361c684a099cb01b42524ce38c0e1c2a670c4e30821337e0398c6116aa097a66ec5ab039218da66dc2eb19b304b41ad4cd785e6335603a825e99a7168c33585ca99a300641f34ccf8ca211ec36247b182ca2c7a03cc0790f621e22666c46518c9332e34b85e29993147c28d8a82998f0a841784b21964221ba586c073161a238265fc51b197d331632f802f1121330e26c870a921f250c48787a097a72d2c5a885b517a60982660c18514c132fe23b857c997b08bc1ac42f185e2058412e4819845e206265dc22f0d9132e651f847d13d132de5a284a088e711cc3d04cb5876e2312659c22f05320d62658c5a10bde178a657c7770f6532a62798ca8995b014c0278582901b08bc4064cab873600144114ca9857a1c3a653c51b072e1282652cca5054e0a744bc4ca592fa0a844cb4ca38df6328614a828b12f121be175886e993f071431c4c9d83a62de264dc47b08ea1e8264cc4c1011e25ba64bc3f707fa1baa64ac08f0989324e14b829512b5324608d8142991f19cc01e83a30b95323610d821f02b9322e0c885ea9913074c6248636990f17dc2f14c858e361c644df4c8388be125a234c46907a9285e38c8a1698fb31f4640ca450c9228ca63fc12101bd31f62d88a3298f719242d849b7936e28fc3248a2c98f311f400c83e498ef264c5c78a3c98eb11b435d80450ae131ce2d5892a98e31c6c637c717138d31b62608c6b950a09f2557caaf143d015612986f502a209aa013c055004d31a6146828f12b526de321864f145522f625b8101096100c601885351179234e38d89b6918f17942f583f10c3d230631a881b0ced22fe0a685ca917b141c29b881b0079) (ReplayFast.packedGroup 6 0x124427a8df50b2a0af415d80230ada3662796c39517b53cae21b84209e5327044dd897b137a24944828d8e9e4f26ec0b2897a9caf265c4ca82ef1cad3c96091834c9e47145c28780f701bd3c8601b853a9e3f270432789ba9e0315bc3a28f010e813c764cb895d132a3b361478ecc9c6338c450e4e59934e39644d14f1b82be060411281b49e33073416f4cc18a86330278bcf150a2e143c07b843d0a753c5622d8433049d3c4e18d85170a1e03dc220853a9e2302642664e2380e60a6c7114d5d90de2d546ae4f0f868e0d2c4ed82eb138915ae2b58f0d8d5a1d02785c6af0e8534de1db839508fa34dc46c4f0984421ae2783c285011e01cc0998a9517120292782c71914553c0e10981ba9e03048c55a4eff8e9e1d025efca07139a28344c182fb0c9e2f7a77ec02103793bee10f804a9c6325b46ca89d28cbb096c32e419d853e06726dac64d1b3d1ade2b780f300791ad635a80490d6d1976004865c8017002c7184a7b801629ea1abc28d06ad298600a8a609983004c6604aa785522a9a68ec2891b69243e0278d1c91eb23d44874b8585322e12645c5a9191539f62d58e7c9c771a9c71d4e4b88c60f422dec5bd1c953be61c384069def103422e841083430684025c56f00952d7e2b78b5e9deb1f6c3804ef394a230145084ef1814a1eac4254b0b82be0e1c28e8b0b1dd53bbe29f84be9ddb1a046f04eeb850a09725bfc12d16fd3ba628e87f89dcf11f45774ee58516097a61fcc650a1d202e61f86c489ff202c27f4ee388fa19ec5f08c669d0b3a144564ae78d0a2b9a56cc60115b13b8617788549dbf0a245e14edd80fe3b6e159826e9db306042eb4ae982fa2ba276bc2ad04d53b5615f87109da7055437a4ed18bb237b66f6888899531d446544df19be20c221ddc3bb0ba53b3e27884b49b1f193c6c74ecd864a248a765c2fb1c79364e3cf83bf1b253b26154807110653b1e34282309d8b2cfc2d948d18d3e2342761cb4b0b613b066548b53010521ae5dd8736854b00641528133045e11f42c1886910d61f64418884d034a33442d78b969d7f077c0f2835e9d7b10c421585849b2b0a6c6ca4ebb854e1bea6e5c28d030e175444488031b953ae626d84cc81d303a41ad4eb784a21bd2449c8930f253ad608a8a9e9d6714941c884a09c9f08a47274eb18cae08b43634eaf953e175a73fc77910c6153a67fc45919fd1df63be8e7e9d5b02141384eab889a11643624ea9845e0d7a753c64117413a960ef83589d471be455485b49d430ef41df8def0ba93a7e2bd835e902f2a8445a88169d3b19ec6f04e9b85ea097a74cc303163d3a5e5548d729d2b0bec12f4e9381ca357e6af84809d2311f41ca86c51b1216c2747c51d0f093a3653a82789d170bec12e468986761a2439b4e898572033a743c09f019d3a165a088d89d0701fc25a46a182ca1a844374e81915a29d413e809504f2044445a8aa10baa310c5304e7f8e6a153a32ec719164a2c1428e84a11a0601d432e872c9cfb074c31d4e7584de09ac07f8e749cf709441358e7986220c4c01e4e7784a61694137826b0b8e172407f84431ceb07e401e4e738ef2226a738c2b5056e008a737c445020600f2736c2511b3539ae24884e90b2939a60c785e4972b19645ca4e67868e1d12732c3450e851fa63f482309b4314bc6d04e6393b62fb44e24e21801a002c2dc489196a22c94582829d05f638d46818719163e38845a3865d83c629ec217802f11221972730c6fb15522e026d5cdab0a212d1603a8e5d168a128a48ec91d0095397e14282789c6f11ec28d8e369cbb04c428f857e9cb703fc0414e598cf6269272ace5504f209ec0c3808f12d9395e4bc89a3134e265c40689949cab2a445044e5387fa162a728c7090365393e11687a09627059c5894b7d870212fa3d2c03f0f490996039813304ca02ac5be878d0039393608180f705c5363e1438d8e9b5b36b42514a7194e2319a725c443074d2cc61db8b3117b1392627880829c8f333c3c94e4589e203226dfc2a91b7d390e07a80de9c8303e41bd4e3f81fa050a71ec28b163d38ee2d385ea9c73152c19a87369c6f15042be4e3585f61cb253dc397071e29ea719c4c308aa1302675c18519d617520cdc08d0982043405240a78336029a718c16314f938be04780a491df01cc4774e2d8b1e1022715c5a70d563732714c6a70e852c4e1808b1e91df0e5458988ee9c4f18fc2d9426585ee059c1324e2586f20dd437187609c4704cc0524e218e4a1fe270fc4eb0e9e1c3a70ec7510e19386e28e84a09c331ab42b3874a9c2f084c1264e158e961b3c3a24e1390fe1b22708cb251021383e104820106b1120e22584829c1b2c145494e0b811e201413d4e0986460d6a703c22f1a65381617b825d03b60d62701c06d00c12b7e17c813115bd380634c87689bff136c25b4dfd8bf217926fdc221069d335617d8358961f0a145874b4785f2335256fc6fd168e0d6a42cc285064a2b7a295c77b10b214aa553c2fb154d365617d80730a3a33ba1edc0731b2a097c3f687f516822d0c1ed47d780e61f5c4704df98c9e1cb20cec073033937de0c383b71879219653a88649beb1d6c30687149be71bf45dccbb909850c1e1838df18ef620226f7caa509810e0e1c184149bdb200c13e436586ca16626f5c3bf0ba537a604b84c0860b1dec40483049bcf)) (q (ReplayFast.packedGroup 6 0x5cc80fcffb033f28c448b8953147626440cf89aaa03b294450885411449406e4ab8919132628cc51e8d8f135940665258a0d0a8228821b1c049008e07ec0a0836306d2126c74380828d6b3fbc35a5017876e282a80aca511422290c5128a3b1eca319a435ca37076e27aa35acf5901c20eac18d83a908760fa42fd861310d61ad2809cffb1ffd404638e8a2a90d739f41918ffb149228ec4c8818710d5403e0c9815c9ff71c5c6cb4f599fde3d627efca271c36280a35ace7d0d6a11ba7acc0e11b56403c20c850d08b60e9c1fe8f590b2a165c1b68fde9eb303846d582dd05a6403c2868419074e036c01e841d04aa0e1c80686171eb205b40fd82411fc63fec7f389aa9ff73fec37c500f81c20e1c8044ffb915e2d2c7fd500d8b521bd2805ca410e3a293a804ce7d20073ffc8018ffaa00f290c7538a30a00b147450d5003952e22d437c8717149d40061358271056602127ffca511ffb1c7452147bd8f7a280a7fdc71718f93fe65038a0d1702282a070c25501c23a5e2d286f481c3159c74b834304aa36ac16e82d301b6143c37a841908ce05441d387410c2603827fbc71914693fd638c8a0a9d2f3fbc74b4ff39492293450889ef147629c45214ff18e3226927f7c5a505a93fb614e8d129fd71c645204e979d2e159c28784670e813fa638c85b114553f967f289a89eb305bc7898dab073a0b7406d8e7b007a06bc0fd4e978ace143c1a187690ace011c1c38419083a116c18d83a709d2359c2cb8f5900fe3f8c7f28e971fcf29244ed8a4314620a747304e97936e1c644ea8a2b1d2e2e1a7f2c9a7134a26845298e609fc729047f0c71914993f7e20c82550a220b7416980db0ec6181c30986f502a203827eec0db01fe0b927edca9f04f13f6612886370cca31247a8ce791ea13f5e08e809e9e871d7c7a14fd58aa6284a7e9c17d055a09ca740c25304aa26b417a89c6825704ac2bf811301512b5e0c2868f0ba9115e3278ba08223061c45a8aa10baa115c4568a751d0209f413c8c430782044456b4fd19b56319428a4d719ae212e2373c6ed0dce08440f3860504913f3e2208316846712441194fcd81ca243a7e5c07f1bfd3f262d085f30bc932f61538cbc834316840d04fc7932231e64ba8a4918f228927a7c4d71e9d3f1601281b2917b12dc45e80829f1f17fc3588f8e9bfb1a7c6fe4fc385f60d6a7e0cad50f2d3efe648837a9f7b084c3764fbb88da04947dcc22100951f3e3e787969f6f1e2c00e44838ed21d121f3c3e309060f9a7dac1bb037207bc1264fb38e3227a27d8c1ef00b13ebe01380ce9ec715647b14fad8d3a08f43754fab82aa053c0db4fa9976e023c5e18d1d0a3a147c28d8e2302ce0c1a6b2cddb1ac92ee65dc86f881c30124023803d01c210747d381410ce207ea7d3c6e30db607ea18bc317062a00f27d2c5110a1e036c20d803c96ab0d645aa825c9f4713642644fa1852e0a444b04f9f92de0aa44ea4d858b3e36142ca4f9d89de18344ac4d55845e35527cdc16f04d5073e0e7804a9f3317ac2f285f1079d3e5e35987429f2b0c3c186803c834317c40d04ea583ca3a92737c1c705bd15be2b78e6e9ce315bc7384e758ade39d273dc56f1cf539de2b78e769b3b15bc6ce4c8f8ade323a644c56f191132762b78c9c8ce715bc3394b798ade2de2624c56f18912ae62b78ab8957b15bc55e40238ade008a012c56f00492ad62b78ab4807b15bc01e4a8f8ade2a3a7c9c25d04c216d4075842f0f2d3e460b385b303ca09727c7c3c90bd13e3634f88d10bc60f245af4f8b8ade14dc29a803c9f1303f425a4d79853635e27c3c1f704e12a362b78a8c9f0b2e145414d8b8c921e12221c56f02fa362c2e484431ce93e0e5628b8e9f03061c50e4f7f8b32167421e824a9efb2f64551827a9cf315bc73c431d82060c726afc1f903ee09ca003c4a30afe001c07280a3026a01dc3d787c69a8715f46a18d5e9ef7132426984e501353de60be826e9eef119c7bac51715d6143c7b9c0f71eb5312e04d84cc900f0d2416f821b0e9507760928c4a833f0a1c0c381650b6a21cc43e8ac514ea1f743fb85d50bae09e413e8ceb033e09741308457022207741aa80eb0f3e201a746c4b5097213a41d34d57845e35544ba82b706b20ba44a9891711fa061c6ab89c504a209ac0af819f1d1a1f526abcaf106b2039c13c82ed0ffe213455085d70baa115c3428c9b1aae297a435c53d0ace21ac5284bbb8e6e2eec2ea486b8d0221ac5b34f718a6a14527b7ca490e2e292a6a8c22d1aa13db62d586349ed70c947b4c2910f453d9e2b783a11a1217142e488bd088a07dc01e4f4d9e9a26b27b2c8870f4e150446c44c5876e319c45284c4883f118c20f4f638ade106c01e853301b214427b0c5fd0bc90186541876f00d6034c0304f5f82e232327aec6b30e953d6e08e80de9eb303e402b4f578bda17927aac39507bd3d4e2f885e49ea3036c1724f4f878e13227a6c717135532be65780769e971a145304f49830e05a27a3c2fd045a0d62074c8b90f0e22bc59282ff01d21cb27a2c7931ba61e7a7a1c13f0b393d0635187409e7f0d1c1a2810e9147228c0d6c56f035a008a79ec6310a2d3cee2b4810e8b1f15bc2c7813d18921bb279cc4e31c953cde26f84c89e6b0e5457e4f338e362652798c2bd057625744bc8187175222942ea4f2f8ade) (q (ReplayFast.packedGroup 6 0x290c4f78a111476319c5244fd3862e3f4a861c2210e8143063fc89b2a163276465989a8a15b270c3908a40a1131be43fc88b513f627f44fc8981154241621a8d03b01c242b42839089024a0d440928567009542b68568daaa15f31bc4e24c5d8392012c2d58c5ca15b038481d90a30ada12bc1fc840107fa11046b490af215a0d1c1a290b1216f1ab402550ada16e184c85682210e760d34792870f0232032463982c0a17742ec4e290bf93b626ac85ec2eb214142ee72b90b98e363ca285bc52f06461da43a08221069a3c9408c80c918e636fe85b89c5144a276c52689ab12ea0bac6df50b78e3626e44d7895f1386265485ac2fb1b7d42ce17a82ef132d42c662a804aa15f038481d84410d320eac856ccdd1f1542ae6528c6913b142a651d8a4d1a262642853c71b1385429638d89ba95231ff45a486fb131e2a4451c50a388820e9a7dec2211f7942864e289db147629244068990a13f011c08f909d98ca145a84dc9f70ff228ba58ac87b152e2c5445a86f9094227fa84cca010ff2293284bc0f7023e037a84ac63705b20f12849ce7904e1406e80d8a4aa123143c2888d4f06c640d2847ca4f211b1c5c526508b93761c6c518508984423db2843c9c30e362932690c9e9131628d45058d2112dd421638d89bca107134c26484e71af9420665190809b2f365c528436586ce0d921d2c435074942064e1871f149d34861db8d20a0ff000446f4fc79f8e27ba83ec9cd1392274c63389d6a0f733d44e3507980920d3283bcf27132941d614589aca0e70fa41e750718e362702837c363096941b6521868b147513164f28a2b1452281c262896aa0cf0fe421d8492a0bf27a4801d003146941660c38a809717294c14289d8898f2e2c52740e181c2418c025905f098d41462d285c320b9413e4e882fb13413eee17d8afe898f131c0709063209d131e0708fbb20c6012c10c822120a216941d083a30c6e4164632850f0a7a131c64590670c0213cc26c906b990a41a64f78a431476284452484c512e937de51b898d13d625c46fb8a0ca0cf012c10c85a5044218dc833903e898b023c26244c7898e0f3a833c21304421cf42ab856309260f3c3768c8b1fe732147f9506593de290c51d8a1114e22922831c125209541861458e60a0b312d41b18fd0936f26dc82c8a30a0a3414482fc5ab204941460228fbb1fa2037c1b18039206a0e9a7ddc0e11f7641442d285c320ae417402580dd024a144c632841b03a60e9431b85f10c061aea82ec255043a416e0e6815ca0af0d241a5804aa0a33eec070831b20ae414282cca430c82292282bc12500960d2482950559f421bea829ce7d2025414673e851301ba413e0258349202541364c98ebb13b93eee7dd85bb20730eac18d9037807234c6698850e9f77038481b90390be2182c30386031f763194812804b024a4094025904b823e1442824cc71208f1c7c4e250458ed21d02821c9c313662dcc4af50258442086431b4fbb8a1e3eec31a9024a083264c52789ad0542264c51e8d13149d40e6070831b2072012c1108635207540fe6388ffea07b1d7c376503b990a27143908a42a06f0e9401c8435206e40e6092811f0a2540de06f85149b5731c4598436381e6037a070c04701c201241b18350966333d44e2436386c6038402480470ace29a42878dab0832118c23380df01e62cc481ac3fd096940265189009149140ae2d889baa0132e045214b31870e0e9c2d285c3096a40248158ed316621c0c3a04b318c3a1bd40aa8741069a0dac3ab83670366005c8168c8513de28445218a25147611f4598503398ce40c643f8bf8a05f268c4ce89a518ce2662816ca47146e27ac5068b17876e2c5a769ced30bd540ae3a08755069940264998aea86c703841b185a50b86402420c841d1a7a0e942f8860b0c064092814c7570699409e4e089d7134e28846788970a04b321474eca4d1492290c4c88e9d14753e067c08984a0130384024804714ce0d42802c3e90991400e46c8a0a86c70384024804707560c6c01c80df06c60d426a9d00513ed0d8e2b3851281c3012412a80e11b560b741b185a50b8618142f6900e86c703841c383630c1a183c2fa83a7086a39f4533850f0ac23ff44f88993148a29445198a13147a0edc63d8f8310e5116e2da8c7b134a05944c5436386c603841c3845b1aa611948044ffd8e2e3ff26cdc2af1b35354e070836308b6143c20e8387200531f64ea8a1f1aa625ba5eaca4f14a21be45548c7c88b736ac06d80470ace299c20c846308b60e9c1fe84010c2213245ea90238ea616525eac03d0686051425a8bd51d0e34640b98e7a86c73fbc1b14ee9949e29445018ee9144d0d8e070838707560c6c1d480390bee18441b15015a02a26b2810c71714753d667ac8a5086c739f428a850f05a6159c1b1501f9d4628c280aca4f132628cc0b28ea286c70954165901f17620d8a7acca4f132628cc64086b59b8a26b21b1c049008e09c40428d7f069d038612a80491eb236ac16e900d01c216942e18609201d038612a8f590d6a40346d582d301b60b7407082cb070e40842b084650aaa39f480a83fd0802184c1ce84b506c600f280acffb20293e6e15a8f9aa02b27bc80a8a48a04309547ac86b5201a36ac16980db05ba038416583870a1e1064231841d074e00f47d183fd0802184c25a836386c6) (ReplayFast.packedGroup 6 0x3c7c4dd9077169616e2872c5a70d5215b418d863b1a3e073a871c6b3031e17aa870c74b21a6143a86fc9b7070e0c6c28785571fc62c5437c88af169640242d88d52a1bb05e413550db8aa6132286cc7630b36045c02b50d784760dda86ac2532019434e2338c64963b2c746d550d18b56073c31b50cf8b56072431d509d81b2337401e46978a1e427428a45399a9e186c34b8538a19b038470a4b1da0761a6458e86f302b218da58ecb1d20750a7e51189ff0a3a0a7a860c36304e142d637c88ad1682427c38d90a9936226d446c89bca13f284451d88d913dd4276090836294ef29dc54a509b89aa2d32844cd4f074e1104287432b938a0cac4ed500b82ca26aa7f4c23f0dd93c762b4804a98bb14bc2b6468b938a29344c889db052a0c94854415b82b6012c0ab86a50e861b8c111467d864a27420f3cf1d133d06c60d886810cfa28d20d8ca370d1628fa070c1b103ce038422090511fd231742dd85c30bde182469e8f8b21122a4262ecfe901c211040d8905103ce0eac1d38f8b0bf6402c1a4834b18b93fa60708441036241440f38fe90b76170c3048d3d1f1642248095005a00a3e8a844c349068642227f4c0e1088206c482881e7059614641c383ab074e12bc7c586130bf626dc2ee90130686067c7f48ff10e3238d44ea4fe9919221dc7f450518c0218341d350118a2e03dc29d4b15962a40444fb89fd170227ea808cb1521361fe45208b81148d394e52486038e3228fa1e2c1cb0c750b4638c898a8363079c07084410c063e2c0d882d1078a40442dd85f31ca5404607086030362110416883c503ce0e9c2ff8f8b2026402e2d58a90806728cc525803314a134865138a4f13ba29444d690b512ed0f163028611074d0b4630181b103ce0b441e2833f068234841d0861d20261aa402550058ac2012a1e2c2d1036203843018f8b03ce34842e183a10c3a4014715814107894016828834f1f7b049484f4d2183ce06c416886172026169c16a42d181c2180c0d88f8b03ce34842e182d1061a09140fd81cb20250b46070860303ce34842e185bb0a5e06c47c587651f7a0d3c02380dd024a0b4484e4fbd8092419c7de4d2181c2180c0d88f8b095e079c2208387074e17dc690833f06821774165819f18ba402c7ac8ca3202222bc5a5845a9a43038422083a707f206c4301852f03ce1d947de834f024a427c63ec5ab05a90b460e586f50c6e1b4c16845dd82e61ef20d8c0e10c063e2c25785370a5e0d440f3844106460d241a1834b028a17742e183a10f7a34842f986050ed23c3c62e8fe30df222d44568c7d154229d401281b1205e032c5c5803498fb22d445688b9154229d43c390c5205e2e2c13d82790112060406482c50366089438c8c7c9e1f158c3ed8ab50e81348630185dd0b8616ec0f38343069203847c5908901c2180c0f385dd0b763e2c80281e701c20d44301834b0bba0e84013852f068614dc0a284af0882170c3de82c301a23c3c7f185ed06460e1c65188b5115a2cdc53a8d210e32425650889ab18a625d2787c5631895177607086030a5e079c1a18537069605141a48f8b095e0d442208323070e35a41d384010fb642540fa81e91e1e05b42ee82d49e1f1844787825104da0b941648fd71c8942561a5834306920c8c3de8f0f212931562b386ad18a9177630b85dd151a2f12787c2cb0bee18440cf82c301a23174787509598ba424e7f28b8b1fcf3f8c4db8fe70df63b0e38c88af1d8628aa844c14105a21bd2802c1cb0d3218da787d0ab1fd61be44578b4b08b628a468989868fb7158c26447bd84a2424a301c0e103ce15b42c585bb0be2180c3ed87bc9ca7404c548d025039618dc31d841d0d751ef62b683870f7a40947298a91083a18ec16e85169523409435d90948f7b146480587f90f791f6e070856d0b16180c30585f10b8616ec0f3844106920d0c0a08f0f0fb614cc01e83c585a20f123edc7db06960d2429d80db15213c3e28c83871d3a42247f542d98e322752168c2d905a207ea729c5070c6a11b435d43518952394a0f3cdab20760d442dd90250b86038422087db200a079c30085ef0c12181c69e80270a5e12bc2548f8b18e64334191834d1e4a046406490b11caa1c6c78790a09cab26e44e0897b135e257c1438e55101e3552858ce5713552d4e3a88b528fb7141c39f863483cf40ec1a885bb01c2110428c838703ce14cc297858b1ca610042f8860b007a0c8c63987db024604641a382c3019e42ac854829f1b7f1c6c86047dba04a31720f3c0e1207640141a885bb204a1f6c1d084af09523e2c81390b103ce36fc866c34718b936fe191834d1e4a36fc08c80c90362032a0f3d03b06a216ec81283230c3a009c34c86350c6e10740f390670dda1d546df82c31e4a0332858c5bb0d522a1c353907302aa17aa813cc7320751f6e81d83510b7603842c58e53080217c4305860318e6409422085190fb60d1c29d80f71523145c20e804a8fb70c8c1c382c3069a3c9408c80cf21562a4440987db136626044fe89cb1966266a3edd0ab1522204c81387db1946270c858898ea1970a546895005a0760d442dd902501c240142548f8b099a048c62e50058b16394c80250c98a6600f26ded0c10df222bc582871b0942280214fc9c313520bd44ff898f12e626a4039829f1b79431e080810304e140be81789a6a18b))))) (q (q (q (ReplayFast.packedGroup 6 0xc9414687fd1026355a2dcc613070e1c6c2dc4855930e36344e845b9937625ec4de89c11e3e26bc2d88b4b113e2ecc33d8c73137d0d4609c8b0101c2180430385b90ea232a43a287430a7a15a42b1856706a221547c58507219e41aa1a8c75106a21c2461a8d31189e1452668cdf7134d215625a869721fe43f22dcc139160216ec37a86090c02170c0708253063216e47c58855219e40ea623c71b217d2156283874b21a61abc318814103f516e609c8b010b76180430486f501c207ac1298607070e16e438184f309b230d43a2853d02b218ec83545b99fa612d403185b9136225ec4e289b9137a27044ca89b5135e0edc23e82fb188d16e685f8063216616e451b898d13ae269c14c825f0fda29d40cc45b9a166018c2dc898913a6268c14c825f16a2204442a4c358e061d143a1911321f916e685980630b7242c461a8983101a273261accd112fe25f41db847d050a30d2668c80d13920edc23e82871869311e14c8c359a16097a2dcca1d0b722882580cc350ada40e2437ca311322276c4d58165160221ba61ac1390b76170c3038d3d0b160e9481b4b07936227144dc89bd1366270458389b497df211c59b871b10912c768808a108c0b42f44ed45b9944a26144e790b31019117e524851d14410abe58e8a3a853f09c413582b7010907ae3a78c46827336ac84380e1053e0d4409c85b90b7617c42c581eb0bda14bc25785f30a321be445a88b7166e16246428027070e26445248a2513de2efc23e853d19a216143a58f5d12ea04a435890d3009630d406441eb984a1a9c01841399b5604e48434199830e2fba09cc0e1053e0d442dc91471b7a0e847e98f8b095e14dc2e185bb070e352c30286f9033222d4550845f0cf204e40f59108827309143aa837b06ee0abc8878139058d117e3aa8d6f0e8e117c833510f8d4a0f8e351804a855f0abc6488e1483331a2c37c88b515422cdc0f5910f0e3626c44bd89bd132a26bc4da83b71d9606641f1510f84e244441394d4b81c20a7c1a885b9228e36f41d08fd3095e11041c38d4b0c393f4e3ed8c1108d60f426a5c519222a3f4c37c88af116a2c9459b8aa1109241c46a58a77223a0bd48904d4ba21e1cb4360871b136226f46a589b483d707ac88786790c6e321288ac769222a40ea424ca3b14222924512884913dd36f61c390870a3236f28a3c29f210e14bc28c83871b79451638d897b1bc226f28a1c4ed1d0545065218a1f1c3627ea89fc5530a1d3b5e18b8ed6a27b018c138513b938a26e428e89b2a273047426946e78dce18da712ce25035e0dea89bc23703f544a60e79128a26b26b414e89dca26707c418f5131936644be38d8a00a25b15d4364429f853e36aa895c41d0aaa143a894c6371df60572893c9cb13b6386c4e7512593821c8451f5017946a27a465c901707bd448e28885150ace31921d8c3b1153d44864d889b9109226f288fcd630baa2b6c0c4803ea23b26644cf88491345446e01282c5036544665048ba912d9326664c8a0aa22f1b240ef86c4903325944c088191395442651d90cd9422382e1e589ee962f036401e4b0788fa0edc70d8b0707bd29de38d89b4853f44242b4851101b2379421a803d01c216e481690cd213a18c433c811d022e309402385c30b760e1c37a874518e60a7c1d0861d07a2092c5758b170eae165c18c84ed03f6089470589c5149a28444ed897520aa3e841928a769c17445c4e18a0f13b226a44b990b3064a2e2c70551178df222d4550910f8e3626c44de90e5879626d258bc769162e439214fc387074a021c1fe840107f2182c0648597221e0a7c65188af160a445c88c82f51372386c4d951199336386c4cf51178e36410a866c569008e30fa816c56921992dee34c8746962f005c8168b7b149a28ec5088b1713dd2dee85386f9116a2cdc38d89b116f626e2414c82911c544563a2874322271abc5464c4f81ea313a063c2c3018d444612982c2a21703c406f4e4193f227cc46c89de81ff03fc7205109a07629a4884910b0e724342887ca4d140226ac4ba807306e54436656893aa21729a407090ff0e95442653480e1220f43fc3a151058e3626e2881c71b13654406502851d13e543fe357804aa1fb319486985670e8d410e82189948f9f3a8c2d886530f9e05a287dc37301da1fe287ccc8b009543de0c490f5812a2982879cba912ed43ae19289caa1d327345d48960963b147450e45b9963a16e487490eaa1e318d410d863aa1d331742ab90890a1e14441fe83f90636165c08b90908b732c741c385b921d143b638f89c0a1031c7c4de4e8994a61bea2dccb1d207616e4840861507d20fe462a8e890ad243b2772cee5134143be77289a6a1db012c35790d09d132c7474490eb870e43a684790eb166139160b6815c819b391406682b902893a2658e903b0b72420430a8f130802038474490e91f1543ae37c88af169640aa86ad0d50e5943a62d587450ed2439e37a90e5848205640b6815503f60dbc0d94e89a07614442dc9081163a18541fe8f130802038425a8e89212140ae81590d58e363c7a815c71b20553a2608e811718e61d1468c8e890ed142062ff90e518ff353c1d390891ee200e463f45b9a0762c7407083870c3e185c1f485b9210230922dcc61721aa16e2840c5a70d5238a42b487391c7618dc10b804a8b7342045988cf5115e) (ReplayFast.packedGroup 6 0x63616b8f8b1bee11040708387217e323c888886f031a0f1412a81c705be3e5484943c58b560f12647d0bf05ae14bc2548df7088203841c385bb07423f4c4379111078a323c7f186f9116a2cdc80143c58a5e3e2c0e583c50a16419c241511181c242fc6fb8e14a21f062c7225101a026438e85e83c4a1bf0f1480950bf85ae038443790131f16072c2d590bea1833e5460f50bf9f1618ec85ec50b202d41f623e89eea0e741c452450679f2a0b8a82dc9e9143e2eac51a5053936226e45d589bca0a326c44bf89e703322722064c0c9059137de16b80e110de11048168df7075540b62848f8b202f09546c84fe99fd226aa6efc75106f6377c3a15003942a1c6480b4fe993de28044c88a31144a06744ba4fc5a0fa27527d3d02d143d3c66128830b05623b0616f821106ed10067ca8401007939be07f8ec09c87390c8604d1d83f63e9c372859a9a172cec4b2467d8cfa26ea30fd0e30c3d32364568b41213d29ce73c82de8803070c89b43fd93d229cc80142d781c2323416b90e120250ea67b283ca85af21bc7378c8d199a145416b80db1a3e14f41748401059606341c3900d1e32159c2b1804b1fce342c37a815102ae3f141d583a900760ff43098321129a067c15e8719134a34744fd4fc5870e3f14309819f0e3226944a38911146a28ac4c58d8f147d38ae7158b99130d3f161d3861900760c84654823b05763f127f3c74d17c934765058d1d12dd3c6664690129cdf323443780e11e3210d412a8e6e9e33333468f90130ace095478c804a991b21bc6468fe70a1e14447d28aab01ba07d420e85ab22513f9e0708fe710dd323643780e1183d1006200886f01c232347f3cfe71cf918ce379850d0c65307e12a8c1e9fcf143418dc25506353236200886f1f4a072c28880dd0a1e10740708fe7155607d42d58c9d191a012a7f3c25505bd3f960c582229d5b2ff46a2cd45154938ae51d845b145110068098ea910de038489180dd080238ac3088d4f14ce012c35281cd031608f41114e2b880221bc7548e2b031a038430d83f91d5a448c06d8255151a1a940e682df1fca0c8411c822302ae1bd27f2c6a50eaa3fa2756c0e121c110064378ea91c56063407086170c2a100412a912301ba3ab42b3804b039a0b7c0c580db070e437c1ce803d02da08d418681b305063f9c7f24ead84aa0e1c21a81c705be0c3484944358a1e144421a80db007938ae43780e11d5a1aa4715903984aa074c805c04b01ba0b9a7b8cea30b62192462d47b1948228ac4d287b113153bc66458a8c9d5b21bc0708fd101ba3ab48094edb8b520b52756d0e10ac6159c839804b0d6643e2754c86f1bef16ec16a4d7f838e05726a5c7171491323e42487bb8f76431262dd00b1321309e51889911b8a26aa5d8c75f18b521f60478ef08e133fd450845f98e3227a451a83cb141514e601e830d1cdd131651f89d51d52262a18dc1d305cd063643780e104a20c6c0c68441095e3e2c73c8c270f79063618d886f04a2063426284ad0e122ec413744c590de0944806886f0636352c07084b51bee42246a790530a7a347c74182511fa6159c37a8e7d02b641a44db839f1ae621cc1d1cb410e32417a1cfc4c514590636437831b073e0ff425683a31a9e42240c68ead0a71170e128830b1b3514e6128861b1cfa05bc30d8edb0a06158c809418d86360e7c1fe886f095a0e8c8448d4f1a3e15542e1818d0bf214e42ab9012831b063430f45c381c20c6c437839f07fa12b41d18d4f0c2a35fc82943a38b860e8c3de458b8f5621f21cfc86f1d5a21bc18d80e11d0612d40408c8f073e10d41ce80250c36347c2c590391cfa299c809439f84a20e7a647c58b04a216ec2e183a3191e39e4737458b84a2162c7b8418d84a216a40b7818d1b7937de04082511bed40e6128816f009607340c5823d05be09a40d94f718c2a37de1ce839e8b1709441d1839f9cf239bc01e431b90de038418d856d073e162a6bfc5571c290c6e43780e106360e1c6bf83ab075200e46fb860d0c2617ec7b88e7d20720ba41859037936e408c2d88a971696232c44f9037132228ec5248a4313b619ec5d9503984a20b7c0a6829ea06f1c643968a15205b14744fd50239e0a28c27b8c1eb20a53ca638b8a309d5b09448064df790de038418d8e7d20260384437831b1bee299c816815b1d6d37de6bf886f01c20c6c73e90df202536f682d804a9b6703740254d7f90de352e1288d0a9a7b09441858d7f1d59342e2dd86f498ff155c811439f8b8609441cf8e7918fd0c6e1288435063639e42e18c7f85be2cf43de81c70d6d313e34b84b4986b28ec524899113b61a046e54b01973225e2437c1391b5516e6406899686a3275451a880d131504e609c83510bde17ec61a435181c204e45808351189e31fc1fe83e90c2616e43ed894d0ea232a414182b10e8a14f45bb8a31132228444d5886f12e92dde38d8a5d9e522652437c16517a636ca2dcc35101c204e45808c4f0b720e1c3098a5d10de271252ec1390c2603845808351189e16e45bb85190e3626ec83b89c11e3e26544d78b3914ba38d25bbc61307fa313c2dc84b500c61c6c4dd897b20ee27044ca89af16720bec14c8b76989f18348288e151a9e00e47b8856901bd16e62dc8c359a9e0e9c01c84411a6116e60f586130b7227145188a25147629244c889db0332)) (q (ReplayFast.packedGroup 6 0x1ccc19585d30cca106c24684470a3215f42258c20987322b457d871f11721e1c39b90c70d2233622c7c2952026016430d849119fa30e42ac855520063af42c75137862e094489b8a648b1f412438b89db00961d7c7ca869d047e0cfc2c7837aa0071c5c4a94ebd982e0d4c37d88b51542444c4578b4b16e23af261cc0590df622d459790130c36451c80186fb116a2a842488cfd0e2e30e44ed514b9cf209448a4c2e1226f0b7c06d9136a007305c37d8353116a2a8488988af16962dc42488cfd1d7b1c5c7c989ab0656344a6b7c8b70b1222bc5a581331d7a161421385b083bf077c8104cfd8cca03846b64ceda0822a0a0efc1df05571c5c4c841df8df20aac801829503bd1526240858483bf22d44578b4b165e1c5c4a98a01144a152400f816303be36e22a4c8b51542152c88988af16962dc4582854519f90aae37c80590c361244801853d202622bc45a8b4b165e2a8409c8ced1ada0aac38b854b1872276c19582a70a9130e65cd8d6e8a97061434985d486570c8c1958e79183d152645a8aa1222622bc5a58b7111721e1c582853d218e30e45088549140228447a1854b1bb21e82863c8b90f0e22bc5a590c69e8728041cb9099086216c2155c491228e0a9c15589291e86246a8a3c051009a061c0d14d6f89221d7c8a386671add451e01e813d21c544de0e5803c9adb199420d8531088d33b645a8aa1222622bc5a58b71165e33b438b89ab1ada2802889c0150026175a676c921054233b2801c0591e513d0e27b8f429873137461c4df189d2400a09cc387179a04e266cca831be2336452f50c79d4a007a61cc8ad14ea22d455081870bae30e413f4cfd8a8e33f2820c3970cb216c2229c4530705197e150865f111e1e6c03a82609adb059415086fb115e2d2c2da838f16a237147c88d6c9f27059415086fb115e2d2c2da838f16a237145c28d6d9f2635b41304fd5822e3bb607880569cd714bc7354ee7973225ea712ca610ba51d8651f8a1f19721b1203dc28300f6324a02cc0590ec241ea2e5c55309ba132a0b8c5a30c7e05c42e5407b80f609ca1f8c4d307e2133268bc78f1a2d37060af8b1e91670204889476180b24122263c113098d1aee0448bb8898f043405444298a5e450a163c5bf0271016635d85c1202619a46ce805901b6094473c90c711660b9202cc6bb202636743358669058e16fc263860b211e036c071863f194622bc45a88ad164a2d444268afb00b218b46e0914912ae23fc48c8a511326277482089ad149608bc17d8eeb12aa0cbc19686c702c2113c21487a08c5b3e5428a862d027709541724059994622bc5928519020642f43b08dc11c4a4104191813b1c9a084402c4e258e2e28ec4c88eed1491370689b87170ada0cc44ed44c7a11e036c31f8fd51f2a131c7d285150c5a10748338dc1067e012a263c61d01c6146407e8537217a303c3b086f91c4a22bc456832306820cfc5828b2514ea3b9c4ab88ff123228f452889f1135a41d45258a2700961cb468184c704f22f2422483010226062467c4ee78e2e3b9c14589aa9fab18fc52986fb115e22b45928b41228e452c51e8a5113e227744d682fb1c6a3e9429e8d711406147446c8fd51429453646c8a12a29718fc52991470df622b457d9149953a14f47d24a9d9ede1c5c51d8a9d13b5451e37d88af164a146485e8ee7226f29444ee8e3513593b9e38b8a3b13de292451286811dcd436628987630b2a13dc86c42c78d76198c809413b86ee0dec09d82c6a253147451351239f16144288ed11d13dd44561fe91150df1448606d8320a23b277c28e89e29e83159c7a051158e32445451d89ef076e284288ac8b515421c6451d8b8f1321437e12a82e7044636ca35dd0df2026168c12a8e7d03a6445420d841d0c6e05d401e86bb01b6409418d51159cfa074c0ae841d0c6e087c35d51139f1612e2888ca4317b22922880cf8b1c9312e472484b0a1c742f42014c2d861a30b46bf44038b36100c2cc4e859d0a1be286fd0df202603842d18dcd0c6a22fc31d850d0096049418d50dfa02603842d186351b9a012c2e580dd0b46053431d817508363e940a68175007a432612a810305c942fe85e8fa49b9b1a746e650bd8a624322849c4d301321412808ce4b09a518d620e869b0c69400e29784b09fdb0aac4ba4f3d896212e403f85029e4314d43de4ea99b223e2a715c03b1e4137de26485bb89c2026a2b6ca3b132229344ed8fed13550b5e0fa832081c3038409c8df705ae30943a590d30d623d7481d84419b66145a1d5c9f1144e34cc52542d79b560b5c07083ab1f1642f41d5813905ae3e2c2d490de87573aa42b682d682730b5c22081390b760eaa437c9d905f626a22ddc5bb10dd03de07b8516818f009c0634dbf93062e645044c1d9b7e42622ddc1391bee0b5c22080e1183a16ec30381eb074a4042647c9f508fa277a2ddcc1d0b7604e46fb82d7088203841c38c8f1c5614ec06d8e4d1e7a1d2a715c53321c600f2647c51921321c640c6429f9cf2094414f4c1d85ae11040708c8f007a036c0818c1c991f038416b85bb220129ce0c38980831b29043fc89fa827342fc09c818d1bee0b5c2208ea9217e03843a586791c2a3e2c2578519070e0b2c1e283a70c26405c28590cf136e09540e382df05d2067c39688c910ee220c22d8e2a878b1ef412881e914e5) (ReplayFast.packedGroup 6 0xd3c52785550ab21d7c248804b047e23c44c98a330b1a1ad2478c23f0c7e320434e903c8b1b15542ac804b067e28cc128830b1d82163447883ad116a2a8463b486180b2186c1eb80ef132629441a7853d146628f452788ff12ae1afc4ee8b27209a0a9c43488af116a2d2c5a88aa1027234546628a271afe0cd44bb877510c226b219acb5b0266148429183350b0535fe29e88ff12ae280c820851d1cba15f419aca83107a12042278334998b293c82688af13ba29446f885550ab2012c35f8a031ff633146bf8e791fd935fe5198b511326293c153891911fe255c4d690151afe22427f6c251198a074417287330a1a036c5a7434f81de29441a78c709ea313c4741434f81de29441a78ffb1ea219947ca4f939466293c37c88af135a38344f88611132637140b28727163d372629b8f8b0e32291462481cb20060b9231dc151029a18ea2a4c79315061e7c41e812d0a9135fe0b28dc8869f03bc02c8a33147a294459388c91f2631c452882e90e3229145278fed03be199c0fa81f1062226b489a8d7f069e14426bfca4f0df622bc5a88a510e3229140ef8667007614bc3b2825d02ca264c30890030a2e107424986ed0cf218bc599818104aa35fa801c50b219d3fb652882e90e3229144ee8a4f14063fb4801863f03f21cb485f9128a00729441748719148a074c2d58aab1406293c61c8e7d0c6e037420d86cf0da20b9c73c8119135a166c5138e3d1dd214742d78e349fdb29441748719148a14640818c491fda39e421b8e7c9fdb26b489a86fb115e2c145a88a9304ba27c40b2861113253e4e0778a5118e203bc5288ffb1ea3074c12a8c1f05ca047c75ec0db1b7b312461c4b2781de2c9c5274c9f81c2111a316c1c305bd16361bd83770b1a04fc14180230dfe18b42044b4f98921a7464f4731853a35c2366c053009e1612077d013211a01647949049169e03bc2c0831b0d9a0d3e06e8c3881df1c5c1a786f9115a2d0407786110e6222bc5a5909f06461cdc33c85ab03a62adc12a8c890c6e107401b863f03be16cc2b2815f16be36f275dcf8b19fb199c66e46658cca0dfa49ac053009a24d41db83e48e631cc48464cc5891e33f2398c62100b203bc30886bf0e2e23f44a98a3113de28043988395174a1be40f188af160a2a4c87d843119890d3e1a7908c9bd706242ea465f8cce197a1a7c34f20252be6188817904a209aa398caf90e61372e01b825106221cae0bc90008a9b04542a643e78c921964395894711ee27a44fd83950a4e2dcc541878d107a006c1f34d6da17a166c68dc0f10a2132767c591230a1e106c35b84b8987316ac31a804b0d3a43421a7c34f20912b4e0b681c903f52aa638d89b0869f14f402c80ef0c220d3c31f866703be1be44578b4b0e2e2a26518873193de2374500434f80b20d3c794437f883639f21a7c0ef069e408429e81df0cbe072c01d837e869f03bc308853d069e1be44578b05116a2a843988fa503a614f45548a890a752aa606d90c88c771ccc20d863a9513106c31c869b0d3a1102399c2511ea200f2398c73113ce27e41578a928e63072c2d5825519ba2b4c722434fa042038429e80ef0e620d3c85f873303960dfe121837f0b5605b412a8cdd02ba19e40c08a5316650dfe7ca816d03f50d3e07087330cbe39e401e834f027a0dfa399c48f1ad90d3e1a781ab035e39ea32fc3110486197a398c53d0d9e337485f434f84a2452c73c865f007a42f406d82e50432412c1a7465f839605e40fd42ab8afa2a0c225883d0555163e24f8d4281df03bc84645818b56095464e432b9cfa307c20d8f94860f1a446f542ab94be1204096858081df01640778f2883bf3e2c7d240ef80b2186c80981df091a1afc15583070c7e199c36d86dd18923e2c195854b01de26246e289a281df016430d854b19ea3e2c31f859f0b1e03bc6ac862d955204e22cfc9951b8a25ea2c7c0db0c59152e7c588b3010240d2195c4e90b3e03e46b34307a042404c0ef865f01c20aac02c861b091a1afc077835320921c7c38b88fd12a6264419589ab18b60a846e286fb115e2d2c5a885b51f22098412e842f01d60c1a195c7751fda1cca077c6210e2e2a2447e89531322276c75d88b51542152c07789ab18b6163a077c99113b63aec45c8787116e16241538953122e23f412b832b0eea25d45ad81331a360d6c0778c388cbf038402c8df10c350aae02c861b2026077c24682ab20411236332841b091a0e7429a84468557404c0ef853d0556199c7c591230d6e2be409c84b88557404c0ef90490e2e1cc44c88dcb13b60aac34d869d00960d0486042ab8a7a197c7ca82550555344e027805106b922c628884b9213a0d8a32fccdd1f490aae7c581cb055618e20efc1df2041163e6e282a71d7622bc5a58b5104ba2e142da82f9085e331219ac44b0ba50aae28582e483bf016479482ab03be163c19a88b122190cd660b83350b1e0164809861b20921c5c54486f913b622bc5a58b050272329c14a88b5154222bc5a88b4b122e23f431083d70d7e197c39986650836123422385190ff230861c78111171d197e47e89ab18b62f447c8865e8e6744dc1918d12866b163c0ef80592026186c75d88af116e2d2c2c48139221a305c75d88b51542152c88988af16962dc445b8589160a0a9c1a983d70d7e1c5c5448f93135639746538c39066a))) (q (q (ReplayFast.packedGroup 6 0x132e42e886315061f8c21386c51d8e1b2a232c9ad09ba0ae409f802101a2033c83a8063011209ec5678e8103a60c8c61843f9935a23fc4ab89dd226a0bec71a8acf085a03b424f8528806b0164003800d14a228cc5258b4b1672057c30b803501df0ab4043c85f18e100d602c80070c2a154c0068a510c2e1d8c38d808101de271a006c059001a3ca2015c03f193634fa006d08f0df2001c043800d1ede1c5c4568afb116a2a8451d901d14221a045b38c2b176900360038087001a016484786150c2e0fe437c802b1ede00d445a88ad15422bec38e8717147625d44d58a430d022d9c15187370302412419185ab183e074c12a82e91b82057201ad0210d021c5c512897513560a8c46d88af116a22b45a88aa114ea2db41d68035182e01cc1b98bc310ea16bc2ba8aee87f3016400386170c2a423c006808700561c5c4d588e900b2001c30b8615010e3dbc38b8a3b0d02008427288af116a2d2c4268aa102722db41d68ffd209210242388f150d8a18fc73e402b80563dbc81086810df222b457d87371ffa4124191830b183d00ae1fc8d4b20420ab412b84bb07ae0654340871711fa245c4a98a2512ea15142a386f9115e22d45a58b05109a2a8409c8ccf16da2d9c38f802b138a280426b8af91f1612c2015c297031233ec3c4802b15aa1f3c1c783c087f3008412983f92042139429e8d4b0df222bc45a8b4b154204e45b68f1717810fe67e58f511f9e366a043c059010e3ca20eecd190965021e810800700b2423c30a8717010e1be45248681116a22b45508afb16822db45b38737075a07744a2834e83bb154c26e84c8810f001c02c908f0c2a077404343ef8b2e0fe46f84087a11e1be40038c170e2e2924340895311fa003402c908f0c2a185c45788b5115a2d2c582884d154229d409c8b6d16ce0eb422a83ef1356132c1a78f43097a11942b982b9027e13dc01080d10812018c04384710946038c88b852a8997254c48b85730976172c04481cb03121532232c975052e15621f7c2ad0e3e27140b7885e83bb077437c41cb851609ea006c00700b2423c30a800d07de3ca481087171492276c0e589ab053a2e1c45a88ad15422bec53a8b6d075a2a7401ac53d203a1cd426b803509a1072e37c8717149222bc45a88ad16962a8457d813916da411c3ba83ad1ffa072c29e8a9c839709440ef803b0622072c8a582e5023e026c54e901d09ae132a1f7c0591e52016400386170c2a423c00683ef2042305c37c88af116a22b45a58b0516a221345508afb0e2e29245b68a250d02333c4ed89ab053a254c48b88fd168e3e443c98465203a0d3c39b83071c720ccc3cf446587ae12ec54e8681199e15142a3879f08ca08a489643efa042159429e83ee8acb3ca460b87171492276c37c8a25115e22d44568b05109a2a8457d8b6d16ce411c2b2901d15391596128818114921a046678953122e23f41eb84bb06621cdc34385471ffa119428c8fa502f2072c2d5815c88cb128c3fc838f0782209c41588250ef208a4363876f0ca601ac3c9400d800e1d8c02c908f0c2a00340408f290e2e276c4d581dd170d0206274852f0852359c258808107f23612006c007001a14f484783ef8df222b457d8a9c801b408402c8f2920921194003908f182e00341a786f9115e22d45a58b51109a2a845b891131ede3ff438b86811a722db45b389db1e8626ac1de8181053a09542d581d302ba3e445a3815f14fd003602c80070c2a00343b1908f09ba16541f785cb14a6022437d88ad14ea1c5c43689da801b423c28c90bd03aa1be43fc88af116a00341cb838f160a213455084a322263dbc38b86811a7226ac681856180ea29f22acc73504f5119623290488917257c38d897488cb0164003908f0c2e185437c88af160a305c23285591cf20c4c24590d90836404a2acd01304a205bc0e990011fba09c2232c2510a3214c485e84a31cf205e489e40ef81de404a1eec531091616521a7c717142103be07784030a223e948958117062205e402585ab20ba307a077c2510a6614c485e8e790e55001e1a780ef14a2001c30883dd18e2293c51e89f10df222b45a0853d229a29442b0856500960cfc7fd869d0b010f760778a5118e203bc02c8a33069e14f4003861113e2119452786f9115e294451e8b4b13ba15643b28139115a2d041ee89ad226a453417d8719148a15842b2804b047a1a740e8858d189214dc6b8458d8dda344431c43dd946618444f889dd0ab20f7479e8f8b0cbe365a1eeca330a7a27c45278a270df222dc2c4855916863f2c4bb82a916b604cc28c85830972018c05583dd18e62f522acca03072a3ba2232c00701de0d3c30889f1147a154c5098a4f0a7a3a12003c0ef14a2001c63841dd915e2d2c09c8df0800f016430d83d701de264c528834f0a7a28cc52788ff12ae21842ac8a27000e12740ee89ad1eb205941508dc50df618fc32c865b115e22b45a58b410b6a11945098b7d08db3a6461b44658aca30e20eeca3304a20c2c0ee86f91b9222bc5a581391a8215c4232846d156e3fea003c34f0a7a01640778a3d149e280c28e86f9116e162438c857f148a001c4d682a11f25001e37c88b70b1222b45a08a75115e2c14128830b03ba3af4128830b03ba095c1a9853d167a0c8c19f8295030e012c13f85610212001c509455990c203bc02c861b14a2) (ReplayFast.packedGroup 6 0x38437186cf000e1d4c415865f1f1614d40ea88e90df222dc5a1894502f22be43de828305662cf60318b2795362bee38c8a9d93b62894508875f12e92a6e3c88a0a928b22e43c388ad168229d445a8aa1115e2d2c3a98a53128a293c549c71911fa254c51d89ef142229fe45a8aa1076e175c1e5868d115a2d044578b4b0c461dfc2d8838b1549251651a8a0b13d225141db85d704ee1dfa527c7191461251651a8a0b15b622ca474c5351f16186c0038a9918220c8c1a488e91f9605e43de88f18956312a474c04b0892075430d8a530df622bc45688b9169629d43c388b30e32276c4d5827b1cbe02240c084cd09b605b488d48b3945628d452189a5128e244447b89d5143e27a47e18b951cbe06245bf48758d4a012a436c3cb13bd218e51589fb152627a2201c4910aae100c63f84f71a36369a430c5630d0e3d0470a86a510bf012c42dc5630246047c37685169057197c81d4335946a23dc4ea8a1f131625bc68a8334904f28ec5008adb1462192c4a9891711fa27bc544909f076e0f2c1ca864d0a86175c10590fb0f411f8e15982728f23275450f896f0ebf04cc717472385d61cc2376c3f12021197e00386990e461b6c376865e827b155c299813d0b351bb600385cb0e82159c732804a8cbf001c39186db0cbe2f9434c8a8d0e8116061a485808cbf1c8c36d80070d321bb43af87230c7e31cc37c88af1696197c89d871b0d161844544475f8ebe1c8c62480070d321b6c343863f18e61e4429e90b50c22167e2cf871b0d15167e2cf89ba8f23144406c878fa1221d923afc7230cce312431f8c730a3214dc85e865f8ebe0f5c308865e8ebf1be44578b25160a2d2c544854d0ebe4294396878f1526096c4cd47658eca14423c7cb4b214a16cc38d87271c7a26523b2c36309711d8e34c87408ebf2c1425191028e6b236451d47238e46001a395ca9509151c8e34c87228ddb155c3a0465f8d161bb432f47238b5618dc0acc1590de9197e6ac88af16a23294345865f183a42942d787270e3609744ca46338c66385238fc0371165152e2a5803c8e3b1cb4376c71b22751ad62bf91048d0f158c3a0465f8df622d455088af16961a2c84290a516e216c438d9113124a26cc610897a8b970d1c2b487468acb354c518455994ee28422a7c3430e8e1424532454d955227ba2a3c16f04e515163a9874081ab01f476740918df222bc45a88b917422d2c42681670b62132c1cb8a83005e1f9c391852904621b2c64d80d50122380a294caa1109a1a142ea82010d8d1396179879289a301b453d44cb8b6629ec2d844c78f22208a1fccd1909690f76148832f0f450aa64ca88e112bd08264ca82a312bd07d67d08b3282572a945b3408191aa1cda02cc3bd154900d627884b0801b07d40f881b2800f423c37c800d00b2001c8478a331496294451e8617006a020445788b5115a2d2c5508a7516721c6c0af89c70256404a0efcdf3077a077654f827c827f206c0ef412b8b56074c12a815d0302175483a867904f20c8c5bc40878c9e147437c8457115e2c1459284a304b61cb2040ca4b1466294484782ad08ae057c0434035801a00d45138007149601645198a510c9e28f448c88ff12ae423c30a83d713ba02044d69135170e0bec5cf88af116a22b40b38b4b164a2a845a08033027238d428c851d0a42148c5678a030f2e2a0c031882109660e6427884d70702348450984bf0bae08246874081801a00d45138007149601645198a51147a423c30a8617032a02044bb81330df20aa422b88af116e057c5a58b4302721c6c4e3812b142604fc5018e2f00c63c8425c413f8df222bc5a581330c9e0aa445c87871d8a22b45a08a75116a2a84426891911fe255c28e846520822b6c5ad85431e8904ae37c88af16962c94099864f055222e43c38ec5116e16245a188b5109a23fc4ab83d7097604ac50184d7096e35040318519015637e46b7801d05fe3522095c2a90c9e1474232904116b61e4c3cb8eab10b61e3c2a8801d025502060068035144e01645198a51000e292c84786150c2e0acc37c8457115e057c5a58b05164a04e43ba808081df357c7c54081940614746fc82e9153609ca01ad08f0df215cc003800d149601645198a510c9e28f447f8957211e185c0ca8615115e22d445688b716962c145928b51109a2a845a08b4300662ce409c8035142602044d6816707f20d4c0778977054631042688adb0996280c29784e90966018c0cd854f175103be52882b9027e13dc01080d101de37c450140ef80c626b4251872920ea2b3a040c00d14a201645198007149622bc5a58b3902be185c077800d006a284c5288059146628f40038a4b115e2d2c59c815f027222e43c388b7168622b45a088b5154221342b9864f123223fc4ab908f0c2a0f5c30b819513ba1d8c38d8081138e280c8208adb03ba25dc154846507ba130425f808d0116131c7a58eb0898f1e4c541879f107a1a1423f8aee87bb15cc1eb853d07ba075459f812921c511962938ec887bb1e4c541885b0f1a153c00e84c683bb0acc27b802103ba14f426084bf01120eb471680ce83bb13dc15983dd1cf500d602c800d146622bc5a5813914a2001c5258b39006622b453a8b250ae6193c84786150c2e154c26e8035135a1c6c0b389c707f2404c232897709a2280c29781dd163513465b9872910e9)) (q (ReplayFast.packedGroup 6 0x22b45a088b515422cbc47b8947134a116c15081651b8a3a646758659150600bc44a882307320e0456d86950ba50296003801f0eaa197c4308a0b0df222d45508a350c2227a41e5867920760d0c3a3853d0d9d007e0978a4f025e001c00f815b014a0f9c30d83d70806146437c88b515421c6447e891712a628ec4ed8a0113222dfc84c43e7825e001c00f857302b6029443086110df222bc5ad88b5166e2d2c0c2871911fa280437689ee830b250c49a892c825f001c00f815b014a218432f86bf0e5e28ac51a8947122223dc4ea89fb14161be452188af116a22b41488b4b15422d048208adb025e27a43088403131614640c3818d0bae0e3c088412f876e0f2c1ca88dd0bae082c34a90fb0cb6224a00fc00702b6029443086f9115e22d445688b716962a845a08589025e18440c283e7149e14f438c910d066a23f448b8a3b13b6280451289911e86130472e8ad7003e2b6c04b87a087cf06140978611014a056c1f382571056293c003886105961c6437c88b90f0e22b45a088b5154222bc5828b4b066a23f448b89531476276c5008a2513223d0c1538ad7003e2e6456d86790e8e0c8c6ec8cd8866b1c645084185825e18441eb80a50df2197c5cf412f814a001c0ad86f9115a2d0445a8b3710c2197c2b28a4f0cbe001c0ad8861014a1be445a8b37115a2d042b28aa1115e2d2c41340a587ce056c4158007014a155c2978b1b1cd6450c28780dd01b6186c02b859b0dba1b4421987471cf200f416e81791a390296052800702b620ac1f3825110c20614308812f149d089e04b8a60825f1be445788b716962d0c09c87750592324c5b98719025d061630d86f9115e22dc5a58b43149e04e479e8f8b0a6a1c640bc8af90f7a0a0c159812f80c62a72052c00702b60f9c430882b0cbe1afc5158a35128e244447b89d5143e282c52186f9115e22d445b8b4b15422d0c2c4813907fa0f5c308877513160cd47cf896f1a2a150c29f8133025e1464290852309722a0c0318a5f014a061425e85d6825f04cc4578b4b1a2a22e43c388b70b1235bc2c28481107620f43cf8a83044e04ba1feca0b0c363cf47c5853502f22be43de82830566018c3c843e7800e197c35f83fd07ce14f42ab846d0c22158437c88b70b12443458e88ae88db001c0ad83fd07ce155c29e88610cbe1afc49f43e787fa001c0ad865f0d7e0f9c3088d59115e11b4201851910c62d9a236c3e70c220ff432f846d0ac31c645188d59115e2d445a58ca50e323dc447e891712a628044d589911e860e3c6da891f00da1582236cd59115e1afc4a38b1c87cf0ff4003815b10c2197c35f861b032a11b42b983e7149e1cc438c89ee8e631be44578b5b16961c6447e895314021bb65448f43072a193487d852a87cf28ac51a89a5128e23dc4fd89e914161be45d28395076e22bc45a8167031a43ec5a58b05166e23746b283e70a5515965158a35143e27ec4f48a0b20be0edc1ca8f550aea06321fec3fd0c221bb21fec00702b6218432f83fd0aae14bc2878d4f0aca290c4d289d505f61cc21fec00702b6218432f86f908da14f447483fc88db001c0ad88610cbe11b42b2c7191462276c4d5829d152511b637c88b90f0e22b453a88b5154222bc5a58a2b146a290c4d289d5143e27a450583cb053a19e4589874706461b3c29f88b282b720ac2b2815b08d9007e326801e82b70944003873d0ad2159c0ad86f48b1f1424754446d800e15942b1853d0ea6197c35f846d0df222bc45a88ad116e2d2c5a88aa116821624886893f07ae18446528b1d0e3223f451d8a3113b6280451289ab14223d0c4c88f71123e36d456d858e963b290c4d2891111ee27544fd8945112124fe37c88ad168222bc1fe893f223a2c7438c873488db001c2b285630a7a197c24e86f9115e22b45a0893307ae18444318ca5169628ac52189a5128e23dc4c58a0b08b634546e1816516fa196423649338d9e23a638c8c8c8d9f22b45a0905e8acb001c36787531056197c2b283d70c2223a449986f9167a2e7c45a8aa10c220f5c38c88fd122e254c51d89db1422264414881870bae0ef40884b9f916a2a845158a35128e244447b89d513f6262c4a2818d16ff0a446104b3d953230441a4804b078e3dea499c2510c221b3c36d80e10ea61be43ba88b70592324c5a18933167a2dce25c826f02e63e2a499ca9901360fc2376c65f0dd923a632f85650c221bb637688639ab222d45508a4f0e3228ec4d589911732188c6e246ed94862694371c9d505f61ec22b2c00710561b3c36d80e10dc61d4c32f861b11d2159437686f91b9622bc45a88ad16962c145508b411266218c527882796b62c7438c88271449218e4a2886292672a6460885110a1e0d2416e804b08321cca376c0070dda3cf22b2c8e90c36001c41586cf0dc61d4c32f86bf14a61bec4578933127e25143768a930ac91bb654c8c110a22143c16d8e4b0dda1bd4264809b016e02d40a88157036525167d38a429267001c4158a5311d2197c288850f01ba392c4998945149e2a4e54986fa928b28ac52189a513aa0a7437c8b13128924ce3768933099123a632f851911d21be44578b0510c6293c5adc719140227bc1ca9098927f24fc5ad8b67948626944a3891111ee275444889fa927f23cc49f890d146227dc4e8889113412d6e38c8a011c1a27ba474c61b0db6) (q (ReplayFast.packedGroup 6 0x22bc45a88ad169621345508a750272333c2ea85d3075a197c50883bf077a3dac552818900560ce43d181cb052e26ac3ba8974805728c44a9891700561e7c329881d073216c232fc4d70fb50fd60348741000d034e20e88c0805301a400387450e820c8c33c822101221be481d86ad0dbe22d40698aa1005242142ea871b0ba624944da836f877e0162048c22110b62ad47bb804a80d31be41b78a3b1462001c048875713b601a450089c512a6245c47e801f149215cc30b81950c2a22bc45a88ad11722d2c5828b51154229d45a0878707ea28447a18adb05220c947b58dd9071e1fe43e78f910a550fd64568a75116a2a8451d84dd0fb613341d680890ba619e43a5832312710dbe842800701221d5c034801f0c2a0dbc37c86790ae60f5c1fa88b5154213745ab87da87eb22b45a08a75116a2a8442688af164a2d2c38d9113137623944e08925136626bc78f89b50a5241042d88adb05220e3c7b4832f0ef220fc23f86cb045a0d547a2852721a90dbe00380910eae01a432f801f0e960dbc37c874b115a2d0453a88b5154222bc5a583230e36444c4dd88e5124a26cc4d78f1f136a16c456d838f1ed10dbe191801f0c2a185c00384dd10b60fc43ed8b5f0112012c1fa821301a61bec1418a5302de06ca069c8ad14ea1c6c49c89ae812340ec00f876900d2197c30a8617000e0dbc33c86af0df222bc45a88ad11722c145a8884d1542034c52488fd122e254c51d8a31138a2804512804b0baa333c08385d30122062436e8a11077e0ef452f8aa506e301843298ba1059b076c3634091875a28044e28a750a3202445089099077e0ef425180630302041c4a9891711fa2a7c1668067135625d4156816f0a8e00841b840918a3228945008953122e23f43108353032a1cbc7ba84d30836026429d897501c6040408182970a8e26ac04880731b8d1b76288811d07e1151e156854687df0784182436f803e1da432f8405000d0b361c78dad05162c7c16687a281a7007c3b480690df222bc1a98b4b160a2c9438d89bb11ca270449289b9136644ec22b80872082128c86a81e101d60c12034d03b003e1854034852f163613a4069811707dd034e297878e80d3127432f801f0c2a0f5c30b8195000e1da41a986dd06de292451d89c50dca01a4288850f08361d2c33c86af0096041c06c803d03aa00aa034ca3b0dba27145248353093a0f5c0ca8f8b03aa101433c86af0096041c015ca11144a1be445a8aa11462174c1de83bf109a333c2ea88ad12a6245c47e8189154a2a7c015879f01a61f2c40e879d073201a40b4901e880b1b943a5436f800e007c30b86150cbe1da437690850dba1d2c33c86af00961cc42888de501b2106c3148631007a03840b6824103f60dbc571800d080a12c2398c74b0d5e012c7c581d5020e19e41a981950df222d4456884d15422d04398863f0e3617544e08925136a0624363911f0fd11cc628c88af164a43541748f8b04822b4a376c7690dcb0d1436fc34700951b7626b83f10fb60fd436e8c110d5e012c08e8517224616ac31490e68dbb0d1442f465f8cbe40ea369c021178119be8038a4889670d8c259465f803e001c20e865f0cde1b3c33b8a690da61d5c71546d3800e1ab4368c04720f21d2a367c4450a1d19be20e80070d5a3db232fc41d000e011c53485170a6e037a32dc6a5068a1d1a219c3b703322a8c5c7401f803e3fbc21946358cde19cc06d91228c67168c31a461b8d32198c86846118a22166c2b2c117221515860bf8f8b1e7910ce00f82c7000e10cc81d454f822639fa2a5ca7304f111b64fc8a731a1510ce34c866305290a9e1538cc719b6335c67444038a2212e408f8362852b168c45f8636825f0c2c2e18fbe803f007c003812f052a2a347f184030db62f92201c1d10d4a0d246e686330c710f9e54686a50b010a560038e15000e04bc1a4834b00960a547a040f7883a029407b8a68827f107409f4295800e007c09783490696012c52686db1fd6107473e412f803e421a088c543153d02966248634803f197c81180a5000e007c3aa88610cbe04442ab882b06860a5409786110df222d45508432852b1d543a38679146a282c37c88b515420f9c1e5898b0c2227a2097c5570eaa2d6c28c8bb10da21d02088c01f000e20ac1a180a50eaa1be445b8589115a2d0445a8aa110c2197c09783350806186c1eb84330a7a443438c88fd122e28ec4c884bf077a0a5408844338eaa1c6451d83e71321100e19a83430eaa18446078b5b055e447446c8c45079504be37c88b70b1222b45a088b515422cdc4578b0516961d5435f8a35128e23dc4fd8a0b1486287c4a291410aca410425183950c222b6c4c58d1507ce14f42bf8e930af9029600f800710560d0c09780a50eaa1c6451d89910df222d455083e70ace15a41fecbe500950f9e5cd8746825f0294003801f0eaa218430886f9116a22b459b8aa11682061441583430e3223f451d89ef14220f2c1db86790d1a175c3a3853d1d590296003801f0eaa218432f8a35141602942ab852f1cd6143c4f48d4f0df222d455083cb0cf2172c3a383430ec9029632f8007003e1d545218861141628ac24e86bf0e5e1be44578b4b0272029430d83d720760d0c097830b0b862994606837b0dbe1b4c37282450e8e153c2a5815b8a1a111a097ca350df222bc5a5898b1a2a) (ReplayFast.packedGroup 6 0x13bc3098dab0272292451889911356316c3028287149e2f4c521888120b104e64749027000e2e7c021c3f1204e23a400381391642010c4e28a49146227bc50889ab144a11f45b689db05d62e941e58881110e220c5a8883511423bac42485af0d892e9681380431356001c47483f1027227145b689db050a0bac19289ef14222c845188a4912a6245c47e86790d061d043a5870317b6428c25b806304be1fcc3f68b3714ea2f044244b6d942227bc5188953122e23f43a88a4f19521d143a089b71e1243144ba832308920a245ea4043a14a2db400383f10272409c53b864f16421c6c4d8899513720edc23e8bb1135e0a1402186791749010e17d87410e961c0c5ed8519214637e425b804311912f6e831878e97ab22044448b4b100616c45e0c38b0f452ec63a88ca9149e1d144af89bf0646023c1448f7c974b2f841e54b6d91d241c209cc00707e223a46388a49146227bc5288a11076e2db44408f651696289409c8ae6964314bc573878f1a9e347a1f8d02711d2001c6d58b2110b6184c1f884e309923c045bfc7512175215642a8a2c8c0b18144e2485b90b6001a590d0271b5623a40038b7f0c262e944e28a31132226ac14381872076293c4ed8b211cc52e960038b9f8c262dda5bfcdab000e23a45bf88fd12a629245188a0113de284441785730e9e2e9c0764b7fa14a36ac00388e920e2193c38d89b5136626c41ca8b0717b619e477f4b758a22143c725908296e743b45254b6793fa28b43c289ea96b729243408a5096af111433b4b3d93fa26345168971134e2c7e0b28073158d14ae441852b1b7d2c762d2892a801b094c02a86f502ae0032589c7450e821404784485590aa26ea0d8c1b10cf62912573c52f09d612c2551c9fb1546277a571c47d045e384c2ec4acd930a36344e74943928626ca551c9f5206627ca549c351137d22964da897b12be0edc0c38b69114a176242dc8b30e061d140b8874110b615ac7dc40ed872a0f2c5ed88810ca61944076482f944a28445248953122e23f44f78395076e11f469b884915ea14fc2a1882f105a2d2c5628ac30b620f2c0f18ae693c3283450289e113e6193c7474a89851a08bc40988a111922bc45d989551bf2369434282ff1935293e3a887450e820d141a390b6928727f44c08d8d139524fe38b8a3c9273420451e48e9800e40ec5c188e920f524b64078198923f0e54136826b00c6057c5ba48b391661332474c00720762e0c82448c1937a225638d8a3a894b2afc44a8fa281db2c1425080ed094922ce26488959c9620f2449ca3510c71c6451d452b8ffa220c2954433938a27bc4c8843313b514ae1e5905082e31d040b88744805300a43a340ed81da14aa42fc5bb0b9505c60b88f08907b143c7b9851690570c9467848278946134603a84d090371f4c0b44007800e421a3f4c9a5159a27523f1c46708411f3e51b89d7033226323e5ca0b152a25ba3ceca1f026625ba3c8cf090e891d7e4dd8ea713811cd614889d48e63282433d8a0c8dbb26e44d789b50ebe257a32fc4a313650dc64de89c112f626bc11783708c2b28fc4c58cbb13a90d465fa83508b830a5438d90648b77011c02286b8800f001c81d4501808e41e214ac9bd138226c44da8a71137d00a62978402800f001c01482950cf21cc214ac0070cf200a48a241599b3a18a42998500800f001c0ac8029052a1d043ab868a852b001c0ac801f00521d043a58757064631cc6ac88b90f0e1c6c4e0897b132a26bc17d8cbc81eb1ab462c40298052182c00f8159058e001c30a90bd22560f442dd80f5149228ec4f78a110df20edc45a88ad1772213453a8b41213e044c14a86af0096101685e8f630a1d0a564a989170ae61cbc202874b13b60c8c14a863f052209e40c48eab1cfd140606c851281eb001c0ac8029058e185430590bd003e197c89583d10b76143c288841b1ec60d8c125803d01c635b407880f50eae165c28090ff0c161d2c14a86dd0b821f8a36ec6f9116a2cdc0c288b90f0e22b45a0884d115e2c1419182950c7e1c6c4728905137a27044d889b3136a012c8548995135e3acc3bf81fd02263aac14e8f470f4116ee85e913f09a61f6c7b185ba8cbf0b1c6ad865f0c3905c62358f7682b340ec01481710c16056433c86dd0e6326446f08a3a8dbb00a40ac81710c1619e48a243719b7225ea0b8c00700520b1c00f861d0cbe056435786ad0dba0dc4163801f0c3a19e40b846ed820e012a36ec0070096216c1e890931fa5197e64e861582f6334a0b8c71b1b0627044d886f908fa22d442681710d890fd653085d686e327bc51d8a11076e28944a988fd14021be45dc88b5115a025c04a8b3715422d044248735071214fc7574159a076001c014801f02b2101482241598b4610740ac863c860b249418240698a6e3e2c6ce8cd303d218da015c41d103500a6003872f00d200ac2b9802911fa245c4a98a3b0e8219e404886f9142222d44568aa116822b6c2ea85d307ea0ef40c48aa520761304357804b020e39fa015c069003e001c0148a4911fa245c4a98a3b14622714512802b14021be445a88ad117221345508b410e8219e466785d50ba606240488a11077e0ef455284c10a860dc452f409181221d121fac6ad207500ae01489c5003e292430b81950c2a001c1fa86790df2127451d8a31144a254c48b88fd07ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c56496897487232acc35286a30e2a012a194c4ff07222cc2193c2eb026601cc14d8cf10f5233bc19483270fda1fd45a88b410b1220445fd835f14be08b4664439181da001c27f8a01135628ec51289db16420c743888a49138a28444a9891711fa0c94783897509f627bc81d83890b46284450089c513560c9414282eb12a6245c47e8abb02be3bac5aa87f30fda08b41148aa114ea2d046648adb161e297a1c4c325050a0bac6778bab00ea14fc2a1838910260d64116822914be2a0c1c88bef09410e2642287fd09420e243d144ffa10a31c43ea80ed000e2d7438d89b9135e26c427f89c10e3211f44df8b070b460e1c2e485c502be05f431f897b051a25541b887dd115113fe4ac874d09fd2d763ea80ed000e1c6c4d7899505f640ec5c185a3160e0e1c2e485c502be18fc7758b6f0e392bde0bb8aba958705f455d47d598e2248c3ea492d856e20da491cb1d01d91f5638d89af132a0bec4dc89b31642270407680071e2e0a146ca895f106e13ec15f88ef12f6005c117818703460fc43ea8323158a2e6c3a548ef881e0f5423586d091471bc43a54855829e171a3aec2bf106d09ce87589cb12ca0a3c13947158e9a1d1455986a317061bc608f86bd8a223cac28b427393ea27cc4e58965124603f6407858681db09cc07e80ed04662cc226fc76f166103b607e8a11166203f451d8a311402254c47e82730ae6001c3a787410cf21c2c27a89ef01da2c8452440fd84e603f479b84df099a1c6c35e423389be13341198f368d7b31bc119c74f1e0103f6852910301fa09cc003871b137a3c7c63789b50e9e1d0433c8f2d136213d41198c6e8b0f0a3c5c943db800e1c2a119c74f0e1503f613980070eb21c54141910301fa3cbc15882bb057a1d7411989bb140e26844b589e5011e0bd41ed42338e3626544bd895f11de26c207ec2730eb2001c07e84df0e1503f6139871522060a0c38d89bb135e03f427c82b7057e08cc4ca897b0b0e26c207ec9af136a26f43ac800712be1af44d884f5092203f42ce81eb15663d0408c88748d7b0e541db835716d225ec42782b5160a2b944ca42338eb212441198595018631746cc40fd8eb212442ce859501fa42f402b8047008a228c37886ef0cce1af238ac2730eb2001c38a84f509be13e4012871b137a26cc4dd895f136a26c41db892d135e26f442a897b1287023c0c38782925b1d6438a84f51362137c4da84f912be00941db808f16d20d5c3c1884f12f606045a58ac3037121561238c1890570a14144896084e736ac3b78b6d10aa271451d8a01144a276c5248273063a26ac15a82b7132225d4192892d1aa90c764ed8a25138a0bac4158975057e4282139c85513b628c450089c516da001c3888b7f12ea250c5d28b6d10aa276c0038711140228c45bf8975128628940998a49178e2bdc4f785191c5611f41ca831d0b0a2d74434806310ee09cc561c15f15852e961478325147628940998a4912a623f4508882f152a023c1eb87fb10021ff45828b431026329c0548d5706b6376400e82ed1a912dfe51d84e709f620ba4a1c9c5135628944158a0090ab2db45bf8ba5056a421442a8b7f174a0ad45b6894313722b365668a2092872db45bf8ba5056a250c15b8e71000e2ec47898f1719c21c6c4d88f1f1d1d2ec64a1871b119b23344af4943928627e25d2d0a51b06001c3888b6d174a139c27d9103210a14744f090710f762aa25d2d0852206001c5b6871b1e3e257c74789b1178e23364da89af0266270478f8905124a239428e808f051e233486a8da505fe2e9443485850afe11d423d85430f26326c6c385290ffd2e964da808f124a239443b88450ffa21442d8865f04fa09ec5d48e33174923364da808f124a239446488cd10ee21143fe88510b1216c432f827d04f62fec5d48ba5871e019c75a4b7f96fe440c5d8910496ff2db45d28b7e97633ccc38d89af1b2a257a5d2c2bf16ed2e7e38d895e96ff360c5b680070e3626cc4dd8f1f135e26547478d95136230a44af4b6d9b562c865c1903a963f138c025811f0246404428b4b099392362c4ea4af7800e1c442718b74810b03cc0424af58e3626aa527ca1b13ea261458f8968927f24fc51d48e99b06289242dd01d213d1eee1db847d15e916e64cd89a10f0a266209cc7e30a2d010e4d689f11612264a003c8c111d2001c8138043058e181c3048dab10b604e457385b913de264450889ab076e18146548a4f0f7631e22dcc5b9207522964d3899f133240bc81889a48b7323a400380430c0e36ac42d9027058e04e457386090b72293c402870309e61d14191871b1ca920162588f8b02ea334a2dcc9a71cae1d443a287410d5a16e209cc8e9000e010c3038dab10b61824813813903d61d3c19187410cf220144f78991142226ac1db8af6900b23a40218dab027240ec003860710b607ac3a78741044219e430486ad0e3626c402588a5023213e47bf45b9932a25e479f90b30b7104e681388e9000e010c6d58609027226ac302876f949e40ea09cc8e9000e010c3038dab10b6409c304903b20e204e4527871b1286239449289b5120a25ec4d889b9160e44ec4d79053050e061c1c4822f05f633bc03683f1065a1dbc68743f1900a397a09cc007149e395a021d02711d2001c1f88043157e3e8c6d5885b1e02184c5bf4043800e0fc481388e90086) (ReplayFast.packedGroup 6 0x14f42b385690e9a012c19486a5042613dc60b89b10fca26ea00dc31d003644ba5d2d05912f9006e00d8cf4950b213c44088bb89821fae5528a8083332ea45428586803703b42b4856717d614f438d8a11144a254c48b89db1356012c52481fd033226445d2909f13de214c42b8851076e11f459b880310d223141f285830b0e1a0c00d812d117506661178199051a1ffc40087fd165e2a843d3881315b61fac57888ba974b28945088a490c262c0c27d89750faa2e945184beb99ea1d34076853d15ea2fac6144c2b8c7e1ba2614cc290e3610ce2198a1098531d3427b860d0e1a0a0c38d8a11132225d4610c187011e31b218ec31d210d307653a8b41161e2f8653084be863b2f8418e8557215e2f8418e8c198aae33d260bc60119c6016e377805b0dd10c764608be1063a301c8578cf5180f15a42b3804b0ea20d143a186af207522961a28f0a90870af427d8df4901b0d14194c74d064f1a943a1431d97c20c7419489c4863b2f844528843065214f4193831d142105c633d8170863b276c18e8c06871320344bf431d85d6095c51288fd12a6292418e8917106e0a144f7909f0712213c4298b51166e097c24f8848980f0bac12b8a2514920c7451890a11a6e2dfc60389ee864f2f8419488a5108628944ed88fd12a628445248917064e25d2604c2bf18112c6633d8641163122965f08329114a27125ebc5a30cc64092452ccf517c2210c19485670ad21d345eb860112b21c3450888a509f60afc2194bd797c20ca43a685690ace210c29e8bd709ee28440258a3113de1a941ca88d90e86213c109821920762d2c5e6858c97af1d342b48567114b28944ed897500960bac45286a517ad210e1948a0089ef183427d8958865313dc38d89b5207631c44d9913b137214f44d78b4505f6305c2d189c120a6210c4af860709f6159c2b4804b03fa338c41b873905060afc4bd8c4d045e061c12783f1065e0ca438e863f1a510ca64e0897b135e0bec677806d124a239448288c9065221143f88683170a33e260bc925120a3c7c4dd90d5119221dc4228d03099513de38d89b5136626bc89d8c71137214f4421895f05f6159c2b4874d00961a943a1821320760a1427b861b137513de3f289b10c1a1c4c374897b0c7e2bfa248c4f70922315a606c76b0f8a207409a842708fa0e6a5f8cca717e22fd65418cc91a492fc63298d9e97df1a146f54be181da270c38d80ed14992ec60048bb097b70a346ab4a898c9e2a22066c02101991b9e14c8dc28abb198c37341b18d7e06c220fc6a70e9e1d042ab85a70aba1d0c0928b5f0bd6012c10c863d204a10e420f4bd584f6025c04a8fda97a738847a24265853609925e3cd1319b12f061448fa8976332b46a147eb91b21faa5cdc2b11e61186e319861a819b13c406648a58536337a2e7c5cf11490fc614283f08dcf168c373430591ca0c125c9c25518592e2e2d48ed2968b147c5a240698b4601a207bc56701ed2dce19f8f1880f701ec65043c580760f125b7c5631ee92db62fb8f8c95bf0a7456f413d8eae04f206ac53701a92d3e01b8b4e8b031abc2c041b18b9e06c25aec4d521b52d561298f9a964316847a94b1f888a19d232dc5a51ebd154e2d58c8889ff0d4c27f42338aa608ca229c7550cb510962128452960f095c5c54383884a0e0a2b7c1f90add2ba62a18de8826b23842be85850a8604d2561cd470735194623a857c87773e44265865119d21e4c34183bb0ed50146027805106bd24e603a851f19dd248e2a1812d0afd105e3428e0f0ba90e163d38385097e14fc20b46939c0a33a2199c3330d261cda347c68f1bd51fce32e8eca8fdb1c6c4ed46338cc618ca139c27314011eee51489f9143a28dc51a817113cd1dbe2668f3909a5016602c85d48ad7280c5258a33142628f451387bb13e105c63208e9082b3348c4078c5281db056407682331b5503b60ac80070fe60a0c2b582bb02e224e4076870b099a13243ad8089075a2dcc83d8cf50d0225ec0c38ed081db15ac076815902e2001c27187ed207d05c600387510e16230c0b8456b92461dba0b8c74102e21d142b586af163d0c76500831d13551dbe07680070ede1fb481d48c38e821d147a086a5163d1dbe3f9828302b203b400384e30e16133426483c711861d9c41e876f0b461bd40a781550b92171c1f5866b0c521d2c1918e17036e42c430290b1210a2aee38d89af138225ec17d8187045e0fc23b7cc65084216943b748c382b2138c003870b0e9a36aa415c5a30cc61fd642a86f48fe740ec0ac80ed000e2fc43f6c5a30dea053c55d47a387a22baa3b7c4390b891c560bb8e7689bf2e644c043299192230c4228a6b1c360eb477c415982b20ca426f43919e821b92194cc710ede056638a8329072203b40ac8b3087230ca438a839116611c5638a8c708eb3057c77547158e2a0ca40ac80ec874b166c776851282b3001c3a7870b09ea07ac3a0822116260d342d1815907491c5638a8328874b17142e383a51a551c561c88c7089ff20ac147895c87231d640f58b8315663d0435286f106990ca627f8b31000e03b427f832907221c5452489db1476271481d85a30f462aec4c8815f051a08bc0cc81871a0a1ffa38aca49144a28444ed89c50e2a1f561928133011e0a3c2c388010ffa2d0c40980a91aaa0d7400b8991044a2ba23d1c5a31585)) (q (ReplayFast.packedGroup 6 0x1d347a0810f04b315a41a587448143220c050875d18121d3443585d281431fc43dc81a305f602843d48968834725d4039829b1539028630488451b2a386c4b8838700b21c644b7408d80661bdc00d89f91396266c413808d102621a445088c911aa02843418681140622745008e3513ea148429182fb04b2068c4c08299045e3a7c4aa41a38eba068a12cc9f5121224c447589df191e2e5c727812d0a86160a0d1c909126223ac4b2829b026631841af832f1c9d02864e589f5104e02844c08bb3113a2b0450140a193ea2b04501889d13ea02844b286c50eba323a050c13313360a6c48488eb1402227471a87191d623f0c36386c50a4627ec19182291936160470c86ec811b1bdc00d8033104e266c3ec87f10ffa20c442882590dee006c4fc86811406227450086830d0a0c1c4e58981045e0a6417d89f513f2023405089df172e227c4548e41164a1e1c71a857706bd028605089810532242449883d714e62c3c6b081a2811b272c4c0822f05320bec48488eb12ca20644088815164a213471a8c410d9615d42608b85011a326a183c6f7003618244fc8681140619ec4fd85810b461afc4e58307057e1d744ef8c8f076e0f941ef8017070e3ed40a585c8860f19e44b2829b060e377454a430792ca32542e88d0a84b300cc37b801b13f2137c4e58a0311061ff44fc899b126223ac18382590ba5137e4e588271336280444e84df13ea150c29f82fb11061fc4484893111d622344b2886d13020a641178bb3110a227c2bb8b251c6921b63ae886c911b223417d829b026622146208e4e910b1b1c442835e90fb11ec290857d17ba38d226fc9cb110621f426f489d940218fc32189c690fb27d4500889d10fa04c4291857f10ce2c9471a87190c7e271e4fd85a30b0203d432c489d9106214449888eb1d6222744b3cea114d521f617d887d125b1954446c47b0a421b146018e3490fb065449888eb0b5a1e6c3e887f102d63baa413c9fd1402233460947839e821cde82b84259bce012a20acb3516222dc2199cb4b160a2fc2198ce231ad61302132c4bf077e09661de8331050a2f52103c32f193501c60998923193601c443e84a28223023c43b87b910a2220c2d88e2f175238cc2ea838f00ce0442090c0150022004c3c1403382421bdc00d803313561c5c4d68ff10b02132c095c639021d00ce0908207151600cc5088a3b1402276c47e891712a62d6c5188a4914a240745a288c506660efc1de8851110604ac779420782421bdc00d82cb04b228445128a3b1402276c47e891712a628c4524882f0ae2290c4db82650cf622344508ccf0d8e1b14116822908ea081c2a18b45118a1e6c01783bd0fc220e420a81c10c4d081e23a867b14be326c3e687df00ea2d14693876d084a21043138ac5040e2a0232cc04b0c730d2c18d426591061fc43dc884510ee0f5c5188a3b149228944a988fd148640240208bd9070e264413283ad0c2625d45bf8d7484b3048437b801b04b215c47824259824218e437b801b0cb2193c12c88c91b061c6428e872d1c6a0ba44ea84cb20ae307a12cc64f10ee211459c85b104b2273c48389290a3a209a12cca150c9e21dc5e88d9504b227844c1896709f61a463098ed484b31474428884510ee128c6938d031ac6096232cc7190ae228fa31cc6f700361c644fd85718996154e82b85812071132e2b38e19083a1ab453385171c562d5c16e86388637037418d442b8796174c66783bd07310cce46283bf10d2228446a8e37066638e43cf8d510f2500ce38b8a8b140624644ab89dd1466292c28e82fb0c9e1cb44648877108a00cc4138b3884b30bec3278df91672132c46782590f0e014212ece2b16ad04864968f4d024224b437b801b085629447fe8125883a1a6c55b4121925a3d3437b801b125a154c2b88121024a0974528831b1ff9154e4968f4d125a1bdc00d842b142229445128a3b1402276c518901d1ffa254c48b88fd0d7e0cc432c85190d22235439b86790aa600dc7d24691850a1ff44288b0f1cbe09ec87b84be8cb30a1419887e50cb221a446a857d12460ccc39b86910f3e20ec2408ddb108229d460e800317a9196642287fd10a2340c5878e5f097e0624530442b925a097638b86bf147a27745198a03144e0bec28e8957123223fc509828519de24e44e388691192248c3968da5085619643c9853f0f3e06241968e5f0ff62d4432e825c88571f942be842b1762113c22588c4938f280c513851d19de255c48c88450fe23f7c268825c925b1bdc00d88cd9fce1d347a08f1d0e9a415c3a24391872203b42ab90ae8723306407643278eaa0c747a08a8d0dca0c9a18ec75507221d1200dc01b063a293232fc133051e161c5c48e2e863b006c85340598b4634b200dc0590035089e4c9897721e6061c149808f18d5016602c90af00b21c6c5984059980e03b200dc8c1063a006c4ca89b5137226bc49288e501da14f45f589c1044e271c34083310e6e23544288883180a12fc1df8058844f2fac4e089af136a03b429e85670ad2012c0fe88cd12f6089c4dd913b125a26e2113c9b5137224944728905138a44ec544884510a2197c26084bf00ba089a466c9af137227044da88cd227624b68298bbd125a257a466c9c1136a26cc4dd8d3713622c0c27d88cd13892fae4da89b3137226bc076853d138a44ec5de895f18e2) (ReplayFast.packedGroup 6 0x349c70d83871dd62c3c0af8a5f0b92181c30489f113263acc7c240ab8a3a0bec4ab891911fe21a446489231c6a297c14286570caa24e454140018dee006c00089db0e2e277416c80a1809a415c045c6ad00cf107455b404d8b02386481c4001834a1bdc00d8033009a000403388a1011625e418389ab17663fc431f85a30b0203d4095408b8dee006c019804d0002019c450886910260234050828501560bec28e80511272248c6778009024232d41e5853f11022c145a88eb31dd6022c32e40ab876e26441ab81871c0e25d42ec8a49110e222430089591fce1d343d388031e821c3446c8279009602dc062853d0646302a050c033009a0004033808d050a23244508813026a0bec28e8e350e320144677863f024205ac0508b9911022d44055416b92fe262c303829a826b16b447e899112a6245c4f78607026a29243a684f705821c3209ac2851142204c5d9822f15e21b2409a81a30fae05aa0d1c47b045e061c17b82f90f36326c447832d0cc21894107416b88ea11ec142822f15e224e41ac832d0f3e068c64d41358a3e15ec75f82651935028628e82fb125a3ac469c8121053208bc49c8cef0d920d7c004806d0af21e4c46283bd0ed5013603388d502d600cc000808d00ce23244508869009a0f5c1db83a914a2264c17d851d1c6a0a640c38719124618fc2ec8939148a22042d18cb5160a04d429f8eb30c020282026c08d00ce23544648033009a2b0428e8e3513e21c6431f8607148a0a6e2d1813483472e141f0800e8003023403388a110d21bdc00d80011242240c47181a313320a6c18389ab08fa1474362858512462efc32a81310a7e022a14dc999075226b20d1c00111c6240c0468067119221a440980330dee006c0d183070eba26ac4ae851d0266161427f826500e2195c6d14265865a08a41ae41a38002019c46a816b958226b209ac2fb0b8e2c2c2e240018066023403388d511421bdc00d8001026a09940b583b7166a349c1e58887168620d43d381a3126a35946b188d91b2a14fc2a1808b0bb509961d483e514a104d61db813518121d345e583b7166a349c1e58881110e22245a888350f4e200c49a8d651ac62364587853f0116117c52484a305f602aa045c47d011504d609a816b94da210209acd270752255c48c83b707ae0a141e58881110e22245a888350f4e200c6b288d9161e14fc05086bf009a0bec28e8cef0157197477540a192ae246447f8a4b1c9e0eaa000c6f7003600cc046806710d2228446488d5003a0002045ce4f0d910136528901d179d0076304875d13de447471a87190c7e27a42d18be68003065409a833b00e60a6c099804d1082212c5628b410f561f646b180011c4602ac045801d0ed61e2a026c33b02660a6c03981950b5a0134429885715421eac3ec8264809b0f9459a81950b5a0cec039829b02662384572851b070e131c0b58887168602ac026801d01421e345be8cc90aea445c80c416b82660a6c03981950b5a1f64050839b0156208c3db87d316a205aa263c4df1ffd05ae14d87a917860bdc0b5433b958225da09ac5ad0676213c4298857160a2a843d581a31b2a240409a433b867621044258ac50f561fdc3ec81a305f6147449185d515b61ea446f891b153e0a146e7433b8c120cec4438b430346365428e8e1b1c6a1c641c3863f127a25ba19dc8cd1ac616b43ec8135053636540998ae51492068c4a98bfb15861ed4047881d14ea361a09ac7d9166a176c4ba892d0a3a386c6818caa80cf023401986f7003621143fe88511106019c4e7892911ce265c09a89dd0a82301446c84bf075a131c4be8287012e061c04a827906762982263c9c9011e258427d8d77070e449a09ac7d9139e265c494890711ce276c893851d070e23846818961098e25f429089d70ed61f1440e8135076e23642ec853f198104d668187d91a4e16b44088ac308f6229c2c48134898f1d741e589c884cb238457280ab0a3602820d2c6f7142a006a007c78b0f26003c0b081a481430074263839a80cf023401980a100ce220c5804067910621144d5899f0fb2147425180670eba0f2c4cc4067832a238c481888312ba04cc03383cb0f7213fc047876b1f6e02a2050c033011a02844a988fd0ffa09944c882990dda061c04a827c84cb220c3dc81a30eba382a050c0a10dee006c019808d142a211428e8d0310a2358c70d8ac9110620c449687d910220edc49a8264902316b465547d9877a174a2edc9711fce1d347a082591239099642884bf0a7e130c08988451a062cd44418a9f0bb502860508f4d01422a2c04680a1108a00cc59a87d910a21ff413247d9908a386c1c38ffb1ede137e300805881431bdc00d83070dee006c01980a11106023426f88110fb23e042ea47d9908a2b243ec4811949213dc70547d9908a147470d8d03070e14844a5898d0ddb220c3fe8187161e176472f832d14c11486300874d1e8216942e485c5029a19cc82b825501b60b9a26fc6f7003600cc05087f1108a023459a84df12d2289417d87a889bf1ee40d18883108a14746ca8e1b1a0625c448d895b070e18047f3874d00b23d044b7891d15ae041c71240a181423d340508033011a2a2c4228b3510a21ff426f826592a6294480e826489bf18244228e1b070e404c02c8f6e87cb365438b89768143023401986f700360284183c9a71fce))) (q (q (ReplayFast.packedGroup 6 0xd0c3a2853d11261d441a187430cf20b2c03882bd20462e6c20a80530a3a1c640b7405392a6014c4ba40718ea20d0c3a18679129a0ddc1be830f028632d410684fb1f65014601986f7003615c4007c03300022a2c60a800f0a3a1bdc00d82cb0e2e26b451e8a33203623fc48c8957149615ac32782bb185e25dc0398289176e23843b68cef0a7e150c423839706060c0429487a0801f00cc60a8a8b00021bdc00d82cb147626ac51888fd14a240744a9891714922d6c69b89ef00a625d415e800f00a22642029cba9109e215c5a887ab178101463098c15041a1c42019c00100a22b64000805105621bdc00d8251061609b424d817f093200cc3a88b530686377c05d80528067000437b801b00a2126c0bf82b104a20c2c1369013061609440199149007a1adc1a0833f0202012c20e851480a31bdc00d8051119a000402886f70036404c2d186330cc63734025834106550146000805102221d4460d816b13f2266c4fe89fb130202ac143905900e22224401846c82d7014444986f700362854000805102221d4437b801b06861d1429e87430cf205ac28e8719134a28fc82d807102df2edc4b7416b983626ac4c88cb513de01c44ba8287184104860c38c6c8223404c028c6f70036028437b801b000209540284071857a20da028c5a303a600cc7ca914905ca036c6ce8a910079003e143818718da175465a88c5011e025c440888711122a841df8b050b121f7446b8d271c6e1a243cf800f04561e4a000c0010dee006c02881928003000437b801b119a064a000c16b02de26dc088800113f2272c4fe81a513f50006088816f02d61bdc00d80011126394c4db821f1ca6408c4db8251040e0a0c15b812100e1081e81182070452083c174826b04da057c0318b391622128a107d0230452083c3968063119209bc43b87ee824308a420a82070e3204844ea896f128e262c17e82ff177a3604544853f0a861a1443b8ced14bd08a64ed8a4300ce2642038c893136e408c1079037093e087c038872d119e1e1c38c89d50f3a1312038ca430cf601c2107c893041e087e4e78aaf1b022612107c207094621044228ac511921cb452190591321081e4a2851d0cf6276c6c0899082230004103811116a9081e0b781d193f61c6450041118dee006c50a86f7003600040b7816b032626dc174902303a2394c44982b5040e184c58184fb022219e433d89d5148625bc3ce872d051e2ef4467853d0f0e38243a5411180e21cb446488cb10ee220c4268b390baa3c6c3634071824210544ed895312ea0a3c0998885022208a4116886900e21612103c7851f6604d20e8c2af08be251433d8f2d223a2c0c27d84150242285428e851f13b6254c4ba828f026622140888229045a204c450835b040e1b120c9d01302df1bdc00d800102de09442d581d303263f6434d804b01ba0b943328e7883271a740e88fd882df05ac37b801b0ae216ac0b586f70036000412881d30ece05bc0ae820f0326087410f8b78841f305437b801b04a20ad45fb871310f22a2c106851d0e2e15aa106cb7f146105be37b801b000205ac54581d302be05bc0b9863b0e6618fc5ab8439156e31d428980dd1bf6307c174820d041e1c5c396851d1405083e46488770e2e16cc519420d986a2942102c67716ae2ab20d8c66d180105ae2d2816a834b2604033c67b00cd068e2be8719197105ae37b801b1d6e00020b0c1351475043e01c810e826b29244f78ee31485043e01b8674815727e44fe8aa31401023677189c880cf416443f8bb280a7340438640338cd20dfa000c6f7003600040198051942202847fa4033800200761a78a1280031bdc00d8001127e28ec0508ff6801301341a5808b0095000637b801b142a1bdc00d80010012276c00e88cd0142275c33d89d4803b1c5c4ee40098dee006c01980010cf20234055872f003a002418382fb00a6014429e853f0a862acc4a589130ef2226c38c869480a70814106820b07e1014617d851d050a33bc397867900a61fc43fe88511dd62c3c6b184bf0ba209e419187190e8601443a6886712961972029c72f0cf221a4491857d0e3211c4028891112261d342ae4051995a15f4227804f9ce61a52004c6f7003619e42d6867b001226942c0804f0ace3cea027c5810e960d2c033810e80131a0c342851d0cf20bec142893919de002409588450ffa214409a8053009e01444388584826b358c5878e1b05f614741428cef00da002449c8789104204d429e874b064633e432b8f471c2238d209ac51d17562df41cd842f10f904ae17d8685102621a446480511c6a1b0c36086570caa0d642be8a830242343a00ec679003a29247f3874d15663d0478e401d922e254c4d5872f0cf20b2c33d86850d0600743fe8b0f0f49007648b89530e5e0b2c434801d12461e9200ec813135604ac4ba8285122e254c47e851b0a3e05ac00e8991045e061c5788a5f19922e140b08d06803b23244348195003a11f409a416b8a7a150c2bb874b1c9e249a09ac3b711b2160c429812d166e345c3c4412b811e3c1c6ee8330815702340198001015604ac38b89ad1496180409a88c9108a386c1c384df202504d628e8e350c7e0a6c7fd412b8066000433c8b5b14a2180483680f58b4603163318d2881571afc34286830d0206c45ad89ad11fe24644ab85a305f602ac42287f10ffa) (ReplayFast.packedGroup 6 0x27220f5c75106be07ac15d804b06cb159c5b142bb868a3e5a114c60715b907ae1af875103d6159c6d783b883d70d941d481eb06fe0d7c654875100960d1411487450e86008c29e85630cf208541ea85a5072213bc1068e6f05750e4630c8b2307210d962d583a883d714bc275855703d60d9470f43a986be1d4437a82550752012c2b383b98e820eae2338f2287531d441af83a90dea09540a7825306fe32a41a281eb0e8a1d0c114853d0ac619e410a83ab05761c2c27783910b8e172408790fd095234c21d5c0ff01050ea6452804b0ace3c3215dc2bb058e0e9633880e0857712e425b8e3f0c5508a615d8751068a08a411d874506fa03ec6484391a0d233441cf89b7072226144c4898b12fe3b8c4c14391874a0e444f343a59732173c4408b4b17a10e4651a8a1d134611f40208d890d890dfe1af87511e8220340254369876e250a1afc7510ad2399a1adc6ab1cd10d5e1e780ec82231c6408889d4869f012c1e786b319150d0615b889683a70ad40e9421f8b52095402590570d66087a19fc3491eb90cee21e824e866315bc37542b193420abe5038c5312d50a7e1dc876a84cb00e462f414981da2d7c55a85e4813b02740a48126849b1c644ed422b9db6000210fc5e50322054c805419d833a273a0e9c71107e606ea076c5e71df6178a061c46708c6178a000c22b0002155c07681eb06961d3c3a08ab51b5e074c27a870b0e1e181c3069057090a1ab42ca859d0ce214cc0708057018610220e9c0010456155c07688cd000208ac2ab80ed055e1d3c3a0867903d60d2c6d7823303a6087c82b86ad08ce11844db83a504ca093428c85310a6642f45b3829f02be05e41988877110616cc158433191422ecc168432b8692012a10fc5570e8219e41a590570d5a119c23089b7074a099412685190b7238d4464884503a2128c039821e86370d64112875903f50abe000822b0aae0aba187c51705b63a5a183c463080d0bde12a90df05be0b9c0f8912085af405c85e424589121554377824506d242f42cd42b1940e27945148db7130d09964e589d3139a272479689d0849b28445008a3b14623cb44f74247808a012410d8efb05ce0b7c0db80db05ad08ae0008247072108a615d90d683a713e46dd86190e1506ae0d285c5087200f20d2c5c903ee171202ac2bf18c5000600082870ac603b46d7805509c61f6c26683ad078e3c043a682bd00960d242c08c110cf209547f78807136e0ba404d81ab1126174c4408b2501561cb438c8944815708a4524405580020a1c2b180ed1b5e01543a6886111861c2a042c3430e89015600082870ac603b415e822b00aa02ac12881d30dea026c575876f08d6145c0a88c1105a6021413840ab80020a1c2b180ed057a08ac5ba8e2b0092093415884cb00aa069481189b70a320b2c13283071fe2139c04d8aeb075a11ac608832305ee00440558e3113f102ae59e8a4f061e24c4055430f843e3654584405585620004143856301da08ac2659023136e0af418787db041e0c1c72582b700aa145c1698fd2861f139c381809b0d0e11ac57543078ac61f6c26683ad01123f4c19182f783a2224c17b8ff1060e3cd47478cf6860f27ac4e489e9050a3df217bca25149227bc0b88a42834b158c0d2820f004a026c575876f08d6145c3a08c1105b61c1c37a8157037508ae00082870ac603b415e8b750562012c1a48581182226dc33c821b0f76393429d843704560eb42e9888311422ac43b087190532280215eca9906960c6c2dd42b180020a1c2b182af9fde03b2152c8f71222251c3d0429b93563b7c4ba42999462292474889ee8513147424581330d690a1e1238daa833b27244b0897d13a206744cb4265940228c44f78395033d091e63e90128457420c28b4227907e120210fc96312de362c4b5416b899213341e3816a841f13242668e4b00a10836207840d0876093a103c7cf1381074e15b8d348357184c0d2c2bf1a69064e50d8a2113c62b2c50f416f8e32287a0b5cd7d0d79059650f879d1972160a040c0811469044650f8a3f13d225bc152898a810328dc4c48641176501c6142828d12f1014e142827a80a335f428b40438992392c2874033842a06ea00ec1f90641003e309870a80031bdc00d8001001e00741a18a11009a3fd200ec01d001f000437b801b0086094424d830b001e0d0c0a682de801f3054021800105621bdc00d8251061609b4007849b00660534172808510860144038891f01010146518891f13dd010e00786f70036233449f8c150dee006c50a800f0066000437b801b0596014428e805300e204442a089ad132605941438043161a210c4bb41118a3a1f94029808110861c5c11340818e2e27c2029c75b0c1e2ca2028c75b135628c447e901d00a6210c4f7885b072a213c0cf8cb51696091c3078679185616c2007c0010dee006c007849b06160ac40288751068638745b9837703563ec2028c93f006600040078c1515160ac437b801b04a20c2c13680630936057c028851d0946211c54b807116723dba038c71714650146000800f0066305415886f700360944185826d093628c4528901d16b620bc0288c2f029a264416f818706462eea028c08512ea29945d4832310a20202007c03300021bdc00d8051001e1d441a1874510be1d0c2b386b9042a303c0388ab08157363c4c040718ea2)) (q (ReplayFast.packedGroup 6 0x143c29a824f02c3140470c409183d60e7c007874f220a00940378007001e1d340f581a902c202443a582290b76168c37a831b0a2e448c3148c50845301bc0f5800f000e00940d4816101221d2c81d8e1921fd02462808091023e448c0bd86f10b4619ac2e340918a020d345af809104261c1c0db817b22463e2c8374161963a003c3a7874d045201bc00381eb18d2058485882b50582168c38886f5061e1abc356804b0636144489184a903490c6e2d180d91b3a2152187c74d03d61d2c1918aba856b08a40b08c69152619ec18782ef06a106a6007874f0e9a08a4012806f03d6081c18d81a90e9619e438d89b5137a2cac4d840338e960ad40198c730b7500ce3a580070756012c77d80328353081c0038323001a06a408f85110a320b7411ac8cf0f0e079c17d8c61173d06a619180910506066638d89b512be08844ca400d800e0ad4048811f001a448a048c501069a2d7c781406f801e1d343a781eb0ac6159c2b4873d0e7201bc04880ef09e626ac51d8a49144a28440258605057e01543488711146227bc23e83b71632290c4558c4f0a6e3e2c08d819903523a1a0ccc1c5046a088a048c0ef09e6360c048869116ee181c149409189e640ec04885a3006212d403e8d9d21a10246279853d11561c6c4da89bd138226c41db809081df13cc741807f056e03bc27982b714b60384388409196ca1464627406f83d604840f5800f0e9e1d3429e85630e7240ec03785a3006234bc04889c5149228944ba8a1113de04cc2c3847d10ca160a048c00f0e9e4414007874f0e9a158c11481eb0a7a1ce481d806f0b4600c4697809080df01bc090c7ed135d01be03789c512ea0664508406f8452081c6c1833b09de1c6c4728905124a26d44de895f13760a3c0998121132a0bec43e806f05ba146425a8ba900c62eb2037c8c9119e0b1c1c4887710a21e1c0378065167e16c45be8a7c8243023c2778b03024225ea103c2291e3e193c50d896b040e281a19dcd8301231c6c4da89bd136202444af431b84520c6c0b0408d93ae2754321808c852713bc69783a10a6a0f54127840684cf13bc581422992e2288450689c1040f03f47664111936e02ac08889d313ae25844ea89cd12fa023c1498ba5030e37b2055c9b7015628ea088c0bd152604440b0c96d131228244de80fd1dc1044633d8d810e3625ea05ec97114422704103880f1d99003e0078c7d0179024609983b708fa32545f98582801f08a4133800f022202f40f58091067605843a28741000e0c8c357870b0e1a0d342758283023e145c288912302b218a4318862f0a3214dc25481ab073e0c641af822503f6057c1c483a9a14a41c432782dc8713232446787f10f0e3a2c0f3435f86be205442690a520e21534882864f172d0d7e66a81e682c302f42b38569220e07ac11482670ad2003c01280bd069a058410985a307121bd20b0c229001e05820acc9c513b628944ba89ab02b228420b0c0bd0e7e07ac2b4834d045214045af8219042600940b042c79192233c3f887871d2a079a0b0c5ab21a21bd401881611f56053c72884b0845302f463e822909d6155c1ed4229817a07ac19d835f000e15a41148567220d08a60f5833b06be001c08890b10c0a024405e873f058e08a485c435f8e161c3427982c0858f0d7c279870b0c320b1c03484b086bf42c430282c10e1a186416380690972018c1af839f8e3626ba19dcc7301790246661856301221d02088c0bd1e823e7434c8b830ad2155c088860f00b608f402542218266023c1d24111919a02f45c185570ad23e7430d86990e860ea47a081eb02220864109858d0cce3e2c0b084b10972018c279833b04420d7e1af831b8e360c3e4da897b13620da44af42dd8e3638d44ca41619a9e16f431e40bd83d602f402380490ace3d043a2874106462ad423390050a1e145c28c8f8b0a5e0e7c18782db05a60b744db86710dea0f94206816104cf13cc6dd41619a32099c277808d063628940b08a1086370dfc17d84ff1c6a232446787f10f0e0c6a206c2b515f10f96338814102a207ea1f0c3e11fe902364eb808d13a90f861f2816f165625c41f08a3e87cb27ac6c0897e87c33b8c1dcc36913190e7e05e856703d63d0458940bd817a0e7c35c8f1d0e810ea64308cc2873f02f439b839e874b09ec4078fc2873f02f40f58111084a0d3439f86f082232acc3a18569069902f608880bd17ca40ea1c8ca1b12d626ec32f8a0686bf25b450e8a090cbe26f219dc9d312c227344e4836912f908862198a3a822314bc5738557187d02f605e8743069240ea05ec2210e8a158c08884f304ce01f438780bd10f21c2c6dd833b0dea095481d433b87aa1694338861901c24404204803b049d099e38584b706be0e92088c1110dea0cec27782290e161c3c33880e1117a099c25b433b8222088437a874504aa0cea1c4c6091f55091e72d82e2822308843a2856303d6044400782210436169433881eb0e8a158c3798111004a125c19d858f05be0b9c28682471746327c73c4247842a08841238e5b01c212e219dc53d0ac641aa088c3d500461694338811109de08340708409067612c2088c53d20d21694088839e801f13bc007437f8b9e268a1afc70b058e12da046c9d3139e02344e6435186a2190c1af896d131228744e9822f026622121afc351159a14ac4508bf90712) (q (ReplayFast.packedGroup 6 0x1b7c3b440f9840e169c2b38569151a043c07c82c78d4e169c1e78e3b16be085c71486db0c6d043e2b38569040e169c546800d079e187c07640c38b42030c63285c5021e06aa160c04711450afe50882b58b0e276a149c5bf01c1099e3598f5d046b1d04119c3450ed108a6201874a826322dc2c4854d190a443447e8917144a28444ed857f0afa248c098847708e5083638d89af137625ec3738994840f3b6c81d41eb8c82202a0e9c6f9115a29d44578b4b03a605be0b78ff083a723f44a98917144a28444f78a3113b626ac4c88e5f18b616d456f8b0f03060e4c3d041c38f621c6451889ab18b638f20d4c30d046e0dd20cccf8b0a6a14240e190670ed105be38c86e282cb16a4061415981ba1af209cc00d178a1ac43b48259043d04465208a2f0c922932068ca31209e3b92057c2fb159d02ae7c585350a12070c11c849306620b8a00bca41143e2f244f4400d802e00342fd80af0153169c3538a8702aa1792040cd83046a0ea2038ca25142226444e280ab12e9005e00681eb022208cc2b184d9157e3e8c1e68f010e9a020409a85a70d4e2a1c612825306462ffc5af814921a202a404d8f610bde1c143c7863f004e034428c8063027229244ed8071002d04e61cf807100aa3cca09ac83d08421af401c8f5a822300340f580af18fa04443538091079e2e2a088c00d01fb159c2b4834e81f3159c2b4835681df063c2f440bd84a21ef418881e905c902be040903a815703f46aa40918d621b42040cedb001901be34f8ab280cf0d2c06e809c80ab0bec048401793b6264451889c51aba26aa007c3d504190036007874d0e9e07ac006801713b6289463e80670ac613647d183ad00aa05ac3488fef015501565248a3b148619ec4f7820f08fa2f6444188a10d8a381c4db80551321019e007800d002e31f43a6874f03d6019c277806f09de28445248a3b148619ec4ed895311fa26dc51880ab04ce1a444d584ff117a25d41c3900915fa21cc43d83bd077e2b1453a8b430baa2c3c54e8065153d019e007874f002e28943a68a3b142204d403389b6802f0034007874d03d6005c25d856309b23e8c15e83ad18fa02bc0b58f4f1fde03bc348804b136e408c1a481cd04aa304416f867905d20994210850f0a321cb446488cb110621342e98081129102be00680170ac6003c3a68c7d09b207ac107804301de14647f790891bfe018c4db82d91fe20bec71a82851a7501be30385a51ecd005e0068fef002d019e7f7800c802f00340f5801718fa0b6200bc017001a003c3a6874f18fa13bc16589b700ce03bc34890231fee01bc38c8911128e262c6c789a480df01c451689a71f762632033c67109de019c45e80e10e220a0c4db88bd070e3c142d8887b152e2d0c465871912de282c3ce89a51c5e38d403185190969019e4db82670c063fdc634806f1456019c4c3406f89de0b440c38d81155e19ec47b891112de282c047827d0ff61ff45a58a890a3235ca00bc00d001e1d343a781eb002e31f40464017801a003c3a6874f03d6005c63e806e8153051407c8f8880df3fdc077837f0c060a1455882fb0ce226dc279806f057e1c4407084b1096e146403180919a7638d2037c9b717be408c57f897f1dc6262a00bc00d18fa005a019cb9517a5005e7fb800f0e9a26dc3a7801709fe0dfc3018ab11f661c644b78a0b02660edc7718b2b011e00cc33c8ddd0749005e007874f0e9a005c006860302de3ecc3a689b71fea3b8c4b7840d0e9a1d3c1db8ee3165619e4019853d22461d2c1698b54806705945f98c94803316045464017801a31f4007874d002e31a43a789b7006625b44c48a1d1412279c099822f0032023c5cb8aed015100ce4db8017006619ec1f0403392de282c4f483691315005e51b8971141a0ee44f5400d801e1d340f5806f000e003427980ef0e220afc8588605002e2afc25280af1bfe0e845bb4017801a01bc00384f30e220afc007874f03d61d3407790b10c0a2ddc09c801713a6275c4e789cd12fa27241db847d011a20141c383df1f0620b200bc00d00de001c2798711057e003c3a681eb01de1d3c858860516ee04e46c182fb002e26d44de89c1136225ec1db822f030e0fc4191874b0cf22b8a00bc00d00de001c2798711057e003c0f5874d01de311a006c06f000e003c3a6874f03d6003426c8abf1f46129438880891afa20f41d6816b0506144428c8033002e271451d8a4913b628944ba8325026609ec3ff87fd1542204c2eb8d5510b20d740c08991135608940e940338b463d9a00bc39f1b0613643888283157e022400b826707522324163887700c612dc1c3902a802f1c4414182c104a61bd4317874b064602f438d88e5120a26f44dd897b04f61ff4544400d80de001c007874d0e9e07ac04889c5147629244ed8a2512ea28441928133051e161c047815910021ff43ea8b43102628c40548bdb002e26440068032812307ac1cf80910272003c3a781111b0504e6277806f000e003c3a6874f03d634bc1d082931ece14d425b80470a02168c1b181390e950446007874f0e9a01bc003809109de1c4414182070222099c0d4803b03320c8c3a582291c320f54127820d080e005c1c38325136a257c4dd808f026616c42c580a8845316ec79190d3117906a68918f8b07f10446277806f000e003c3a6874f03d6008c08888ef1e2a) (ReplayFast.packedGroup 6 0x294006876900fa1d1c33c8a5300ba1bf2012c00d008614d47c580a50066007c03f8e7904a2009437e9055050639b2012c8b5154202ec7fb8719141627a439a83b705aa009457940bb947628444f789db076e0a445c78af3132200960c0824321ba05e40db82b3004901fe052800d003e1afc39780790b4a069203cca530dfa22d459b805d00f23fdc0c282d914a61bf445a8aa1222622b45a08a750e32282c4d28b0f15b6310c0274079947623f44a98a1113de290c53f8a3080bb22d455085f9221100ce00680431f16075429a80a5093a1da404680bb06460d241a5805304a239e4019856114ae1ef4031807f0e0222d445b8aa11686431438c8a9a806726dc37c88af116a22b41488b4b109a2cdc5508a751682061486280e90e3209ec51a8911141627a451f8a2b012e2b6c0194053811a294c09886fd002622bc45a88ad11722d445508a750f0e2ac4862902f1a263fdc17d8fc300a6012c0c4825f18c20394096805d089201e205dc07d0e89010e03e80a50a1e14447258043017502fe3aa85110aca1d9425c84b101b2346406081a2817740ec052800d02b6007c05d807d0a22143c06d80dd035602fc3aa834303a70f8c3a341ab9a9e10d433981a98b4a05d42e340bf80fa143c28880db014a00340ad801f017e16940d540bf801a056c79e807d0a1e02ec28880dd01b6029400f83e303520c8c16d804b0892106401e81d503a6090c0b684b909621bd468c8157017e06da0d4c07d0e95056e052807d0a1e392c288804300fa143c28880bb02b640ec1a180db01ba095402584190a71056e05d807d0a1e00343b481a902b643f47de834c82b702940d4800d1e7a056a0d4c00d017601f4287851101ba012c2338bc482631bf445a88ad154229d472f902e8177029403e850f1c961444021807d0a1e012463280450eca01f4287804918ca003479e8131068a114c28880a501b607340d485a5097212c40d58d190c3a030405d823b06ea2aac32d8fe4835301f409884530a1e0124632800d1e7a029437c88b5154240bc8628b37030a21344578b51164a26dc28880db068a0d4c0fe8045097212c40318d19018202ec0d4803d08460b44174872d142a1c646b882630a4623dc4f48a3f14560a840b38771172d010e02184d309b635f2098c13100fa143c0248c65008a1d94132c6a5027f0d243a54131809201f4052800d0ed21e443a040ab825a393a03ec00d1fc604fc052800d003e155c2b3856900fa0994025407d827e0294006801f0aae01f47c581d50a32158c29e8a8d03fa02ac09886f88157155c2b386a5069202aa03ed03b001a01f47f142658d4a1d5411f805a80fb04fc2b4856700fa1d541fe407d80fa3fbc09f80a5001a007c2b1853d04ca094437a8a8d074e16f4352843b0dd608f488a42658ad2159c13283a680fb3fbc2ab8563001a3cf409f80a5003e15a42b3853d097212c4281807d018202fc1608265007a0994249887502de06f612181bd03ee1baa132c26505a10b8e38c82d5946a282c4f48db713150b4612a804b039a415c16f42c1947623f44a98a1113de290c4ed89ab0df20edc5fe829d115a29ac5798b410d1a3512046c08d13b50a562848f8b0ace415c80b413f827e40ea149c2b30885056e529829502b61bf20d1c37922660df207cca41148e293432180f8827f3fbc09f800d014a158c7f9415b916a2a8438d90c4827f003405285630aae14f409f851905261be450a88b5116e2a842c481a3218904fe00680a50ac6155c09f815a840f3b0c37c415b814a0b5454686f3001a081c2ab8c830ac63cf425c84b100c6140c03e89b70ce203e437c88af116a2d4455090c5205e0a2c13080af1ae2057c04682e90802056c17042939482291c517864101f1081e2b39056827f0e1c4db80f90df222bc45a8b4b15423fe42d88a29145a27946338a2a81f327b45078a411446291c7718a3881ef22b433d8a6a814b03dc09f80a50bda20aa052c0a501ee04fc2b180f90d4e422475d82068453312466e421f944a27144ed8d231355081e2018c24827f029407b80f90ac604fc103852f021d081e61285a714d21444201811f0526052209fc0f7014a158c61280f921120b44297909b1636135409184b281f31a9c2d38563067e04fc54c804a81ef03dc7f7903a81ef02942b180f70d3e0b0405280f901ee1a7c10386870eaa087c2b18090843f14dc2b180df0d79081e07b80f9014a1a7c60885630a1e353c20140f981ee029434f8563067e2a6402583cd126d03de81d80a501f203dc2b182070d6216a410f8f8b04520d2c06e901684531ac455c80ec843f144406e821e840f158c09ac00d178903e62b1909b16362d7408e83cd157204d482b8c1081ef40ec00680f7014a158c13389b70a6a2f1433c86b11fc6012c12c834b01ba1be43b48517115e22d48338413111621340df86270ec103de05285630a1e14446a780f701f2177c89c878e81f3158c11440f78ac61444006833f01ba012c3588bc4814b081c052852f0aae2c6c5348c25023e0f3c5af8e3a814b081c35385a701ee03f4171853700d2043c05280f885c7081c76d80fd184a1a9c2d38a69080603e61e782930bc503de10386a70b4e3b6c07c8c250e82422416880f7079e38ec2f18b5f0db6047c31b81c922450b466128403021f1a9c3a08c250b4e00347c5802b04ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6402180c90e950366287851108360364624909c819300940288699014a003400f80f50192010c08f8cfd2245032602880c9004a010c34c8ebb022742243b2410d823e1d2a064c02500861a6404590570e9503060bf8cd2817b31f40124051817a014205fcc110e820d1c3b440bd98e6009203ec08f052e35ec6c940698b460692028c05100860094052807d000e01a445984db017a19e4356804b11821be445788b516a2213455080bf1552009433c80a50086001c38d89b9138211f4362863f01823c7a05fc107135623f44a98917144a27bc52489c512ea11f415182f30d8a18fc05f8a310183168c3fa40bf88fa445c6998b33199e174c1008793076a1e7a05ec06900fa02f4028802518220d1c0258a69212e2cb2034c07d00d219e405f86f9116a030455486f9116a2a8438d867921c9030655090cc817f029403e88c080d301f405f80bd014a010c02880251182012c1a380c915521c6c37c88b5166e061442688af164a0d4c4dc88e5136a27044ca83b708fa0a2c1ef8387018214647c5806903aa435452e8f1f13760c0c0ca8b970a520e4c3b840c991821be402588b5166e06144568b41154226ac47e8a2513de28445248849076e0e1c14580c10a3201a45e48a310a7e0e2c2eb8aa50efd030628785111ae212e4258841b0aca036417486b70106030484e81f306e902fe01280a514d214d41e9849518a902f60218025014a00343b480bd0d5a02fc064874502460f4456840c980fa1534052807d017a230433c80c90e361be445a8aa121c90326052807d017a230437c88b5154219e41e58a10817f014401290b7017b00343b480430e8101f6028802500fa1ab432c407d808604d2028c051004a1abc006868704663042028c0250b02153402180250d5e01f41a280a500a21be445a8b371542160405e9071004a1abc1a28581017e3e2c11b81c504461c6c0c08b6b136902fe0128581008a010c3b28387220a11f41ef83b714ed02f60228a1110920edc1c387651f1608dc0e28ed9044501f60068043004a1abc8224051814a01f40124043801a0144021802480fb1604460405180fa009429e8563017a014400c8aa880fb158c29e8025017a014400c807c817b029451d80250032421205dc6f9115e2d2c03fc5b1211501f67428a7680a327bc7428a1080872a34014c581210d009603e80a5004a14bc2878e4b16ba00347f1802500861d5c03e852f0a1e2c6c052800d00a2007c03f802921a615943088765091e1b6406c8347007a0dec18a80be80531d5c297850f00521d1c1228c6480ff114c3ab834301ba074a028c025008602946e885c0808700347f1807d004a02940288043085201fc7d980a500fa00940288043085202ec51a8a0b12de1be44568b410f0102ee052807d004a014402184290e3201fe4ed90c5102e25d2028c52f0a1e01442478489084101463a98b1b0a5e31fc2cd84ed1fa9010e0128a53008602940288a3511ee251c50589e9147e26944ea8b8705f622bc45a88ad159e2d445508a751682018c5878d6709da25bc1e5808f1af21a0c1d781dc80a31c64021c07d004a029451d89ef142241943a986f9116a2a845d383ca804b00340128fe280670d348704025a07600cc01280431f1601f40528051068601742e183c5057a23c2028c0250066094402185351cf23e2c03e80a5001a3fbc1d38fcb041e12ac3de826d02f20b22019c02500863e2c0ea851900fa029401980511166136c6428a3b11fa254c48b8a2513de290c4d589c512ea236c15188af116a22dc5a8884d15421624179807f063a292203fc47d0cf62f2423c8d3317b22a042c28a8304020ed40868a5e80a300cc012807d06860174608867900a219e47f7807880a328944f78a43149211f40f58fef146100ce81d8043004a3e2c28c807d014a00cc03f8fef14a61bf44568a75116a2a8459b88af164a0294006801f00fa3fdc38c89e9145626944ea816f1c6a3b2c121863f0b5e02ec0af8050817719e460886eb064611c472f85d107bd01462e985d5075a0604028407f80fa010c7c580a5004a00cc00685191476289452189db13560a7437f88af116a22b45a88b2f154229d403f80bb02be28c4775817b0ada26441aa8db88177276c4d5829d13de029451d86ff116e16244568a75116a2a844578b511696245c4a988fd09760754397807f02be3bac2da8ba105f20e4c541879310ba188c2e983b517d2361c089855080ff02944d589db001a007c03f83230ada397c0e582430302022475c911a80ff029451d800d18221d1433c86d70ba617545cc83ad03022644028c4d30992446c05b81b4806700343b48bc5057a1d147848ab51e1e119c26984db00a1009681d80430a6a3e2c03e80a5004a0d0c186805d0066094416f81e91dae1be445a8aa105c64192019c0a500fa010c7c5802500ba0d0c28c803280f326dc37c88b5109a1c643b0405d8686014e3aa874480670d4c01985a502ea2e4a019c9b70df222bc45a88ad116e2c945508b410b1243148178ff70e5a444c50a87190606282c4f48a3f19721dfc56d83b716d214a42c28097121d009602185351f1614dc0068025095212bc01982511cf20f1405e87bd04da0d2c7eb8179028a009c064403380863e2c01980a5001a007c35f807d0e5e01e431a81a88067029424e803306460d241a580528067) (ReplayFast.packedGroup 6 0x2b606080f10076043c29a80a1035e093c05641af808e107479141ada10e06ae37c817f916a2a842e988c08143028401d414f80760034085c6af046a1d2a056c007004a13c425b8407082202b426683d481e3030401d8025001a29a4287851108363c540858f510e3e350425c803d00c6037c6d98403184a16ac12981730392001c1ea900f02ba3b5c2058181034e39d4458867901e204ce0fa88c081bf01142c080de82170434060c0c1007600c654686af0b5600c2060c1330ac600ec012817f02163d4438f84b90d2e106c78a8469007a03042b48567007600940068131009607142d58253221d00e601c80370cee4342085ca8d00761abc09984b900c6009425884f1001a15a42b385630a7a06ac2d186f51c92396c0e790d102aa053c31f85c90c16421c07181fd0df201ec45788b5115a22dc5a8884d14ea2d0c4148057068a088c112810b15ea2652085cd7104c206a40f086cb0916042c00a8013187a242a085c1ad0e3644144da8c9b1c5e042c54a41ad944a27145088c9b06722a520d5c03b0d5e00942b48567096213c425c8d19035639220bfc17f1519015e52980570dba3a6c54e41ab806e0814868417f80761a9c2d38025001a12c4543817f02f2055446341338ace154c01d40b9817203c651189c313b2283c32f897281731be445b8b43115a2d0452986dd00ae1c8c8744057933e25744ce8133132d00ee012803b0a5e155c2748b1b1ab6143c33881ab18ca0384023848508c616542cb840f0eae03c402b80b91acd06ae01d819b9be200920adc39113a100ee01d903a8283118c35e410d80ca0092052c5bb0219019601a8d4c80773fbc03280a5004a00ec1ce81411f1612bc2ee4141804a0e74006819b0a1d00ee0328251004a1dd4338803b1f1614d409c82510622056c0e3817300960b7c0fd8e7b0f7a0d0c0a081ad095606bc77b415b869218b201dc00d014a0194287815b0076066e3f18bc482b7144406e850f0972003435b841920ae0b44185848280cb3fbc00680651fc504e61a580dd1b2101964db8065070e081c09aca43149228c483089aa80cb056c09c81ab136e3e2c0ea8519004a0f5c24e8065117a0b2c26b86f9037e22bc45a88ad1cb22c945508a7516820a2c7fb8e3522261c644a38a3f0f96326408a833c80cb26dc5218a4911fa254c48b8a25146226ac4ba8a3b0cf60a2c46d8b3315de398445a88ad116e062423a847b15422d045a1911107020e6440e8825026a1e7c1e08065033504e60d589b71f16075428c80a5001a2f1433c8139037f1be445788b5115a22dc592884d14ea2d0c3968ff11c6a0c0c1458a150e3241fc4a38a3f14561b1c6678dc50f2904e6052800d03562f143588679067e26dc29a80251486309c02586f90bfe0d2c06e88af0272145c4459067082606fc313415b814a074c0f4800d004a02942788201178a11ac230815a8403003405286b9178907a605281d3004a06ac28c85370a6a13c4024824f136e19c437c88af116a2c9455081e91fe238d438c8a3f1456275422b815f080107a64db8c2714761b4c88841d3801a2f14358815903a5077671e89aa83a70cfc02541ab814a144406d850f004a003472490d3178904ce099828f1c5d02960068fe320760a5405241a5869240b2052d03b034a15a42b380a506160b42052c0a50ac6009468484f1074212e403180c8825f1bf40978fa120aa22dc5a18afa835329244d382f5138106960528025074212e468484f11a3214542b38025014e10820bfc5f104ea052c590412f916e2d0c54d40a5801a0294520800d1fc102962b4856700960094052873f0ad2159c0bf812f073a33340d481a50a2906a612986f502a2044c721412f82fe029439f812f034b40ec0d1c2510b1d04be0bf8563004a029439c871f0eea085439f84b900c640ec09780c882ff029439f817f205a40ea0ccc5d3147505fe01285690ace05fc1c3839d20760b447ca8199115e3a220ccc9b7169616c4782900882ff05fc81d419588a20e0a0bfc0a50436009439f84b1097213c468c8246814b15a42b3804b014a05fc81d41858b5216da0bfc00d069206643a1417b885a109c2be41798bfe063c2d485e482b7101c20480210c2d04f633e82ae826b245c3b540a5814a40ea098c6170046102a053c039073a3922052ca8d0ad2159c05280a7022739e416840a78ac600947a88251136e19c41a4856900720e740a184b900c6403437c88b5116e21345a180c914ca0c2c28682df088e0844238837505060ab40898a3f141628ac4b78a431316115c365808f014d044e38c80f5949228ec518867b03d5032637c88b716863e8459340a5819203d42b38569014903d6012839d007600e488040c9801a02f61a487690e8502967ca82d080a319ec54086c703b63d22021c3450d5e1d1a012c00d004a02f484340258086009402880a50d321512052c0c9004a010c02880a501ea001c08984050cd606a2089c02500a214bc53490ff00a2010c297850f01ea2c6c1b18d6709da03246d080a5004a29a420d824b0226230437c88ad16821c6c4d889b50f02257a089c9c5142225d437c90d1115a367453a813d056903d60218051004a14bc5348b1b0b0236ca064c02518e6010c02880250a5e29a4287841b04962c6c06481170b2e13b48448d4c8193010c028852f017a044a028c02500a2)) (q (ReplayFast.packedGroup 6 0x22dc5a88b4300ae018c082850d0c7a43c410b863f0072167a00ec01d0032158c29e800d0972018c05c401d806a009200cc00f07ce004e010801d00263e2c29a8019095e177481d4019801a008c012801d0eea006406680ad2159008e012801d0eea004c29a8f8b00320034007808304a204e406681130d46094473c8113090e008c3de80a103de1baa011c0630956008c20840138032143c01d8c65008e0124019800d003a00947a880190a1e00ec6328f4f073a094421a8e7902e609c41358063002500ee00c8511001e00ec35286a31b6640ea01dd03b0032007412884b900c600946a0871f1ea2143c006800f010600ec243841908c6102c01e8e790047008c86e80138506004a01dc51101ba0cac3a5401d803a0086193800e803b40ec00e8019001e008486986a50d461102010c025003a0e841c3800d0032008429b84af0196017401d80cd0e960c8c0328fe280bb009402e834900963d3c04f405d9822027a010c0190596009400e83a1070e003400780830a1e1444632846302ca037406d84871e9e3f5c0108d1900ba0c8c0328a231352293450789d912e62c1c110406594a6415445788ad169629d4158909518f61f2a02ec435038e0954007802505be07e40f8807c804313c401d840f00c600840cf8fe314a61bec4578b4b16a2116c06840558282145a00ed03b0032003c02a805d00390156006800f004a020c31a80650b9a05d47c5401d819200640078055017614dc066801d0d46019c025401d801a009400780190176015406480cb058a3e2c29b80830096121c06f801d1179037e011840b079209540e380df215626a45178a4d022221bc57f898e81bf070c174816f05be0c8c2b6401d890e090c0de86eb07e600740f6846f0a1604ea02ac019001a0094007808309e2015406e834b0196145c3a281410daa101a02ac019001e00940068083019213c406f85370a320152065c34b0e95015627881450096121c208840700420eb41e480551e9e0b0c031809f0195015602a8a530dfa22bc5a880d102de26ac51d8c5b158e264206fc50f0a2203740258487060d0326064903a819b009426b816a80770514278803a815b41544568a750916321405640c9801e006413240559352293408889d9160e015205dc0190219029e01081b6810717dc00f407f9352270c51789d90d42263a034d087041a309a00cc02500d20e7400c85690ace044c81d40698ad2159c025801900d240ec1a481a280d3006438f8569004a1dd40a1800f097201a43aa823f068a0df4134837a80d3006425c80250eea158c006806301923f8a00cc5690ace012c00c8f8b0a1240ec1a490168033003c35280190eaa399200cc01900d240ec7e88d19001e1a9401285690ace0b4406d801d064208e403ecc97096901a600c8fd1004a33342788c4f004a13c400786a50ad2159c2b1800d06920b4406d81cd003a0c8408d82f701c208e40c586eb05860fec74340198ad2159c0258019207500ee06682c3019500660d28018807306d40a682228033159c0128e49014e12e40798b9c802704bc7f1400f807631cc01d800f0aae2c6c0128d5b0a5e29a400984e900320e1c02581170b2e0fec0078557007614bc31c802509d22c6c08b85990eae0c642cb8471001a356c843811d080a143c20d8e8d00c6346452980cf0df60b0c45788b516962d44426807f0cf218a456982250d9206a487740198336003a009c0450d5e00e406f400f801a009403480190176004c1ce803b0106003c33c807d0c72053c2d58253039205cc0ae900f03023b5c76e8133210d01f603480130032020c01d807d0095003e03480130032020c01d8025073a01f405d800d009618e40a780bf000e16ac1298037039205cc547826b04e2057480784ad034e003a041c03b004a0e7403e83a1008a160435790d104a619dc0fc81f71c8609c42578510802700ec00c801300fb022c0d74013801a0094034801901760e7401d810f0c72001c2d5814f006e421c03e80830026135c26480bf0dea0eb41f5867902aa05b40bf8ca280fb00ec0128069021e18e400c80bb001a13c4788813c80270e740a781d5000e041c1d083870df222bc45a88ad16962c945a8884d154229d45a088c100fe19e42ea81810026074c03e8b770a3205b41ff84b482db05b40db81b904820b120a7cb17224504f600383a1070e13c40078021210e328c4578b4b211616d483b871b18b501fe66e863f00fd043e00680190076042c02540f1827a268205dc025073a0e8401d810f184a169c3538a6920c605246b490f88033003401d8069070e00941d080190ad2159c54686af21a218fc05d9086818315a42b386a721f22a341f48184815b0afc4e240a18ade3e1a034c06918e600ea034c03b018203c40878f8b0142001c03480f10076030405688bd004a135c05081af001a043c0a78f8b03aa14640258107037e19e40d68015210e1be445788b5115a2c945a8884d14ea2d04460807d83a6441483890d50e3634e44728995136a257c4dd807d0606391a0e9ca4911fa254c5128a31138a28444ba89ab00fa333c15184e4837f003407880c1029e028401d81af0096043c29a824f000e3e2c01283d5026233740b681f303a6060484386f9115a29d40df41d3836a0b141a3874a837f06fc38d89b512be082459d41bf942225d44d582a31675) (q (ReplayFast.packedGroup 6 0x251c50f89d5004628d2009c0250b5a001400c8257001a07f429e801313fa252c4898a2113ae28dc37c8023916a22b445b8aa11682162456d84c1097e236472e83bd0df222dc2c488ad16822ea404b809514be1ebc40f807706e605ec1cd40138ac60014017853d0df222b45a088b70b1244344578b05166a22d4550884d004a00640fe80130df222b45a084bf098222bc5828b35116a2a8400583d70df222dc2c488ad168222d44268257143a274c88c8e5d004611d433f8cbb0d922624112817d0c160acc77e40238df222b45a084c1012a025c5d48d63097e297c3c487af15aa01dc1e18b7d06e5004e6b184bf09823f140098097001639744f38cbf0766008c32388f4805f0014006853d13f219ec3a483bf077a1be449888eb116a22b45508b41117500962b18005001a14f437c88af116a22dc5a5884d154216248868025141223b44f98a051416283439889cd140e3fe40b88e5d17b207ac6678641071e11d436383c1045a3f02012c00d0a7a001437c88b70b1244344568b41115e2c1400c825703fa009459a84bf098200bc02e8a34805f00bc018c719149100be002800d0df222b45a0853d0032095c01284c1097e22bc5828b35116e162488688b5154200bc514800b95b6002a017c005001a1be44568b410a7a006412b8025098222bc5828b35116e162488688b515422d2c5c0838f000a1c6451d8adb0fd5009637c88b5154221344578b4b13ea27ec4e589fd13f227dc3208ea7170219ec2158bb30d8e208c116881a80170ef43f54005800a00cc8564005806600144df871b1485001601980250066158c01c8033000a1c844d74005803200cc00286f9115a2d0429e86b3097e0eb445b8589221a15a42b3800b0b4217ac5af87691f2d008e23e83b3172e02ac2c1400b8df222b45a084c1097e0eb46b188af160a2cd445b8589116a21345a586b30046397439081fd13761d7c3208acb1702192c4d8838f006225ec005895502c6024c64d40238e4226e2002c00d0a7a158c37c88b70b1244344fa89f3139626cc00289f7003b1684495400591d61be445b8589115a2d0445a884d115e2d2c3208b810e3605ec5be801d0732208c5da890911d60254002401d979219145cb852d045a343200cc00d0ac6006401180351482288c4d489d900360b2c5238a390cf600344ff853d0ac6283c5a2894f122a23ec1eb81fd118a00bc582801d0b5a0194260885310ae213440183bd077e0a146c38b0f103a29845618ce480cb19ec462894f11f607f402ec09721e900be33d88c5077a0efc4a788fb150900765238a2f0c8228e433d894f11f62d2c4458db50c9600bc3cd88390fc2070400e40358ac6008c29e8035141a275c4d38a37170e22b453a8b41097e13042b18a0d11f2252c0fe8057961e43d2020c3bf077a3daa01ac563004614f437c88b5115a22dc5508b410b12443401a88e31cb2268c4b3899c80770efc6f74035801a14f42b186f9116e162445a884d115e2c145a4802303fa00d44fd8a1f1416275451a8d27053a287c48888f7128a290c2be892302563ac464d40358ac60cd4011803b0df222bc58288ad168214f426084bf166a22dc2c4910d116a2a8401a88628077003429e86f9116e162488688ad168222d4550856311d627cc4fc84bf098200d61b78a80804700cc85680330d660064006856300460644590402380464492012c7211381008e29e86f9116e162488686b3004a008c01a89a50e42265201ac6f911721e1c4568b41115e2d4458281fd006a23dc4888a0b13aa28ac4df87e91a4e12fc14e82eb02ce329c3c98a8319b62b3c52f806d053d00d637c88ad168207f401a85ff031e17a41d684bf00731c844da403591721e1c45a884d115e2d44652803511e624344dd89d1130e2d1466d82f1054e326c33f8cba806b3a9c3908f2680671acc05e40318bfe03ba011c8ad168222bc5a58a05004617fc0c784bf075a17a2012c6f9115e2d2c35989fb133627dc02081791301008e50f8a1b133e01044c24019a076158c29e80bd0d66006200ec627032a16c200cc0f9011a419452c83a31159004e50e89e311b22812007c19313e90036012800f001a155c3a98e6a801b00347c5800f00261a6429b8228801b004c534800d0032003c34c80d9009500360078013008a003429b8dbc801b004c63980130b02011400c851106c60094006801d09ae12d2006c0130b020034843401d804a007400780190026114c2c083a1070e01140189055115e22b45a58a7501e22f3461c4021808a012461285a7029100760098581008a1d9400cc00d004a003c041801300322a340078755004a123434c823f068a008c377853701fe12e41fb84b48033006463980128033004c0078a8d00323e2c2838b4e8033003c012800d0106004c24686990042008c06a800f0026009400680830042006400e83a10ad20b1461c863f00d22f8c11e818b07f606ea011cc49007a08e437440218e7a003c00c8025003a0e842b4856700261a640068023004230e40e78fe50c7e01fa010c569004a003c009801d0062051c00c80230e7a0e842b1800d01061a6401980c10b560082019c563004a003c0098569003a00c400c831907420e1c2468699189200f464b81c5096a07ec031815f1d46056a018c0d51b79008e3708c38803b004c018801c80430b1418c86f9115e) (ReplayFast.packedGroup 6 0xdc2041cbb90ba209f2027c71b137d00960468005006212ec00681fd0e5e020c05186bf08a640ec31080251182013c055cd83214a0e7c37c88af160a386c1cb83950a3a128c4568b411ac6150c29f8b35116e162453a88b515422c9438d8da5124a15243bc829100d620e4032c07103bd013e4a988fd122e28944e289db0a7e150c027806481470014018810b2075024e8208b39010e078438d83048107019c018c005069200c4352874a8073192c6da8bf4806b1be44578b05166a375c3c981e503c22e82018c00d000a02342c08093010616b40fe8893014628540188a3f13aa160400686f9115e2c144a388ad1682358c59a88b5154221342d6800503fa2b6c09f86790fb20f2c03480388063224c01886f9115a2d0445a8aa115b619ec5388bd90fb200d2051c00d011a160404986f9115e224c4568b411ac62c1459a88b5154221340028349010616b40fe83530ed21d1c33c87d9142a028c4a38a3f15b60f2c2ea85d300d200ea051c6f9116a2a8444987d9115a2d041e58adb0ba600c401ac6f9115a2d046b188af160a2cd445a8aa1109a34e403480350981020e16581fd136e1be44578b05164a2cd44498a1501460d4c0418947228225145218a3f14560e5c3968ba1010e375c1f7408380621be44578b05166a22d4550867b15021c640418a3081470d2424140a185b2276a049c5810031023625d800504ce0cfc81d8f5d043a011402485a70042234416340718a8612f404a85d700e22a7a041c6f9116a213469c88af160a2d2c75386410c961b1c0cb81db04621dc43f38d270f7e05a2038c38f0709010637c88ad1682358c4578b05166a29d445a8aa1143a24ec4dc8041097e2ee456d854e80d3150c3bc8a5f10462b0c3fc8575222e3322032c2910e0222d44568aa114ea1f647b5403b877a00ea02ec2ed06b2075c167402d8dfa22bc582802d0a3633e2017c5a11f3100162b38569000a012a014c6f9115a2d0426084bf012a0efc1de8097153e1be445a8aa100ba1a142ea400580e2003429e85630ace15a40fe80050b021abc01480010b4e01941948e290ea201a438d89b9120a24944e089af136a44ec04183ad097e213c4288b05164a21a4328802e8107270465880ed137617ec65b89b080e30014014800d0002020c0328e290ea20ca42d386af0b02158c29e8a491422276c4e28991064a0a341178071011a0eb425f885710061e1c13c827b19660d740c08089135604a42f28341056e1c0c7d7408d801a00043578ef08107169c2fe835a80cb003400085a70ad2159c2b1821d0292016e6d88e3a805300142c085630ab201a400285810ac60034014801b00ca14f4474835303fa01fc28e871b120a016c4de407f92a628ec47e86f9115a2d0425f805d098100a60028029000a158c2c085590df2001435785690ace14f44568b41097e0eb487c4069800a00342c0913080cb003429e8563000a1604032801b00d20096898855902421afc0fe8025118201f400a83bf077a1be445788ad116e2c1453a8589166a44347b540259372241449289bd138a44ec52c88af116e00945828589077e0edc70d89230afa1de40bd822680d307f446080690df222bc45688b7004a2c145928a750b1200542ac83bf077a048459a910d1ed600be59a89b91382271489d8e5d1c36248c2be817b193600bc32b871c80d301a44f94041802a010450e40699366272c49888eb21d60a4438088ad14ea2d0413d8095012e2f82032c0050b020194843800500d20eb42c085630a7a01f601286f880d3169c35785690ace158c6658c87058d019e006913080cb00142d3800d0ac6160429e87691c5208748128e3b0c7e0eb401286f9141e27644e18a4d097e0bbc61d871c80670a4413c4005801a001401980010ea20aea019cfe30ac61c24019800d000a0d140fe853d00ca1a943aa823f003e10fc37486ef08e2074403482830dfa22dc0338589143e25142be406986ee0df47ca831703f203ec18f406786a622b445b8b410b1213046b184bf0e3228ec51283bf0afa160c5d480970a3e243a032c033001a00140fe853d0032394c01cc3530072244450f8a35128a016e37c88af115a22dc5828b410b12128c26084bf0afe028c1df81091f9900e637c88af116a22b445b8aa11682162426084bf221a00d65828b350e32002e0058a3a8067158c3848fe30df21acc29e88ad168212fc1d68c8a802f28fc4a28016803300340e840058ace003400286a500320004194874d0bea08741098b590bd2016c1f684ce805f147472e89230f3e0bf43c94019a0763f8c2b18709001a001401783d70032007c35f853d006600d437c81d103fa22bc45688b716962c145928b410b122cd425f84c11ac6443401c8719143e275451589451cba41046d282aa807307f402e8a3a806b15a42b385a50362044a019ce89001a14f400286bf03a200bc1eb81fd115e22b445b8b051682162425f84c11ac6443450a80330a3a386c2be857f02f6112c240810914dd00ce00c800d0a7a07444578b05166a22b45a084bf116e162488684c114ea07f44d589db00ae28ea017cfe30ac6006429e89330df1008e13989b28033001400c8022804b22b45a084bf0ab1008e2b180fc8033020c2f04005800a0034009c22b207500167f185630e12006401285ad000a095c00681fd0a7a004c4fd86f91222)))) (q (q (ReplayFast.packedGroup 6 0x6c00c8005000600e400b8bc50d62014418582510061014600283430072005c00680770b42285438c89a500960a2c06e86fd0a2222bc7158b1f160a014470d4077942a1c6451f8a2b010e269200dc0191422000c00d8077207500b63cb87930ee600b404a8d7a80ef001401c8017178a0c2c12886b1006300c4025401b803640ea02bc6fd115e2c1469388b70b12339c60684a08037289400689ab05161bf44568b4115d222bc5828d2714ea22d44268b4b000a00e400b8343178a19e4358804b01ba16a400d85110a3238ac58f84a100a30e1c12a88bf05cd006e4d58a491486245c47e8953146204d43378a7b003602540e540398d3e1d543a040039fc640ec0018708806303741a582e0800701f40188e53003e006405080391ca61cbc14886fd115e22b445b8b05168216240088003142a147470d8ae90d9a1c6451a805b052220cc03186fd115e2c1459a88ad14ea22d45508891134a014402b4065831209e202bc2910b5a297c3c48779103e226c34a87d90ee602541e5827d0736061c211898b02fa1ef2001ca431476019414886fd115a2d045128ae900b6254c00888af160a2cd445c8787116e2d0c45a8aa111160b2c002868f14be1f343ef80790646000c54e84a306e633241c18ea50b4a095403b862700ae26ac8658293132101de0ff81d906b1000e14886fd115e2c1445c87871bb222b45a0805b15d222d4550868f14be1ebc59a8a751ed22a5400187d900ae01da03cc6a30e95019600b8005009603741a582550b4a0b9c1708511029a040c55e40398142224c14886fd115a2d04008803905221bf44578b05166a22e43c388b70b1222b45a08a75116a2a845928adb142a147470d88330e32251c5158891194e36941ca8bb100ca01ae6ec808c80cb0a4437e88af160a2c9428e8da5194e251c41988ad16822ba453a88b5154222dc1968d0f054a1f7c035806480730a4437e88ad168200444578b05166a22e43c388b515422d2c44982cb1ca600144a98a25148628c402d8ae90c961a3c52f879f007200d44d580790d461d2c1918dd906b22f1c0ed864d174101e61288017000a012c06e834b05c20b9c189814d02a602743a587450cf21b5c5cc9109014e2642018d03b0e12003403c8019000a1a7c3a5832300fa1be401088af115a22e45828a750f0e2cd40188947143e251452189d50e6a128c4488dd9134a02340598a2a811b2c945828ca71b4a1dec3d9827b152a025403b4031849a003437c88ad14ea0064002869f0e960d2c1918017011a17b40d080310e32028a059c5a11d6d028e0c085a11cbe2bdc4d5408d800a1a7c3a5834b0596005c50a87190df222bc5828b3511721e1c4568b4114ea2d2c19189531462012c1488ae90c9611246ec808d0ff23a8c2d8837303c633243bd8a5f101230cc1ac825b061102361ca89ef0b522db203ed03b0e12003437c88b90f0e22dc2c488ad168229d445a8aa1115e2c1403e86bf0ed207444498021166a02344a38a1f128a290c4ea873500b6248c05183231bb23d1c0598685054a0e347b440b38fb23da2051c0050e89023601b8a1480fb1afc81d80798ed200145b180170e6d015e37e88ad1682016c57488af160a2cd445c878714ea22d45508b511a4e020c02b82770d25015e5828b3500ae175a02dc3bf1ddd01460c4832d04f100de37c88b5109a19ec69c88ad16822a8456d87d9150229c44578b05166a2ba40c48aa514be13043df80690c823a9c19980508023005400884c3121500b63cf876b012a38ca010c01500222ee4485401b8c8207ac6da86c70406326a00bc005001a005c000822b1eba1acc10c8ab30e8200b400d85a70042409431e85ef0e06097421c8677099a144401b8f5a805b0014006801700023d7410e80490036016c010401b801a004c00bc005002e006c1a2874b0d5e3f8a00dc017149a001400d8349214d006e3a2874b0d4a1da200bc02d00f21abc00d80170ab230445eb86f9000a005c016807900361564046871b115a29d44578b4b0d5e30443a0807d000e084c10e832308a6012451889db0d160a4413d808915d613341e883f307da06dc7d6815f1c4d02364568a75115e2c945a580050d5e114c608832300ce1d0403e800d11821afc4728905124a271489d89af13760a448208da51122023431f80e917421e6c3e88f4904f102360228c3880fb169c01086db204901e6002810b005900c62d08f56805b005c81d402593720c944e74017803616041a480170d4a304438440178b02394c50a80050692003400d8581004a1c243a287691822085402480451df619e419f8c0f0df222bc45a88ad160a21345508a751a7200b42d2803114863adc7f8800d128a00141458d0311ee00342e985d5075a2bac7bd8089002e27a413d8455022a0ec2018c6f9116a2a8438c8bd91d3a0eb424c8aeb0992026c05a82b9016606cc1ba815f05d20772016c6f9116a2a844db85d3075a3dec03c8298804b001419f85811125006e00684bb011a009400d85811fc50096046800d000a00c400380252262028c22988c1005a360c38d8453135e29644578b051c360e1c38c8059137d00b625d81fd12a623f448b8a25138a276c14883250dfa22bc45688b9160a1eb453a8b410f0e09ec5748dd9012a298403e853f0f3e1e6401687c30f26017e02f805c815b057c1a982dd02fa) (ReplayFast.packedGroup 6 0xb6c169853b08461114375822504921bd40a88a5520021bf445788b51172224c5a58b5115421e1c05087492226175c1ae8d1301ce082c50a812d007e297c44c86950e3223f451889ab1f222a0a00ac00300220f343588b8a802300140018011002e012c31c802b002a00cc00d83471822001c033802516de2b44314811d0a222c7428c86f9115e2c145a882a90e3625d414d89ab02be01cc2e68387094d00960018005002e012c008800d0c7200ac00a801b068e304433c803300ce168c1d6892b0df222bc58280250e922252012d13b0551006e00880150b4600ac00280170006012c31c80310646048c08f8aeb0a220f444958519004a019c82a88af11722c143c3848b043e23840f340158006004400680051e26005c02586390056006c1a38035006600dc60886791e2e0d4c08386f9115e22d44568b4b16a221345508a75118244c40d58015075a2dbc56881310836022408e85110a3214ec07181030202151c01c90730e3634e447e8a25146226ac1458d7b19ce0eea01cc6f9115e2d2c4dc89c1137627140499042806f003428288b28067026401287a2803700ac0088005002e000c02586390062048c57583ad07a200944609055116a2a845d7800d0006001400b804b002200c408f85110a2e106c29d80e30c7200ac0918aeb07a200947d0806720aa23041eb8519075a02fc35f80370066006a01bc003000a005c02580110062048c31c802b15d60f440129055091622e43c3832318e61c6c10f4033916e2d0c83f88af164a122c2c489b9120a24944d789bb138a0a246b78af31b4a116410585488057004400280170006012c0068c250d4e169c19183470246046408f80bf16c2133428b85110a0a106c29d810118e600dc06381811bf9009604c8dd480371d244de4011802240ea007ce53136e1be445788b51696213400787610d8a1c6483e40198246047c02a8aea8023005c00281590095000e00d9087003615640028003003600440b086ad0e821d5470c836b06ce00640038323083a0034012802b0b4618f40a68153036a1c5465086fd1182172445788ad070e2c1453a91051c36152a015c00d0006006c008800502c20d4c00c86ad1c321d041b3836b0eaa009437c88af160a00ac38d8032805700348814025800a001c3568e19064610742248621001a280451d90cb1322009451885a30c7a05340a981b4804b289451d8a490df222b45a08ae914ea22d4550884d115e2c145a588b9116e271448b88fd12a6329c5f7807f0ef2297c41c807117720a041de85d1008100660028003003600440b0841d0d5a011c0068c250b4e1aa41b28039064600ac31e86cf06ce0d841b6814d02a6034c01e85eb16423f2403d83ad09fa009c04f86fd019e22d44568b3714ea3f1c3958a768023006c2ac801700221b7c0068003003600940088051000a005c02691311182360c38d80350b460134003835313821be445a8aa1184614743fc8387120a23942d687d9003226542e4817d1dcd01460028017009a003489886e5006a00144608a250df222b45a0805b14ea22d455088fd12a616b43a586790fb201445ea828b18e626aa028ca490df222d455087d9144a22b45a0805b109a271448b88fd12a60cdc1e5806900fd013636f8c248023000c012800d003600142ac9131009a001c4608051144a276c00889c480a31c6c2d189b9227626bc1488a59115e22d45828b25165e386c1c385c500b2172431f80ac809b000c01285a3000a1a9c3a087690bda0312019c033137100c63a58e010e890096006801b0006188400b872f00620094372801b0ab200c4006800500061cbc00b86210036009401a86f9115e2c14033835311d200cc38d800d00361be44578b05118223a401988ad1682016c59a88b5154221345a588b9116e008400280030c42254c5248a3115d2329c5f7807f0ef2297c41c807117720ef4611804180c2194c16685b28067271489d8033094500d63aa8b7a806726ec37c88af164a2d2c86a89c101d6024a012c559118244c40128121226200cc008c2910dfa22bc45688b9160a1eb453a8b410f0e2cd4008805b15d20c945f68d131bb209ec0c48a5f012a1f0402f8cf2806726e44728905124a271489d804b13760a4452c8107106622bc45688b70ff22c945a08589072e369402d803300820cb452f879f150600d472e8df9015500ce04387f28063006c0018017000a309435385a700961d0419183470ed200c42f28121030229644568a75006501064dc88e5124a271489d89bb14b20a4445788ad117220cc5828a750f0e01aa01bca5314f100c62d386a70bee1b6c1e7863702a638ea012c6f9115a29d450e89cf004a01041488064805309ec04a8777005a1f0c06b805c8037000c002801b0d5a04945e2401b80360d2c00b804a8037013400140198516015a001cfe320761c240068005000600640e88343003600a4029860280530034001801903a2006c1a18a15006200a453280db02ee34f2014c51d0df222bc45a88ad116e2c145928aa114ea2d042c48ac90946224c7f8801100b61b3403a806d00520a2c57481df097a174c3428cf30cae0c0439640318a3a1afc4db86f9162a22bc45a88ad16962c145928b4109461c647fb872d00b628ac0758ae90a522ce41cb81e10549006e1a18005122e28945218a3b006e014c5244019a076)) (q (ReplayFast.packedGroup 6 0x22bc45688b9169629d43c38e63172206040448b4d0b2214446d490250c7e23745188fc9003a264465989aa801300340018573000a1d5c3a985530aae30941918009073e29dc14880030aae309419185a70d4e15cc37e88b5115a22e44268a7516821e1c00c8279152a025c0c0871b1ac6344c71d802f1e3e03a42f283ad079e12fc2ff8eab002e25ea004c5a70d4e28444ed8a0112a6245c4e282910dfa22bc45a88ad11722c144268a7516821e1c2c38e63172237640c080971c7617941d683cf097e17fc4c8801719fe113465d40059fc640ec00480050006155c12c800b0ab6006c3a0400b8012000c2ab8021001602144ea400b80420024002825900960d9451a8a0b00160a447a08a3f001e195c008400f946a28fc00689fb1416296445c8787115a29d445a8aa1115e2d44582829106a6112400780250caa1c9439380151066105c1978027054900566ec82790312008a007ca35147e0a444db80108013002c00280150042013c0018753147e00344fd800f0eae155c06e804b00121cd42358463078e1bec608913f13d222bc45683230b222d2c53a84cd125e022451581cb163a269200ad03b00061d5c0058015003e008451a8735001a27ec50580030ea628fc37c88b90f0e22b453a88b5154222bc5a8875713aa112401289b70cae195439287271066105c011802780c627542328b4701ca25bc4d284c5056609447bc40259416004600689fb0df222e43c388ad168229d445a8aa1109a22bc5928b05128e244447b84491ba6009429385250e52008c0088f4701060cbc04a827707e900966e9894711ee1cb417f82fd0046376c1c686cb06aa2f52011c947122223dc3c982a5012e361a00fc01500061d5c3a9800d001600844fd88f71222251c51f8a0b13aa1cd452c88af160a1ac400185570e960c8c45c87871bb222b453a8b25089215cc2d48019011e025400f86550a4a0e344198e35195d007e52c88b90f0e3d1c4568a75003d008638c800a803f2a0c3e38d130032025c0478e4f026e0d7200ccdf315c209fa00ac0030ea600142ab80150d72032c025401580163fd4006800b00061d4c3ab800500960d2c06e85570e9619e438c89d514b222bc45a8b25109a005400f85110be217cc28c859313d218540c6812707b21aea00ac0030eae27543a989b71bc6146485e8e35027209444d2400b800a000c2ab800b002a156c3a080190037012c55a84671e1e2bac28b84e11af9005681d800500161e0c00a80030aae021400d40158006155c1b2874500960d2c81d400b80061d4c3ab80150036003c0018557014a002c1d68008803729245218a3b0cf61be445a8aa113b622b45a08a7514221d2448b88fd12a6000c2b985d5077a0efc347803b1ed20cbc3be4015a076001400a800f01ba012c1e68008802b001400a873b0d62006a00fc0030aae1d4c06185168037000c2ab804b01ba0b5c2884015801a000c5008a110eae276c14886fd11721e1c4568a75115e2c145a587531492290c48b8953000a155c2b9874b06460d2c6ec804b089209ec13c8a95012e060400b89911f1e3f2400a4017845e060c3e4835c802b27bc5658a308027430c2ad40118fb23ac4362872d1bb6149c56d8f69065e00b2002d03b000a000c2ab83490e8900160028fe2801f000c2ab851100aa16442644005a07600140018757008a155c1a4833f182219e400483ad001e27544a08a34801f000c3a987570aae0cfc022800500120eb438c800b948628ec4ed8a4901ee2962004c0030aae37dc57540059fc640ec384800d000615cc3a98757000a074400785570cf200242d28eb714a61bf445688af160a2cd453a81fd00163fdc38c894713aa269458780af00da2984535400b8006155c2b987530eae0034002800f0cf2074400485a503fa1cbc4a988fd122e28ec4ed86f90e9222d445683bf1d6e2a8453a8b41135617545878e7f0075002601086f9115e2c1459a88ad168229d445a8aa1109a2c945a589b70012002c40382e90e5a1c642938525128e28fc51589d50e6a28d475887d915b60f745e9400b84a2294c38c8947145627544d28ba10b620bec2688ace80131be44578b05166a22b45a08a75116a2a845a58953148628ec4ed8a49146203d40cc8acb15b60a44325800b0011003e00183490aae1d2a004c47f1b0e20ea002c0030aae0cfc81d40038006001400680010bde02a4004400580060014006800100121a9c3a087510b4e3094037822b002e36a4792800f0a22133400887030bc9003e00680030456005c00280010012309435387410ea201bc6d485a7001e17ec2f28511002309740a98636801f003400180050002002435387410ea208ac61283230b4e01bc00b800f1e4a0d341e781191c76178c2fe87030e0a055401380cf0296008c5fb8fe9033a23a428e8080801f0034115800106ca1d440484009801a004c001c003210e005c004800314823f84001c0050022000c0d7903b00073fbc008808b0022011c0018005001a006c00a8343182219e43518f7b001d0056001800500360044023800d1ef6005433c86a3001d00560018005003613245758011008e005404d80b1016e02d46088bc50646007c12a86f502a2055c0dc826f02de15b200dc015001a00442248003002e001439783ad08d6118c22e8c11178a143c28b832306861afc00f8e2b01b6) (q (ReplayFast.packedGroup 4 0x34001855712a2154c007800b114a157c025400f8006155c2ad80130096048c08f8b4d15d6145c26e8e4a8013001400480030eae01240458047069a3862004c0030ea600142a9800920e6000c3ab85530242003400185570eae154c005800f0112004438d800d00061d5c2a985570016003c044801122060a444de86fb115a29d414880030aae20f4044827b04fa0c8c0c08187182225ec357862f0c62012c7b1809912be2a9c7228253132900461488b8d1389003e0018b4d15d613741e8400b8ae61cbc005839f0e360a4437d88ad168229d445a8aa10ae61cbc4728905124a26d44de8adb001e09e413d8bd50312025c1de8e7f097d003e4de82910df622d455089b5115a2d04492890515b615cc3978323065e0cb473f84c104ee308c2ea400b947628444ed8a0112a623f448b89c50df20c9414888af116a22b445c8b050f5a21345508a7516821e1c6ec8e6304f6062404b809514c212fc73f8cff1d561f64014842f08623bd2004c00500061d4c2a99073000a002400187570aa6002c1cf800b0e360034001855714c6002c8818291184a0c8c2d387571362296445788ad169629d413d8089169a13842c8895f0a222a9c6d48995204a007431f88dd1375002e001855714c6309419185a70d4e1d5c00689db140227144f782910df2) (ReplayFast.packedGroup 3 0x1000631f400240038006285c50c400180020a1a002c8d31431000e80980018006001400680010456107c81d40058006155c0028007008e0124356808b0e9640a43a04007800e293485385530009001e00280030aae002478680050012002c0018557000e010c00786990b96012a007c0030aae003c021804b0c7241c2007ca490dca00d2003c0050012002c00380030aae154c3b19070800f000c2ab8005001225442a980070016003c2b9872f1492254c48b8a3b138a28444ed868b05221bf445a88ad07aa2a8453a8b410b0e2e447318975012e062456d84911cfe427a005c0050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1771912 : (runProg 6 (evenMask 217) (s1771912,get4 s1771912 0) p1771912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h81 h91 h97 h105 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1771912 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1116 7),(R Z4121 u126 126),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1841,Z2684⟩,⟨⟨Z466,Z3786,Z466,Z466⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2034,Z2811⟩,⟨⟨(R u70 Z677 70),Z3943,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2273,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z898,Z4037,Z898,Z898⟩,(R u1 Z1644 1),(R Z2459 u64 64),Z3333⟩⟩,⟨⟨⟨Z187,Z3635,Z187,Z187⟩,⟨(R u71 Z1156 71),Z4143,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1901 u69 69) u97 97),Z2700⟩,⟨⟨Z527,Z3828,Z527,Z527⟩,Z1390,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2839⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1533 u126 126),Z2343,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R Z975 u52 52),Z4056,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1733,(R u121 Z2516 121),Z3384⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3707,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1200,Z4159,Z1200,Z1200⟩,(R u70 Z1949 70),Z2754⟩,⟨⟨Z569,Z3872,Z569,Z569⟩,(R Z1422 u91 91),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2862⟩,⟨⟨Z786,Z4002,Z786,Z786⟩,Z1563,Z2388,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4086,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1768,Z2580,Z3443⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3756,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1994 71),Z2778⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3905,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R Z1477 u125 125),Z2256,Z2900⟩,⟨⟨Z856,Z4019,Z856,Z856⟩,Z1617,Z2419,(R Z3311 u126 126)⟩,⟨⟨(R u6 Z1074 6),Z4103,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1821 u44 44),Z2639,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3602,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1127 7),Z4126,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,Z2688⟩,⟨⟨Z474,Z3792,Z474,Z474⟩,(R u27 Z1378 27),Z2045,Z2815⟩,⟨⟨(R u7 Z691 7),Z3957,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1506,Z2306,Z3098⟩,⟨⟨(R u27 Z916 27),Z4042,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1695,Z2464,Z3341⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3645,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1172,Z4147,Z1172,Z1172⟩,(R u6 Z1920 6),Z2729⟩,⟨⟨(R Z552 u44 44),Z3832,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1394,Z2154,Z2844⟩,⟨⟨Z739,Z3989,Z739,Z739⟩,Z1537,(R Z2351 u45 45),(R u61 Z3168 61)⟩,⟨⟨Z987,Z4060,Z987,Z987⟩,(R (R Z1743 u66 66) u97 97),(R u121 (R u81 Z2529 81) 121),Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3713,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1210,(R Z4163 u126 126),Z1210,Z1210⟩,Z1958,Z2758⟩,⟨⟨Z575,Z3876,Z575,Z575⟩,(R Z1426 u91 91),(R (R Z2217 u105 105) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z791,Z4006,Z791,Z791⟩,Z1575,Z2399,(R Z3262 u123 123)⟩,⟨⟨(R u81 Z1037 81),Z4090,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1778,(R Z2591 u122 122),Z3472⟩⟩,⟨⟨⟨Z427,Z3760,Z427,Z427⟩,Z1307,(R u71 Z2002 71),Z2785⟩,⟨⟨(R u6 Z648 6),Z3915,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,Z2260,Z2907⟩,⟨⟨(R Z866 u17 17),Z4024,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1621,Z2424,(R Z3316 u126 126)⟩,⟨⟨(R u70 Z1089 70),Z4108,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,(R Z2645 u123 123),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3615,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1139 71),(R Z4130 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2692⟩,⟨⟨(R u27 Z486 27),Z3817,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u27 Z1382 27),Z2054,Z2823⟩,⟨⟨(R u7 Z703 7),Z3969,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,(R (R Z2325 u105 105) u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u81 Z937 81),(R Z4046 u126 126),(R u81 Z937 81),(R u81 Z937 81)⟩,Z1704,Z2473,Z3359⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3654,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1184,(R Z4151 u126 126),Z1184,Z1184⟩,(R u6 Z1925 6),Z2742⟩,⟨⟨Z557,Z3860,Z557,Z557⟩,Z1414,(R (R Z2164 u105 105) u122 122),Z2849⟩,⟨⟨Z755,Z3993,Z755,Z755⟩,(R u27 Z1541 27),Z2357,(R u61 Z3225 61)⟩,⟨⟨Z997,Z4078,Z997,Z997⟩,Z1749,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3415⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3719,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u121 Z1249 121),(R Z4167 u126 126),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1971 7),Z2765⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,Z1455,(R Z2221 u123 123),Z2891⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4010,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,(R Z1586 u91 91),(R Z2408 u45 45),Z3297⟩,⟨⟨Z1045,Z4095,Z1045,Z1045⟩,(R (R Z1795 u67 67) u97 97),Z2613,Z3495⟩⟩,⟨⟨⟨Z434,Z3764,Z434,Z434⟩,(R Z1320 u122 122),Z2011,(R Z2800 u126 126)⟩,⟨⟨(R u70 Z661 70),Z3923,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,Z2264,Z2911⟩,⟨⟨(R u81 Z875 81),Z4028,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1628,Z2433,Z3320⟩,⟨⟨(R u70 Z1097 70),Z4112,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1833,Z2676,Z3566⟩⟩⟩,⟨⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨(R u71 Z1150 71),(R (R Z4138 u45 45) u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2696⟩,⟨⟨Z507,Z3824,Z507,Z507⟩,Z1386,Z2062,Z2834⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1529 u126 126),Z2329,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z954,Z4051,Z954,Z954⟩,Z1715,Z2484,Z3376⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3670,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1193,Z4155,Z1193,Z1193⟩,(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨Z564,Z3864,Z564,Z564⟩,Z1418,(R (R Z2168 u105 105) u122 122),Z2855⟩,⟨⟨Z771,(R Z3998 u45 45),Z771,Z771⟩,(R u27 Z1546 27),(R Z2380 u126 126),Z3245⟩,⟨⟨Z1001,Z4082,Z1001,Z1001⟩,Z1757,(R (R Z2567 u52 52) u58 58),Z3434⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3746,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1283,(R u7 Z1978 7),Z2770⟩,⟨⟨Z610,Z3895,Z610,Z610⟩,Z1465,Z2252,Z2895⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4014,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,(R Z1609 u64 64),Z2412,Z3307⟩,⟨⟨(R u6 Z1065 6),Z4099,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1800,(R (R Z2619 u52 52) u59 59),Z3510⟩⟩,⟨⟨⟨Z443,Z3780,Z443,Z443⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2023,Z2806⟩,⟨⟨(R u70 Z670 70),Z3931,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,Z2268,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z882,Z4032,Z882,Z882⟩,Z1636,Z2444,Z3324⟩,⟨⟨(R u70 Z1103 70),Z4117,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1837,Z2680,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1118 7),Z4122,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1842,Z2685⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3787,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1375,Z2035,Z2812⟩,⟨⟨(R u70 Z679 70),Z3947,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2274,Z3095⟩,⟨⟨(R u27 Z903 27),Z4038,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1647 1),(R (R Z2460 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3641,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1158,Z4144,Z1158,Z1158⟩,Z1905,(R u61 Z2702 61)⟩,⟨⟨Z528,Z3829,Z528,Z528⟩,Z1391,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2840⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2345,(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨(R Z976 u52 52),Z4057,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1736,(R u121 Z2519 121),Z3385⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3708,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1202,(R Z4160 u126 126),Z1202,Z1202⟩,(R u70 Z1950 70),Z2755⟩,⟨⟨Z570,Z3873,Z570,Z570⟩,(R Z1423 u91 91),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2863⟩,⟨⟨Z787,Z4003,Z787,Z787⟩,Z1564,Z2389,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z1032,Z4087,Z1032,Z1032⟩,Z1769,Z2583,Z3446⟩⟩,⟨⟨⟨Z421,Z3757,Z421,Z421⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1997 71),Z2780⟩,⟨⟨Z633,Z3907,Z633,Z633⟩,(R Z1478 u125 125),Z2257,Z2903⟩,⟨⟨Z858,Z4020,Z858,Z858⟩,Z1618,Z2420,(R Z3312 u126 126)⟩,⟨⟨(R u6 Z1076 6),Z4105,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1823 u44 44) u52 52),(R Z2641 u123 123),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3610,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1129 7),Z4127,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,Z2689⟩,⟨⟨Z478,Z3803,Z478,Z478⟩,(R u27 Z1379 27),Z2048,Z2817⟩,⟨⟨(R u7 Z694 7),Z3959,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1508,Z2311,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u81 Z925 81),Z4043,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1696,Z2465,Z3351⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3651,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1176,Z4148,Z1176,Z1176⟩,(R u6 Z1921 6),Z2733⟩,⟨⟨(R Z553 u44 44),Z3854,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1395,Z2156,Z2845⟩,⟨⟨Z746,Z3990,Z746,Z746⟩,Z1538,(R Z2353 u45 45),Z3178⟩,⟨⟨Z990,(R Z4061 u126 126),Z990,Z990⟩,(R (R Z1744 u66 66) u97 97),(R u121 (R u81 Z2532 81) 121),Z3401⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3715,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨Z1212,Z4164,Z1212,Z1212⟩,(R u7 Z1965 7),Z2759⟩,⟨⟨Z576,Z3877,Z576,Z576⟩,Z1428,(R Z2218 u105 105),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4007,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1576,Z2401,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z1039,Z4091,Z1039,Z1039⟩,Z1780,(R Z2592 u122 122),Z3488⟩⟩,⟨⟨⟨Z428,Z3761,Z428,Z428⟩,(R Z1317 u122 122),(R u71 Z2003 71),Z2786⟩,⟨⟨(R u6 Z650 6),Z3917,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,Z2261,Z2908⟩,⟨⟨(R Z868 u17 17),Z4025,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1622,Z2425,Z3317⟩,⟨⟨(R u70 Z1091 70),Z4109,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,(R Z2646 u123 123),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3616,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1144 71),Z4131,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2693⟩,⟨⟨Z487,Z3818,Z487,Z487⟩,(R u27 Z1383 27),Z2059,Z2824⟩,⟨⟨(R u7 Z704 7),Z3971,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,(R Z2326 u125 125),(R Z3103 u123 123)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4047,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1705,Z2477,Z3372⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3656,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1187,Z4152,Z1187,Z1187⟩,(R u70 Z1935 70),Z2745⟩,⟨⟨Z560,Z3861,Z560,Z560⟩,Z1415,(R Z2165 u105 105),Z2850⟩,⟨⟨Z758,Z3994,Z758,Z758⟩,Z1543,Z2359,(R u61 Z3226 61)⟩,⟨⟨Z998,Z4079,Z998,Z998⟩,Z1751,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3417⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3721,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 (R u81 Z1251 81) 121),(R u7 Z1973 7),Z2766⟩,⟨⟨Z586,Z3881,Z586,Z586⟩,Z1457,(R (R Z2222 u105 105) u123 123),Z2892⟩,⟨⟨(R u81 (R u65 Z830 65) 81),(R Z4011 u126 126),(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1587,Z2409,Z3298⟩,⟨⟨(R u81 Z1048 81),Z4096,(R u81 Z1048 81),(R u81 Z1048 81)⟩,(R (R Z1796 u67 67) u97 97),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3496⟩⟩,⟨⟨⟨Z437,Z3775,Z437,Z437⟩,(R Z1321 u122 122),Z2016,(R Z2801 u126 126)⟩,⟨⟨(R u70 Z664 70),Z3925,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,Z2265,(R u121 Z2943 121)⟩,⟨⟨(R u81 Z876 81),Z4029,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1629,Z2435,Z3321⟩,⟨⟨(R u70 Z1099 70),Z4113,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1834,Z2677,Z3568⟩⟩⟩,⟨⟨⟨⟨Z162,Z3629,Z162,Z162⟩,⟨(R u71 Z1152 71),Z4140,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2697⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z3825,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,Z1387,Z2063,Z2835⟩,⟨⟨(R u71 Z721 71),Z3979,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1530 u126 126),Z2340,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z963,Z4052,Z963,Z963⟩,Z1716,Z2485,Z3378⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3689,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1194,(R Z4156 u126 126),Z1194,Z1194⟩,(R u70 Z1944 70),(R Z2751 u125 125)⟩,⟨⟨Z566,Z3866,Z566,Z566⟩,Z1419,Z2170,Z2857⟩,⟨⟨Z777,Z3999,Z777,Z777⟩,(R u27 Z1552 27),(R Z2381 u126 126),Z3246⟩,⟨⟨Z1002,Z4083,Z1002,Z1002⟩,Z1758,Z2570,Z3436⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3750,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1286,(R u71 Z1988 71),Z2771⟩,⟨⟨Z616,Z3899,Z616,Z616⟩,Z1466,Z2253,Z2896⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4015,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,(R Z1610 u64 64),Z2414,Z3308⟩,⟨⟨(R u6 Z1069 6),(R Z4100 u126 126),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1803,(R (R Z2620 u49 49) u59 59),Z3512⟩⟩,⟨⟨⟨Z459,Z3782,Z459,Z459⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2025,Z2807⟩,⟨⟨(R u70 Z673 70),Z3933,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,Z2269,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z884,Z4034,Z884,Z884⟩,Z1637,Z2450,Z3327⟩,⟨⟨Z1105,Z4118,Z1105,Z1105⟩,Z1838,Z2681,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3591,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u7 Z1120 7),Z4124,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1845,Z2686⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3789,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R u27 Z1376 27),Z2042,Z2813⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,Z1502,Z2275,Z3096⟩,⟨⟨Z905,Z4040,Z905,Z905⟩,(R (R Z1661 u41 41) u49 49),(R (R Z2461 u44 44) u64 64),Z3337⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3642,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1163,(R Z4145 u126 126),Z1163,Z1163⟩,(R u6 Z1912 6),(R u61 Z2709 61)⟩,⟨⟨(R Z550 u44 44),Z3830,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1392,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2841⟩,⟨⟨(R u71 Z732 71),Z3987,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1535 27),Z2346,(R u61 Z3166 61)⟩,⟨⟨(R Z977 u52 52),Z4058,(R Z977 u52 52),(R Z977 u52 52)⟩,(R (R Z1741 u66 66) u97 97),(R u121 (R u81 Z2523 81) 121),Z3386⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3710,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1204,Z4161,Z1204,Z1204⟩,(R u70 Z1951 70),Z2756⟩,⟨⟨Z572,Z3874,Z572,Z572⟩,(R Z1424 u91 91),(R (R Z2195 u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z789,Z4004,Z789,Z789⟩,Z1569,Z2390,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z1034,(R Z4088 u126 126),Z1034,Z1034⟩,Z1772,(R Z2588 u122 122),Z3469⟩⟩,⟨⟨⟨Z424,Z3758,Z424,Z424⟩,(R Z1295 u58 58),(R u71 Z1999 71),Z2782⟩,⟨⟨(R u6 Z644 6),Z3911,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1479 u125 125),Z2258,Z2904⟩,⟨⟨Z860,Z4021,Z860,Z860⟩,Z1619,Z2421,(R Z3313 u126 126)⟩,⟨⟨(R u6 Z1077 6),Z4106,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1824 u44 44) u52 52),(R Z2642 u123 123),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3613,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1130 7),Z4128,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1849,Z2690⟩,⟨⟨Z481,Z3805,Z481,Z481⟩,(R u27 Z1380 27),Z2049,Z2818⟩,⟨⟨(R u7 Z695 7),Z3965,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1509,Z2317,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u81 Z928 81),Z4044,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1698,Z2468,Z3352⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3652,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1178,Z4149,Z1178,Z1178⟩,(R u6 Z1923 6),Z2736⟩,⟨⟨Z555,Z3858,Z555,Z555⟩,Z1412,Z2158,Z2846⟩,⟨⟨Z749,Z3991,Z749,Z749⟩,(R u27 Z1539 27),(R Z2354 u45 45),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z994,Z4062,Z994,Z994⟩,Z1746,Z2541,Z3410⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3716,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1213,(R Z4165 u126 126),Z1213,Z1213⟩,(R u7 Z1967 7),Z2760⟩,⟨⟨Z577,Z3878,Z577,Z577⟩,(R u61 Z1432 61),(R (R Z2219 u105 105) u123 123),Z2886⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4008,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R Z1581 u91 91),(R Z2404 u45 45),Z3295⟩,⟨⟨(R u81 Z1041 81),Z4092,(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1789,(R Z2593 u122 122),Z3489⟩⟩,⟨⟨⟨Z431,Z3762,Z431,Z431⟩,(R Z1318 u122 122),(R u71 Z2004 71),Z2791⟩,⟨⟨(R u6 Z651 6),Z3919,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1483,Z2262,Z2909⟩,⟨⟨(R u81 Z872 81),Z4026,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1623,Z2427,Z3318⟩,⟨⟨(R u70 Z1093 70),Z4110,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1830,Z2674,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3617,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1146 71),(R Z4132 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1874 u5 5) u45 45),Z2694⟩,⟨⟨(R u27 Z490 27),Z3820,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1384 27),Z2060,Z2830⟩,⟨⟨(R u7 Z706 7),Z3973,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1518,(R (R Z2327 u105 105) u125 125),(R Z3104 u122 122)⟩,⟨⟨Z951,Z4049,Z951,Z951⟩,Z1707,Z2482,Z3373⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3658,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1190,Z4153,Z1190,Z1190⟩,(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨⟨Z562,Z3862,Z562,Z562⟩,Z1416,(R (R Z2166 u105 105) u122 122),Z2853⟩,⟨⟨Z760,Z3995,Z760,Z760⟩,Z1544,Z2360,(R u61 Z3227 61)⟩,⟨⟨Z999,Z4080,Z999,Z999⟩,Z1752,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3432⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3722,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 (R u81 Z1260 81) 121),(R u7 Z1976 7),Z2767⟩,⟨⟨Z592,Z3883,Z592,Z592⟩,Z1459,Z2250,Z2893⟩,⟨⟨(R u81 (R u65 Z832 65) 81),(R Z4012 u126 126),(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1589,Z2410,Z3299⟩,⟨⟨Z1057,Z4097,Z1057,Z1057⟩,(R (R Z1798 u67 67) u97 97),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3508⟩⟩,⟨⟨⟨Z440,Z3776,Z440,Z440⟩,(R u27 Z1330 27),Z2019,(R Z2803 u126 126)⟩,⟨⟨(R u70 Z667 70),Z3927,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,Z2266,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u81 Z878 81),(R Z4030 u126 126),(R u81 Z878 81),(R u81 Z878 81)⟩,Z1634,Z2437,Z3322⟩,⟨⟨(R u70 Z1100 70),Z4115,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1835,Z2678,Z3569⟩⟩⟩,⟨⟨⟨⟨Z163,Z3632,Z163,Z163⟩,⟨(R u71 Z1153 71),Z4141,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1892,Z2698⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z3826,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,Z1388,Z2117,Z2836⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1531 u126 126),Z2341,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z972,Z4053,Z972,Z972⟩,Z1730,Z2486,Z3380⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3690,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨Z1196,Z4157,Z1196,Z1196⟩,(R u70 Z1946 70),(R Z2752 u125 125)⟩,⟨⟨Z567,Z3868,Z567,Z567⟩,Z1420,Z2188,Z2858⟩,⟨⟨Z781,Z4000,Z781,Z781⟩,Z1558,Z2382,Z3247⟩,⟨⟨Z1003,Z4084,Z1003,Z1003⟩,Z1760,Z2573,Z3437⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3752,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1991 71),Z2776⟩,⟨⟨Z622,Z3900,Z622,Z622⟩,Z1468,Z2254,Z2897⟩,⟨⟨(R u81 Z840 81),Z4016,(R u81 Z840 81),(R u81 Z840 81)⟩,(R Z1612 u64 64),Z2416,Z3309⟩,⟨⟨(R u6 Z1071 6),Z4101,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1812,Z2621,Z3515⟩⟩,⟨⟨⟨Z460,Z3783,Z460,Z460⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2028,Z2808⟩,⟨⟨(R u70 Z674 70),(R Z3935 u126 126),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1496,Z2270,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z886,Z4035,Z886,Z886⟩,Z1638,(R (R Z2456 u44 44) u64 64),Z3328⟩,⟨⟨Z1110,Z4119,Z1110,Z1110⟩,Z1839,Z2682,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3598,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1122 7),Z4125,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1846,Z2687⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3791,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R u27 Z1377 27),Z2043,Z2814⟩,⟨⟨Z686,Z3953,Z686,Z686⟩,Z1505,Z2304,Z3097⟩,⟨⟨(R u27 Z907 27),Z4041,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1693,Z2462,Z3339⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3644,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1168,Z4146,Z1168,Z1168⟩,(R u6 Z1918 6),(R Z2723 u49 49)⟩,⟨⟨(R Z551 u44 44),Z3831,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1393,(R (R Z2143 u44 44) u58 58),Z2843⟩,⟨⟨Z735,Z3988,Z735,Z735⟩,Z1536,Z2348,(R u61 Z3167 61)⟩,⟨⟨Z985,Z4059,Z985,Z985⟩,(R (R Z1742 u66 66) u97 97),(R u121 Z2525 121),Z3388⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3712,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1207,Z4162,Z1207,Z1207⟩,Z1952,Z2757⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,(R Z1425 u91 91),Z2201,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z790,Z4005,Z790,Z790⟩,Z1570,Z2392,(R Z3261 u125 125)⟩,⟨⟨(R u81 Z1035 81),Z4089,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1777,(R Z2589 u122 122),Z3470⟩⟩,⟨⟨⟨Z425,Z3759,Z425,Z425⟩,Z1298,(R u71 Z2000 71),Z2783⟩,⟨⟨(R u6 Z647 6),Z3913,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1480 u125 125),Z2259,Z2906⟩,⟨⟨Z863,Z4022,Z863,Z863⟩,Z1620,Z2422,(R Z3314 u126 126)⟩,⟨⟨(R u70 Z1086 70),Z4107,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1825 u44 44) u52 52),(R Z2644 u123 123),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3614,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1132,Z4129,Z1132,Z1132⟩,Z1850,Z2691⟩,⟨⟨(R u27 Z484 27),Z3816,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1381 27),Z2051,Z2819⟩,⟨⟨(R u7 Z697 7),Z3967,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1510,(R (R Z2323 u105 105) u125 125),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z931,Z4045,Z931,Z931⟩,Z1701,Z2470,Z3353⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3653,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1181,Z4150,Z1181,Z1181⟩,(R u6 Z1924 6),Z2738⟩,⟨⟨Z556,Z3859,Z556,Z556⟩,Z1413,Z2161,Z2847⟩,⟨⟨Z751,Z3992,Z751,Z751⟩,(R u27 Z1540 27),Z2356,Z3211⟩,⟨⟨Z995,Z4077,Z995,Z995⟩,Z1748,Z2560,Z3413⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3718,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1214,Z4166,Z1214,Z1214⟩,(R u7 Z1968 7),Z2764⟩,⟨⟨Z578,Z3879,Z578,Z578⟩,(R Z1449 u25 25),(R (R Z2220 u105 105) u123 123),Z2890⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4009,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,(R Z1585 u91 91),(R Z2406 u45 45),Z3296⟩,⟨⟨(R u81 Z1043 81),Z4094,(R u81 Z1043 81),(R u81 Z1043 81)⟩,(R (R Z1794 u67 67) u97 97),Z2594,Z3491⟩⟩,⟨⟨⟨Z433,Z3763,Z433,Z433⟩,(R Z1319 u122 122),Z2005,Z2792⟩,⟨⟨(R u6 Z653 6),(R Z3921 u45 45),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1485,Z2263,Z2910⟩,⟨⟨(R u81 Z873 81),Z4027,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1626,Z2430,Z3319⟩,⟨⟨(R u70 Z1095 70),(R Z4111 u126 126),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1831,Z2675,Z3564⟩⟩⟩,⟨⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨(R u71 Z1148 71),(R Z4135 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1876 u5 5) u45 45),Z2695⟩,⟨⟨(R u27 Z493 27),Z3823,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1385 27),Z2061,Z2833⟩,⟨⟨(R u71 Z714 71),(R Z3975 u126 126),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1519,(R (R Z2328 u105 105) u125 125),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z952,Z4050,Z952,Z952⟩,Z1710,Z2483,Z3375⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3663,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1191,Z4154,Z1191,Z1191⟩,(R u70 Z1940 70),(R Z2748 u125 125)⟩,⟨⟨Z563,Z3863,Z563,Z563⟩,Z1417,(R (R Z2167 u105 105) u122 122),Z2854⟩,⟨⟨Z761,Z3996,Z761,Z761⟩,(R u27 Z1545 27),Z2362,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1000,(R Z4081 u45 45),Z1000,Z1000⟩,Z1754,(R (R Z2566 u49 49) u58 58),Z3433⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3724,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,(R u7 Z1977 7),Z2768⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3884,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1460,Z2251,Z2894⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4013,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1595,Z2411,Z3300⟩,⟨⟨(R u6 Z1060 6),Z4098,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3509⟩⟩,⟨⟨⟨Z442,Z3778,Z442,Z442⟩,(R u27 Z1339 27),Z2022,(R Z2805 u126 126)⟩,⟨⟨(R u70 Z668 70),Z3929,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1492,Z2267,Z3052⟩,⟨⟨(R u81 Z880 81),Z4031,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1635,Z2439,Z3323⟩,⟨⟨(R u70 Z1102 70),Z4116,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1836,Z2679,Z3570⟩⟩⟩,⟨⟨⟨⟨Z164,Z3633,Z164,Z164⟩,⟨(R u71 Z1155 71),Z4142,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1900 u69 69) u97 97),Z2699⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z3827,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,Z1389,Z2135,Z2837⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1532 u126 126),Z2342,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R Z973 u52 52),Z4055,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1731,Z2487,Z3382⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3696,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1198,Z4158,Z1198,Z1198⟩,(R u70 Z1947 70),Z2753⟩,⟨⟨Z568,Z3871,Z568,Z568⟩,Z1421,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2859⟩,⟨⟨Z784,Z4001,Z784,Z784⟩,Z1562,Z2387,Z3257⟩,⟨⟨Z1004,Z4085,Z1004,Z1004⟩,Z1763,Z2579,Z3439⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3754,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1993 71),Z2777⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3903,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R Z1476 u125 125),Z2255,Z2898⟩,⟨⟨Z845,Z4018,Z845,Z845⟩,(R Z1613 u64 64),Z2418,Z3310⟩,⟨⟨(R u6 Z1073 6),Z4102,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1820 u44 44) u52 52),Z2626,Z3519⟩⟩,⟨⟨⟨Z463,Z3784,Z463,Z463⟩,(R (R u27 Z1347 27) u59 59),Z2033,Z2809⟩,⟨⟨(R u70 Z676 70),Z3937,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1497,Z2271,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z889,Z4036,Z889,Z889⟩,Z1639,(R (R Z2458 u44 44) u64 64),Z3331⟩,⟨⟨(R u7 Z1113 7),Z4120,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1840,Z2683,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1771912 ok1771912)
