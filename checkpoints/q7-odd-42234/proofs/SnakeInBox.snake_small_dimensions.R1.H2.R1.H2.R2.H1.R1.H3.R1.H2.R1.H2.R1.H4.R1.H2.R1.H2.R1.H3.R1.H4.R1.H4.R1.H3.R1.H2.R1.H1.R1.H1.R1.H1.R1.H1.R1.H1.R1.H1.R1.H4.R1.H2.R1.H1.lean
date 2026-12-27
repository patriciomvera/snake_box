import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2362262 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131956697071716) (lf 286739) (lf 286739)) (lf 15906218149) (lf 5436465223) (lf 69826572574799)) (node (lf 954862087519248530) (lf 12282290327) (lf 136354006204568) (lf 68726725247036)) (node (lf 14832345237) (lf 34638576148511) (lf 6308986960) (lf 3195173)) (node (lf 1368103) (lf 127007486173379) (lf 9150634525732254580904) (lf 109963242962996))) (node (node (node (lf 1417373) (lf 138555109113976) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 16040845519) (lf 132507192058031)) (node (lf 18143619768341) (lf 136901614280873) (lf 122060489179290) (lf 17114718399)) (node (lf 12819095707) (lf 1144019321196298414) (lf 59380406698052) (lf 3162439)) (node (lf 26940786663461) (lf 119310502109321) (lf 130857723322538) (lf 128655075131446))) (node (node (lf 5570224147) (lf 3557187619) (lf 5704933395) (lf 16175194349)) (node (lf 50031738724379) (lf 105016045559963) (lf 105181121517887267174711324) (lf 3260675)) (node (lf 2885984291) (lf 46734143692867) (lf 56631493189671) (lf 3309935)) (node (lf 10994520702001000833058) (lf 120410416455883) (lf 68727060930605) (lf 1638472))) (node (node (lf 46732801187861) (lf 103916265447573) (lf 119311307415701) (lf 2089143)) (node (lf 981886983818403986) (lf 11658617006051033448476) (lf 778319) (lf 3326223)) (node (lf 10773348923201055662114) (lf 125908377247941) (lf 136905372803303) (lf 139648178307096)) (node (lf 1417261) (lf 6241787981) (lf 132507057823917) (lf 139651399532616)))) (node (node (node (node (lf 1597587) (lf 128658296356966) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 7449731147) (lf 61030076833839)) (node (lf 3691192343) (lf 31339772813337) (lf 423388948615282762) (lf 2089087)) (node (lf 2214846487) (lf 69823216672815) (lf 6913040483) (lf 3162411)) (node (lf 56628540203047) (lf 126457663250626) (lf 61030211084363) (lf 126455917625396))) (node (node (lf 385055) (lf 16040583343) (lf 5436448841) (lf 131407411994831)) (node (lf 119307280507029) (lf 1116994424628740248) (lf 8389369947) (lf 16980582641)) (node (lf 14966841503) (lf 9371806279240076607646) (lf 59380406452260) (lf 3195211)) (node (lf 101716705222823) (lf 7969930299079227113608) (lf 1941613) (lf 139650191573046))) (node (node (lf 10134659219) (lf 3959840787) (lf 6107586627) (lf 16175145137)) (node (lf 87421711769747) (lf 104466222637210) (lf 139103053766861) (lf 3293449)) (node (lf 11208532131) (lf 55531042086981) (lf 56631426072614) (lf 92369177608216)) (node (lf 102815948431523) (lf 129207314784459) (lf 110016824881924623630434348) (lf 1884262))) (node (node (lf 86321931657363) (lf 101167217803412) (lf 120960776315028) (lf 2040041)) (node (lf 4093911069) (lf 139100906021045) (lf 8523603999) (lf 3277077)) (node (lf 99517413499043) (lf 1026937276964839618) (lf 128108608430249) (lf 1376296)) (node (lf 3288703013) (lf 7315628109) (lf 139104127590573) (lf 128657088397396)))) (node (node (node (node (lf 40134926082057) (lf 139653412798566) (lf 40134926082057) (lf 40134926082057)) (lf 7449468971) (lf 14027448523) (lf 69826438291503)) (node (lf 10256632915856673923090) (lf 31339638497305) (lf 122610379350219) (lf 8523595838)) (node (lf 6375596059) (lf 105015911309487) (lf 7181492323) (lf 3211569)) (node (lf 127004935774371) (lf 40136872591368) (lf 495455339820105802) (lf 138550545711156))) (node (node (lf 1695919) (lf 132503030849709) (lf 132505178595529) (lf 9372026984762366017742)) (node (lf 6789122479188201341064) (lf 34638710399003) (lf 68725718605853) (lf 17047716080)) (node (lf 2214830105) (lf 5033746499) (lf 130307497435301) (lf 3318163)) (node (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 59930565189709) (lf 119859250413626))) (node (node (lf 1220629) (lf 33538661834773) (lf 46734814781461) (lf 811091)) (node (lf 120407060603027) (lf 1548349) (lf 995415378645057692) (lf 3260685)) (node (lf 1351717) (lf 117111478853827) (lf 128108608413863) (lf 1245208)) (node (lf 129204361715875) (lf 129207314768067) (lf 132507057873069) (lf 2064508))) (node (node (lf 117108525670547) (lf 34638307680279) (lf 6308905030) (lf 16712016057)) (node (lf 10805813403) (lf 139100905971869) (lf 8523603999) (lf 3162395)) (node (lf 125905692598437) (lf 56629748359235) (lf 136904835899593) (lf 128654135607336)) (node (lf 7315365933) (lf 15906480331) (lf 9298240007367613317292) (lf 139652204838996)))) (node (node (node (node (lf 13423018121) (lf 139653681234026) (lf 13423018121) (lf 13423018121)) (lf 11879702699) (lf 14966972619) (lf 140203907735787)) (node (lf 100065759912082) (lf 101717107974313) (lf 122060556427466) (lf 2089151)) (node (lf 10805829783) (lf 140200551866527) (lf 106993846205060452603936802) (lf 3309887)) (node (lf 1035927981128999074) (lf 128106595147973) (lf 495454789460115498) (lf 109963377180726))) (node (node (lf 1812111379) (lf 131953275027628) (lf 131955422757064) (lf 62129789829200)) (node (lf 7969822190145161576584) (lf 279256166205636650) (lf 8389369933) (lf 3187075)) (node (lf 10805821592) (lf 13624713411) (lf 129757741613220) (lf 3309933)) (node (lf 8560118009301034123400) (lf 58829979607107) (lf 68727060930661) (lf 131953878499386))) (node (node (lf 46732801122323) (lf 252230719546621972) (lf 46734747664404) (lf 2089209)) (node (lf 120409073901723) (lf 68723570860077) (lf 778331) (lf 3211535)) (node (lf 55528357437477) (lf 125908377182403) (lf 132506789404901) (lf 128653061865496)) (node (lf 1053937981860438178) (lf 1679437) (lf 139104127639757) (lf 128656283091016))) (node (node (lf 117110136316053) (lf 12819308727) (lf 136903762026697) (lf 68726792364093)) (node (lf 10805813397) (lf 1135011022429847708) (lf 122610177917086) (lf 3178785)) (node (lf 1026915284316102818) (lf 6912860231) (lf 136905372803241) (lf 139649252048936)) (node (lf 15906218155) (lf 15906480325) (lf 62129856929871) (lf 138553095848026))))) (node (node (node (node (node (lf 548883) (lf 136354743648356) (lf 548883) (lf 548883)) (lf 15906349229) (lf 6376005711) (lf 69826572574767)) (node (lf 1237015) (lf 855785096552431766) (lf 136354006106264) (lf 16980484317)) (node (lf 14832607389) (lf 69823216705591) (lf 6308986912) (lf 3227941)) (node (lf 56628003282983) (lf 113263121064130) (lf 9150666052579047833768) (lf 116560312827956))) (node (node (node (lf 1679517) (lf 139654620758136) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 8781650092566125297862) (lf 140203907735759)) (node (lf 18143619751945) (lf 136901614280857) (lf 1810525) (lf 17114833145)) (node (lf 14966579355) (lf 1144019321196298398) (lf 59380406698020) (lf 3227975)) (node (lf 252224121671548936) (lf 128106595131529) (lf 1071986469458493610) (lf 131953610063926))) (node (node (lf 3422773267) (lf 3557187603) (lf 745555) (lf 16175194345)) (node (lf 50031738707987) (lf 103916399583387) (lf 121510733455565) (lf 3293443)) (node (lf 6644080675) (lf 46734412128323) (lf 61029808136231) (lf 3252619)) (node (lf 10994736874783114616866) (lf 129206509478091) (lf 68726792429645) (lf 1736788))) (node (node (lf 10182836931263069331474) (lf 103915996881045) (lf 121510330671253) (lf 1892535)) (node (lf 1286173) (lf 11658900734477227884572) (lf 1040479) (lf 3178773)) (node (lf 95119098552483) (lf 954875284611965122) (lf 132506789404873) (lf 98967321215016)) (node (lf 3288703019) (lf 7315529805) (lf 139104396091597) (lf 119860995244116)))) (node (node (node (node (lf 1597603) (lf 131956831289446) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 6375989319) (lf 69826438324303)) (node (lf 2080563219) (lf 66524279136309) (lf 423388948615282714) (lf 69826438225983)) (node (lf 4228128799) (lf 69823216672799) (lf 7181475939) (lf 3195179)) (node (lf 10846928735012546469922) (lf 1646665) (lf 61030211084331) (lf 128654940913716))) (node (node (lf 148439304618014) (lf 8781505959783715651750) (lf 7583965261) (lf 131407411994799)) (node (lf 119307280490633) (lf 1116994424628641944) (lf 6241869853) (lf 139654890193136)) (node (lf 8191210140627843104918) (lf 4765294659) (lf 130307766132933) (lf 3178833)) (node (lf 101716168335497) (lf 8560226109437932765320) (lf 62129722712165) (lf 1523770))) (node (node (lf 10403094675) (lf 92484965266054652776169490) (lf 6107586579) (lf 132506789224625)) (node (lf 102815008792731) (lf 855787295844155546) (lf 139103053766813) (lf 3178765)) (node (lf 11476967587) (lf 11953868503918762827842) (lf 16040927463) (lf 98966247473176)) (node (lf 129204227498147) (lf 120410416439491) (lf 132507057873125) (lf 1917034))) (node (node (lf 99516071190675) (lf 103366241058964) (lf 118761551593620) (lf 2040025)) (node (lf 4093878293) (lf 139100906021037) (lf 8523604059) (lf 3162391)) (node (lf 125905692565667) (lf 1026937276964864197) (lf 136905372803301) (lf 116559507521576)) (node (lf 7315267629) (lf 14027432139) (lf 9298240007368016167116) (lf 131955623329876)))) (node (node (node (node (lf 145140367032329) (lf 131957099724906) (lf 145140367032329) (lf 145140367032329)) (lf 4228243495) (lf 14027448519) (lf 110620845065368920025317422)) (node (lf 87421443301523) (lf 66524279119913) (lf 122610379350171) (lf 69826371108926)) (node (lf 4228112407) (lf 105015911309471) (lf 6913024067) (lf 3277107)) (node (lf 100617059377319) (lf 43985364631560) (lf 495455339820105770) (lf 139650057355316))) (node (node (lf 13825851550) (lf 132503030849705) (lf 132505178579145) (lf 9372026984762366017710)) (node (lf 7969714099905612644488) (lf 33539064487979) (lf 6241820749) (lf 17047683312)) (node (lf 1297054836638056472) (lf 6644359235) (lf 129757943210180) (lf 3228003)) (node (lf 8560118009301034123428) (lf 1663051) (lf 59930565189677) (lf 125356808634426))) (node (node (lf 29138736029715) (lf 29140480991253) (lf 51132995510293) (lf 811059)) (node (lf 120409073885339) (lf 33539064504365) (lf 1135028616763637916) (lf 3293453)) (node (lf 29139809902627) (lf 125907571876035) (lf 16040911015) (lf 109961363914776)) (node (lf 129205167055019) (lf 981897982156300482) (lf 139104127639781) (lf 2080894))) (node (node (lf 117110136283283) (lf 279253966913945638) (lf 6308904982) (lf 16711884985)) (node (lf 10537361557) (lf 851282596235411612) (lf 140202699612367) (lf 3195163)) (node (lf 125906229469349) (lf 5302198343) (lf 136904835899561) (lf 131952670539816)) (node (lf 11879686315) (lf 14027432133) (lf 1957999) (lf 126458467762266)))) (node (node (node (node (lf 13423149193) (lf 136355548954736) (lf 13423149193) (lf 13423149193)) (lf 11879702695) (lf 16040714443) (lf 132507192090831)) (node (lf 100066162573463) (lf 101717107974297) (lf 122060556427418) (lf 17114718431)) (node (lf 12819112095) (lf 140200551833775) (lf 1876069) (lf 3350935)) (node (lf 1035927981531660455) (lf 119311039013061) (lf 130307900137643) (lf 116560447045686))) (node (node (lf 5570207763) (lf 131953275027624) (lf 696403) (lf 62129789829168)) (node (lf 7969822190145161560200) (lf 279256166205636634) (lf 8389369885) (lf 3195139)) (node (lf 10805805208) (lf 13624729795) (lf 1062977070777794724) (lf 3342701)) (node (lf 8560118009301034107016) (lf 12175256455500821782594) (lf 62129722662989) (lf 136351925076026))) (node (node (lf 29139004497941) (lf 270245118056103956) (lf 50583239688212) (lf 2040039)) (node (lf 120409073868947) (lf 68723570860061) (lf 6376087631) (lf 3244303)) (node (lf 55528894308389) (lf 117111747322053) (lf 136904835916005) (lf 131951596797976)) (node (lf 1053944579064430763) (lf 5167996997) (lf 139104127639725) (lf 131954818023496))) (node (node (lf 117110136348821) (lf 12416639143) (lf 119311307448473) (lf 8389492828)) (node (lf 12684894365) (lf 1135011022027194524) (lf 139652943790238) (lf 3211553)) (node (lf 1026919682362613922) (lf 12027736546106405347394) (lf 132506789159081) (lf 100067638165556)) (node (lf 11879686309) (lf 15906611405) (lf 69826572574823) (lf 139652607492186))))) (node (node (node (node (node (lf 141841429446674) (lf 138553766936676) (lf 141841429446674) (lf 141841429446674)) (lf 8707709976289488486564) (lf 7449747535) (lf 69826438324327)) (node (lf 1677910035) (lf 1515577) (lf 1794139) (lf 16980353213)) (node (lf 8117414157133615939732) (lf 69823216705583) (lf 6308888608) (lf 3309861)) (node (lf 56628540153895) (lf 126457260597442) (lf 9150666052578913616040) (lf 119858847760436))) (node (node (node (lf 1679533) (lf 139654889193596) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 1712209) (lf 140203907735727)) (node (lf 252219172996694036) (lf 136901614182553) (lf 6241869909) (lf 17114833137)) (node (lf 12819095703) (lf 1144019321196232862) (lf 55531914428452) (lf 3342663)) (node (lf 101716168335525) (lf 128107668906121) (lf 129758144315562) (lf 136351656640566))) (node (node (lf 5570256915) (lf 3959873587) (lf 680003) (lf 16175177961)) (node (lf 10404224882845128286226) (lf 105015911211163) (lf 139103053766869) (lf 3326211)) (node (lf 2886000675) (lf 55531042021443) (lf 60480052543558) (lf 3187075)) (node (lf 102816082665643) (lf 120410282221763) (lf 68726792429613) (lf 1785946))) (node (node (lf 10182981046451145187346) (lf 103366442524836) (lf 120960776315076) (lf 139654621610166)) (node (lf 6241361947) (lf 103916399665325) (lf 778271) (lf 3195157)) (node (lf 99517145063587) (lf 1026932878649893058) (lf 132506789404841) (lf 100066832859176)) (node (lf 3020251173) (lf 6241755205) (lf 139104396091565) (lf 125358553464916)))) (node (node (node (node (lf 13020446866) (lf 136354877866086) (lf 13020446866) (lf 13020446866)) (lf 3154468903) (lf 7449731143) (lf 69826438324271)) (node (lf 3691175955) (lf 66524279136297) (lf 414381199000682522) (lf 8523726942)) (node (lf 6375612447) (lf 11732412989545260630046) (lf 6778806339) (lf 3244331)) (node (lf 96218610196643) (lf 44535120453701) (lf 59930565173291) (lf 131953475846196))) (node (node (lf 1433759) (lf 1369121227842879528) (lf 7583965257) (lf 140203773485263)) (node (lf 119309428007061) (lf 1531963) (lf 68725718605909) (lf 139654890193136)) (node (lf 1318945) (lf 5033730115) (lf 130307766132901) (lf 3342673)) (node (lf 128105521160357) (lf 8560262138234951729288) (lf 68727060930667) (lf 109963645616186))) (node (node (lf 10403111059) (lf 1482805) (lf 1744981) (lf 16174948529)) (node (lf 120407194837147) (lf 103366643761306) (lf 139103053717709) (lf 3195149)) (node (lf 11476983971) (lf 11953940561512800755778) (lf 131407277777063) (lf 100065759117336)) (node (lf 129205167038635) (lf 129206509461699) (lf 139104396091627) (lf 1966192))) (node (node (lf 117108257235091) (lf 1499191) (lf 120960574849172) (lf 2039993)) (node (lf 6241361941) (lf 139100906021021) (lf 69825364451407) (lf 3227927)) (node (lf 125906229436579) (lf 1630279) (lf 132506789388489) (lf 119858042454056)) (node (lf 4094009381) (lf 13758980293) (lf 9298240007368016167084) (lf 136353669906516)))) (node (node (node (node (lf 110512261243017) (lf 136355146301546) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 14966989007) (lf 110621361578709332567638062)) (node (lf 100615985504407) (lf 66524279119897) (lf 121510733373595) (lf 2089199)) (node (lf 6375858207) (lf 140200551866551) (lf 6913024035) (lf 3277117)) (node (lf 127005338427555) (lf 43985364615176) (lf 495455339819909162) (lf 102266795671606))) (node (node (lf 1204243) (lf 132503030833321) (lf 114912791199944) (lf 9372026984762097385646)) (node (lf 7969822190145161576596) (lf 33539064487963) (lf 8389369941) (lf 16913465584)) (node (lf 88521357631641) (lf 6644392003) (lf 129757943210148) (lf 3309923)) (node (lf 8560081976655523119240) (lf 58829979623499) (lf 68726792478797) (lf 126456320278586))) (node (node (lf 46730922074131) (lf 270246767524986916) (lf 50583239802948) (lf 679987)) (node (lf 102815008776339) (lf 33539064504349) (lf 1135028616360984732) (lf 3326221)) (node (lf 55528894275619) (lf 117111747289283) (lf 15503777959) (lf 125354526933016)) (node (lf 129205167022243) (lf 1053955576194228418) (lf 130307900350669) (lf 116561655005256))) (node (node (lf 99516339658901) (lf 279253966913945622) (lf 5503500310) (lf 16712016057)) (node (lf 12684861595) (lf 1135011022429913260) (lf 140202699612319) (lf 3244315)) (node (lf 125906229502117) (lf 6912811079) (lf 128108474212521) (lf 136350717116456)) (node (lf 11611234469) (lf 15906513101) (lf 62129856929895) (lf 131956025983066)))) (node (node (node (node (lf 630813) (lf 138554572243056) (lf 630813) (lf 630813)) (lf 12819243183) (lf 14966972615) (lf 132507192090799)) (node (lf 100066162565266) (lf 101717107875993) (lf 999920078253801626) (lf 17114718399)) (node (lf 14966595743) (lf 140200551833759) (lf 59930162520133) (lf 3178821)) (node (lf 1035927981531652258) (lf 128107132035269) (lf 131407411765419) (lf 125356540198966))) (node (node (lf 1812127763) (lf 3691421747) (lf 6107603027) (lf 62129789599792)) (node (lf 1269787) (lf 270248416591036442) (lf 68725718556749) (lf 3219847)) (node (lf 1335331) (lf 111063963566275) (lf 1892455) (lf 3162479)) (node (lf 1400875) (lf 12175328513094859710530) (lf 62129722662957) (lf 138550948364346))) (node (node (lf 46731190542357) (lf 270246767524872212) (lf 121510599237829) (lf 2039991)) (node (lf 837756402579759250) (lf 68723570810925) (lf 8523604059) (lf 3260687)) (node (lf 55528894341157) (lf 125907840344261) (lf 128108608659657) (lf 136349643374616)) (node (lf 1053944578930204834) (lf 7315497035) (lf 139104396091621) (lf 136352864600136))) (node (node (lf 810733705035423890) (lf 12819292327) (lf 136903762026649) (lf 8389492796)) (node (lf 14832378013) (lf 1564735) (lf 139652943691934) (lf 3277089)) (node (lf 1026919682631049378) (lf 113812943986883) (lf 9150666052579048063176) (lf 102266661453876)) (node (lf 12685025453) (lf 8707854109071898132676) (lf 62129856897103) (lf 126459138850916))))) (node (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 5302214727) (lf 61030076833871)) (node (lf 2080579607) (lf 31339772813353) (lf 51133398278171) (lf 139104060407996)) (node (lf 1302559) (lf 69823216705567) (lf 6174670880) (lf 3227943)) (node (lf 56628540137507) (lf 126457663258823) (lf 1925227) (lf 125356405981236))) (node (node (lf 13691617436) (lf 16040452263) (lf 7583965263) (lf 140203773485287)) (node (lf 252215324504653832) (lf 1116994424628740264) (lf 6241869901) (lf 17114800369)) (node (lf 14966579351) (lf 1144019320927797406) (lf 486444291670442020) (lf 3162443)) (node (lf 128104447402149) (lf 8560262142083443769540) (lf 130857655943338) (lf 138550679928886))) (node (node (lf 3025491222364862709779) (lf 3959840803) (lf 679955) (lf 16175145169)) (node (lf 10404368998033204142098) (lf 104466222637226) (lf 121510733455517) (lf 3350935)) (node (lf 6644129827) (lf 55531042054213) (lf 60480052543526) (lf 3219847)) (node (lf 129204361732267) (lf 129206375243971) (lf 110016382146554406048989228) (lf 1867876))) (node (node (lf 10182981059645553156114) (lf 103366442524820) (lf 990910679573102740) (lf 2039929)) (node (lf 2214830101) (lf 103916399665309) (lf 8523604047) (lf 3227925)) (node (lf 125905424130211) (lf 1026937276696404162) (lf 136904835915977) (lf 102265856147496)) (node (lf 7315234859) (lf 7315497029) (lf 139104127590605) (lf 126458065109076)))) (node (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 4228243499) (lf 7449862223) (lf 69826438291535)) (node (lf 3691241495) (lf 66524279136281) (lf 423388398255423514) (lf 8523726910)) (node (lf 4228112411) (lf 11732696719070832476190) (lf 6778806307) (lf 3309867)) (node (lf 100616656707747) (lf 43985364631620) (lf 61030076801099) (lf 136351522422836))) (node (node (lf 1695903) (lf 97318524526761) (lf 12396716465226540220488) (lf 140203773485231)) (node (lf 119309428007049) (lf 34638710399019) (lf 51133398294557) (lf 17047716088)) (node (lf 2214846489) (lf 6644342851) (lf 128108474179749) (lf 3342685)) (node (lf 128105521160329) (lf 8560262142083443769480) (lf 68726792478821) (lf 116560715481146))) (node (node (lf 84672462880915) (lf 31339638579221) (lf 51132995624981) (lf 8892402629997261095088)) (node (lf 102814874558611) (lf 104466155389082) (lf 139103053717661) (lf 3244301)) (node (lf 93469629776035) (lf 112713432342723) (lf 15638257831) (lf 102264782405656)) (node (lf 102816082649251) (lf 129207314800843) (lf 132507057873101) (lf 2031736))) (node (node (lf 99516339626131) (lf 31339772796951) (lf 5570617367) (lf 16712016089)) (node (lf 6241624093) (lf 139100905971885) (lf 8523604047) (lf 3277079)) (node (lf 99517413531813) (lf 4899528771) (lf 132506789388457) (lf 125355600674856)) (node (lf 7315234853) (lf 14832738507) (lf 8855504637150434525356) (lf 138552693194836)))) (node (node (node (node (lf 11275534473) (lf 138554169589866) (lf 11275534473) (lf 11275534473)) (lf 7449600047) (lf 13893198023) (lf 132507192090855)) (node (lf 100615985488019) (lf 66524279021593) (lf 122610245001371) (lf 2089183)) (node (lf 10805829787) (lf 140200551866543) (lf 7181459523) (lf 3277119)) (node (lf 127005875298467) (lf 119310502125765) (lf 486447590205374506) (lf 1490998))) (node (node (lf 1543675923) (lf 97318457409704) (lf 131955422773452) (lf 1974385)) (node (lf 7969822186296669536392) (lf 34638576115739) (lf 6241820701) (lf 3162371)) (node (lf 10805821596) (lf 13356277955) (lf 127558718357668) (lf 3195245)) (node (lf 8560118005452542083208) (lf 58829979639883) (lf 68726792478765) (lf 128655343566906))) (node (node (lf 46731190509587) (lf 270246767524986900) (lf 50583239802900) (lf 6577340466)) (node (lf 120407194820755) (lf 68723570860085) (lf 1826911) (lf 3162383)) (node (lf 29140078370853) (lf 125907840311491) (lf 1071984270166769830) (lf 126454038577176)) (node (lf 837765199746654370) (lf 1053962173398221003) (lf 130307900350637) (lf 125357748158536))) (node (node (lf 117108525703317) (lf 252231819058266134) (lf 6308806678) (lf 2072701)) (node (lf 14832345243) (lf 1135011022429913244) (lf 139652943790286) (lf 3277083)) (node (lf 810742502202319010) (lf 6912794691) (lf 136905372803273) (lf 138549740404776)) (node (lf 12684992683) (lf 14832738501) (lf 69826572574827) (lf 136354072559706)))) (node (node (node (node (lf 147339658756124) (lf 139654083887216) (lf 147339658756124) (lf 147339658756124)) (lf 11745452199) (lf 16040714439) (lf 132507192058063)) (node (lf 1253401) (lf 101716973658265) (lf 120960977551514) (lf 17114587327)) (node (lf 10671579287) (lf 860289795624386718) (lf 59930162520101) (lf 3342661)) (node (lf 1384489) (lf 128107668906181) (lf 130857723322570) (lf 126456051843126))) (node (node (lf 3422740499) (lf 3959857203) (lf 5704933443) (lf 62129655382064)) (node (lf 32437539397651) (lf 105016045559979) (lf 68725718556701) (lf 3227907)) (node (lf 2617548835) (lf 1613893) (lf 61029808365639) (lf 3285391)) (node (lf 58827831861283) (lf 113813212455107) (lf 68727060930637) (lf 139650460008506))) (node (node (lf 46732801155093) (lf 103916265447589) (lf 121510599237781) (lf 2089191)) (node (lf 981871590655615122) (lf 68723570810909) (lf 6376087583) (lf 3293455)) (node (lf 10773132750418941878306) (lf 125908377215173) (lf 128108608659625) (lf 138548666662936)) (node (lf 1053944579064422562) (lf 5436448837) (lf 132507057823949) (lf 138551887888456))) (node (node (lf 954848893111279762) (lf 12819292311) (lf 136354006204616) (lf 8389361724)) (node (lf 12684861589) (lf 34638576148527) (lf 6376104017) (lf 3178789)) (node (lf 1026919682631073957) (lf 127007083520195) (lf 9150666052579048063144) (lf 1474612)) (node (lf 12684992677) (lf 1695823) (lf 62129856897071) (lf 128658162139236))))))
set_option maxRecDepth 524288 in
private def p2362262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d427dc02d09f913de27d802f09ed266e32186450b3d26662d685b90ffd265e06e849e932b0d641e8846d0b3e1cc424f85d5104d1e163ce87430ef51c6e38d87850cf5264e3d884d308c91ec6235810108c91cfe261873e8f0b19f416b84a90f091cde00387368e8f244433d85b90f0d11be28481850cae152423782768e8b167c39885f08e53052c394474382b621da39fc491098e1cc4013473780e61cd6134826703fe05e238dc71b0cf51cce1e8833c8e63167c0fc85a68e5307d40bb471b89521ec2389c15910e5007e38d801e800b1c6c002402b8e6200aa361c7310d851b2639886c88da31cfc36846c58e7e1b12360c73f0d8114663a185188d7f1d0c35f47038e861c0a376c7430dd91b9e3a186e68e171d1c39b47098e8e1ca2380c7470e151bae3a387008dcb1d1c37246df8e8a1c2236ec7450dd5146639985188dab1cd428c424b8e26092a015c6df00551b4636e802a803f1b5400f46cf8d9e007a362c6d1003d001636280048d871b0c00246c18d82001235fc6bf00090c3e2fd830e841317d437041e383c6082249dc3ed1275264608184d5131f009417d498d879e16924c5c3cf0b3d26261e784988c530f3c314859e930f0f3c211497786121a3a36cc59b093d1b360b885348b6f25e4305802b0db21d1c36689770b6e16d400f49858baa167c1f685329307048c16449818b9e1744013497f839a0b1a4bec0ed0cfd1b5e36b802a92f707e40ec497989760b7c33f49778cfa19ec16f82dd0972007a4bac217042a09ca4b9c0ed04ad1b4e00f87310da525c6275844308e125be2d6867c8fc712a43f146bb8d76001235ec22d003e1af4388496d802a02c24b5c4a90cf525a60fa82c692cf17ec4714717830e14542a3430f8bfa17fc0158717061d259626e89638c0a1a324b0c42f108b2114015495f89ba1a324aec1d5058d256e22187e292b30d7429948a9859e0b1c07a88548bdb178445445eb8bd600942f647218e8a1c824abc24506060aea4aac83d0f2d0c8e01180210bdd0c86191802d0641254e1ba847692a3022423b492f897624bc33f494f86162536278869088270e0c209841f0c9d252e26784cd004d2526011802505e5251e21685f50b5a18e24a2c1670a69250e2b5853a928307f4179493f847e08f43ca493d8a12142c40446d78e8a1b5a49dc33907a91cf63a2873c8ddf00ac04886dd0e7e1bba49cc23f04a924de11e885c926b16bc33d4933867e1482498c509122d24be0748502925b144430288fc9257199c355492985fa1a3a1c8c0110721249e1ba8925885a0e3a491c1730abe14da490c5ab11d11b6e36d802a923f0dd423a491d8ab214ca48dc02b0dba1cfc37e813291cf002406d88e69233128c33d49178b72148248ac08308ed244e2d4853492230b5c33f490f85a219fa486c5b90cf5242e31a859e921317d42888544920f01cc1354905854e01e4155490382b621ca480c5a90a4121ee43d802a91ff17ec34648fd830a151a47dc42d0a0123e621d88c491ef0db41d448f5811211ca479c5f30c9d23c621d845491df17dc34648ed85fa1a42475c43b08ad04be097850491d3142c29148e787aa1282472c6050a89238e271868c8c7f10b431f48e18c0a151a46fc5af11bb12d433d48db89461a1a46cc5af0cf9235e0c2854891ab10fc220884891a7142c2d883490a4123461228656919f142c428c5ab0a411aee3a386ba8b33214401543dd8b32164c1ee83ba80b7016c12b488b80be222a466c45f04d51b2e365801e919716b433d48c980be115a463c3470a411ae634782fd058d1ade35c86b6918b0dd423848c380be095a460c02b0c261b7c39887408e4f1d1439342f786720fb41b442f585ee008417a43f587ea0fcc29948bf87ee0d8a45ec3f706d1215e2658856917716a429948b98606225245bc02b061a1c5e36e873f0e2d22d60b9856f0a691b86288840586ea1512201c40308091b1e01586c70dc122ce16b82ba916310b428248af8886136424548ad8caa1162455c60f0d1922a62ef8026914f0d7c29945e58bc61792452c5090a89228e1ba88a18a12152244fc225006522762738505080b101434645e58bca009a44dc35b08c91bc63a286f0913304a419348978d22103c34746f38e8e1bca44ac4e30d21224e238840d0d192246300868c911f0ba4164488d84c614e2445c43b08b122261aa8464910f17a4013488589ae1a42441c4dd0d212206254867e90ff142429247078e861c1a43ec37908e2103c2a2487b8db61c8e3a1872290f3128c2444877847e0b5c12a4875868e1492439c5090a45082610481c090e314dc29a83f90bc2009a437c50b0b5e1642436c3f1093d21ae047808d106d21a6028845690cf054429c486582060b22431c2c910c304a424d485f81b6126a42ec08904e9216e0c2827290b314e4299857302ed211e002815d108d215e264802690ab16842d3820310a70fc401348518db2213e00f86bd8d7a1b32426c5f50a8d1ade35b800490970f442d24849800a211e00f86b70e8a1b2a422c6d70e8a1caa421c5db0bb2009a420c3cf107f13cc24c483d86061a3a41dc37d10730f2c19e4837830e062441ac00500561aec3a386d890671b6401548318672167a417c07908d520b60b98536905720a43cb882b051a05cc3b4482b850a0994414c79705161dfa413c0f3004d) (ReplayFast.packedGroup 6 0x1a1c15885cd0f950ac640981571001054e262829300b6235404f8a37109e054c3e084830852119419f89f882a728dc262829300b6235404f8305060e08fc397835f08da01444b9825704b2127c16882af02a60ecc3438157056216a41978473102619442cb42b1810a1aec2228657066611c201ec4e30d220154226823f0df61f142218657007a11c4239815b05610e4e008839313d2277a390c691060e1a3411f84430cae11c401e850d0a7e1c8237dc293047e0ab4262849909361bec50089d513d718dc35949d58d22027c4b9846d07da0ce4149805b11aa0c14183868d047e120c1af872f07fe103444e83d508ee028412b825905a2056c34385cd10011cbe01587410e5e20040ad89eb0b62184a397c293065e1f1c34382d10e5d25ce079804b00f91bee1498691060a0c1c346823f055a1d4446a8a0108f61f0416a8a210df628f421486f90a021b5c1f2840d071d0b563488305060e08fc16a897313aa095a51ec84f026610a42824a01898a1194234849b09320144079804b01ba0ce41f68257005e0b441ea89d190861a1a4b9c23f12e50cbe2ee85cd0f8e1f2c0ad85b080ab2804271876913a201543e141578ba61a1a02ac4b709661f3c02f82910d220c14183868d047e235412c815b02a6015436988ab0c16055c19749d193a21f0a4b9c2d512e5274625b87cf0d220c1418388d513a1280650084e30ed21f0c3488305060e1f3c1a180549477174c29c405b847e0b5402d405580be0a4411f88d504b2054c02a4a018ed2138c3e187cf0d220c1418388d513a20a4c5004a3985b219f40f382b8946f0c1c18288328727100c2068392946b17143894a3387d610d23f1c4b50fc528c64e2891093ab0d0c28186d701ce2752517c0fd0175287e2548910943b045427088328dab08fc49c82b90d1e07bc36a4739847e0b5c488897905761a4425c84e914390246206804188ee11c4020809089cf0c14183823f05ae139c48889790cfa24e412b84b903de014c271884f0d8a1b2c369868d10661bdc36f87390b6e180406385c7057a05540e144e785ae24444bc867d127212e40f7884f09ce20ca4cac3030f4a1d742718305060e0bf4242823f05ae24bc37d89110cfa1a3450f84a3097216a42f985b7109e20540f385c5057a200c05e80c7132a126c24f80350b421064006814d03a20a0c04a803289cf139c1a1840309721c942824a2d8b1a070a515c65d0f3528a61af853a944f11a43f64a25890a0b4e48884b912f20c14183823f05ae24e41698a1d02a6213c36982bd10661c3c27381c30b6e1a32511c35f08c928862718305060e1bec169884e943b08fc16982570d8a00e437b80c68df71bec50e8832943f1bdc37886d10df2139c50ec4030266141250dc10b0a05224e2778892943310342384a1789de22aa504c4b512210d0e2738a0880bb1b5c41989f31422115c22a8349068a1b2c02b86ba80ab1b5c41989f300aa284422b405580ba015436583430d752856287850d0d75284e2718a02942310fc22086ba94170d1c22c49d1941604cc4e846d584221662197c65708b20cbc36a4a0f8dae20cc36589f30692116a506c44100b2115a1a1c43f06861152505c6f90df61b5c4f98a0988061402503c5fb0f9127c63e389f10ad617ec3e64a0583961682501c43b08e5280611f82d500c2095a4fec5f302a2096402889fd102e1ca42d385a10792175c2988027098e11b24ffc7ef067e0d7c3ef842909820e54008813293fb1814331880e93f7175c29c49f980220e524fbc5bb085618e24f5c15b0a12240c30889ea8b63142c30685b08e5f056c49c44c18a0614141f0801f0e5e13024fac419127527ce25b84b3109d235614982d3847e0b4a228c2590ca21144292415782a6055c46a49f18f8e156c3e449ef88961afa4f6c15b0a12240c45589eb8a4a20cc1f3884e93d3129c214850093cf054429a49e58a6e14cc100817687eb0fd421a42d385a6055c12a49e3902610b43ec49e1894a115a2c7c56b0a6914662888656807b1a4418283070d1a19442388473066614fc20682b10db6054c28c86bf0b1e00f22d8c523106616c442749df860e0c142cc40c381862122158c113060a1a3420686d10dae1ba437e89df0916140c06082b093bf08fc25584a70d960b4c12d8939006e0a4403242b1856204cc1488938807b00f42474721860a1a34206887b06f50e36199840108ae115402c838d07be1c824eec23f0cad1bce37980c4800b142428780048e430d3438e87210d6e14541bd472582661b1437e4005880e0dec002872493b712cc1a4845493b3142432b49d78df604ca4eac6f902651bce379883293a7110c23949d18a0622742598598939f1da4149877e939b273414682930ef527363b1828b0ec9272e27184d90ff527261228272938f071c2d149c589521fda20ac415083a0eba4e1c1d511510e6e1cd839f0c9d27064e08765052e1d324e0c28f051a1d224dfc7a10b5e1e724dec5ed004e0d8429c42278446089c0a749bb9302167a4dcc0310832169c39881d6936f107420c833c936b049c04d48e18a2223824d9c9af0f5526c61818796935f267c3cb49a7934e20642d78806935b267c3d188ef0f4126ae2fa85909353048c06e49a79032268440349a5927a268e2d785209343142c29049999332204c2d78800933f0c0c348499d8842)) (q (ReplayFast.packedGroup 6 0xfac21b4b2185ee128424c80f707ee135258fc0ff05f52a9e00a81b8871b19441c649038b72240a4d2c19f154d230e14a88c2807b093401e49378b0e2692474c289126d18ce2d988e88c6318c4018863295af067c36e403d8d1200f251fc50b15ad0cd62ef8a3e800b0cd400249b9884226e2472c51111c929261968a48828f079c0a34ab182962ac258ec06d009d2c6e0bb853896330d7c2364b17848a146258ac93b09312c4e39482c69623001c03e4b0f8d2e1262586c29f04d12c2e0a5817896130ba43434b0788f611a2582c07908d92c0e0ea85a0960301e41354aff8dae0de44a84afd847a09da57dc6110d1e084c57a4af98a12148257bc00900f9141e1f483e30a0d2bd6284854695e716bc28588d90a460b440a882648cdf19bc2324af1800e0372577c69115db044c2394a19897e19fa4bbc60312ed103e2078a1891770cfc45d48ad87a2126202fc2951186017c4564aeb81b60b32574c5af0a4525f616f897d04b92b9e25a88ca95cb036c24f4ae3833a06d2125c6c104952b86448884e95bf0cfc2994049817602e4024809c95bb0a5c00880a695b701e423443b1875e294c1d8433b87120cec2cf473b8abe1cea56cc2e9058d2b5e2d5859093ab20c44ea4ad5820222fc004807e95a707542d24acd84d2099407f8acc95a30994567c2e505ce009a566c203004d0dee271868d08e210341bd4acb83a618bc2d042db8cf619fc2df82db0d952b2616482cf020607dc0134ac787f6040c01349ef889227ba51ec4dd12be11541a48347147a1a441a18501021e085c4b046f3891e122408780e50de52b16236853104d51cee2b285f08b8f007c39d85c6958708f44ec4ac1873e22fa424c84911d52afe1fc8364957b142c32b4abb88f601f255cc9f70d952ade1f683d2956b07f411c4ab381ea0372558c1f503ad2abe0fa826a908f0a2c11e8254821b0d241a28846814b021c239810d014929f602f8a7c955b18ac5364aab86ea2aa622184d908e12a9e34486dc94fb056c53e865310e92a96302868e954710941d54aa1888613642394a9f896a23c254ec43b0cad2a6e21d84749533144c28a86be952f126454ac4210b3d2a4e085810d0d212a4610e8238951f0a641344a8d85d209aa545c4ad0cfd2a2618b82c6950f074c1674a858e060582541c1d3062e0b3a540c08f04e9046608c809c94ff136447a4a7d82b6096253dca11106529e61f2867a94ef00e406249f985ba27e238ac0bd05910b8e17186c50e290eee19683ba9437139450d4a75811e11ca539c4b512190b86362871505c129c627a8498929b0c1c4a6489181de03ac47544ef89de2242537c2d70cf9297e52f849a94db074c2d04a6b898a11b228ec67b0cae147422a4a6982b6148a533c12902460b2a286c50d0a1e1ada532c0bb016e046409b4a638b9a167a424ca0d02ba05540308349068a2122530c43b11e9297e20c849e94bb047409b48e982ba23a252dc5d70baa009a52cc07904cd295e1bb83791069295617782f1004d294e19b838892a313844a84a5181ee0b32527c2c903ee0b3a106c20d028a07024bdc2c9059a08844bd4a4d82e614d2525c65304a929261ed834a908f05544234a4785ba171433e4a458a1e090432b4a43881604544194a4184ea084c13b484d8a222132296c52d0a5e0ff2276c4ed115528fe1b0891c947b10f42454a31809201f2516c14103ca070a0a1c14302c1244e0a8891294570e6419b8364944328844194a2582b624823eac3750fa923be34688ef0bf62022443c5e7110d288650a865694030dd44ffc5450ca211c24fec2d909761b2c25c85bf0cf512ee25d82db0cfd0b6616c89f98b8219f24f6c56d114d27ae19c89d587da0d9236ec6dd0efd265624d897308d90e3e1ba838e91ab10ac1f38638913b02f415e46dd807a1f4a1b7c36f0db91db643382588e73095c028846c8e5f0d7c2414721890a272a37ec4c508d1051e0a38a2c8df31be444a46fb8a6a14e42b883628df30c0c48884b5145500f601e84e305a91b7622284708dab1f24368c9630f9513a632d865d0f3d139e05b80b901f204da260c43b08e10cce199837a865f167c341849885ab19744d742d38cc61f220a9c153093100f601e82d3065e0b4c01e82d51461129e2e58532872707dc2d042d585a600f43ba82d505220a1427189950d210cbe50487ec85ab1dd41978a3085a70b4c149876885a700f416982d5143e1db216ac48509ce1a4444b84e912f20b5c488867d09721b52169c03d05aa13741698738865f289444a42d58d22287c1694133896e018447540918ab2177429a405589560304245403d8f9e138c02a844d007a1ddc19784a705261a4418283070d1a267c46a82d5098204cc37c86dd01221b5a197c03d0eee0a4c35584e300aa113446a805b065e1fe4390868d07261a42197c7770526016c22688d5090a267c3d38691060a0c1c346823f0cc6203c455860513da28dc3688817100a213c37e85cb13fe27f429c403d807a1da20a9c123093d00f602a84e3007a054c19744a785261a44182830705aa288425383e18a060d0c48d432f8d220a4c1828307133e0b54510832f0da21bf4099850507c2140a197c68d081a227409986f90dba01020a9c9eb02a613da158c3d10019054e26282930d221a3411f8153081a182c44e84770142095c12c82d102b6) (q (ReplayFast.packedGroup 6 0xbdc5ed8bfe98030bdc5ed82fd067e30045f6849898030bdc5ffc83f00652ff6559868697f700b417b84990d3e2fe601884fc97ef012c5ec4bf589ae0bf419f827c97e710ec28c4999933219f25f5c6dd0f552f961ce83f306d51276011802505f1065e0cb8b4900662f8424e4bdd8a421f1a24ec49d032e2d24019831712762f9424c449d832e2d24019849d0a5e2f7224ecbe109392fa64038819119e207a24ec02d093a001c5f4839f08d22f640614be9805a002c003836500460374061499793322fac402449d832e002c4cb8be90a5e2fbc112803301b204a424e893b079207541b185a10aba15b431a4225844a2fc60e7814e97df0c5c18c803297d3265c0cb82f717d212625f6c4d704f92fae40b85ab10392fa60948033062e2f925f3c6870582127a5f2c4d705fa2eda5efc807175a20624cbc197132e14bc5ef893b17c200cc0948be1168a00ca5f1c7bb0f5e230c3a74be1845208842d04bdf893204a45eec033113e08840a7499780160da417b8023132d2ed62a68525176a201a4cbc99717b704a4090849c932f001c4cb4bd981e603720cbc02f032e00c434c832497af15ac2b986dd0f5a1ed43db8bd584121ee25e5cbcb0f192f4e36e87bc97a31b743dd4bcf82ca053a5e6c39f08d122ce11f88b297971e243c582090f012f260a7866103352f1e3e58b890efd2f1605b80b901f202025e1c43b0fd52f062fa851111f9222e3f5878d11161d6a5dfc7e911c21f9a5ddc43b0f5d151e3e485470a221f2a2a8c4b50fc909f634889a6832f00c40cb8a5f058a1544297856f0ab209f22a8ca5f05821a1c0cb800b05fa0cfc2a885770ac20d941f68ad3107e126426b869117752ef62928ba0977720644128937100d2e863ff87fd0fae2d1e1ba88e4920b2d1c4d34551832e154452f82c1120a2e825dcc9370f95269e4d38824976b1534347852517631ffc30287fc920b297c069802f001620fc1e08365073e0e8c2bd8315004e04dc2348905009225cc0b48ad08aa3065c00585510aee15ac1b34551832e0bf45d88bb50aa2135c5dbc6910fa515460cb8bb10ada190c2a84bb58ada13cc311855097630bdc5d84b5196a21e4a5d8c49f09320b042798ba0975f14944024b518ef22d444034ba18d0e1aba5b9c2a116e523be3ef88ef10392e3e1508264832f19a40cb4a2589c6209249ec4e3103d23be40b8209101d214640583750fb518c640e881710a220122a6c93d0ffe14443fe427d829e09f40cd4197974200bc477852f0a9a297c1af82c5029e065c5c7454d91de14bc5d0854d08322894318849e944b127c2a782c5029d1536477852f174215342ae8a24974b2a7c3f84a25893618c633282c504fa053a2a6c52f1742002c1b1855107da2b4c24e8631058a15340a748ef9742297c16282c1176e002c1e0836501a6009c1e7868705fa0cfc51287d1174a2ec44774ba5903e138c5d74a258ad22ed45d2881d102e20143c88a250eed2e9617e8bb117492ede52f82c10d0e2e8419f8ad309322edc5d448ef91de269a5dbc4d705fa2e925dac16917552ece40b892110092ec627189a6975f1a4440f4bad8a1614925d5c54f029d2ea640e8817119e20125d3c7e50fd2233c3f54ba58d22269a5d0c4f317422e8e32c86b497432e841e08b6e9743127416086868aa314bc005836307da0fcc24e8423058a0e142a8814e973f12d43e14b9d8f1a1e2c467878697370bb40134b9981a603fc1664b9785fa22525cac3fb0b3d2e4e01383c913752e462d085cf13022d0e5678b42971f0894193409d823e013404e4b8d85fe0c0441940c394be24ec24f40c18182030a5c5c2f70755031637880c497130b5c4b74b8782aa1ada5c2c46b0f6201f25c1c193050502a623680a908c90d0614e801b0165019e35b834100cd2e0638186ce96ff0f445a64239837206dc0fd823880230a5c00881a296fb006c23f80b696f71924322820493c310f44f04b798936126406983c9004d25fe175897e96ef1d44147879696eb059c29b4b7382ca09920e8c1d10065065e0cb818f0b052dc6166812101bd2dbe3438b6d85da2dae175802696d30994482826a96cf037c013812105d607241634b658c3618740194b6380da2c1a5b0c1f105c110fe21f8441106d2d7e3fc888310492d762e685a296b7131c261802696b303f42344ae98a162ba20bec1ff02f92d5e100826a949b05cc526853707f22b32464c4e3087612d447189790a0623241a186911526085c48d4b55908616824c1c12913052d4e2848b5182b614925a7c4c3093d2d362d2859f0446075a511c10104cd02fe1af8a230a6614dc3d883fb0402009a02bc00b079a0762023c84f0d76015c05f8046947b257c252843d0bf628f2591c11f16452d2e2d6878a969304a45a24b4785fa22125a2c12109352d0e06982cc968318143c54aa78af62a9a59fc28f0ef529de0c2818702bd123600a848082231234244811114ed2cf621d88d0967704940274a33882228ca59cc09300192cde0ff82c6966b1b2c36f81c088131a443468489042e102446049a38a16268a599c77d048a1dea598c3ef07a92cbe26c8500965b1f343e38a730f85240e3dc87b30ece240c3da47858f66056c3b347658f0a1d92595c125063d2ca6250849901ee0372593c02109a92c963dc85b90f652c8e02680dc924b0d1c49243eb8822) (ReplayFast.packedGroup 6 0x23c221cc9eb06ca0fdc5874337900a1f7c451880e86371f1c49a87ca84f309e42fd85f7101109e64058605102508a647d87c0832f19a40cb421d8a421ffc40089ab0ff9065e114819707ee22fc19c8337058a30c413c852f06a62b0442b82eb043a00cc5a884390d662f9418d4b51917e09e40cb8ac106b2128c17e833f0d4a22546214ac1917e09e41ac835304520b146188339032e0fdc5a88ac0843b088410e82049583128c17e84d501a6128426b8be5158130b625080f709a909e611488bf058a065c251833f04f230ec2628b44858b0ce42d28be110620b142508129185930ee0cb827909460cfc5d34c1b919e1fa25d3c8f1174d2f9618b8c1a976b1e74145878684f3065c13c84c516a308a445f8339066e1abc3238c3a920b14943e34279917e0ce41148197120a215c13c827f839a169213cc9050452065c42b84cb07ee0dac2bd856307460e7c5f288bf066e0ce419f8c3105d630ec5da832700120c4c09b803305fa190c13c827f084602e426b807f04ce1a445a84bb585fa088410e820502a22ed2482c9051641310e47887f09883108c0194905845222fc19c833717ca30ec19f8129120a2f84418861b006530ee18b8319006613cc3118422987315bc2bd836498670c9c618c129187530a60e6854b0b4122fe0cb8699188a22fa465c8151036232c410498789e618b44c34c278cbe15fa612c1cd184718642d048bf832e22f445f856d0d321aca60ccbe1039a16842d283cf0c692e9616284a0863f1e842d687a28453065c18f8be10d322e94114865d06412e960058c2717490c96248859f084218d2114c699063e08a429781971832118c5ad832117c23094614856f18460c92614c2fd0dba22543df4c2584f209a260cc8bf0ada1aca608c1f704d52f8e146885a974b00241e88c2895831a443f088fb103d0c7e5608c11063d2b0634f831f832e310418f498d8202040c135431f84520c7c34c898d06be0bf45608c18965700bc6214ac18cc60c824c6c699032e0c7c114856b18891bee61e826a863f08a4297819707ee22fc56086fb074615b418f86b28d3b1ebc5dd8454863f0fdc37d869d10ae132c330898d18760c7c5fb80311871263661d82fd026e0c7c0188221043a24ec10284a105a2295405e8b230efe02cc49f82bb17c51a761fb86fb0d690ca614d826886371a7421142298452065c18d8491174a04a41948b5b0252263434f89b909f90ca645e800b18490c6e1148197186230cc23184c506a20c6c5958c4916b6308c1944917900620342848916989319743554c23805e00b46248c23140926360e5898d00652cae26285770d5d0c6e0cb8229186230cc1a88463073a0fdc515831b0d3a2d6c5028b2a989304946244c4d898a1ad218ec2d70efd0c6e18e831b1897312c31680329897261c0194b2b97c20c7c5958c498242311e027800c981f273c3e7432997c20ca2114c19704521a6426282fd067e303a622c4c50d5d30c61fb89eb18620d92621c031065131060048339185130fe32f854c987b0b4433f87d0987700bc0908c399276128248bc8031042245c40d4229832e0bdc45e80090452128434f8c11825230425a2cb45175130de2a68c35968a18c2619c2f7117a30c60048c29845212825a2c9970cf50c5647887ee845303dc09080dc832f065c18a8c2904522f845a28359169230c4617cc1d0019308e2a58634968b0c541148be11852065c5a28129183a308c1a9800c98472d140948c29062a2f841b18c2e97cf2b3c135422984522d246148b4517ce307418a8197184627ac24f82c50b4930c642f800c845330a418a819705ee2f6c5728499045230be6158c2d884200ca615c5a3058a127a114c22910620032614c31517c2065c5a28c27825230964dc8032968b0c545f08b45131326240194c2386a200324eac9d50b3d308624c849b13d62fdc5e64be797c20c525d2c2290b3d0c565f383150d0e0b040614315832e0c545f38ba506b2307e0618bff81b600325d2c19717ce2ffc60a82fd17493076019841915c92e9626b833f0d222e944124c1590be2fb424c4bff982a0c5c5ff8c1b89e600ca5ffc317182a217c5f68bfe9833225440c87e1103e08244084779902a1f745a3880c87231f843bc881107221d82605c7d90ee220241c88758928f206441287e1103e251c4084b898d221efc5c4882486c70fb419c83629713206440f8b890f252f9e60a8be7064a00c427e8c0a87230dd41c84c0b982a2f9c605832497cf1a7c5f34c178f961f043e482090f993056017893b17b5304e3db87ad0f6a251c3dc4bf98dba1efa5fac7cb154a1f225f3c66109361264090893b00620c7a18acbe7032e030c06d8bed09320b043438b49062a2fd45fc832697eb0c5c5ff4315862a2fd25f6c33900192f9e5f38b4917da030c5fb86fd073e27ac24c869f18232fe419247858f0a1df2607c895134d2d065a0878898031ea4145879297f7303c2344bed98022f9c17e833f17da2fea607cbf70185303630287c897731f445dc87c6981700c458a4c018d3e3002604c7b504121eb2601c29f04cd30065f38bfb818604845fb849907da0ce45e6836497cf2fec17b8be718012d4640388190a162d42600cc0117f60bdc18b849f05821a1c6014c0790521f3a601c6690d5d2fee17b8bdb17f6300c1924c058f6e1ecc46787b89807)))) (q (q (ReplayFast.packedGroup 6 0xf3c54b438f879e2a5217fca070f9906fe14c82648177013405d86870d4a301458a8661184e1a5c24c83ed127629541ff865f127e2acc01a80bd05a20cfc46182ff11461f2c0df87ad17aa1ed20dfc445037d0bfe49f82ff1016146440942ff927e0bfc1c7851718110e3e40487d913c60e3a28bc6570f96145c0df48c3873e0e8c1af88c2984f126c24f84f31275230e168877f127e03d45fb809d026e230a602c6971809306e15c8c13821e031a602c0bb0d0e126c24c80f507da009c0fb869516a9230e05987c30f9e230c3a8463d91ea1d5a0f5c63d03d618e20e1c2bd0576083c0e14a71819a009a05dc0bb09ea2c54538849b07da2fa634a8c62978f2a7c3c14b1589ea00bc58a4ba9806603445c4c8bf004d0c7618e87aa91471e643d1879f04121e8205dc0bb0d690bfe3cc842d171102ee45180bb1082013429782ff12a31a5c24d42ff8c3231a45578951137902ee02688a306be14bc0618bf708d202ec32f858309062c3417a826b11de304c5e387cc8177013445186970175076e15380b081770d7c2b78559018602f4297833f093224ec330803107fe066c0ed89bd01ba001c01a81df16f60b443e8867d0cfe02ec3288655088a1e5c3e581bf0f5a1d9c3da837511ad06fe15d82bd05fe0c040df883481772ea427f8baf017631543d64baf8f3223143cf4ba9971202ec3d6838f0f6902ee12280ba97131e641c7879e951f31a45478aaf81a20032530c2230065228e45186b483b724ec018802101a2076c0a78bec914701342b68363161d15a649f87c90a320da621d87c28177195c15e858d0f95013602686b30176228c1b4815305ee27ac1cf86fd005e24ec1e484f50ad10e660468a5686d30e6405d88a3009a0da461086970d650da645182f706d212624d6c2450f2d261e14c8b828e9b0aac39a43998176228c61d84d7009a0cfc1cc869717d21bee13c868c887329843ae439d98361f921ccc0bb114630ec26b804d067e197c3318be9135a3012111c59f04461692091c28b052a1d3208cc83d0f3902ee02686ab009a02ec21c81190afa048c1cc839d130e0da427a86fb138f2d6c24880330c5e271a37dc04d017610e408c857d073e0e641ce8987024613d41b4835b08d21bec547c02712a322fc019490d8f3a1e1c14582568df701c4019862f18d200321b4c8bd06d20bdc011802518d9048e02681230d5516160b1814e8247013405d8439023215f4590835b073a0e641d1833f0b0a128c2318b5b0cc222fc6258107024617cc2dd890d100a203c3d387910a12149457a815102aa06040c4854514ae00d400681cb029d16ee0b786fa8247041c0f085a1140a318c0fb81f503e60674006804f04d606c401a8083012624fc1428123121a1ef4402881d101e1e9c3c8875f15f229040aa805b0b76295c36589510dad24364a48747121a1eca4a4c7b912221e3245fc62f038e1682318c0d70019048e0918baf100a1424407412382461ecc3a38800824714942948509024518ae2dc8a6e8b0b02ec21c8119009a15f41cf8b2106b611a42b4c69518b9048e2dc880a823315a4314811913d60d94618859f169e18ac0918032887302ec026833f0afe04642c2846316b6197c2bf84390a9616840fb8aae8b0b02ec02685850afe0e7c08c835b067e197c21c846900e601ec2a58c5a88732f4c36e87b30f0a2c9429441198c5222f41b482f7004a16940a981d1169902ee026833f0232252421c833f0c6222fc54784d7073e11841b2857d0cc602ec4d3449d82de09920d6c7c912ce1f3205dcba9035a02ec5c441ad893a099c0d6826a88730cfc21c894989460fdc1b28569186d10e63188439073e197c2be4631932e0cfc1b385690a9a30d431885210aa10466026833f129215fc4d3866302312a3e45f80c318a211a24eac41b127504662718118929301346134439917e030c23484f517ed01360cb89d511461a9421c8c390af6008c1f68c31093e317c34384d7135201345478948887310e462289d511461a94343864318ce0d6c637ca5517d531b624f89a9000e2d32635c2d7057931a60e885a098cf0bdc2cf4c6583961692631c0cd01ae316e62d802693ab27543574c6191c61f4a62fc49918a2127a622c9eb0b02185c2cf49d593aa19843e8843907ee311430c88bd16b630e4231833f0b4207d40fb826b0f9e273462f87b30f0a21fc3da4c5f8f8e1da43a1877e93ab27541cf84390c32167c1e482f708d21a5c62ec49b104e012c62dca0500193166039800c98af2fdc13549d5887218644ea4c55918a1ed2629c80f118a1f7a599c2bd063a1f4249fc93f166531162b189eb13352fee47087c888732fec4518c3b188a158c21c8c4f989e1f4a628c12317ed313e26b86d4988b2fec4518c3b09ae10e40cb89eb06ca127c011868713522c8c4a4804b151f2a3c4d987d2951f198c2c08299151e069c141411984fa02ec3de83030f4d02ee4df8303188902de05d8737023202da624c80313462052622cc450f6526fe4df879c988b268c3db49bf8f4226fc4d04c3b893222fc17b4c3193d60d941fb849897f710e43574be582b61e4221cc6a50871228e26288bc887310e41cf88a296a313cc27a80329147197c5a884f50fa2228c5608bfa91471f4419f88a296a31f4459088bf1583128c18d48bf89323084017893a91471f2c49b87e50aa2) (q (ReplayFast.packedGroup 6 0xcfc3e887c71346312a040c33f0a5e0d4c1ac85590ade006c23f866104d6027415380b90ad2302a02fc1950672127c069888b1146054c0cb805f09e600cc32f86a50afa15fc1a7802705d608bc34d843880bf1acc0ca895d069e0ce424f80d31116228c4cc8b09073e0cfc4b485650d0e034c52e82d100360024040847f0cc602745f280b3181e017c40187dd0fda1dd43c78a7d0eb9017e3e38bad0f061dfc0ad805f0e911e0e3c1815b0ed52666343835516d525a60ca8339073e313a4aec1950672127c06989691115228e1ab896891171a5c357477997e21e743aa87870eaf022457e454797621a3221cc1c5034e0812202c797051b0a343b4439f82a6145c530439d9742201a113c80910321f6413c8404832b19a41ce8195009a065c4ae8227009a065c2db849705910e761138195009a065c14083ed092e1dbc1408497059e0e740e68127001a009c07f804e873b0a0424b82cf03a630ba140c49f0586169213dc4f501b62a0c60e4227832a01345bc81cd0936036424c83cf032e0b1c42f81ff001a270c1138032832b06541408c4f04f50e460c6822a84f706540268add04f6065c19f884703920b1c1758bb885032b7413d804d032e309c06c8281072215ec4f5883f006618940e7818d046608aa1c8cadd032a1a5c0268197108e072459b88a28503013461380d301b22b74003827b032a0d9c0cb833f0afa0e7c1d1839109ae13cc01981cf058e0b4414082eb004e04dc1ad80810cc202745ce80b3073a1fb421c87a4873b222c1ce805f0eb2233c3aa4281984e03641c884f30066073c16382d105010e4642381c9058e0b44175828193321f4213dc195009a0d9c19f852f15ba001c2a3856f0ada006c4518b0f0d0e0b4417582ed137a211c1b1849f02a60b0c0a7818109fa00c40cd847f04f60a045e283910ef2302c4708bbf0eae1e22587c1950a5e2b742a3856f0d5e228e02686970932211c49d81c900622f222a3c5470d65211e24c849b07da034c0134547809a2b740ca8367032e2c3c61380d30cc204f4297851b07da24ec013803107fe07840e48b0d17920b1c0c0819f0aea0b4417588a31756301c5e58afd047a211c139816102261bfc36b82170a8d2eae40a881b12de208256ecc1f009925a613e80268c53158c2b28c4484fb0bac3434195832a01340cb827d0a96270a13ec195009a2ab4314819704fa16dc1f6849705920b3c0fb802701fe00cc0938c468b6f2b94006427d832a01346148b78832b01341b38add12d2158c2b289eb06ca030c572802502fe00340ca868705862eaa0cacadd009a25a42b18c3113d6054c1b3856515ca197c0068365004a05fc0ca83ff09ae0f6419f89a704fa198c2db878b0f42205c5f2830b06120b7c16e85988b6f1a345f8879d061616da5f8cbad134216bc45e45b78c1a1e1c2db880497cb20543ff878b0ee21e840ad8846832b2fc40ca80328a9f153c0068b0d8392053a56ec55912d3197c35941a7834e08aa45ecbe50eed1fae5e387ea8eaf017c3ab476f83aa0b3a1b3c04d032e0d9c3b783f708c62d6c567896917cd1dbe334804d06ce1dbc1cf8461117a27ac5728add1612197c3574add8b022b740b2800c95bb16045868482937f1f1c4d1c5af0f9522f6297836117cd1dbe0268b0906ce065c19f846915b6014403d8073117a317463a8c670aca31142b286630ede3124410476f8ede1ddc3ef87a715ba1d7a3b7c9bf18f2268c3aa87d715ba1dba63cc7d90eb22b743b84c67809a2c2462d88bc98bb156462dc65f0d5522f61b3846900e600340268367032e2c2456d846900f601cc62d8c5d07da0d6c00c858102a6319c45e883f0d5d316e633852f06c226f45678c5a98cf319c2be8c7586b63172633c36118bb2b3c0138c5b98ba0b1a56ec08915b922f60b28033039e063411982c704c206c21b3c04d032e0d9c1fb88bd159e14bc16382c904d6036c6334b47904a203c40b8b470fbd0d9e026819718b62b94584833f18f20d9c63a85770ace0034569854d132e2f7263ec4b50fd131ee0a8890498f301345848c750ad619643584bf197e200ca63bc0d9006531d6026819718b62c2458786ae98e718645c94c718b3e088c31a4c6f95a60032636c84d0f91319e4138c5d8392003262dc3ed05ee2b3c29782c705922f9c06d882703922fb25a9c7b30ece2d4c3da4c4b93421f2a27dc03109f530de62f8468981b19c460681ff04cd0136334804c981b19c413447638ec623f43bd4c0598be030c49d8bfb805e2fda5eacbfb0f95242e11185171215240e481877c978f12d440e4315896a203a05dc26b04ca0a8c03f404d8176013419f84c517a9013605d804d062a118c251852f0fa2243c1358927863a19fa34ec80f103a249c3ef431587ee14bc19f84d509461a7418a8911131a2f1a5eac4a30b0723c43e140bb809a02ec2c189e38ab21aca2c1c0bb0b0601344f18687181a2f541b08a550d6615bc6024bd5981a1f4c1b487c917aa1f022c1c583009a156405d86b2986b25543d54583809a02ec4f185830ade1aca17fc2ff0d19160e3438c0d0b06266c1f68c6e981b15d41ae8c6e981318144714c058dba1edc3d687b5168e1efa5a5cb4b0fa52f5627188c496971f2c6068c60962b1ee401e878c952f2d2c3c64a958f7a12d43d74a0788761fc24f1c0bb0d5d230e03b84688a2f) (ReplayFast.packedGroup 6 0x142434686110c1e0c343484a61959e297616482c701a628aa0c1c1830c222bd2515c1cd004d28662e18a7915f1278e42b8b7893630f241fe49a985be2862480c01f109e1cb4419842f15261412059c33f120202ca38cc1f516150c365018a9d0876044c01f847104e200ac52b8719048e0c32445c46d08f625ca437c935111621ba4a3c3c5001908be11787d291af01cc236486790ce05d442b815690cf07fc2e9816d14aa0f245a644bf90ae1a1a117c6b30d5e08ac2ee822f097e077c29c817502da215c5a681570792295225fc6af0bba08bc2b7822b097e1b743da8c090f6d12fe2ee88850a7112f625f84bd0d9520be23d882e907f144c2a247df94de1dfa325ca6f10ee16a4433454b80f6251a295c2d7047e0ae2115c52b016506665ad849a832f0dd446285490876089a008c011045e013429c819702da066418b8319045614b660e885e84570dac0194199809a14e40cb816d02ea00442b6822f0a962b3c32383fd12a22b3c1e0816d01b6036416186610ade06640198625001a08ac1e2864b0a59152e1a780db01a60dac013800d078a278a0cbc04d0a7215bc11787291362065c0698699059d0dae2a5883e802315b42b7822f009a14e40a889a902ea05b45ad8a2b05a2098c12f836b0d32128c1678661013a2df43e780110cfe235c40783750fbd0046008880891af19fc40787770f4e144446b436b85861a5c1b54a2b869e036c24a8699058e0764018800d13c70e1c19e49a98ade1ca44d48b5b132226c634c82c6935315bc0ff8699162508be02686af045e14e44d3888512ba0e7442b815705da009c1e48ae518dd0e760ff8c19073a055a442c56f0c861ca42d0422f8d661f4c2b7804d0d5e14e44d38729045e05ac0a488570d0e191c321864905da009c1fe83c113520bf41608885093526a6167822b18ed08be357804d0a7208bc4d3cb0902ea215a117c04d0a7215bc117896982ee07fc589495d87a20cf42cf841f18e1251e5ad846c923f126c24c80d3078a009a487c81712122072445c4a30766126241dc0db10be293c16484a116b6040c1f784d4906311b455d84648fbb20ec00647d9809a14e20cac729032a05da3bcc43b123d1bee30e8a6c8d3b0f3c30d859e8c5323ac33f80eb006e018a2ddc46508da01e42414567800e036c42f807306d6130c0ba8be68a9f05d429c454b87960032297c3cb00650e8e0128b2686d712841f78acf069f0b24166822103b100463b887a1030a0042117c2fd17e9065e0ff82fa832b07fc165404d8166196c059865f0099017e01980d909410136059805f032a13141fb822f06d6158c0cb804d09460cfc5d3854b1061065e02f8195098a215c05983f709460cfc11782f706d609fc0cb422f93c602ca0cac0b3032a08bc31486aa832f158c5d3419580be065c1d18b5b06b201341a7805f074602cc1ac804d16b614bc0ca84a101b6153a1d1c0b30aba0e8a249c8f10fcd06b60d687d28167017c25180b30fb910e64d887d283b7006c0ed43a3832a017c1fb836318590cde56780ba844f1dac0c2879a816702cc32c822683bf138c36a40b380be131435a822700be124c2628b5b08c6131c0ca84a301660024005833906a212842c0833701ba00b41b381df0b7615342c08235067e0bd463d820486cf18644184337832e0654113805f07ee124c51580b306720d9c5ad83510b0208d425084c5094603640198625038a10e411582d103020cda1b3c6230c8e108a059c227032e198402f845d07ee124c2628b5b08c6131c19f804d06ce0d9461c8ac90746036c24a80d9013a09fc09b80b3181e00340e482c705a207fc5f2814f03021de2249c05f098a2d6c2518197067e0d7c1ac804d0ace1a7452780db001a0724249456780be13141ac835f032e089c22e804d0a5e2d6c23184c707ee128c19f856f0cc22b2400d809d01b6125406c827f026e02cc00681c9029e0b1c0c082d1181619fc3ef880f06ea14442a44561831a16121cec34f04fd089e02f84c5044e128c1ce83510ac20c6c5a34561906217cc630439d80be13141138197067e01345dc8b5b039a0e72113c05f098a128c0cb835f06b20134113839d168e124e48782c6873b2d6c2d2834f892a293a113c35916b60fdc0e48bff159106560ca86590df5065602f84a3067e06542628582832b065437d805f09ae0fdc3ec84fb044e0dac2b38325069d089e37d865b00be2d6c24983510fb20654251899d111615344778227126a0e72249c05f0926065c2b0488b80be124441885a3039a01323ecc1950df6017c24884d70ab626742cf834e8ac3293c02641958df61a9c02f86fb0ad60fdc2bb836b098a2d6c23185790ac2124c0cb833f0fb2293c60686dd032a2f4a37dc05f0df6128c3eec33f0b051bee3ee805f098a222c37d48a386361f42445c359045d0cde33f83368fbb1bec02f849110620e3c11185f3006613d43ee84d709460cfc3468c428fbb017c2488223071e00cc27a84c50d561f6602f849113351e0e49387d08df7017c24983f7032e2b240264569896a1e6a1a7c33f0cb61bec4a38571134d06563db89370f65017e33481950672017c24c40819566315a008c7d90ee200443ac405f832a0ce4004805f0102127c0a98bfc854f1f1c3e588cf0f99020635a86af032a0ce40a9839f00be002424f89a901e22acc62f8081045f))) (q (ReplayFast.packedGroup 6 0x9ee35288a2843f00743528645009a03f410f817b0fa20c6c54a85510fbe16bc3c58a090fd105ee3e8831b08da0144330817b127e19e44d1890c843f128c45140fd8c8a03f20d3c317138600320bdc7df0f5503f607e804d043e007430c86a50c8e09ec17a817b0b020d1c27984f50d3e29f41ee839f136200cc00681a7004e01c423641a78c921b940e381a687bb13d427989c6868f09ec32380fd009a007430c8347115a126c4d883dc82f70074352821f04f60bd407e804d0c3215ec23784f309ea29f40bd873f073e00cc12e800d0dca009c068807108ce041423d81388dcb071c5bd446f81fa097413d804d003a18641a388ad09360f7663183a397ee11b21a3c01d0d4a087c13d82b189461e0a13dc01d01fa18641a384f309ea0ac413d839f15750ac61588b5a868f30941f140fd87460d1c2bd821f003a1a943e083dd01fa135c2378b9f124d11be40788f90fdd0e7e1e8839e81fb186434e859f07920f4407e849b18c62ea457d40fd87a20f24251849509aa040407e846f0106013c0958afa88df249c40787790fdd0f7634c801c87470074352821f003a18646128699074616840e98b5116f10e8e4c882c703a62d4430c89c30e5a0e4e41d800c868f0074352801d043e0d1c4e78661127e1f443c185510ad21f242848a9d08de1daa1a3c01d0d4a087c1a3801d07260f7406989508727264400e86190d3a167c5f783ef14b90d1e00e86a5003a0e8c1a382f50c3228140bd802516f6071c30c86970d3a22b424d8c6300650d1e612801c856307342d0421f8c8a087c02682b1068e0d26010854a868f00741a3802509860f721a3c0270c320d1c0fb8854868f05bc502859f04d60f4462c42b1843e160412e82b10692009a158c01d043e18641c986610b4207d45b4421f8c8a0d1c00e8619043e0ac4011802115a61b942bd8707001a01bc557800d0936013c26b8083140611dc3ea87e68dcb007430c821f056200845698023068e1b94383801d001a01bc330874c8dcb0ac4010801d0c32087c5698023068e1b94383ca7d09ea318c24d46e580ea2abc006849b09ae013c0418a030f850ac61a3801d0dca31cc30c8a0502de1a742d0859f117e07dc15846e5803a186402683470b0228d40138a050d3a16842cf88bf03ee07d4158c3d1001a29b401984f50935087e1a3801d0c32087c011802101a629843898a83063230ac0ea852d0561087e1a383dd041a087a1eec04d07ba009a10fc347009a160451a8027003a186450281cd05ca087c425800c868f007435287c309461b9447887c1068e1f1a380c48107511b962bd801d07461864372810102061684585826a8dcb0e8c63946d980ee2c1a105c5ff15ea082c31d405b80b61b2a302c0590219172662f846c8b8b1424439810d0a4116ce21d89dc8a0f1df414a874e843f0734575414d843e05340ce44b788f61192248c0d30db21c4a22dc3c1078a0e2200ec01d0d65114639883e2888323d43d444298e06057a1cac47b15b508be2e78900844305e40a5876683171914343401d803a1f4a0acc221059105160e282c68147114432b401d845e1f1c3e4801d045e05642a6819f090a028c0c58605028a258a0c5c01d0f95028e0ac857b0f81007627186af02b208bc05187c70f92062c2e6804d003a1a1c23686470c8603fc4d88393004d00762bd801d03161734026869105fa0f742e2418b90ae124434685f30e61028e27186af02b208bc3e387c90af6028c0c5801d8b0e1f0c34888ab0cee18dc3d58a370dca1c2c00e87c08147173402684c50936126434388ad08da0f24321882718c60bac5fb401d8a1221d446381ef13e614241a38875118e115422d85c90882284400e84290a0e05541ca80a300c5062e2e6872d13c60bac11a818a88172bac00643fd888e195a1eec3c907f908362e884b6831707345758a78828b23844728aa50426102c5218371022a1b6c38087090e0e0f740a2818b060608342d981e50a451276172849c87fb191c1fe491f923e003257ec67b14de2a5257dca7d00192b7652386ca94fb1a7453e4ad380162dfa55dc00d14fb00cc30e8c6894f300340b181cb0409288e1e8873092030f24569487f90762cec01947678e260f242d2472d87a21a7437d805e8e57288c01347139686009a25bc2e5046a07340b78204825f007c427872d025d114e30783790a8904be419842f025d05660ac87ce87c72d6c5bc4159845e16040ef815904ba1abc26285cd009a1a1c186846d01fe009c1758bea86932d6c2a5807b179909762e783c908660d6c26183fc8307126c45688d708da318c5ec41598f92138c11781df0b02060c3e385cd009a09741c5863702b21dac284868d115618441a484a3096612dc18689010dba07843b3802705da1a1a0acc5cd009a1f0c12e838b0d1a18440ac425d8b9a0f2421984c907f9056645585090b9a18dc1a484a3096612dc18689010e2605640f8887f08a6273c12e877e8693140c2808a930dae1cac217834907c6148251ac3c9143310cc1fe45c594ba25fc5cd430d94aa1a1a0c1c4e3045e16041c5863703061f944028551125e237433f868d115614040f8861107c624020c1c4e3045e16041c5863703061dac3bb892f1432237457d88ab0b8a24020c1c4e3045e16041c58637061a1fbc50c892f146a060c455890094db012c135430d89c6) (q (ReplayFast.packedGroup 6 0x6b644289c9035904c6098850293931a8c4e44a1b8632286a0d3c1a701b62a0a50dc0d90ede00b427a81ed14130f4402f41a78c5e074c0d383d10b4d27263e88b2d110b1aa43bf87d10d4e1f4c3e187c70cce1ebc15687c9096a22144e3ca1b1129221650b889511c6085c45b843b15850e6604783988457174c4338885045614e24d8c8570935086e0dd81b70436067245dc43b096a19ec45d8454935f1da45e087969357135c4d787d2934b0a745c14991900e174c40c410581a204124c5c5d311ea21ce55885a0888311043b045c5941a1712222c4450cad213e4ed8873109e27cc030c06108ad21ce2de815d10e5156e2ad899085b70b6416d495581ae262a130c00712a906be13081ae8c0b18dc30245b18c1616c2023ca11008d26462b88bd689231244013487f81b621fa4c5c70b175125565b380e08e0313143804951849a26921a0c463180902d61a080b4926f129459746d9898e1b620d3c62f034d181629e8604924b08fc6354901898a11921edc24d180d0e0e20e838280af00c402b43bb87b60eea47cc46315a923de19c8ab691ab080c563434d91aa0d3247ac5d30a691ebe3d787ce91a3172c34e48c78072070a3f4c5d30a661fa429a488d8f5610e444a488b8cba2552442c5d310ce14d243ac36d154521a631e879e90b70fc42f7484982ea14d241bc3f70a6520ae13c88e28fd30d8c3f3c223156216923d7c7ab0cb219743d747e585121d4203fc04b01e601fa3eac7ab0f5f1f4c45c87968e870dd449241a38f8e1e5c3b4818502b6068a396c009037e1282143c2870e85191e40085fb100d18c61fd85f08c0b09e42fa88188b6707ec0fe826a816f01e4151847d016d0176334805c8b072d043c9454f9762201a237c8ad0c62126a1d2c0610c09098642b86830a9d06fe20d83d4835f11b41a48887031b2234343405d803a00440c6805d035e19843e687c90ed21e5c5e087ca835f15d460b4067898a0e8a02ec0110afe06342a6857d00ce00740d7805d093219841d981bf0f561f2c2c185b30876195c122879f0faa1e720dfc499187611bc232846d005a0e943e581bf0d0e098c1308ab50362060463687cc837f0ecc2d4872d0f9901760d780110afe019c42b82ef02de06fc0f084c50946063402e8ba68b671f943ea87e680bb191c2a687b30f6a1ee43d787b70f2a2eec2d583450bea1c5c105884d10fa017443584e508e506be008818d0afa00740d78c3b09361c0433085b2835f019c26284a3002206345d381af0f661ee43d787b70efa212449043cb805e00241e580dd09411f562fa8a3e8f3709543bf476b82ae126c0ff80f5004d06360338011031a15fc00e85d3045614e443387290d3f1a542d0418d80ce063411585d30d3e14e442b817302ae0bcc07a849a8e03222c23246478c8e1954122826b10d21e6a0c6c01d0d2a063219dc5090f91063600e80670ed600442be818d00ce1dac19d85b3927e06bc2d946478f861f1c32387c88b671ecc3da86470f5d0cee330801c835f1f1c3e487c30efe14242d9418d835e126c456884109320f2418688430b360334068800d006606345e741af803a215c26486830d0a05bc0268a050faa00bc21b833b0e660034135826500d606bc38047d5917e1e6632580328ee305bc0df476b898a126c23788ad093203341e4884318c51cb633c87c88e1718b44c5470791fa1b9633087a68d3f05c44fd46798a2226aa325c3cf0e61191e21d89d885f30ddc435412590aa07dc17c411b8236049405c46298b7a148c0f4863a8b072f0c46887a28ad30f245ca4551932e24622a5c0931639124e23a8445106d11be61083a287cf005447b43938bea21ba113c7bd0fde2cf43d340fd97662072033c6b500231f3c07e801d00ce1a9411384f309ea00442378032802300743528010851b0c5c0194227803a03f403382270023191400842278c32172c565872d0b421a740ea803303db0c641c941978bc217b4069819880cf0074352801d0cc203f42b6856f0926152c3e887c10c52019c5cf85830f9219ec33f837507ce07c43e585110dc215240cb8609044e2b8450e406780ce2a542b48245051a07b43e440678f9219fc03382d100a220ac47585508c53007407e856f0a9619843e8822b124e273454a864b0efd152e3e8801d0cc203f42b7822b0ada191429c854b139a24fc0a88927094611b402882590efd152e0ba8b5b0b75124e07e822b003a191429c86430ada16842cf888503ea052c1e88c73001a2abc2a5806f009e020c3e087c90ef21f0a0f6c1ed17e61542033c24d0cfe019c168828504cd0b861f784a080cf19ec33f81f100ce1f9c24987b50f3e22441f3824504ea217436786e70c51019e33d867f03e207b42da85110aa223c444888eb153a1b3c36582e1048e091412486e700ce1e622a8c7af044e27243cd41ed83da1dc43d0865310b50e8e1d1849a88df191437d4451879e114210fc9810d3903f607e87ce83db1fa43db8b3d0f4103f600e8697043e03f42a687cb0f8e007435287d1126e24d41f289350946236457481ed01de16bc156886f09320ecc2cb814104222cd21eecc7d102d0d1e312803285eb14bc1ea421f81fa0074352821f0fa20c6c2a88c7d11be1f0a10fc2f5043e00743528645009a03f4236846500f2120c2bd866105561f443e58af30f8d0bd625180fd003a) (ReplayFast.packedGroup 6 0x1094479417f82f21314158817b82f205fc32c84c509862d6c25186970cbe05ec00888a3032e0d641a3800d01b60b8439684a10822193c0f981fd15d505fe0bc84c516b6128c0bf817a846f202449a87fc82ff197c32c80110542228a0bdc659189a05e60bf865f0cb21a8c00881790d2e126c24c817b068227ac4ea893b07da00bc208846909060dac37d86a7004e08dc068864f0a6202021b5c65902fe05ec34b849913d61a8c352865f0022126c05e8661127e1f443e4836b0f021df43c58b330fbe162c370436b90521eac3ef891310ed05ee32c86a30d4a16ec32f801102fe1d9c0bd417f8cbe196435180110d2e126c24c80d302fe27ac60a88470bda0d1e0b5853482ff1a5c24c849b01a6197c32c86a300220a8c32c86a30b761a5c0bc849b01b20d1c34c817e868f188c1a3417f8cb21a5c24c849b01b2034c42f865f002211b42328973015a02ac01983c108220dac01381c90e560b1c0bf8bc8873b1af431f41798d46197c32c80110d4a1a5c24c8031127600b424d85bb07461894018831701a6073c163817905f60e7411886348ecf11b42328c5f090601dc15147358f922be43e3472b846a06ec100864e8e272fbc16346a7853e2932351c65f182d1a4e2a685210ffa200442687fe8ceb20143c88a690eed087e06b821e8ccf1264018802d12760e8a143c80310421dd43dd87a5050e1e3a1b4c369006518d621a864e8bb32f9c17281f5059907b600480db03da026c42f845f009d01262ec80488c63294c111445189e618b422845d9826e03e45ac45cf8f9617d43e4459393d6169a2b5c3d116510f2e250849901ee0f2a2a7c9c9059d14b63ce88e90ea913560e685d10b41124632d805e85c3036c170885e873b008c4c7438f83920b32170c2e111cd0e06285859086d30e0441c434f8b561f3219bc031005e14bc24c4325847a1e5a05dc4c916da215c2658843039a02ea191c5110b250b1611b81f303fa0b1a15fcac90935073e42f81cf038a247a151c2a110a614ca150c537040214ca140c28101b220ec3b7800c850300b40178a0884f308cc0c981b882b30564166422f91be1f1a111c3af075a0fcc21b421f89422cc424d41ad8f3a1e842d587a282ff07fc0bf417984060bea05dc39d04fd024e1e7849e80df128406984d480bf01bc35387c300de1aa402f82c5012623743e840938126268c3e84093900e153c471406f8cb201ba03fc85f123d01be358806f0cce1ebc0d682e9012601fc3e94093800e132c42b8169017501fe162806f035a199c3d782e900be001c58483230176052c56c82fd00fd01be03786b080ff138c049406f8cce1ebc0d682e900be01bc06d8aeb069e07d42b5406f8cce1ebc0d682e900be0b1403787c300fe034c05d817904022c24251866d0e6a0144475409384f21a4a03fc34f059a00940108719066d01be33387af05d22e3c0b788570d460d3c58483f907e2036424c83250019017e33387af035a01bc03f86a700bd01fe0ea821f1722186c01980d9059a08bc567405f835a01bc35482c50cce1ebc32e822300be01fc336821f054600bc06d806b0126014456883c9057e2b92111c6670f5e06b4037821f0cba1aa4150820d00be036c151802f00d6088c0498b8f15a201442e783c905020afe25188eb0f850a8e06d8327006614b416488d50d39088e06d802f00d6024c1318aeb13060afa049c0db009e26d443f406b80d6024c027405f8cce1ebc0d6806f043e1974006836900bd087e30e81d31721017e1e881ad00de199c3d7821f005e054c02f84d713062b3c1fb873306da11c210fc033064e087c0118a6080df19640374221943600ca03fc71902f207fc575406f858a199c3d781ad00de1ac40ea800705d22b645b982cd01a6210c05d8c19044101be33387af035a19742488631071e099413582a300fe0b3416481cd03a60c9c111802f001a2d2431a806f0ad2009a1c7cacf05ca0f24111800d01b61764250838f18e118c633387af0c6205e438c820103fe306416346318cce1ebc150816f0446003406d85d90ece0afc1c784fd18e2260c1e48ace8bb317c4318886c857f036c5bc883b09420afc1e4872a84470f4411185f10c620fe44568153064b26dc27e422387a2242c4ae8223064a2c82248c2e9092215ae3368264892312440bc8201183225fa248c16f10ae2c242ec84908a77177c4ac42c58cb2199c3d781ad058a19d42b5865d0df614ec005816d10e2008c4c682e701a61c4c16481cf064e00bc1ea8bda8a771bec29d86a28df700840ba88708d472b3c01380d3069d14ee2ef853307da1a8a162c6670f5e06b429d865d0cea15ac46888850b961bec29a816d02ea21845308acf004e0b141938983001a01bc43f486187921a8e1ab83f70b6d19d60d686670f5e1ac429dc2e90d46216432e88610d0613242658857134e02ec56880db15d619d444781c5186614ea430c2e91612221c2f385e901a61c4c447897b039e218419348598ba6269c302c539009a14d21cec495059506b63e486670f5e06b450e839d0f861f4432c851b0fa627c445d439d8be61aa43518605103e09e42e9839c8c0b1a8c35485f30a3617d42fd860513220e761ce859f0b420d8c0e681d510b1287647184bf8cb21f4a1cec5d30d4615c447a853306ba0e745b684be9393293c0ec483f86ee20fa442c56b094d))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc0e283a708be0c3a0e2c36d0cc2071440188a510190c3e1508733075615fc006816f039609a40d5814e838b0c3c1a585450cf6194c2848b25038a20021a5c7fd101616e431f430f900a229440742e596b6131c511800d071205a40e583a710aa23320d7c02d0ad60e240d7857e843b131400981a70439013e330803505ca0d2c18081fd009e020c1c089490e8e0c3a1c0c543103a1e9c2fe8492869f1e64009434b927e0d2c4a487470efa1d3c474879486971d7c3c887a7052a2172180c1fd051f24fc02d89490cfe1d1c3be874f0f2a1ecc14782df1571016e49f881d100a1ef43af87910f4e0a3c4fb829500b50bd640087b30e8e2012172c2a712921d1c3be874f0f2a141c3ab42a78ebe1e443d382950ead08ee01783cf165108863d9880505ae243210ec01303db114411041838d2e004c0bc8841115a126424d83c907d602941a488d7004e07b463b800d0cbe05a40e5805d071227ec5e4814f075606040d58acd030617cc108c7c715ea1f220f6c02d034e03720f2c7b3038b1d543ce81bd851e27f20d7c00d038e15820d4c301051d05ee2ba8b7480cf048c59f874a802705e4033835f0d2e004c0bd865f06b606a419f81af09462d120d7c54d132e12641d9821c83530d0426283e480cf196435a817b049a004c34b8659098a019c24c88d70cce041c1d9865f0cc206bc61f87c70f960d3c0d485230b2e05440de81c5033e2f245b4894714a907162cb8211028207943e4815f0c0e1b5c37f41a98f8e0e043e5417b82f2036c1af833f054d03f62ae82a081b7196462680a58d2e05e403fc4b71329004e34b80a50026159c32f807f16b60b9407e8145080e00ca03fc697002602940bc835f0cbe159c24c849b08da036403f802505ca051420382f480ff209c1f8807f02da14e2009c17b014a1a5c0bc801306a20d6c0e285eb03522d6c23185d917ce036c0b4800c835305e41ad8acf182a211c05381c902d2081456881a9047507160528013067e131458485a90cbe1cd20a2c3170289004e0098ba2835306a42c240a7839e2a22009c6590d2e029432f8179105e30fc12682ad0716131424d82e9161229ac330849901b22ddc2d4885b03f2080402883b303c20b1c5b48317033e14bc3e487c70f960714291813d02be1bfc38286df0d92004c3cb81ed014e1d6a0f6c5f5041607042ca41c5898a235c00640a58d2e05e432c80a506be0f9c25184c50cc2232c34b80a50cbe05e41af83e716b607b423581c5080e036c03684a107d6105c1d383a90aea005a0e2c179014a0d7c0f6846b00a21a5c1f3834b038a16a418f8a97051608f43b641c58d2e02940bc835f07ce0d2c5ad84a301fa2fbc34082d1058e071401941ed8d2e029432f817906be0f9c2628b5b03da101c1c985a9114e14e42ba872903fe1c4a0f6c17908f6001c0f64407806205e41af87dd054205ac0e4857517910e4e0bc8697014a0d7c1f389190697197c2628b5b02f20d7c40b881d101e14442fa834b0e0e1dda1a5c5750541029634b8659014a205440d88030696208432f839310190f9e24d885f01a620c21a5c6591006205440d85ab0a1605e4262849b12661c0207ec31901b2293a052c407098a128c052833f1689029633083e70cbe101c2628997094605e41c5844d0cf6265c40b881d100a1e443af880f0f4e17d40918af50c72233c0c484270856243c195834b0e3a03f436b844700a602921f3c65f02f2101c262847b07ce101c262855087cf207440788170bea265c1f384250c710f9e2a689970cea203c1f3890e880f1a5c24d80d30932217c0bc8831067e3054423893b039200c432f8407132e119c2c281810d25119e4cb8c3f1792054429387c6880f05e442f849b01a620c461f833f08ce2db434385a917b90abe157885c814f022405343e5861a0f942f743bb880e0eea1f2c30d14aa2d5a1efc3e507be14020fec1fd101d168e1bf833c81fb03f44028b870f2115fe2bf80170755119e011835b106110d623d846687eb17d4426863b03d229da10cc3e3034e114413e822083fb202c3c487b50c561ff20bcc69702f2197c32c86350c32004410c81fd07ea172c46884a70df626141b38a8f033107f6017883b098e2d6c2618981140a10d432781f303fa07ec425890700190fd610c86350ece05e430c86970fbe131c5ad898110720f2e5028031079e0f2c00685a300e62ac4608421982f218d430c865f0cb200443b383f50d2e1e04017883b098e2d6c2618981086a08642d0483b915a126424d83c9019a260463143f58b9623441fa85350b42193c55882330e511e063c081790c6a1d9c41c88410946249a41cc6350ece05e434b87df098e2d6c4c08033117e05e23efc8ad18620e8a3c0c6350ed71a943e8476782f21cb634b86190e5713541f146e182ea27ea147c089051e290457f46a394de24442d484a30b3e22b424d83c918c518d63518ba30cbe1a5c02e8179098a126c45684990c6a0f24353c0cd10862fa2351c1790d2e0f8c5d1827d898a176c13e463f8cf6203a31ac4c500ce22b461883610ed623d2222c5130889162e60982bc82ff27ac1b285a307e605fa1b5c65f0f910d1e2d48734856319843cb421983e6193a0bfc2190c9d05e60bc817b8cb21f3a0bcc17f0cbe1a5c0bd805d02f2305c15882e196b6128c37d831a856305e426287d0832f) (ReplayFast.packedGroup 6 0x1f24426837906ee21ac158405b800e1f0a009c92102aa16ac4698633119e0ab42608a03074a04cc08686cb01161b7c3938a0f038217e42ca83bb1341001e0358b5b0026001c30c84c713022814511805b0d4a01f4040800d024a168455889068103004c396800680fb01ac009800709461a5c35282190f0501ae003884100b61a5c0098619107600ca02dc1790026001c12e806b098e016a035c17900fa004c34b849b000e22b430c865f034e0d7c19f802d17ee0974234806b01a200343e38a7d0b52060a03ec007034e00b434b83a280d7260401382310735016e4c08b88800f029400381790cb2004c352807d05c21f42003c0a50d2e19640bc801300fa126424d839500b601ac1a084690742197c1a0893b005e05e41ad835f0026196433080070556099c39b8ab2800f24ec018802f000e03445f681650101001e01380dd02de08d40038ae280d7196405281790d2e126402d893b002610c4352835f13aa0d6c1d9824d00fa0ab460a88470cc22b3c32f8c3f027a05a40f08b69033e08d406b864e80b702940bc83950d2e126c24c8659002601f4352834900b618943118c77054601aa02dc0a502f20d2434b849907660e5432c801300fa1a9405986610546016a059c0a502f20d2434b84990cb2004c03e82a30d2e029415681790692235c1ca84990766093432c801300fa1a9461f80b308620cdc1e0865f082e00341d58027159e04f40b481c9002e078411a8205033e035e2d487d10f961f1c3e4886f0b2e18240e08ae908521c32059c49b01b20a3424d80d902f2235c1ca84990026197c01980a701662b3c00b843308b60eaa059c1cf014e08cc1c88947159d02960bc80a506be0cfc00986a50cbe2ee2052c65902f2004c03e80a516b60a8405284a304f6004a03ec563002101ae1d9866100b71f1c3e78b770f961f443d585af0a1623642cb87970ea20acc157404f853a005413c4013802605e406d835f06b6013c34b865f00fa016c0d7805d0166041409c802f01ae0a1c24d806b0946117431882e5002d04e601989890c5a0f2c5ad410582f2036c1af835b009e01f4009869700b606f4059c0b30be1016e00384c508de016a03ec17901b60d7c34b865f009e0d6c1a88013020a17cc03e800d050e072c0b4814f0302084203ec0db009e1a5c09c801300fa00ca082c0db009e1a5c09c801302f20d441ad810500fa197c0198a1b001a0a1c02e8021039605a442a826504d6053c5e48461035618c209cc01302f20d441ad810500fa0d7c01681a70c5e003463485f104060804040826b08c6126a082c1790cb213141868a55072a210c006807b0cc209ac1338165055502ce1018201120d016e0398179098a0c3452a8b6302720414421404f8cc202cc32c80db02c6197c19f817906be056c009805b035e245c02e835b009e17cc3168033020e035c143849b03c2128c22e8631030a0054180418585ea07f2027c0b302b6036c0b1805b002606140278989069e2d6a027c65901b60cfc0bc835f02c6197c009805b035e245c1ad810701ae0a1c24d81e10946118c027418582f20d6c36c8b63004e05e41ad835f0026192c3a28033092a152a059c65901b60cfc0bc835f02b6058c32f801300b606bc48b835b0cc224fc05981fd030a06f42d48af9035106f64aa88bf033102ce0bc80db06be004c1ad815b006210dc32f81af08f602cc3e341af834e07b20adc16300b605e406d835b0026131424d80d110862552059c33f03fa1424059815b02fb00541d8415b95f214940d788bd02b616e43c6416381b60cfc0bc835f02c6197c0be41a990021e1c3aa88050f3a14b40d489fc835f1ddc2dc8772830b1ee43de89310f6505f63e687350f8e16e43e84163802613cc02d84f50066069c00380db02f219642628b630cbe19843e7893f06be131419f88290e6a16a4343804d05a2058c3bf83a104ae014437e416385521f3c41487350b521a1c168817d04361dfc1878b5280b7004c0d7805b00fb114411d405b8cb205e406d835f035e197c1ad8351067e004c0e281d11436003433082870042245c0b1807d00b5058e009817901b60d440e8800d0cc2071450d81af0cbe1964110405b86b60a1c0f0805d020e0d7c19f81fd068e17cc0f2818100b60a3c0c284a302c60e842344185927e27044818765030a1d240de877282c7058c1a541e5927e2bd415381e510010d2e15481b6850f29c40cc422180ba0d7c1ad833f08f61b643188027002a0a1c0fe83470be608840288b0709460bd617a85090ec614940ad8785117a1d1c3b94221927e0d2c11087868697273449f85090ec6149412b878505ae22f21a3ca050b522be43c387b30d4620120e8c17901b60d7c32f8351067e004c006803303a218bc1a385a0838b05e406d81af06b60d4400984c509361a9c0e2430f92721f1c0ad8768838b06bc262849b01b6197c0bc835b06be0cfc00981c501ea0d1c34341c5804e09f406e41af82f2004c06d865f09ea13cc34d835106be0cfc006834718d1060e57c87c881b7004c0bc86590d2e060c2518b5b0986131432f80db105e06bc0048073038a0174150821d05ca0c3c31683ca861f10dc1c4857e85cb05bc61e8906843b23545ab41c5834e114443f41af82f2036c41780130d2e060c32f84c509862d6c2518659043a017411d82a1086e06bc019810705ca)) (q (ReplayFast.packedGroup 6 0x1242140c0ff03fe098c179405d80ba0a041a0866b0df9017602e82818cd6240202ec4c50f961aa43e6833f0186034c02e8361110e2dba13dc62d0c5e00ca13cc7e50efd025e04b800c84bb15b429d40b38ba628ec05981a680eb01d451742518252056a0d3c1a70d0d08ee2f48848846f10840ad42338b96163a0f2c02f03c908be1888a8682430b341638121064d08b6263805e845701c4006417b86be05ea113c37f06a20e9a110c67b16bd0336066849e84371fb425687f68433188430f803284230a6424e894b161108263e98207800e1f12102c6bb14220cac22c41fd96b617220f6c68d042e1a420f4c575114d0796018832683a3110c24541cf88ca11a41fc8826838b131424841c185d22dc456c41bd8b6a19ea0d7c25904aa03ac0f882e283570f7c22a41a98caa194447e868b17c5008601081cd16a904ce23e8015054a0124017802d0762193455381330375069e1fb826b131a118c26841a3876e181c2c841a18f8a12a43e84185940e001c0c2419d85fa0b1c0c4c4390f55061621d895a82f3293c58f82c881f703ec08b8136826312ac09841638fc61fe425287ee824f049c0ad415f878e167a0adc4f9000e13f200ec007003904fe26c813e828b05940c781b6827f23c45548501067e21d209cc57108f202fa085c6410d0d035e3ca8a6f0ef503462218a7e815f153429040a58216042413a407d800e1f4a02ec8cf0f8d016e0b8887080271da414b8750800f196400340118bc2193a003c139000e1eba007c2d9097a0b6a003c013000e003c09c807d0f86004402e88bb0fa1004606b8139001e004c00886270d6a15642e588730a69004e33080070272197c00940478bfe0342009c7c90f8610ec3cb87c70f5609144ec400f81ae003c316807d079e0cba007c66101ae01f409c8007001e189c02e80130ba608ac47a8533127e20a40a8833f0f8623c4251815705a21e6a009c0d70d4a003c313813900b617cc3cb843b00d61eac12287cd0f921f1c0528717107e2bd40c4886b0a12276c4198629008d003e003813901ae01f4352865f065e00441e8805d07121f0c4c587c905ee0fac3e687c70e861f041d580af0026003c41481a30efd04e606b807d02721a8409f83cf174a169a09fcbef0273035c09c862d0e16210446a856914b904e609c807d01ae0a040088032827301f406b89e30d3225fa099c1490339049606382bc81af1984003865f01ae1f2c3e181058f9214443cb8b3d0f55035e3cb80d70cbe016c15687c90fa21f2c28884b5153a08f433f867b1122041206bc66101ad03760fa81d881af035c06dc6a50f99035e06b87ca814b0de405240d78cbe001c3e187c90f2e17d421d851110fa20fc426820900d60624435883314061bac06e85ab1242213c1fa40d183122bd2052c4e10981022e1228abc81030144546406f847a2a72008c6590021004e17b83eb01ae12341d340118cbe001c009807d0022017403787c30876020433087c90fa21eac0458a9f0b962b7a045c7cb162e1e5a040c00700fa004c32f80110f8601bc02e80810cc222ec21d851b040e20743d3806b01a21384419822709c2144c28a86bb011a1de454d853f01b9020645d880e80df0044009805b0cc21f4421d84b50f8e1eac3cb82450a39004632f8007002600c403e81a7062e016c04080110116029406d853312760fdc03740db8bda177c06982be814b00c424d849901a624ec151408b834e1f2c11787d08103001c009865f034e016c045851b040e02041ee8817102619ec33f80a50b7e170444884e509c21662040c0db08760ab4040881d178e146433f88eb0cf6224412881058b6a2d82040c43b0a2221f42fa8209121220fc21d80dd010211ca06dc80b101e2b9c404408b840e022c06d8817102629cc3ff40db81b6207446f880081b717d44268ae701b62012045c08b101d029e4388171004d01ae2728a74802701f432f805b0876004c02e806b020a1f243d587cb0a22195c12282b080d71a943e6865f00b610ec00987af00fa1a9402e8207006201ac31786610f921eac3e385090e8621f43e080af0f2e091421d877f1052213c4198b8d150101ae3e58207024a1f22009c07d0cbe1a9402d843b040e12140d380a70f921f343e580130a2217d4104851b10fa242441f806b01ba280a009c0130f9604962fa884d0f8e036e49085ab11a604fc31d81a103d208b435e871102661bac0af401390121ff43c480db0025041601680310c5e174c4c288bf15a62a3c4d840af800e0cbc1f582f707a20f241c48a5501ae0e9c24080ab015e099a053c2e9014d037627286c710661c7c1a688f109fe07ac4f940db90121ff446988090ffa1e2427284e10c6604cc2cc40d787d62e2a053c0a7028a215a03ec07d16a1029625a892f11d6130450185010a06100405240d1901e1ef43d382450876195c28a84c10732280a03ec05b0cbe198403e40b38ba61f6447a407d89ae01f40d382070f5602cc3cb87c90876280c122808d011e295c28a86568167135c260408188762b9c40785110cc2203c04087a6814b0424050891a81170c5411b407d800e135c03e86370f86022c1c582070982280c05284b5153e140428183df080210bc0848844814b1dac03e408b800e135c32f87c308761f0446287c8810321f417c884c80fb1f343e5865f09ae016c2608a0300d7) (q (ReplayFast.packedGroup 6 0x121425880e51272096c36286d30dd21c3c14682951389039602c82d7023225bc4fc867f14de0fa425886d30e1e083c2438705047e093432b8ad70285016608c824d15ae01640a38a6f0b720b5c33f89f912de039202cc2ad049a013408c8a6f0b5216e416b867f0946003c22683e913f225bc11f87f710062f440f482770a6a0c040a88a2704b603b436286d30dd21c3c119828c801f013413c81190fda003c36f86f11352208c0eb82d70cfe29bc11f895104d2096c22780590436195c09282ba84f3075c08c8a6f0b7227e416b896f0cfe051c13c87f112a2039613480e5124a083c0a08a850e1909a653785b905ae19fc1f489f912de08fc36286d302fe1bdc382870f0cae0584107804504d109e60a38a6f0b720b5c33f83e913f225bc11f89a9001e1b4c37886df0e0a083c10d82570526058400082698282306a10dc9a905ae19fc537823f089e016432b80c7021e086a0a3c2d7023219fc53783e913f225bc11f824d1272096c14a80ed0d8a1b4c36786f70dd21c3c146844f00b2195c10d81251802198c54c8810824b0c1418381470249086e29588b304d2051a0ebc2d7009a046433f8a6f07d227e44b7823f090a2a2c258821b0fe21b1436986cf0dd21c3c4a881d71272096c14a828c83af0b5c33f84b114de0fa411f81d704f10b56516852a841f0b5c11f82bb124a083c516427982fe195a119c09f0905075e24389ef0282249208cc007023105fe0f78b810285046650f87c4809b12fc08c82d70cee08fc4bc8a6f0cfe16a41f484a3009a146c0bf815103de250c11986d30e0a00f40cf81610342050444e80c282ff0b5c33f84a30df208fc49c825b00a20934234847d0cba09e2026c7c705ae22043e28a6f137e0b5c33f84a30b52046437c823f055a0e7c16a825b00a211b4234804d08f20d944f5817f1862008c01282f7169e054c2108af103ae164a16aca6f05ae19fc2518a470b0e0fa44bc823f02aa1b4c38781c3017a126c26b82d4860719743cb4119823218ac3e642698052031a08cc65b05ae1a2433f84a314de16a437c823f055a220408c803d0ae609a4180846d06c20d6418182e50a6a267427d887286071be416b86890cfe128c440865d04d208fc53785a9060211b418f8957017a030a08cc6890ffa191c32e81188603014412d81510c09050e28f814280b72d6c263805a803b159400e42f9884e136c28042e585ca181217bc15302b6126217ac1a71609040e28782470cad033608180ff019a0f4462342f180160b62177c1ff01fe009a172c16702e2009c557819885c72ac401888f685c323d42e987e70a6623dc1ae835300622ac416c42db86da0eb216cc5a10b4a106c1e942b5858e0c4c18880328567137436a4087810e021441a42af8cb6173c3e642a98552056424d849f083200ca154c0d910c503be13680ee82f325cc0bc429b89b2138c104428d80ca0004463418d831a069e4a582ef034d06360c6888700f60bc4562418d85360a340c6429b88da0a361b0830c834f252c262868302ea069c29c42158b7a148a0f8c0250bce2c6a084c29f051903a62a482150a89031614d8a58807f1364254867f03e2110c23980e90a06195c2458109007e1b2c15a80c4854f0b4438a42a5883a105c24c42198432227c2ab42a389e22bba13bc55f0039068e519864e8227044c34840c98ca6150413b40a382aa291432886550145025e04b80c9188d05fe30e817e81c314440d140cf8c2e26ea006c0cf00190326064800c81ab0354006406980d20032036c06d0019012e025800c806b00d400640098012038206fc00901bd0266004809884d31fd413487fa853b03443a8426992ce1fca116c869175e11cc46280890ea501c652d807105460a7402f822d069201ec29884690ce609a214ec65b054501c600385d3053a0a9c33182b305520a9c15785d7053a198c5ad80070b96296c07185a900e2027c03b8b07054a067c16c8a6f0f2622e43bd42d98f721efc3be87ad09c6238c33e88fb0c060b7425c839c854b1b745fc87b90f5a138c47188b10c02180c549891a80e3001c153829d0cc6172c52d80e30b5201c45fc86dd162a1df43ca867d05ba19ec4a784ef12ee12e42cc40718bae0abc5ad82a7053a17542e9873b00e2059c0c88537029e0d7c2cd8483186d01c62eb829d055e0a945ad8a5b001a01c415fc46d0e5e11a2159c65b054d0abe15782a70ba60acc15f865b10410afe2d485d3053a2bf2159c65b0f1d0abe00385d30b9624aa154c7bd104a1e9c512899e854f174c2e5829d0b520a9c40e87b914de1e32153c0070ba6172c14e85a90d56001c15387b51022138c348830309d10a9e00382a70f7e20945378792854f001c15389670f7d0a9e2fd888a854b0f441ac81fc853b0a8c14e84908547001c2e985cb0d550a7614e8a5b01a6175c5ad849f14be166c12882ce853b296c06980070ba6172c2eb819909221ab20e0c43b112501ce080894b098a01cc0fa81c081df1f6c04f82a31016214414e40e981d203bc28142a38cc61e8a14ecaab0fea001c40f893d118a0dbc23b8651088e22ac2a4889503da21ac08986ee852f01e419441e38886195a00fc71d0e3e1b7c36b86b7003e078c26f844b00a90a3e5ad846508d2030c1ad8826851b01e4532427984f21e5a10fc21f09422fb45c2421f801200bc10f405d80ba) (ReplayFast.packedGroup 6 0x46619c8532822f177c41b410f899e1792084c4cd129613145b68261071d03be266894b098a072c1784075802a0a7c03a810881db1bb436d40b9822e047c05c401f8bea19e419189f70c76007c52440e5836e07ec0dc40d5882a049c0ad811d0171033625188f0819700c4016815a8137026c1de40658aea0192063cc5908d1030e34188c3108501963418064816f13342f1835b1431026e384883280e304f462c405f8fce14e202ec2810a71012e06c802d149e0b242a780cd05f5012606c82c9149e0f243b780cd004d0076005802d16b607640a9846d14ce0f145b68b1e801f00743e8800f0f8a012c04f865913960c0c02487d28097003c181875101122a843e240498952110c03580c6803b1aa4092400f8cb6017c02484790096003c32c87d30cba007432c86b10606196c32c805f009204e400787d30536267c3d581430be6238a00ec88d0cb6017c00e81188097130c44d400f8092196c007805f02720174560865b00be11e4147802508ca11a406183510682012c56781c902d2032a007c65b00be012409c805d00e215dc23c828f0cb2197400781330dba1eac04d831b0946043c232409b8aee196c02f84790cb21974018843103ca066c1628a4f01360e9c1a88bff03922cdc586409b88620df420f8bff0c9e0804586400f8cb6017c024813900ba26fc23c867b0cfa128c168831d001e11a202ec05d0fa101c632c87d30cb620aa024c65b00be02dc038805d01de01242d485e1040607e410088ef01360994135867105420d6406a409b8cb62f2c04d8a6f0f55026e32c82af0d721f4a024c0ef00e202dc32c87d30c0a05d40fa81ff009214cc2ad8b97058d012607280ef016e18140b8801b02d605d4038865b00be19741ac845d08c603b4623866d009226d410f809a8093197459c804881db196c02f80b706b203bc302817102d605d432c8bff17d5039607780b70c0a05ac038865b00be03940618359009603b2077c071016e196c02f8b5b01de03940618361104e03b2077c0710cb6017c5ad80ef018619ac0e7410f92760bda077c65b00be2d6c335846481cb19bc2994071816e196c02f80710c0a03bc5ad839f0a2e0bdc1e4802701ca01ec0b68053155e049c0cc40e58cb6017c05b807101de2d6c28b82f707920e7c30280e5004e19640bb8beb07c6034c128876e81df02dc03886050cb205c40ba81f502d607fc425840b17d502de32d805f0cb21974092814101de186c1c3810f0ba2051c17b827f0b4a31943d587e7029a07dc0f9816100361b7405b826b11f21ccc62c41618af219b40d94147824a05040778b650be619643e9859d028e036449482ce828f03bc2f983030cb21f4c41e87aa821f04940a080ef16ca196c02f83030cb21f4c5ad8153079216740878027050e2e6426b899f0f5503be0a081250cb6017c0a1814716b6058417b84990b3e07f407789b882c3050409281471726196c02f89eb0cd61ec20a3c5d10e62168451981f30cd2193a0a1c65b00be1cac26a873f1726034c24f82a901fe043a0a0c6590fa6138c32d86d4824b19643e984e30cb60bfa00ec2ed038a007208cc27d004d043e236846908f227aa077c00b157d03b6335846881cb0b940b88167024e125c013822b188d035662c83410197196432e8121044a0b1a063c1ed125e0f82032ca2902e2252a02cca03011a070434881ed04e22882029caaf188d013618c82c70592032c02288430d2a167a022c1d5039a035406583c7004d00ee016802f056a048201cc1a708da0d8452a826a801b0034013402991ea00a411d85d30a661f9c17083ed06c6252c186402990b2219a00ec0d30551003e4b982a88003093408c86dd0976067c00782d7047e2204537867f03de0fa4362817f0dee195c014801d000205042c5402985ae19fc007852b11660504243801d801e29bc0f782d70cfe0fa4369870f0d9e1c0c36286f7047e058446c81c3008a031c014810f05a9003e11f82d704b624e40078a6f0cfe0fa407680530a36007402686c50b8e1bdc374803b052a195c2c682b9057a043c01c80ef018d013616b867f096a08fc16b825b14de079c15e80391472043c33f80ed127200ec14a80650dc61bc444080c6807701343e7401d80a608fc16b825b0cfe03b42518a6f0b5201640288939009a113c01d80e503ce28e415e810f090e031c37a86e700ca027c14a82910fda1fdc3ba801d144e229c24140e58076113c07684a307d2014436286e900ca027c14a82bf0fd9014e11f82d704b619fc0768a6f07d224e408c804d00a6113c01d80e500ca0a54144882310061e945238663101a049415d8a1713bd049636286f7094602f424380c70fee041c24d8a5f02b5039616b867f14de0fa408c823f0dc61ba437886c5148e079c51c8807057a0c1c24380c680a708fc16b825b0cfe03b453783e91272013432b80e5052a014c401850d15b9039611f865714de26fc2c382d704b619fc07683e91272003c08c804d049a039440188070b8e2ed40f38a390cc60af43fe80390a2a144c36086c30dee1ba4387812501df2a2c03240e585ae19fc0768a6f07d208fc5238a450d8a1b4c37b86e90e1e0a340e184ad0435016600782d71272013440d82950eb60a2c3d1823f04b619dc33f84a300a21fac234847b01dd003e02682d7047e29bc33f896f13f20fa4007844d00b2)))) (q (q (ReplayFast.packedGroup 6 0x1a61e787c480a70f043e2404f87a21f12025c3c90f8901162528124807315bc0534031834e00e2016c0250bb1001e14c81448003003c169829b00021f045558a01000e1f14307807c800f0a6c3bf80010f820a54007826d06ea254c55588c50f8a1944223800701d21f4c08986ee802b12643e24001939e003c14d80010af6012a000c9cf001e1dfc14a8751050a00c40c9800101060254019829b0a7a01140168aa1041100063bf89cf052a1d4414d8015050a000401784e708f61f0c027802d0fa6001c3e28129027d013e000877f139e10c414a8751002a0a6c142802f09ce11ec3e1843b09820db41d5833f11e21164251812900a2093c3e280b10cae04dc078851101261f2a000c031139e003c0c9803305360004025c02d0cc21f4a016c8ff0f9900064e7800f0062063c3bf829b005a1f44000804b06261eaa025c7d100021eac02587c50342110c08f40318efe273c00782950ea20a14018804f00d20a0c0298033005a0c4c3e880010f55014e142800f139e1dfc14a875100d200c400a80e5036e0a6c017843109ce11ec05a81670f8610ec238836d07560cfc1a9835d11e21164013812900a2014c3e240b58efe0a543a88285001e273c0348015005e139c23d87c3006210c40db815101ca1f1c28486610fa6232451e85250fa21f1419f8857054a0eaa034c031009e14f4041809500660116218829b140605840224031802a03940dc829b04722a4401889a50106280c23b87c306da11ec111404989421f12016c00f05a61a9429e800f052a1d4404a829b020e00b44e7826d050a1f4c02087c1017211ec3e1843b00d21f1c2848a3d0f8a27743d58c0900921f2a020c37513fe0104307861101d901a6226856f18121f2c47a84a702ce01a408b898506ae0d741f685f30fd216dc4af87c480d315bc47a8167094e177404a80a7026a01a43f48187016a2db4080868680d30d4c034896c817315ec027801501aa0a6c022842508621414019812d012a046c05c812a808b00542bd8045075e00bc1b6891509cd01262e6869d00660c4c06c80490176127a007c00f180d0676007874c8337003c0ed4199801e16ea0cac00f16d1061e007847e830b003c155417f801e1aca0bec00f0d5505ee00786ae82ef003c2414163801e1d7209cc00f0cc904be007857c80af003c2c0403f807e25aa006c6a5001a001c2c386370f8e1f440d080570cbe1f24330800f0a12001c3e286890f2e0f6c11e867f0cf60b7c16e85c30d961b3c32b873d13de061c38b88a1081a25d430a4057801a1f1c02b80070f8a0ab43e881a1053619fc4b5892f0b862d8202bc00d06d60ac400387c50f8e14243d5824503c501162bd817c8037003c5bb87ce801b1a64007812f027205dc30c85cb1606167c0068045094e14e42b6856f00360654164825f159e0b9c13183ef14ca015c23f4045825e04e40bb86190b962c0c2cf800d000e1f141b383ed008a01a46238083154104e635286190b96167c1d980070f8a1a2409c818502c6054e14d84888273003c0bb86190b9604bc581859f001a1a9400389ed09061a640a982c902720fb4567412f8c32172c2cf8177000e04bc2b6853505c6129a097c6190b96167c32f83b30d4a0a6c00387c5025e001c3e284430952314a0bbc5cb184505ae2d0800d0b3d030600786b48087010c1dc83b5018102fe23d80be82c311ec3e1414b801e1f3a06ec14b01b9054e232899307f60fbc2cf414d876604be2218488825312943e140fd82aa03f433181098312220c3e940fd81fa0cec32b40fd8892112c35d87d309ba220c34687c90c1e28dc3d5403988da00e41b085310619015e4e188a90b96015c2cf800d059103de52b824307f903ce03c8c0281c31a1c168873881af1a1c16381cd1295031e12186be806f00dc35d407f899e042202bcacf06c214e4131846c808b28ac16c400d83a6073402280330786015c00640759112031a033c47b00ea0e5202dc08f04ea0454501401d8aba229c00e85cb0ba6053200ec65f0aba054c0b0817b06be248c2ae80bf08f611e429b815101fa229c2d4838b0bba17b40b5865f0cc604a400e89cb00ce0b24097805b02ed019e07b80f31631016e0ee80e0803b157445385dd0cbe02fc23c866302c217b40b5835f124605ec23d853702a203f42d4838b00b601fc58c84d709f608ac0ec8369003a04bc0bb819d127e29bc06b878f0e96019c42e41778f4e267c41241298aba229c2ee865f0cc617b419a816102f60d7c49180bf08f603f429b85a905fa05dc58c822b06fe168c0bf821907ae04a403f417f9656015c0bf41778946131c110416b81fe235458c41618aba02fc23d847906be14dc0a888a70b520e2c0b085dd066a17b42e5816b02da052c32f817702ff05fc23688d514a105fe4b982ef059905e626b89cb16b601fa0bbc6dd17f2138c097416b8cc6157445381610bda02fc23d847906be279403d846d11aa0aac13341618cbe15740a9c0bf08f21aca0a6c0bf08f2316a097c7bb0f7e1df43de87b7025e1d3a070c67d05a20b1c38d401f8cf203841dc801e828f0d8417a414392d6203a097c2950cfa238c4be82dd0c1a182c2fb8133025d050650b860b101104e60bc846908d60fdc26980f710c904ce25c81bc824b13041c6893681830304125411f8cfe0a9c24540f981f204ea08ec40312c1) (q (ReplayFast.packedGroup 6 0x1eac14d8883060e0c142218103112620cc5548aa1010a021c50a83310cae0adc247400b80122954005835b00261334174846d024a012c3318b4a8017002452a84cd05d205dc03a813d00161f043e987510f560a6c441830508862a84449836f010d002e266800b004a11a2009c01b00120ba43ea400b801611a2004c009008601e423d826b002600b4251894b02d211ac1a882071542020c00c8c468087010c3308013805a004c04a84a302fe1f4c22184eb12be12242f983b314c5010e0168095005f0a743cb4021809a09ec010402d8026274403d86870b52055c236833f04d6054429487c680270024009818d005a01e423d8b0102a230fc235833f120900b600986610026006e3cb829d040d004e004801300f2031423d80f31602006c38c815100ce0254235833f005a220c5ef402d85fa2b640c44013805a252c04a84a30012004c10e85b30fa605fc15985631106257c3458144805b0024009802d02fe006c343810b031616a4017826b02a211b419f86630a9a023c29187210a8d00be234846d072e09ac1338185034a155c09c402d8012004c00d8687004611a4236817f0b5219143208351072e09ac0a88017017205242ab854d0191005e06a89f501a5004e004801302c602544a5846308be1dc400b817f0fa6077c2b182db12e1006e00d817e8027058c04a810902c602540bf845f099a002403f807318b206542bd80130271008e0bf85e50d0d004e113815d086203a2005c125023e1192004c0130126252c00584cd099e02540bf800900f20314084897f039a00b401d81e501be039402940098016024c004894b0bb6069c0bb846b13d609fc3f3826a8013002c049894b099e05fc2ed80ef18b2010c01788f9012a128c39080090cc60e1c0a6833c8013025406c894b099e05fc021813b034e008c04c8321001204aa021cb6513762d541e681c70065006605e88ae8017002c009c0930d4a128c3e6829b0451002e04981a712960254251800b00f2031400981891106206440387a90f7e110c0454013805a02f439081d08017024c4a581e1034e0254251800b08c6004a005c093034e252c0f080950946002c009c26b02a21f4c26e89c70f8e1f2c34685b102621d42005c093034e252c00581e1012a128c136824d0e42110c55487cb0f8e1224245836d157a0ecc021833d00e1002e04981a7099a252c009846306ca002c135816f0339004e049809501a205fc0bb801908d6043c00940d18e42110c11640138312220c00980d10f51043e087894b00fe04840398c59032a15940da85550aa6068c19e40938332024c0ab86870b52044c103833f0cbe060c093c7d715561ff2089c0930d0e17340bf40c98a461f1a05bc9ad1579024e0338687031a16a43e38c3f12660662047c80715f22042033c18d0f8e1f2c343850b0b52148419f808f08d9017603c817c8063295417485e706c20174236402580960492011c5cd01de1a144a5820d032a01cc0ce401b8bba069c18680310d0e008c01282631379001e00d8661000d004e4418760800f004c003405396ca2d72009c14b0192004c0b980230036019c1084007850a006c0a580c9002605cc2668113000e008c09d812f05fa014c1418987031e316405b802301260efc00480d9025600ca029c02301062c8c550812500a6049c069412f85362eda003c4cd003205dc0cc807506c2063c0b280070362198c324812e8227059c0bb8468819305cc266807900360a5c0a88147022603242f1846d067e0fb43e38bad0fce1f2a0bec35b08690326064801a82e7052c00d828514aa0314133826500f6009c0b78012816f02dc0bf416784ce11b41ad8a5482c71a1c047c07b00cf17940bf401b80360a6c142816700ce05ac3e989d3040d019e0b9801b02c60a6c142816700ce027c0c687c70fa61e5c3e087ab040e1a94047808d04de078c22187cd142a01544eb88b082e7006c142816702d71a24446416785d229620b1c4050295058608a8aec82bb0d442d1404f809e167a0acc59f09aa012c01340ed814e2d9407641458d1a065c28041438096005200fc92115f205540ae820b003d048e05880d4817f110c4af81ed05460dec207887a811302fc044806516320d7c2ba853702a220b4028877f04b208f43cb80c98cc205fa05fc57506be20b4000814a811302fc044817c817f15d41af882c8113081c00e877f028a02fc2218088817f00740a1408982461dfc05f82b1047a14643ac80890cae032423a41238efe02fc091816305120ac2091c77f0cc2048a05fc575017d05161038817101e110c28c823d0dc9050e404880b0b5a050a09fc0bb01a504860f982310241046619f891c8093099c135817303090046344817f0022135c4b140118ade251400880b101760464299803907ee0052008c56f01a6012405a807d02320f540df8027082208d4008413786b214ca09ac56f03e104b62af86cc81bb0b340ac80dc824b005462880d4823f27d449d8bfb01a5046e23d889a822f153c06580d282270ba406241078a6614e42ba87288203110c46240f1967200ca022c4d9008903b6581816a8013121400440df890a037a074c48507ad039624283d281b3121427b40d5893e1f12069c49b0f8902ee5ff87c481732abc3e240b589961f12058c0d30f89029e06c87c4812b13143e24093878a1f1203ec4c90f89) (ReplayFast.packedGroup 6 0xc009817f000a161c31b853d003a0624005401d800a05fc2e686170b3e012c02780ed155a2c0c0ac8b6d0592226405a813e802700140bf888d0b9a03b41748b09059a02d403e8a2a800b00140a54011896606aa002c7d3000a05fc00985dd00061f0c252843d08aa046415940058f960014008851105a500163e980110a22001c00987c902d619440bf85dd000a00043bf86510bba024448e8151067e292c22a82d111b5001658484a3016a01f40028456802300443e94005800a009a008c0110cc6077a008c7d302fe004c2ee801d003e1b543cb877f0f922fd411e81890cae00440d48768803f004c00e817f0bba1e5c3e4892d116a1da200ec007002600743cb806f0efd00760bf85dd123a0cfc14d89b3019a2c22009c7d305361b543318012802b07b421d82a31426130432b89db106622dc1248247002a1bbc102811d01421412009c7c705361e5c00187c3129e004a00dc07d0285002600486ce801f10f42578060801724fc0078c35112e1f0c0058796802b10ec1b78a031416040c01b401388760162005c05b12ea2302003c0030f8500160ba80808007052c0018007000a002c1af80130ba6041c34f40138006001400586a50f9a00743e487cb011219844d7400b800a081c3e080130cbe0016003800100061dfc3e980050f5608fc01e800b0f820d7c00e80650e720a6c16881570da9002e3e98005001613744d9866300272aac3e4400b800a1eac3e980070efe000401e823f000602540bf85dd0ade1a1c16889e704a90016001817f0bba00144f687c0800b000c0bf80050f9217743e980070016257c44189650be60bf43e589c301ae2db41b081351309002e001817f000a1f242ee87d3000e1dfc0008095002a1a1c3e58bf516da285c470896311ca084c08a83610db60dc407080098482031a002c0030ab2177409b8091066a0074003866316da1a1c4a5807f025a07ec0fa89690076104c0f2821880071f1c00186610036001c0028003040e24fc3e4850903c500163e380030036001c00980090536081c550844308e20e2c00f8661040e110c1c580230cae14243cf863d011a11ec00288790015008e192877e803f000c1038443000e1dfc352844d0a9a195c11e86610f4206b400f879e8037197c001401381b6000a004c003040e1f0414d810106d5000e3e9814b000e000c004838b00261dfc441895f0f8e085c3d5823f060e2aa4221840f0cae1b6c28487230665004e00380010006025414d877f00361a444d987c70cc61f2417f85090b9a1a1c16888ab0f5608fc51b89dd1272111422381550d75000e3e98013000e220c4af82170d160ab4004838b0efe1f1c221897102c22914449802b0e82000c2c3817f0c6e009430940038da21f2c22180bf0006008a012c50901ed008e1dc86f28027002400988ed002a0254003802316da0bb41ad811b08da25cc58881168047025401180b10591005604a817f0b9a1a1c00b8b6c8027025400384d701a602c401182eb16da0d6c0bc40098fa6052c0bf80250b9a002400a800700021dfc4af888303121f043e382170d1627a400980fd04aa096416880eb0d0e128c4a58343138e07842cc40138caa08fc3318c548013002401287d28013025400a817f000e1734343801305e625040fb81ff001211b42328177015602b442a864303762faa012c0150037138c36a8663136500563e98015012a252c17584a311060bf44af868b08861c54245401582fe001c00a85cd0d0e2db4176801701b2006c3f087211556110c40886170cc6033c581815f088227ac036846c8037005c441895f05fa17cc4e1815f003611a4236817713d60fcc2c980cf03a60b0c1c28c47084603c200dc9c300da05dc07c897315ee28c4232812b13d60fcc2c980cf03a60e146204017809603b406a401582961f4c003801512be220c345801708d211b40bb833f013e00b413680410d0e0b4433181270a9a006c0a08031004a1492020c33f0b52198c0578126805b001c000877f0f961f1c2858525134216a434382d10082009612981e2802f001c00080151106257c3458051002e027c03b802305a201041368663028200c200bc051000e000400a888305fa257c3458217055a05dc4b98465067e00bc16482d116da0bb41aa8b11006a198c093854d0036050429087cb04ae162432a86f2802b001c0bf80250bca008c5b6802d08d211b40bb833f13d6005c4cc83f3002a03ec16082c3014e02ec1c184d7019608dc021866300aa014c0a8854d1779015616280570c9d014e0c7814e808702740cd86d50aca010a016c02500460b440038051005a027c02a89eb002e005405384d7019600cc1ff805304da198c018c0010d1a07b42c182570caa090c151803080ab00b423280a9015a0154331889505fa0a0c0c08bd480ab0144029c0010081010e0c8855680831dfc192825680631bbc239402d82ee25cc00b8464804b02c400b846d08ca01dc0bb401b8f1630243c4401381fe03d423689eb01a9002e08d80c316dd00264f585a4800f004c330800700122954266800b00ba004c3528207013e0f6417487ab0f821f3414d879708862aa4216805511620914052837312361c944ba81ea8027002452a84cd0016017404f82e90fa61eac3e0829b129a22e44d9804105a5002e009866100122954266803105d2002c3e387d30ea2))) (q (ReplayFast.packedGroup 4 0x39c023891a802b197c0024013800a081c00181288017001433080050d4a002a008c6a50009002e3e38005040e001c00587cb087a02da005c7cb0f56001410387cd000e24840a88a8d00a22782002c7d3001605fc00285870c6e000c3e1812909ba10f44e384090022115424481ed09da0cb404d400b800a05fc001800b002a0074009801b0dba005a00dc01d0b9a15bc4a287e911ea14cc12e87e702e20d4c01c8069016a02e4343801b05de025c0ad401782fe001400a801d0f550056001817f000a002c00a80130b9a1eac36e856f128a1fa447a853304ba05c41a98039017226ac00d40138b9a00a42b6899b00960d8c18686e10025002e005814a802b05fc00285cd002e00140bf85cd01da005400f8be11131007e5b682cb039a004c34340158b9a03b45b6801b039a0b32005c00b0f8e05fc3e980030cc61f2428484530f8609b431b812f0536005200ec5cd01da007400bc07d002d00761178b6d05920b3418981cd0066009c03480b50245006e00d80d3002702d4013400b8fa6000c0098001001600740c4893f0f861f1c3cb877f0f561f24284827313ba253450b843e803b002c0018013000200140bf87c30f8e1e5c3bf87c9047a0074184830b0a12285c0518a7b0cad00762e6868f0d2217cc26b804f160604fc05a81588017) (q (ReplayFast.packedGroup 3 0x1dfc3e18001040e146c11e8045153900060a5800b000200143bf8207000619dc00a8007087a003c09487c70f92276c5068455002214242e2810d068a1f344ee8215001206ba005c0050cc200141038007087a002c00985d3002e129422a833f00be0ecc0a94017800a081c003843d0016004c2e9824d055a0ba45848acb0042013405984a304f600cc0b684570b3e0f341e1803500a20ecc013804901c6027c03186e30de20442009c015000e004c08287ca8027001c0098005040e0ba44f08051151a006406e400b800a19843e38007000a002c00682070f9a278400982f9087a1e5c017829b002a027c281806b0f92) (ReplayFast.packedGroup 1 0x1c0008003000a003400282070f921f2c0998511007d000600080c0800f197c002c00102f5000e3e88001800a0ac4001800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2362262 : (runProg 6 (evenMask 217) (s2362262,get4 s2362262 0) p2362262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h96 h105 h107 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2362262 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4149,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1102 70),(R u7 Z1965 7),Z2814⟩,⟨(R Z472 u66 66),(R u123 Z1368 123),(R (R Z2272 u107 107) u112 112),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u70 Z677 70),Z1546,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3489⟩,⟨Z898,Z1784,Z2697,Z4051⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4165,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R u71 Z2004 71),Z2839⟩,⟨Z528,Z1416,(R (R Z2328 u105 105) u125 125),(R u123 Z3255 123)⟩,⟨(R u71 Z726 71),(R Z1582 u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3642⟩,⟨Z952,Z1840,(R (R Z2748 u113 113) u125 125),Z4072⟩⟩,⟨⟨(R u1 Z383 1),(R u57 Z1225 57),(R u57 Z2074 57),(R u128 Z2887 128)⟩,⟨Z590,Z1457,Z2354,Z3323⟩,⟨(R u1 Z798 1),Z1695,Z2610,Z3824⟩,⟨(R Z1025 u5 5),Z1880,Z2768,(R (R Z4090 u32 32) u96 96)⟩⟩,⟨⟨Z440,Z1307,Z2158,(R u123 (R u121 Z3038 121) 123)⟩,⟨(R Z631 u69 69),(R Z1502 u32 32),(R u48 (R u43 Z2387 43) 48),Z3390⟩,⟨(R Z868 u2 2),Z1736,Z2678,Z4031⟩,⟨Z1057,(R u6 Z1920 6),Z2792,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1113 7),(R u7 Z1974 7),Z2819⟩,⟨(R u43 Z484 43),Z1378,(R (R Z2297 u61 61) u173 173),Z3211⟩,⟨(R u7 Z691 7),Z1552,(R u57 Z2490 57),Z3517⟩,⟨Z916,(R (R Z1798 u67 67) u107 107),Z2703,Z4057⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1156 71),(R u48 Z2022 48),Z2844⟩,⟨Z557,(R Z1424 u96 96),(R u48 Z2332 48),(R u128 Z3301 128)⟩,⟨(R u71 Z732 71),Z1586,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3663⟩,⟨Z982,Z1847,Z2753,Z4076⟩⟩,⟨⟨(R u65 Z396 65),(R u57 Z1235 57),(R u57 Z2081 57),(R u128 Z2903 128)⟩,⟨Z607,(R (R Z1477 u89 89) u125 125),Z2363,Z3357⟩,⟨(R u65 Z821 65),Z1710,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4015⟩,⟨Z1035,Z1886,Z2777,(R (R Z4096 u32 32) u96 96)⟩⟩,⟨⟨Z448,(R (R Z1319 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),(R u128 (R u123 Z3083 123) 128)⟩,⟨(R u6 Z647 6),Z1514,(R u48 Z2392 48),Z3417⟩,⟨Z876,(R Z1744 u66 66),Z2683,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u6 Z1069 6),(R u6 Z1925 6),Z2797,Z4118⟩⟩⟩,⟨⟨⟨⟨Z161,Z4157,Z161,Z161⟩,(R u7 Z1126 7),(R u71 Z1988 71),Z2824⟩,⟨(R Z495 u3 3),Z1389,Z2304,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z701 7),Z1571,(R u57 Z2499 57),Z3546⟩,⟨Z928,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2721 u61 61) u181 181),Z4061⟩⟩,⟨⟨(R u71 Z313 71),Z1193,Z2043,Z2853⟩,⟨Z574,Z1431,Z2339,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨(R u48 Z752 48),(R u1 Z1653 1),Z2586,Z3756⟩,⟨Z998,Z1851,Z2759,Z4081⟩⟩,⟨⟨Z421,Z1275,Z2126,(R u57 Z2926 57)⟩,⟨Z613,Z1481,(R Z2377 u112 112),Z3376⟩,⟨Z845,Z1721,Z2630,(R (R Z4019 u32 32) u96 96)⟩,⟨Z1043,Z1895,Z2783,(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨Z454,Z1334,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u123 Z3087 123)⟩,⟨(R u70 Z661 70),Z1526,(R u43 Z2401 43),Z3441⟩,⟨Z884,Z1749,Z2687,Z4043⟩,⟨(R u6 Z1077 6),(R u70 Z1941 70),Z2805,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4161,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1139 71),(R u71 Z1999 71),Z2834⟩,⟨(R (R Z524 u67 67) u107 107),Z1403,(R (R Z2323 u105 105) u125 125),(R u128 (R u123 Z3244 123) 128)⟩,⟨(R u71 Z717 71),Z1576,Z2511,Z3611⟩,⟨(R Z948 u67 67),Z1828,(R (R Z2726 u61 61) u181 181),Z4065⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1213 u72 72) u96 96),(R (R Z2063 u72 72) u112 112),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z578,(R (R Z1450 u61 61) u157 157),(R u48 Z2343 48),Z3318⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u65 Z1673 65),(R (R Z2592 u113 113) u122 122),Z3816⟩,⟨Z1002,Z1869,Z2764,Z4086⟩⟩,⟨⟨Z431,(R (R Z1293 u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u123 (R u121 Z3026 121) 123)⟩,⟨Z622,Z1490,(R u48 (R u43 Z2383 43) 48),Z3384⟩,⟨Z858,Z1727,Z2674,Z4027⟩,⟨(R Z1053 u69 69),Z1905,Z2787,Z4108⟩⟩,⟨⟨Z463,(R u123 Z1355 123),Z2263,Z3178⟩,⟨(R u70 Z670 70),(R Z1531 u96 96),(R (R Z2430 u107 107) u112 112),Z3469⟩,⟨(R Z894 u66 66),(R u43 Z1763 43),Z2691,Z4047⟩,⟨(R u70 Z1093 70),(R u70 Z1950 70),Z2809,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4150,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1103 70),(R u7 Z1967 7),Z2815⟩,⟨Z474,(R Z1369 u89 89),(R (R Z2274 u107 107) u112 112),(R u128 Z3198 128)⟩,⟨(R u70 Z679 70),Z1547,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3491⟩,⟨Z905,(R (R Z1794 u67 67) u107 107),Z2698,Z4052⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4166,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z2005,Z2840⟩,⟨Z538,Z1417,Z2329,(R u128 Z3291 128)⟩,⟨(R u71 Z727 71),(R Z1583 u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3645⟩,⟨(R (R Z975 u52 52) u148 148),Z1841,(R Z2750 u125 125),Z4073⟩⟩,⟨⟨(R u1 Z385 1),(R u57 Z1226 57),(R u57 (R u43 Z2076 43) 57),(R u128 Z2890 128)⟩,⟨Z599,Z1462,Z2360,Z3325⟩,⟨(R u1 Z802 1),Z1698,Z2613,Z3854⟩,⟨(R Z1027 u5 5),Z1881,Z2770,(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨(R Z442 u2 2),Z1312,Z2161,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z633,(R Z1505 u32 32),(R u48 (R u43 Z2388 43) 48),Z3412⟩,⟨Z872,(R Z1741 u66 66),Z2679,Z4032⟩,⟨(R u6 Z1060 6),(R u6 Z1921 6),Z2793,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4154,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),(R u7 Z1976 7),Z2820⟩,⟨(R u43 Z487 43),Z1379,(R (R Z2299 u61 61) u173 173),Z3231⟩,⟨(R u7 Z694 7),Z1553,(R u57 Z2493 57),Z3519⟩,⟨(R Z919 u3 3),Z1799,Z2704,Z4058⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1158,(R u48 Z2025 48),Z2845⟩,⟨Z568,(R Z1426 u96 96),(R u48 Z2333 48),(R u128 (R Z3311 u112 112) 128)⟩,⟨Z735,(R u1 Z1644 1),Z2579,Z3689⟩,⟨Z985,Z1848,Z2754,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z399 65),Z1237,(R u57 Z2083 57),Z2904⟩,⟨Z609,(R Z1478 u125 125),Z2365,Z3372⟩,⟨(R u65 Z824 65),(R Z1715 u2 2),(R u123 Z2625 123),Z4016⟩,⟨Z1037,Z1889,Z2780,(R (R Z4097 u32 32) u96 96)⟩⟩,⟨⟨Z450,(R (R Z1320 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),(R u128 (R u123 Z3084 123) 128)⟩,⟨(R u6 Z650 6),Z1516,(R u43 Z2394 43),Z3422⟩,⟨Z878,(R Z1745 u66 66),Z2684,Z4037⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),Z2800,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4158,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1127 7),(R u71 Z1991 71),Z2829⟩,⟨Z501,Z1390,Z2306,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z703 7),Z1572,(R u57 Z2502 57),Z3559⟩,⟨Z929,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2722 u61 61) u181 181),Z4062⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1196,Z2049,Z2854⟩,⟨Z575,Z1433,(R u48 Z2340 48),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩,⟨(R (R Z760 u8 8) u32 32),(R u1 Z1656 1),(R (R Z2588 u113 113) u122 122),Z3769⟩,⟨Z999,Z1852,Z2760,Z4083⟩⟩,⟨⟨Z424,Z1277,Z2135,(R u57 Z2927 57)⟩,⟨Z616,Z1486,(R Z2379 u112 112),Z3378⟩,⟨Z847,Z1722,(R u123 Z2638 123),Z4020⟩,⟨Z1045,(R Z1900 u69 69),Z2784,(R (R Z4101 u32 32) u96 96)⟩⟩,⟨⟨Z457,(R (R Z1344 u59 59) u155 155),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R u123 Z3088 123)⟩,⟨(R u70 Z664 70),(R Z1528 u96 96),Z2422,Z3443⟩,⟨Z886,(R u43 Z1751 43),Z2688,Z4044⟩,⟨(R u70 Z1086 70),(R u70 Z1944 70),Z2806,Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4162,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1142 71),(R u71 Z2000 71),Z2835⟩,⟨(R (R Z525 u67 67) u107 107),Z1404,(R (R Z2325 u105 105) u125 125),(R u128 Z3245 128)⟩,⟨(R u71 Z720 71),Z1578,Z2541,Z3613⟩,⟨(R Z949 u67 67),Z1836,Z2736,Z4066⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1214 u72 72) u96 96),(R u57 (R u43 Z2067 43) 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z579,(R (R Z1451 u61 61) u157 157),(R u48 Z2345 48),Z3319⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u65 Z1679 65),(R Z2593 u122 122),Z3817⟩,⟨Z1003,(R Z1874 u5 5),Z2765,Z4087⟩⟩,⟨⟨Z433,(R (R Z1294 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u123 (R u121 Z3027 121) 123)⟩,⟨Z625,Z1491,(R u48 Z2384 48),Z3385⟩,⟨Z860,Z1730,Z2675,Z4028⟩,⟨(R Z1054 u69 69),(R u6 Z1912 6),Z2788,Z4109⟩⟩,⟨⟨Z466,(R u123 Z1357 123),Z2264,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z673 70),(R Z1533 u96 96),(R (R Z2431 u107 107) u112 112),Z3470⟩,⟨(R Z895 u66 66),(R Z1769 u3 3),Z2692,Z4048⟩,⟨(R u70 Z1095 70),(R u70 Z1951 70),Z2811,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4151,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1105,(R u7 Z1968 7),Z2817⟩,⟨(R u43 Z478 43),Z1375,Z2276,(R u128 Z3200 128)⟩,⟨Z682,Z1549,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3495⟩,⟨Z907,(R (R Z1796 u67 67) u107 107),Z2699,Z4054⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4167,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z2011,Z2841⟩,⟨(R (R Z550 u44 44) u140 140),Z1421,(R u48 Z2330 48),(R u128 Z3292 128)⟩,⟨(R u71 Z729 71),(R Z1584 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3651⟩,⟨Z979,Z1845,(R (R Z2751 u113 113) u125 125),Z4074⟩⟩,⟨⟨(R u1 Z386 1),(R u57 Z1229 57),(R u57 (R u43 Z2078 43) 57),(R u128 Z2896 128)⟩,⟨(R Z601 u5 5),Z1468,Z2361,Z3327⟩,⟨(R u1 Z804 1),Z1701,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3866⟩,⟨Z1032,Z1883,Z2771,(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z1317 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),(R u123 (R Z3050 u107 107) 123)⟩,⟨(R u6 Z642 6),Z1512,(R u48 (R u43 Z2389 43) 48),Z3413⟩,⟨Z873,(R Z1742 u66 66),Z2680,Z4033⟩,⟨(R u6 Z1063 6),(R u6 Z1923 6),Z2794,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4155,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1122 7),(R u7 Z1977 7),Z2821⟩,⟨(R u43 Z490 43),Z1384,(R (R Z2301 u61 61) u173 173),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z695 7),(R Z1555 u32 32),(R u57 Z2496 57),Z3521⟩,⟨Z925,Z1800,Z2707,Z4059⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1184 u8 8) u32 32),(R u48 Z2028 48),Z2846⟩,⟨Z569,Z1428,Z2335,(R u128 (R Z3312 u96 96) 128)⟩,⟨Z739,(R u1 Z1647 1),Z2580,Z3696⟩,⟨Z992,Z1849,Z2755,Z4078⟩⟩,⟨⟨(R u65 Z405 65),Z1269,Z2117,(R u128 Z2905 128)⟩,⟨Z610,(R (R Z1479 u89 89) u125 125),Z2372,Z3373⟩,⟨(R u65 Z830 65),(R Z1716 u2 2),Z2627,Z4017⟩,⟨Z1039,Z1890,Z2781,(R (R Z4098 u32 32) u96 96)⟩⟩,⟨⟨Z451,Z1322,(R (R Z2168 u105 105) u122 122),(R u128 (R u123 Z3085 123) 128)⟩,⟨(R u6 Z651 6),Z1517,Z2396,Z3425⟩,⟨Z880,Z1746,Z2685,Z4039⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),Z2801,Z4120⟩⟩⟩,⟨⟨⟨⟨Z187,Z4159,Z187,Z187⟩,(R u7 Z1129 7),(R u71 Z1993 71),Z2830⟩,⟨Z506,Z1391,Z2311,(R u128 (R u123 Z3242 123) 128)⟩,⟨(R u7 Z706 7),Z1573,(R u57 Z2503 57),Z3602⟩,⟨Z937,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2724 u61 61) u181 181),Z4063⟩⟩,⟨⟨Z368,Z1202,(R (R Z2059 u72 72) u112 112),Z2857⟩,⟨Z576,Z1434,(R u48 Z2341 48),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨Z766,(R u1 Z1659 1),(R (R Z2589 u113 113) u122 122),Z3773⟩,⟨Z1000,Z1860,Z2761,Z4084⟩⟩,⟨⟨Z425,(R (R Z1291 u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z618,Z1487,(R Z2381 u112 112),Z3380⟩,⟨Z854,Z1724,(R u123 Z2640 123),Z4025⟩,⟨Z1048,(R Z1901 u69 69),Z2785,Z4102⟩⟩,⟨⟨Z459,(R (R Z1345 u59 59) u155 155),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R u128 Z3096 128)⟩,⟨(R u70 Z667 70),(R Z1529 u96 96),Z2424,Z3445⟩,⟨Z889,(R u43 Z1754 43),Z2689,Z4045⟩,⟨(R u70 Z1089 70),(R u70 Z1947 70),Z2807,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4163,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1144 71),(R u71 Z2002 71),Z2836⟩,⟨(R (R Z526 u67 67) u107 107),Z1409,(R Z2326 u125 125),(R u128 Z3246 128)⟩,⟨(R u71 Z721 71),Z1579,Z2547,Z3632⟩,⟨(R Z950 u67 67),Z1837,Z2742,Z4070⟩⟩,⟨⟨(R u1 Z379 1),(R u57 Z1220 57),(R u57 Z2070 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z580,(R (R Z1453 u61 61) u157 157),Z2346,Z3320⟩,⟨Z792,(R (R Z1687 u105 105) u113 113),Z2594,Z3818⟩,⟨Z1004,(R Z1875 u5 5),Z2766,Z4088⟩⟩,⟨⟨Z434,(R (R Z1295 u58 58) u154 154),Z2154,(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z627 u69 69),Z1499,(R u48 Z2385 48),Z3386⟩,⟨Z863,Z1731,Z2676,Z4029⟩,⟨(R Z1055 u69 69),(R u6 Z1915 6),Z2790,Z4110⟩⟩,⟨⟨(R Z468 u66 66),(R u123 Z1366 123),Z2265,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z674 70),Z1534,(R (R Z2433 u107 107) u112 112),Z3472⟩,⟨(R Z896 u66 66),Z1773,Z2694,Z4049⟩,⟨(R u70 Z1097 70),Z1952,Z2812,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,(R u7 Z1971 7),Z2818⟩,⟨(R u43 Z481 43),Z1377,Z2283,(R (R Z3209 u122 122) u125 125)⟩,⟨Z686,Z1550,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3501⟩,⟨Z913,(R (R Z1797 u67 67) u107 107),Z2700,Z4056⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1155 71),(R u48 Z2019 48),Z2843⟩,⟨(R (R Z551 u44 44) u140 140),(R Z1423 u96 96),(R u48 Z2331 48),(R u128 Z3295 128)⟩,⟨(R u71 Z730 71),(R Z1585 u96 96),(R (R Z2566 u58 58) u178 178),Z3661⟩,⟨Z981,Z1846,(R (R Z2752 u113 113) u125 125),Z4075⟩⟩,⟨⟨(R Z391 u137 137),(R u57 Z1234 57),(R u57 (R u43 Z2080 43) 57),(R u128 Z2902 128)⟩,⟨(R Z602 u5 5),(R (R Z1476 u89 89) u125 125),Z2362,Z3328⟩,⟨(R u1 Z811 1),Z1707,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3868⟩,⟨Z1034,Z1884,Z2776,(R (R Z4095 u32 32) u96 96)⟩⟩,⟨⟨(R Z446 u2 2),(R (R Z1318 u89 89) u122 122),(R Z2165 u105 105),Z3052⟩,⟨(R u6 Z644 6),Z1513,(R u48 Z2390 48),Z3415⟩,⟨Z875,(R Z1743 u66 66),Z2681,Z4034⟩,⟨(R u6 Z1067 6),(R u6 Z1924 6),Z2796,Z4117⟩⟩⟩,⟨⟨⟨⟨Z141,Z4156,Z141,Z141⟩,(R u7 Z1124 7),(R u7 Z1978 7),Z2823⟩,⟨(R u43 Z493 43),Z1385,(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z700 7),(R Z1558 u32 32),(R u57 Z2497 57),Z3524⟩,⟨Z926,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2712,Z4060⟩⟩,⟨⟨(R u71 Z312 71),Z1190,(R Z2034 u8 8),Z2847⟩,⟨Z573,Z1430,Z2336,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨(R u48 Z746 48),(R u1 Z1650 1),Z2583,Z3749⟩,⟨Z997,Z1850,Z2758,Z4079⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1272,Z2124,Z2908⟩,⟨Z612,(R (R Z1480 u89 89) u125 125),Z2374,Z3375⟩,⟨(R (R Z840 u89 89) u113 113),Z1720,(R u123 Z2629 123),Z4018⟩,⟨Z1041,Z1892,Z2782,(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨Z453,Z1325,(R u43 Z2185 43),(R u123 Z3086 123)⟩,⟨(R u6 Z653 6),Z1525,(R u43 Z2399 43),Z3427⟩,⟨Z882,(R u43 Z1748 43),Z2686,Z4041⟩,⟨(R u6 Z1076 6),(R u70 Z1940 70),Z2802,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4160,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),(R u71 Z1997 71),Z2833⟩,⟨Z512,Z1395,Z2317,(R u128 (R u123 Z3243 123) 128)⟩,⟨(R u71 Z714 71),Z1575,(R u57 Z2505 57),Z3610⟩,⟨Z939,Z1827,(R (R Z2725 u61 61) u181 181),(R (R Z4064 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1210 u72 72) u96 96),(R (R Z2061 u72 72) u112 112),Z2859⟩,⟨Z577,Z1440,(R u48 Z2342 48),Z3317⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u65 Z1670 65),(R (R Z2591 u113 113) u122 122),Z3811⟩,⟨Z1001,Z1866,Z2762,Z4085⟩⟩,⟨⟨Z428,(R (R Z1292 u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z619,Z1488,Z2382,Z3382⟩,⟨Z856,Z1725,(R Z2643 u113 113),Z4026⟩,⟨(R Z1051 u69 69),(R Z1902 u69 69),Z2786,Z4106⟩⟩,⟨⟨Z460,(R (R Z1346 u59 59) u155 155),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3158⟩,⟨(R u70 Z668 70),(R Z1530 u96 96),(R (R Z2429 u107 107) u112 112),Z3446⟩,⟨(R Z892 u66 66),(R u43 Z1760 43),Z2690,Z4046⟩,⟨(R u70 Z1091 70),(R u70 Z1949 70),Z2808,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4164,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1148 71),(R u71 Z2003 71),Z2838⟩,⟨Z527,Z1415,(R (R Z2327 u105 105) u125 125),(R u128 Z3247 128)⟩,⟨(R u71 Z723 71),(R Z1581 u96 96),Z2548,Z3641⟩,⟨Z951,Z1839,(R (R Z2747 u113 113) u125 125),Z4071⟩⟩,⟨⟨(R u1 Z382 1),(R u57 Z1223 57),(R u57 Z2072 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z586,Z1456,Z2348,Z3321⟩,⟨(R u1 Z795 1),Z1693,Z2606,Z3823⟩,⟨Z1022,Z1879,Z2767,Z4089⟩⟩,⟨⟨Z437,Z1306,Z2156,(R u123 (R u121 Z3036 121) 123)⟩,⟨(R Z628 u69 69),Z1500,(R u48 Z2386 48),Z3388⟩,⟨(R Z866 u2 2),Z1733,Z2677,Z4030⟩,⟨(R Z1056 u69 69),(R u6 Z1918 6),Z2791,Z4111⟩⟩,⟨⟨(R Z469 u66 66),(R u123 Z1367 123),(R (R Z2270 u107 107) u112 112),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z676 70),Z1545,(R u48 Z2437 48),Z3488⟩,⟨(R Z897 u66 66),Z1775,Z2695,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u70 Z1100 70),Z1958,Z2813,Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2362262 ok2362262)
