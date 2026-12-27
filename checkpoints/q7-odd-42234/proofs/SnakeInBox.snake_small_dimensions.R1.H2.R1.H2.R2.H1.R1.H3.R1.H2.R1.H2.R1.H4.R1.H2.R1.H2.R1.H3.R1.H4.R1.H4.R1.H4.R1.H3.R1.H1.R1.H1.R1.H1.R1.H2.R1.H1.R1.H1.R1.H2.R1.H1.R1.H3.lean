import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2293783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 129205167022243) (lf 15436021862) (lf 129205167022243) (lf 129205167022243)) (lf 7449731147) (lf 7449960523)) (node (node (lf 647199) (lf 14362001413) (lf 647199) (lf 647199)) (lf 1564823) (lf 1531270608053633044) (lf 9372026984762097385646)) (node (node (lf 18143619768329) (lf 14227767313) (lf 18143619768329) (lf 18143619768329)) (lf 2105533) (lf 68725718605853) (lf 3227913)) (node (node (lf 53328528793629) (lf 116560715481146) (lf 53328528793629) (lf 53328528793629)) (lf 8486430125394151096454) (lf 1585320401457348640) (lf 3178813))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 846773498580123812) (lf 53331750412365) (lf 8389484645)) (node (node (lf 401425) (lf 1015813) (lf 401425) (lf 401425)) (lf 103916399583387) (lf 1540282755446358038) (lf 679987)) (node (node (lf 120409073885339) (lf 983057) (lf 120409073885339) (lf 120409073885339)) (lf 13356277955) (lf 123709890928845) (lf 3277077)) (node (node (lf 11476967587) (lf 126457259802696) (lf 11476967587) (lf 11476967587)) (lf 128107668906181) (lf 9445746397716005126304) (lf 3211591))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 132506252353737) (lf 62129856929895)) (node (node (lf 82814444134824463330082835) (lf 14227767303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570810909) (lf 123159866687700) (lf 210015244632126)) (node (node (lf 6241361941) (lf 16107044888) (lf 6241361941) (lf 6241361941)) (lf 55531042086981) (lf 69825364451415) (lf 3277089)) (node (node (lf 94569074278532) (lf 119861129461846) (lf 94569074278532) (lf 94569074278532)) (lf 120410282221763) (lf 15504007331) (lf 3277139))) (node (node (node (lf 9887797121271134814212) (lf 1106053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959840787) (lf 14698586323) (lf 140203907735787)) (node (node (lf 83418980732527781374738436) (lf 983047) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1564831) (lf 121510733373595) (lf 3162371)) (node (node (lf 2080595991) (lf 1015848) (lf 2080595991) (lf 2080595991)) (lf 56630687899719) (lf 122610245099727) (lf 3309867)) (node (node (lf 1333091880732508196) (lf 139652607492186) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 663629) (lf 131407277777095) (lf 3244381)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 3020251173) (lf 15704457322) (lf 3020251173) (lf 3020251173)) (lf 100949364644900102929465414) (lf 61030076801099)) (node (node (lf 1433745) (lf 15033171973) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 990910679573217476) (lf 7584210993)) (node (node (lf 1261025489527685128) (lf 14630469649) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1153025970829394080) (lf 68725987057741) (lf 3260685)) (node (node (lf 10625756950164884652048) (lf 12483067962) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 44535120453701) (lf 123710025212113) (lf 3244351))) (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (lf 7449485359) (lf 53331750395977) (lf 8389484589)) (node (node (lf 1450129) (lf 1187847) (lf 1450129) (lf 1450129)) (lf 855787295844221098) (lf 122610110881991) (lf 1728691)) (node (node (lf 120409073868947) (lf 17046683665) (lf 120409073868947) (lf 120409073868947)) (lf 13624729795) (lf 1008927826794610844) (lf 3408153)) (node (node (lf 15235113123) (lf 13422788680) (lf 15235113123) (lf 15235113123)) (lf 8560262138234951729288) (lf 6913040483) (lf 3408201))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 1728595) (lf 62129856897071)) (node (node (lf 10403111059) (lf 14630469639) (lf 10403111059) (lf 10403111059)) (lf 12685107357) (lf 1794139) (lf 141304358756543)) (node (node (lf 10537361557) (lf 426024) (lf 10537361557) (lf 10537361557)) (lf 117111478853827) (lf 69825364418639) (lf 3227941)) (node (node (lf 56627600613411) (lf 128657222615126) (lf 56627600613411) (lf 56627600613411)) (lf 129206509461699) (lf 6778806309) (lf 3473749))) (node (node (node (lf 1286277) (lf 196613) (lf 1286277) (lf 1286277)) (lf 12550824099) (lf 14430134467) (lf 132507192058063)) (node (node (lf 954848892909928580) (lf 17046683655) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819325103) (lf 999920078253867162) (lf 3227907)) (node (node (lf 6375596055) (lf 14227767348) (lf 6375596055) (lf 6375596055)) (lf 98530627489893313900199942) (lf 140202699612319) (lf 3309873)) (node (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (lf 14027432139) (lf 1071984270166999238) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 4094042157) (lf 16107143280) (lf 4094042157) (lf 4094042157)) (lf 13893198023) (lf 129207851638955)) (node (node (lf 1695879) (lf 15435874309) (lf 1695879) (lf 1695879)) (lf 34638576115739) (lf 990909030104334484) (lf 1153054011731804368)) (node (node (lf 50031738724379) (lf 819217) (lf 50031738724379) (lf 50031738724379)) (lf 5570601027) (lf 105180088500219139439820828) (lf 3211535)) (node (node (lf 2617548835) (lf 12483231802) (lf 2617548835) (lf 2617548835)) (lf 1477220814650114056) (lf 141302345490649) (lf 3547567))) (node (node (node (lf 1220741) (lf 3539315) (lf 1220741) (lf 1220741)) (lf 4228243495) (lf 101553310987325458780586000) (lf 8389533773)) (node (node (lf 1812111379) (lf 1105944) (lf 1812111379) (lf 1812111379)) (lf 855786745484361882) (lf 999917878962176150) (lf 3080313)) (node (node (lf 2214830107) (lf 12482723864) (lf 2214830107) (lf 2214830107)) (lf 1613893) (lf 69825498701915) (lf 3162395)) (node (node (lf 55528088969251) (lf 123159530176596) (lf 55528088969251) (lf 55528088969251)) (lf 50032947060803) (lf 7181492323) (lf 3260747))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849709) (lf 5704933395) (lf 61030076833839)) (node (node (lf 29138736029715) (lf 819207) (lf 29138736029715) (lf 29138736029715)) (lf 69823216705567) (lf 12765570287955625001034) (lf 140754602934462)) (node (node (lf 12684861589) (lf 14362001448) (lf 12684861589) (lf 12684861589)) (lf 954873085387358340) (lf 123710025195727) (lf 3309863)) (node (node (lf 10847144907794593103878) (lf 139652339056726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1053955576194228418) (lf 1892455) (lf 3408215))) (node (node (node (lf 1679533) (lf 425989) (lf 1679533) (lf 1679533)) (lf 29140480991253) (lf 8043744303020015894674) (lf 140203773485287)) (node (node (lf 10256524826167014998022) (lf 327697) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 140200551866527) (lf 1810525) (lf 3416479)) (node (node (lf 14966595743) (lf 819252) (lf 14966595743) (lf 14966595743)) (lf 127007083520195) (lf 9371954918371161129118) (lf 3473717)) (node (node (lf 102816082665643) (lf 15435874404) (lf 102816082665643) (lf 102816082665643)) (lf 14832738501) (lf 1071983720075411622) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 11879686315) (lf 17046683772) (lf 11879686315) (lf 11879686315)) (lf 16040714439) (lf 129207784521898)) (node (node (lf 927837191354318982) (lf 16107044869) (lf 927837191354318982) (lf 927837191354318982)) (lf 11584825526706189451290) (lf 47834326425623) (lf 9445818464106941382832)) (node (node (lf 10404368998033204142098) (lf 15704342545) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6644359235) (lf 123709890977997) (lf 3326223)) (node (node (lf 3422871587) (lf 117661166649416) (lf 3422871587) (lf 3422871587)) (lf 128106595147973) (lf 123709890896033) (lf 3195205))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (lf 12819243183) (lf 132506252353743) (lf 13429788193594113032236)) (node (node (lf 3422740499) (lf 1105972) (lf 3422740499) (lf 3422740499)) (lf 68723570860085) (lf 123709622509781) (lf 208915598639164)) (node (node (lf 2214830101) (lf 15033171992) (lf 2214830101) (lf 2214830101)) (lf 55531042021443) (lf 53332690001951) (lf 3522845)) (node (node (lf 55528894308389) (lf 131955623329876) (lf 55528894308389) (lf 55528894308389)) (lf 12175328513094859710530) (lf 7181459491) (lf 3211601))) (node (node (node (lf 630801) (lf 3441023) (lf 630801) (lf 630801)) (lf 3959857203) (lf 6107586627) (lf 69826438291503)) (node (node (lf 29139004497941) (lf 15704342535) (lf 29139004497941) (lf 29139004497941)) (lf 12819325103) (lf 12765570287405265141786) (lf 17249067249)) (node (node (lf 2214846491) (lf 15435874344) (lf 2214846491) (lf 2214846491)) (lf 47833655337027) (lf 140202833862871) (lf 3162411)) (node (node (lf 15503581351) (lf 128657491050586) (lf 15503581351) (lf 15503581351)) (lf 6241755211) (lf 1612349146651181094) (lf 3391835))) (node (node (node (lf 647185) (lf 13422362629) (lf 647185) (lf 647185)) (lf 1387137825643986964) (lf 46734814781461) (lf 140203773485231)) (node (node (lf 14429708439) (lf 12482723857) (lf 14429708439) (lf 14429708439)) (lf 1564833) (lf 53332555816989) (lf 3547567)) (node (node (lf 12819095703) (lf 983092) (lf 12819095703) (lf 12819095703)) (lf 118211393151171) (lf 53332690051153) (lf 3391803)) (node (node (lf 129205167038635) (lf 1015908) (lf 129205167038635) (lf 129205167038635)) (lf 5436465223) (lf 15638249672) (lf 3228003))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 837765199746654370) (lf 15436054630) (lf 837765199746654370) (lf 837765199746654370)) (lf 6375989319) (lf 7449960491)) (node (node (lf 647215) (lf 14362386518) (lf 647215) (lf 647215)) (lf 1368215) (lf 1531274456545656852) (lf 9372022478413690945710)) (node (node (lf 18143619751945) (lf 14228267092) (lf 18143619751945) (lf 18143619751945)) (lf 12685025441) (lf 53332555767885) (lf 3178765)) (node (node (lf 53328528793625) (lf 117660227125306) (lf 53328528793625) (lf 53328528793625)) (lf 8486466154191170060422) (lf 12986944728738600452128) (lf 3277117))) (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 53331750412361) (lf 7181475917)) (node (node (lf 663569) (lf 1089660) (lf 663569) (lf 663569)) (lf 105015911276715) (lf 1540278906820018198) (lf 203416228479026)) (node (node (lf 102815008776339) (lf 1187960) (lf 102815008776339) (lf 102815008776339)) (lf 13624713411) (lf 123709890928797) (lf 3211543)) (node (node (lf 11476983971) (lf 128656283091016) (lf 11476983971) (lf 11476983971)) (lf 128107668971721) (lf 9445746397715736690848) (lf 3227975))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 8265082710607389065360) (lf 69826572574827)) (node (node (lf 10134659219) (lf 14228185172) (lf 10134659219) (lf 10134659219)) (lf 11658617006051033448476) (lf 119311374647496) (lf 210015244501054)) (node (node (lf 6241624093) (lf 983064) (lf 6241624093) (lf 6241624093)) (lf 97926090784102505085681668) (lf 52232909938719) (lf 3359011)) (node (node (lf 11074289796) (lf 123159664394326) (lf 11074289796) (lf 11074289796)) (lf 129206375243971) (lf 15772442819) (lf 3375445))) (node (node (node (lf 1286289) (lf 1187845) (lf 1286289) (lf 1286289)) (lf 1532083) (lf 14295916739) (lf 132507192090831)) (node (node (lf 83418980840616371454885892) (lf 1106040) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 2089151) (lf 122610245066907) (lf 3187075)) (node (node (lf 4228112411) (lf 17046683688) (lf 4228112411) (lf 4228112411)) (lf 56630151012419) (lf 140202699612375) (lf 3178801)) (node (node (lf 1333088032240467976) (lf 15033204832) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 6241755205) (lf 128108608413863) (lf 3277149)))) (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (node (lf 4094009387) (lf 15704490090) (lf 4094009387) (lf 4094009387)) (lf 14027448523) (lf 61030076801067)) (node (node (lf 1695889) (lf 15033475168) (lf 1695889) (lf 1695889)) (lf 34638710399019) (lf 8117540287063797563540) (lf 1657386792661942320)) (node (node (lf 1261025489527668744) (lf 14630920282) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1597507) (lf 68725987057693) (lf 3293453)) (node (node (lf 15100813471) (lf 126456320278586) (lf 15100813471) (lf 15100813471)) (lf 44535120453641) (lf 141302345490653) (lf 3277119))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (lf 3154468903) (lf 62127843418185) (lf 8389533797)) (node (node (lf 1712273) (lf 1105937) (lf 1712273) (lf 1712273)) (lf 855787295844221082) (lf 122610110881943) (lf 15168323762)) (node (node (lf 837756402579759250) (lf 17046839422) (lf 837756402579759250) (lf 837756402579759250)) (lf 15235342531) (lf 1826911) (lf 3424537)) (node (node (lf 8338730055520019054755) (lf 139651399532616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8560262142083443769480) (lf 7181475939) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 5839167571) (lf 69826572574799)) (node (node (lf 14161240211) (lf 14630838362) (lf 14161240211) (lf 14161240211)) (lf 103916332482716) (lf 52233044189267) (lf 140203773386943)) (node (node (lf 12684861595) (lf 12482723880) (lf 12684861595) (lf 12684861595)) (lf 117111747322053) (lf 69825364418591) (lf 3309861)) (node (node (lf 56628003282983) (lf 131955757547606) (lf 56628003282983) (lf 56628003282983)) (lf 129207314800843) (lf 55531981545509) (lf 3490133))) (node (node (node (lf 1679493) (lf 1089560) (lf 1679493) (lf 1679493)) (lf 12550824083) (lf 14430134419) (lf 132507192058031)) (node (node (lf 1237015) (lf 17046757502) (lf 1237015) (lf 1237015)) (lf 12819325087) (lf 999920078253801626) (lf 3260675)) (node (node (lf 6375858207) (lf 14362001460) (lf 6375858207) (lf 6375858207)) (lf 98531217785703672605851654) (lf 140202699579599) (lf 3375413)) (node (node (lf 10994520702001000833058) (lf 15033368672) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13758980293) (lf 1071984270166999206) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 401453) (lf 139654083887216) (lf 401453) (lf 401453)) (lf 14966972619) (lf 130857656139978)) (node (node (lf 1433759) (lf 15436128358) (lf 1433759) (lf 1433759)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 1153054011731804336)) (node (node (lf 50031738740763) (lf 1187940) (lf 50031738740763) (lf 50031738740763)) (lf 6644342851) (lf 105181121531399715726917660) (lf 3244303)) (node (node (lf 2885984291) (lf 12483264570) (lf 2885984291) (lf 2885984291)) (lf 1477224663142154248) (lf 123710025113761) (lf 3457347))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (lf 7449468967) (lf 101553901283135817486237712) (lf 8389533741)) (node (node (lf 3422724115) (lf 327687) (lf 3422724115) (lf 3422724115)) (lf 1548349) (lf 972895731106496662) (lf 3080313)) (node (node (lf 1946378261) (lf 14227767320) (lf 1946378261) (lf 1946378261)) (lf 46734143692867) (lf 53332690034719) (lf 3195163)) (node (node (lf 55528894275619) (lf 14227898452) (lf 55528894275619) (lf 55528894275619)) (lf 58829979623499) (lf 6913024067) (lf 3342667))) (node (node (node (lf 79174032212100) (lf 3359103) (lf 79174032212100) (lf 79174032212100)) (lf 16174686383) (lf 6107619411) (lf 69826438324303)) (node (node (lf 46730922074131) (lf 1106020) (lf 46730922074131) (lf 46730922074131)) (lf 1432179320012783646) (lf 12765570287955625000986) (lf 1153061708313116862)) (node (node (lf 14832345237) (lf 14630469672) (lf 14832345237) (lf 14832345237)) (lf 954875284410613892) (lf 140202833862875) (lf 3375401)) (node (node (lf 11745419427) (lf 123159932829786) (lf 11745419427) (lf 11745419427)) (lf 1679437) (lf 61029808365639) (lf 3424599))) (node (node (node (lf 918828892453732484) (lf 1089588) (lf 918828892453732484) (lf 918828892453732484)) (lf 33538661720085) (lf 1744981) (lf 131407411994831)) (node (node (lf 10256777031044682629126) (lf 1187880) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 17114325167) (lf 53332555817045) (lf 3449251)) (node (node (lf 10671579287) (lf 15435874356) (lf 10671579287) (lf 10671579287)) (lf 118211393167559) (lf 9371954918370892693662) (lf 3506485)) (node (node (lf 129204361732267) (lf 15704342628) (lf 129204361732267) (lf 129204361732267)) (lf 990906280989769924) (lf 132506789404873) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 1187857) (lf 16107217008) (lf 1187857) (lf 1187857)) (lf 11584834533905444192282) (lf 52232641372183) (lf 1153054011328954544)) (node (node (lf 10404369013426501156891) (lf 15704662122) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 5570650179) (lf 123709890977949) (lf 3522835)) (node (node (lf 6644097059) (lf 119860189937736) (lf 6644097059) (lf 6644097059)) (lf 119311039013063) (lf 9445746397716005191888) (lf 3227973))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (lf 11745452199) (lf 123709085556937) (lf 13429734147099646853164)) (node (node (lf 5570224147) (lf 12482723847) (lf 5570224147) (lf 5570224147)) (lf 68723570860077) (lf 119311441764553) (lf 2089087)) (node (node (lf 4093911069) (lf 819224) (lf 4093911069) (lf 4093911069)) (lf 46734412161093) (lf 69825498701903) (lf 3178785)) (node (node (lf 55528894341157) (lf 14228062292) (lf 55528894341157) (lf 55528894341157)) (lf 12175328519692063703115) (lf 106993846205060452603936802) (lf 3342673))) (node (node (node (lf 368669) (lf 3506559) (lf 368669) (lf 368669)) (lf 3557187619) (lf 6107586579) (lf 110620845065368920025317422)) (node (node (lf 46731190542357) (lf 15704580202) (lf 46731190542357) (lf 46731190542357)) (lf 12819325087) (lf 122610379350227) (lf 17249067233)) (node (node (lf 2214846487) (lf 15704342568) (lf 2214846487) (lf 2214846487)) (lf 56629748359235) (lf 123710025162911) (lf 3195179)) (node (node (lf 1035923583015338118) (lf 131956025983066) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 630859) (lf 1612345298024710182) (lf 3440987))) (node (node (node (lf 385031) (lf 13422862408) (lf 385031) (lf 385031)) (lf 11363464594523139899412) (lf 51132995510293) (lf 140203773452495)) (node (node (lf 963857191810515078) (lf 12483436602) (lf 963857191810515078) (lf 963857191810515078)) (lf 2105535) (lf 68725718605909) (lf 3383707)) (node (node (lf 14966579351) (lf 1015860) (lf 14966579351) (lf 14966579351)) (lf 127008023044291) (lf 53332690051105) (lf 3440955)) (node (node (lf 102816082649251) (lf 17046683748) (lf 102816082649251) (lf 102816082649251)) (lf 6376005711) (lf 16108036296) (lf 3309923))))) (node (node (node (node (node (lf 286727) (lf 3506533) (lf 286727) (lf 286727)) (node (lf 1053937981860438178) (lf 139653412798566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7449731143) (lf 7181459531)) (node (node (lf 9961593105864873607174) (lf 14630469637) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819161239) (lf 121510599237829) (lf 1974385)) (node (node (lf 1261025489527685140) (lf 14362001425) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1450145) (lf 68725987057749) (lf 3195149)) (node (node (lf 53328528777241) (lf 119859250413626) (lf 53328528777241) (lf 53328528777241)) (lf 8486466157489704943750) (lf 1585320401457250336) (lf 3162431))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 62127843434569) (lf 7181475885)) (node (node (lf 1187977) (lf 17046683653) (lf 1187977) (lf 1187977)) (lf 105015911276699) (lf 1540282755446259734) (lf 1859795)) (node (node (lf 120407194820755) (lf 1015825) (lf 120407194820755) (lf 120407194820755)) (lf 14161584323) (lf 1008927827197264028) (lf 3227927)) (node (node (lf 12013854883) (lf 131954818023496) (lf 12013854883) (lf 12013854883)) (lf 7969930299079227113608) (lf 9445746396616225063072) (lf 3342663))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 8855446076609906966672) (lf 69826572574823)) (node (node (lf 10403094675) (lf 14362001415) (lf 10403094675) (lf 10403094675)) (lf 11658900734477227884572) (lf 123159866687688) (lf 141304358887647)) (node (node (lf 85837127663781805736280084) (lf 1015832) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 97926681079912863791333380) (lf 69825364451407) (lf 3522851)) (node (node (lf 11544076420) (lf 14362116182) (lf 11544076420) (lf 11544076420)) (lf 129207314784459) (lf 15772442787) (lf 3391829))) (node (node (node (lf 1417361) (lf 1089553) (lf 1417361) (lf 1417361)) (lf 1466531) (lf 14295916691) (lf 132507192090799)) (node (node (lf 117108525670547) (lf 1015815) (lf 117108525670547) (lf 117108525670547)) (lf 17114325167) (lf 122610245001371) (lf 3195139)) (node (node (lf 6375596059) (lf 12482723892) (lf 6375596059) (lf 6375596059)) (lf 56630687883331) (lf 122610245099679) (lf 3211569)) (node (node (lf 1333091880732508168) (lf 126458870415456) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 630853) (lf 127008828350631) (lf 3342685)))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 368683) (lf 139653681234026) (lf 368683) (lf 368683)) (lf 14966989007) (lf 13355938164155175485482)) (node (node (lf 1302663) (lf 819205) (lf 1302663) (lf 1302663)) (lf 34638710399003) (lf 990910679573217428) (lf 141303419363561)) (node (node (lf 1269787) (lf 15033171985) (lf 1269787) (lf 1269787)) (lf 4765294659) (lf 68725718556749) (lf 3326221)) (node (node (lf 15100813469) (lf 128655343566906) (lf 15100813469) (lf 15100813469)) (lf 1477224663142154308) (lf 123710025212065) (lf 3309887))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (lf 4228243499) (lf 62128917192781) (lf 7584129101)) (node (node (lf 1204243) (lf 1187975) (lf 1204243) (lf 1204243)) (lf 855787295844155546) (lf 122609976533143) (lf 3080313)) (node (node (lf 981871590655615122) (lf 327704) (lf 981871590655615122) (lf 981871590655615122)) (lf 14161633475) (lf 53332690034775) (lf 3490073)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (lf 8560262142083443753096) (lf 6778806339) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11216124826914795126800) (lf 6107603027) (lf 69826572574767)) (node (node (lf 7748434236364146507923) (lf 15033171975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564735) (lf 52233044189211) (lf 140754603065566)) (node (node (lf 14832345243) (lf 13422362664) (lf 14832345243) (lf 14832345243)) (lf 7822338331541218279556) (lf 105784551419033653416149022) (lf 3211559)) (node (node (lf 56628003266595) (lf 14362280022) (lf 56628003266595) (lf 56628003266595)) (lf 129207314768067) (lf 6778560549) (lf 3539285))) (node (node (node (lf 1417373) (lf 327685) (lf 1417373) (lf 1417373)) (lf 33538661834789) (lf 14698569923) (lf 140203907735759)) (node (node (lf 47830433718291) (lf 196625) (lf 47830433718291) (lf 47830433718291)) (lf 17114325179) (lf 990912328639266970) (lf 3326211)) (node (node (lf 10805829787) (lf 14630469684) (lf 10805829787) (lf 10805829787)) (lf 98531217821735768159698950) (lf 140202699579551) (lf 3391797)) (node (node (lf 10994736874783114616866) (lf 15033401440) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14832738507) (lf 1044962122311188646) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 368677) (lf 1015928) (lf 368677) (lf 368677)) (lf 16040714443) (lf 130857656139946)) (node (node (lf 1695903) (lf 15704342533) (lf 1695903) (lf 1695903)) (lf 11584834534455804051482) (lf 1761367) (lf 1085498367650955440)) (node (node (lf 50031738707987) (lf 15435874321) (lf 50031738707987) (lf 50031738707987)) (lf 5033746499) (lf 105181121531399715324264476) (lf 3260687)) (node (node (lf 6644080675) (lf 139650460008506) (lf 6644080675) (lf 6644080675)) (lf 1477224663142137864) (lf 141302345490593) (lf 3490115))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (lf 7449600047) (lf 101553901350691461298487312) (lf 8389435469)) (node (node (lf 5570207763) (lf 1105960) (lf 5570207763) (lf 5570207763)) (lf 33539064504365) (lf 999917878962077846) (lf 3080313)) (node (node (lf 4093878299) (lf 14362001432) (lf 4093878299) (lf 4093878299)) (lf 55530236715075) (lf 53332690001999) (lf 3244315)) (node (node (lf 29140078370853) (lf 126458065109076) (lf 29140078370853) (lf 29140078370853)) (lf 50033081278531) (lf 6913024035) (lf 3457359))) (node (node (node (lf 237585) (lf 3383707) (lf 237585) (lf 237585)) (lf 16174686381) (lf 5839151171) (lf 69826438324271)) (node (node (lf 46731190509587) (lf 15435874311) (lf 46731190509587) (lf 46731190509587)) (lf 1432213954964602910) (lf 12765570287955624935450) (lf 140203706269886)) (node (node (lf 14832607389) (lf 15033172008) (lf 14832607389) (lf 14832607389)) (lf 954875284611965060) (lf 123710025195679) (lf 3408169)) (node (node (lf 127005338427555) (lf 14630551642) (lf 127005338427555) (lf 127005338427555)) (lf 5436448843) (lf 61029808136231) (lf 3490135))) (node (node (node (lf 253969) (lf 12482723845) (lf 253969) (lf 253969)) (lf 1387141674136125476) (lf 51132995625029) (lf 131407411994799)) (node (node (lf 10671546515) (lf 426001) (lf 10671546515) (lf 10671546515)) (lf 17114325151) (lf 53332555817037) (lf 3482023)) (node (node (lf 12819095707) (lf 15704342580) (lf 12819095707) (lf 12819095707)) (lf 127007486189767) (lf 9371950412022486253726) (lf 3522869)) (node (node (lf 102815948431523) (lf 16107044964) (lf 102815948431523) (lf 102815948431523)) (lf 1695823) (lf 131957033582792) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 8781650092566125297862) (lf 7584178277)) (node (node (lf 139273) (lf 983045) (lf 139273) (lf 139273)) (lf 105016045559987) (lf 1540282755446358086) (lf 811091)) (node (node (lf 102815008792731) (lf 16107044881) (lf 102815008792731) (lf 102815008792731)) (lf 6644392003) (lf 121510733455565) (lf 3195157)) (node (node (lf 6644129827) (lf 123158724870216) (lf 6644129827) (lf 6644129827)) (lf 128107668906183) (lf 8302034753247350751392) (lf 3342661))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (lf 12819226795) (lf 132505178579145) (lf 13429788193594112835628)) (node (node (lf 3422773267) (lf 12483354682) (lf 3422773267) (lf 3422773267)) (lf 68723570860061) (lf 123709622509769) (lf 69826438225983)) (node (node (lf 6241394717) (lf 15435874328) (lf 6241394717) (lf 6241394717)) (lf 55530505183301) (lf 69825498701855) (lf 3211553)) (node (node (lf 88255274378863047984037892) (lf 14228095060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 120410416455883) (lf 15772475619) (lf 3162451))) (node (node (node (lf 630813) (lf 1105925) (lf 630813) (lf 630813)) (lf 3557187603) (lf 102157552558725185994768402) (lf 110621361578709332567638062)) (node (node (lf 46732801155093) (lf 16107044871) (lf 46732801155093) (lf 46732801155093)) (lf 17114325179) (lf 122610379350219) (lf 17248952545)) (node (node (lf 4228128799) (lf 16107044904) (lf 4228128799) (lf 4228128799)) (lf 47834058006599) (lf 140202833862863) (lf 3244331)) (node (node (lf 22542605918217) (lf 14630715482) (lf 22542605918217) (lf 22542605918217)) (lf 5436448837) (lf 1612349146650951718) (lf 3490139))) (node (node (node (lf 647175) (lf 14227767301) (lf 647175) (lf 647175)) (lf 1387141674136010772) (lf 1531274456545771588) (lf 140203773452463)) (node (node (lf 18143619768341) (lf 13422362641) (lf 18143619768341) (lf 18143619768341)) (lf 1548465) (lf 51133398294557) (lf 3178761)) (node (node (lf 14966841503) (lf 17046683700) (lf 14966841503) (lf 14966841503)) (lf 127008023109831) (lf 53332555735073) (lf 3506491)) (node (node (lf 129204361715875) (lf 128658296356966) (lf 129204361715875) (lf 129204361715875)) (lf 7449747535) (lf 1925227) (lf 3375461))))) (node (node (node (node (node (lf 548871) (lf 3359079) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 7449862223) (lf 7181459499)) (node (node (lf 1302673) (lf 14630821978) (lf 1302673) (lf 1302673)) (lf 104465551376534) (lf 121510330671253) (lf 7584211025)) (node (node (lf 1261021641035644936) (lf 14362484822) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 2105521) (lf 53332555767837) (lf 3244301)) (node (node (lf 10625473221738958618640) (lf 123157785346106) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1646665) (lf 1585320401323032608) (lf 3211583))) (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (lf 4228259887) (lf 62128917192783) (lf 8389484621)) (node (node (lf 1319057) (lf 17046741118) (lf 1319057) (lf 1319057)) (lf 105015911211163) (lf 12617996332616565440534) (lf 1859763)) (node (node (lf 120409073901723) (lf 1187964) (lf 120409073901723) (lf 120409073901723)) (lf 15235326147) (lf 995415378645057692) (lf 3277079)) (node (node (lf 15235080355) (lf 13422755912) (lf 15235080355) (lf 15235080355)) (lf 8560226109437932765320) (lf 1859683) (lf 3375433))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (lf 8781505959783715651750) (lf 8855446076609772716176) (lf 62129856897103)) (node (node (lf 12013707411) (lf 14362402902) (lf 12013707411) (lf 12013707411)) (lf 12685107373) (lf 123159866671304) (lf 141304358887615)) (node (node (lf 10805813403) (lf 17046683672) (lf 10805813403) (lf 10805813403)) (lf 97926681115943859833552900) (lf 69825364451359) (lf 3195173)) (node (node (lf 1368103) (lf 126458199326806) (lf 1368103) (lf 1368103)) (lf 120410416439491) (lf 6778806341) (lf 3424597))) (node (node (node (lf 1679505) (lf 1187973) (lf 1679505) (lf 1679505)) (lf 1466515) (lf 14698602707) (lf 140203907735783)) (node (node (lf 85771907383428) (lf 1106044) (lf 85771907383428) (lf 85771907383428)) (lf 17114325151) (lf 999920078253867210) (lf 3219847)) (node (node (lf 4228112407) (lf 13422362676) (lf 4228112407) (lf 4228112407)) (lf 56630687948871) (lf 140202699612367) (lf 3244337)) (node (node (lf 1333091880732491784) (lf 128657893703776) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 761933) (lf 131407143297191) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391851) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288703013) (lf 16107110512) (lf 3288703013) (lf 3288703013)) (lf 16040730831) (lf 131407411962059)) (node (node (lf 1433735) (lf 1089636) (lf 1433735) (lf 1433735)) (lf 33539064487963) (lf 972894631594852500) (lf 132507192074417)) (node (node (lf 50029859676187) (lf 15033573472) (lf 50029859676187) (lf 50029859676187)) (lf 5033730115) (lf 68725718556701) (lf 3162383)) (node (node (lf 1335331) (lf 131953878499386) (lf 1335331) (lf 1335331)) (lf 12101424440460528091144) (lf 123710025179345) (lf 3350935))) (node (node (node (lf 1122437) (lf 3506547) (lf 1122437) (lf 1122437)) (lf 7449468971) (lf 62128917192777) (lf 7584129069)) (node (node (lf 1543675923) (lf 196615) (lf 1543675923) (lf 1543675923)) (lf 846779546229620890) (lf 999917878962176198) (lf 3080313)) (node (node (lf 1286173) (lf 426008) (lf 1286173) (lf 1286173)) (lf 8338874188302428700867) (lf 53332690034767) (lf 3522841)) (node (node (lf 29139809902627) (lf 119860995244116) (lf 29139809902627) (lf 29139809902627)) (lf 1663051) (lf 6778806307) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702701) (lf 5704933443) (lf 69826438324327)) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (lf 69823216705583) (lf 51133398278171) (lf 140754603065534)) (node (node (lf 14832378013) (lf 14227767336) (lf 14832378013) (lf 14832378013)) (lf 918844288368394372) (lf 123710025195735) (lf 3227943)) (node (node (lf 10846892702916925472774) (lf 14362312790) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 981897982156300482) (lf 1603336999258325028) (lf 3359063))) (node (node (node (lf 1679517) (lf 1089576) (lf 1679517) (lf 1679517)) (lf 33538661834773) (lf 14698569875) (lf 140203907735727)) (node (node (lf 47830836387863) (lf 1187864) (lf 47830836387863) (lf 47830836387863)) (lf 140200551866543) (lf 999919527894007962) (lf 3350935)) (node (node (lf 10805829783) (lf 15033172020) (lf 10805829783) (lf 10805829783)) (lf 118210990497987) (lf 8265145767599913156766) (lf 3424565)) (node (node (lf 10994736881380318609451) (lf 139653010145376) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14027432133) (lf 1071984270166769830) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 499757) (lf 17046683768) (lf 499757) (lf 499757)) (lf 14966972615) (lf 130857655943338)) (node (node (lf 1695919) (lf 15704563818) (lf 1695919) (lf 1695919)) (lf 11584834534455803985946) (lf 52232641470535) (lf 1153054011731607728)) (node (node (lf 10404224882845128286226) (lf 15436226662) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 5570617411) (lf 123709890978005) (lf 3293455)) (node (node (lf 2886000675) (lf 116561655005256) (lf 2886000675) (lf 2886000675)) (lf 119310502125765) (lf 141302345474265) (lf 3178821))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 132505178595529) (lf 8389435437)) (node (node (lf 1812127763) (lf 425991) (lf 1812127763) (lf 1812127763)) (lf 33539064504349) (lf 999917328870719638) (lf 8389369917)) (node (node (lf 6241361947) (lf 14630469656) (lf 6241361947) (lf 6241361947)) (lf 46734412128323) (lf 69825498701911) (lf 3277083)) (node (node (lf 55528357437477) (lf 128657088397396) (lf 55528357437477) (lf 55528357437477)) (lf 12175256455500821782594) (lf 7181459523) (lf 3178833))) (node (node (node (lf 368657) (lf 3408255) (lf 368657) (lf 368657)) (lf 1466419) (lf 5839151123) (lf 69826438291535)) (node (node (lf 46732801122323) (lf 15436144742) (lf 46732801122323) (lf 46732801122323)) (lf 1564859) (lf 12765561280206010400794) (lf 141304358904033)) (node (node (lf 1302559) (lf 819240) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 123710025162959) (lf 3457321)) (node (node (lf 15503515811) (lf 126458467762266) (lf 15503515811) (lf 15503515811)) (lf 5167996997) (lf 1612349146651181126) (lf 3359067))) (node (node (node (lf 385041) (lf 12483338298) (lf 385041) (lf 385041)) (lf 1387141674136125460) (lf 51132995624981) (lf 140203773485263)) (node (node (lf 14429642899) (lf 1187892) (lf 14429642899) (lf 14429642899)) (lf 1564849) (lf 68725987057755) (lf 3514795)) (node (node (lf 14966579355) (lf 16107044916) (lf 14966579355) (lf 14966579355)) (lf 127008023060679) (lf 1843297) (lf 3359035)) (node (node (lf 129204227498147) (lf 983140) (lf 129204227498147) (lf 129204227498147)) (lf 5436465227) (lf 16108036326) (lf 3195235)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1712209) (lf 8389533803)) (node (node (lf 270353) (lf 1089656) (lf 270353) (lf 270353)) (lf 103916399648939) (lf 12617996332616565440534) (lf 811059)) (node (node (lf 102814874558611) (lf 16107315312) (lf 102814874558611) (lf 102814874558611)) (lf 97322144410151951708749891) (lf 121510733455517) (lf 3227925)) (node (node (lf 87650737709102135901454371) (lf 13422592072) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 128107132035269) (lf 9445746397716005191840) (lf 3162439))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (lf 16040452267) (lf 132506252353741) (lf 1957999)) (node (node (lf 5570256915) (lf 13422878792) (lf 5570256915) (lf 5570256915)) (lf 68723570810925) (lf 123709622493385) (lf 210015244632158)) (node (node (lf 4093878293) (lf 15704342552) (lf 4093878293) (lf 4093878293)) (lf 55531042054213) (lf 52232909938767) (lf 3244321)) (node (node (lf 88255274414894044026257412) (lf 139652204838996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 129206509478091) (lf 15504007363) (lf 3227987))) (node (node (node (lf 630829) (lf 1089543) (lf 630829) (lf 630829)) (lf 3959840803) (lf 14430150867) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (lf 1564847) (lf 122610379350171) (lf 141304291786976)) (node (node (lf 6375612447) (lf 983080) (lf 6375612447) (lf 6375612447)) (lf 56630151028807) (lf 140202833862815) (lf 3260715)) (node (node (lf 10920688686960707141640) (lf 14630748250) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6241787981) (lf 128108608643271) (lf 3178845))) (node (node (node (lf 385055) (lf 14228168788) (lf 385055) (lf 385055)) (lf 1564851) (lf 1531274456545771540) (lf 8855513644349823500462)) (node (node (lf 13745439023113) (lf 13422960712) (lf 13745439023113) (lf 13745439023113)) (lf 1548449) (lf 68725718605901) (lf 3211529)) (node (node (lf 1318945) (lf 109963645616186) (lf 1318945) (lf 1318945)) (lf 7896134315035445444742) (lf 1585320401457348688) (lf 3522875)) (node (node (lf 129205167055019) (lf 131956831289446) (lf 129205167055019) (lf 129205167055019)) (lf 5302214727) (lf 7449960547) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p2293783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b843d6828f001e0ee42dc86a2977f018c0338524977b021438a881f0e4e03c25ddc0850e2a207c3a081868fe71fd43f94bb988be289a5dbc3a511fd2ed633086d497670ae435c46f1924e2e9437886d90de2249c5cdcb9b0cc22d125d8c2ed0d9d2dde5bb891a975f199c33089170b62246a5c2c5f3122e16a448946f18de22e1404580870ae6145c2ba4853815602a437dc6af106a1bec4298bad8d7e2eae31f8696973f18ac48f4b978df209d2378c9230d5a2ea448f8b9f124e24ac29584f1015602a40458087106a20dc37d86f110a6212435f86c30d7218fc16682b30d2e162c2b884df11ee0ae45cb4ba99746249a5d3c64517312e9648f8ba38c56244a5d0cac90fd92e7e03180670ab2158c2924b9d819e0cc42474b9b815602a434b4b99951a1afa5cbca4b11f529f653e8084972b2e3c5c9c6f30d592e4606e8278971f10bc2bf480b9076202a5c6c1b904ea2a9c5354b4996921aca5c5c5bd0c252e165c2806700c614a42a7852697130b8c3674b878fa2212c4154a4188960d8419f849d148211f25c2c903120e248c5c1c4f111de1f1635688370de21f145c0cb6d01ba23da55ecabd16d91bce379883896ff06e413e4b7d83722a525bdc7cf0df61fac2c04b7981ba23ba3eacb1d10691bde37b87d496ef198434b4b75889611f25b9c63f0bad2dc632186be96df2cbc5354b6d889611fa5b5c1830b0928763518a1d0d652da60eb85f096cf075c2f64b6594e209f25b1c64f0bad2d8629b86be96bf193c2ec4a4588aa1b8a51dc44f08a228b2372c8450dc91b9e37383391489183651d8084876f18341ed83b694eb1884493480794ea201a5aec0d904ed1d5e06e875696af2d5c48d4b5b8e0601825acc52b0b412d5e30e891e96ab2b2c3584b45968a246a5a9c44b1467037423f46e38dc628ca5a8c2cd05660c225a7c36109392d3635680dd16932d2441f4b4b909e2d2655a847e968f037413b4b458c42244a56ac46715a92d0e042865b0e2e1f9c4104b4190861eb259fc32307d60d4a59ec46109d12cee2d485ab1402197c504434d87e20d3259cc46906f617a425b866b0cd203e404c4b3787e20d4a59ac04b02150e6e258839b096d2cce0b7817906112c8617186d08edb2c843b64b318cce1a42597ca5f0d592cb657386ac8f57209c3d54b2b838e17c2594c52d0b012bf657e8894964f2aac41b4b259556120a591caa1108d2c864258754963f29fc24e47d390761f4a58ec8550f9d2c2e58588908f1702141698715103e1e2a58dc5b115830d842eb4abb81d622744388abb005600a43b68a8704f221d412b82d7050e21b40e38ac095e70fec5794b0d805a009c5864ad3805a00a456947198fd21bbe04286ef0e312c6615c8294962f10bc2c24b1588a614b42694b138d4e1852576c46715d92c4619083808bcb17943554b0f8cae1afa586c42f07292c2e583888c9613287c35c4b07805a00ac54a4a1f943e1dba582ca1f0f8d2c0e3228b018b52175a57fc5a90bb52bf6310888c94b3098c52c4afb8a6e1b0a57cc3770bd12bde0158029004e042c13e8af195de1ca2120c24101311bce37987ee8def1bdc5784af58a761614579c3fd0d7d2bc641f86b095df212c3b64aed8a9e12c23ffc84b0ffd2bae41f872d8fea1cb2574c37709692b9e37988388e63210c3984ae58d86101c3604ae3810a04643888733908a1cca570c6bf046a0b4a56fc30105552b763588aa30d852b6e24e84050d7d2b6632586be95af00b401487578896120237ac6f50ead2b562b083cb09dd2b4e282848295a314ac35f4acf8d662b3635c8acb906e2b26425884894f700b40148a7a958f14ac3614ac58a621b0a561c45f097215642584ac18056009c53bca7703c52a465488756957f159425b477588c2145c27446f98df21dd255ec7c515771bc455cc8370d612ade359883710961db413c4ab58dee1f2a559c4811007200c41387c895631f2c557c7f50ee52ab63d48aab90961f12554caa10f4d2a9e5288770954b19145474aa3906a2a8642a8852953f175c54eca6d10692a6e2b184b6953313dc35c4a9786be175a54ac5a90b9d2a4e3d58a91904e20f2547c6c1151b29d44294a8b84ce0994011474f90661d3a544c2930eef1bec3bb4a8784b22a16015802904f12a0e1bb8a7894ef29dc3ab4a8186ce127420385d694ff1f4c41d885894fb1c4c3d1c8330f4514fe229853f06ce127253dc44d090129e622f84bb096529de37a883d0d6529d637d8a73906a1aca538c6b314bb29743b6475f903e1d7a537c259057209d2536c855100d29ae19f85ce94d318c4319806094c710645314a678cfa106404c4a658402186a531c245013129860fd82b08c8319044f24a5f8ffe2976425883694b7209c4064a5985da0aaa52bc2f10ada1b5252ac0cf04f1293e3818a4e94a704a42744a518dea200a520ca410f9d293e3178060949b0bb436a4a4b84c60aaa524c5bd0d55291e33086ce948b1b940074a4381ae11fa520c6fb0f8528fe37d87cf093928f60e3828694771c4451cc061146f1b9c3824a358c821762519c6e1001d28c62e183cd0c3128be2e185c5004528b600780610dc2210c3814a2b8e1e210c3db4a298796159c2734a2786ee12ba512c00f010a1b94422871094471c440424a218c5627a250fc6f31099287641488551069286e19383230c25) (ReplayFast.packedGroup 6 0x1f6645680228faf22ac011408f811e008a046c08d0045011e0238022808b011401140418082008a01bc03700451e3e42e80228123024401140438086008a030c78f00c1003e3c7800e810b1f9c0424709903e1c22376c81f0dd91bae40f86ea8f63207c3d8474390661d0a38bc8330e2d1ba641986e88e9320cc3a4472590661c9238fc8330e3d1c0641987008b7721142dd47c1908a204a3d7c8450f5d1d6e422875a8e8f21143a3471d908a1c7238dc8430e351e1642187848eb3210c3ac479390761e4a3dfc84b17d91ef642587d88ef3212c3bc474590aa1d12386c8550e191e4642a87d6833f1e440cf41458f220512060c79101811dfe3c8877e8e5f1e4439747158fea1c523dac7f50fb910264138408863f209c18f46a390621a8a3cac82f0d451e4e41686a28e8b20a435145bb8fee16ea3a1c7f90b751ce63fd85ba88bb1f0422e471b8f7a117238bc7bf08b910263da8408863f1e4c18f47158f2a0c7a0cfc745033d1c363a1819e828b1ce40a240c18e360302042c71701091c2638a808480c31c3403047078e0e0182376c70900c1003e376800e8dd71bac00746e98dd2003a532c5c514c92ce600d8b38953b16a454e4b3784ca2fca533c04714cd0936050824c830f027c0c34189813e0622070c02901c1038e01480e2837f00ac0df41bd805606f2079c03b01e503c601d80f0839f00f40e741d1807a07421b4c03f06d10db601f836c86d700fc1b54345805a0d121a1c02d06850d1e01683468863028c218404f804e013a026c027009910d605184348867028c2194051804e0142588c04716210d3601a834c94c700d459b4385808e0e121bfc04706fd0e0e02383828703011c1c04351806a0d42223c0ab088d110e0558442888b02ac22240e78062039a029c04100a507160238a6281f7010c07d4033806607120edc04503b50d4e01a8352869f00d41a74355806a0d520e1c0330385070601981c081d300c40744b9f87d62e7a59fc035167d30ce1e5861898630df42f84c2f8796184a616c693081e1a6a615c3cb0b7a19cc3094c2987961072613c1c706ae17b2407ca8d16c11dbe41d876e8e23212c4074705983e194c0428711108a1c14314862700c130960bb82aa984703440824c2182821ae2387c70f0109307e2858c1d85821ae260dc53d0d85306606c82c104ed305e0a082768e1701843f3870a946f1504229849c8dcb1b94007482b80c228dc3b2480d907a209c4068837109620ac2d485d70d460c5c1b44b1396260aa260ac06106861c1c3cdc8330f351e66422879881d303140a480e8982706940d182a8982313c42c04c0f8c4226da606c64f0d7d28ae2198a2b0109302e2988b98981308041544c078ac61b52602c4670d552fde4dc8bf71379300e2d489b298030f241974bff97ee26e25fec453135d1a6636e84410d312fee2de861497f308ec30a479f90861e7a5fbc62b13652fd631589b897e7075c1434bf186c22fbe35887d509492f2642687ef0a162f2435c4b678b822d9a54ec6af153a176a5f6c82b0d450906022824097d70bb45ec4be98cde0bbc3674be7806200d42474be5867e2f725f1c2f50ada1b425f0c8e301310cb627484eb065a0f425e3c5a90b5627f2387c8430e1d2e7e19183d0970f1a8c5c3849c909300c401a84908e07249c4898b9f122e1c0c49586f11073199c5e34703922e249c491891300ca018c2788703121e145c481844b0f9e0cfc47f862b123e0ffe2f983fe8e07249c491891300ca026c43184f10a6e1ab441b8839109620ec42487ef10b21ae42bf858116c22bec09d82170c56188431a8af3046a018432d87031037210c40d4bdf84b209d25eec47d1007200c2e74bdb85da0a1a556c33f071a2ab423e4bb7815602941ab8361176d2f66131828697af080430c47c790761f1a5eac3cd0c252f4e48f8bd18c56249a5e7c49b0725200641d88008e5720ec395406580ca248a5dcc6a108fd0196032890696e712ec5dc40658d62249c27888371096212435c82b300c6119c47b8bb311f6098c16b82ab055204a403286aa945f0d5c5b940658112019443388ad145d2f36346861296af2ea45ab4bcb815602a434b865f16892f2609d8580978f1b643664bc58c220ac2517c1a9145e0812545c867115a2a2a5e1c26702552f0613186aa96e72dcc3094bbf8c42246a5d7c1b904f12e9655186be87ff02ac05486210d2a197c48d40638de20ffc03180670a4a244c49380ab014e168c3158b578dba247a566c2b315992abe2298b4e953f0cc43e74a69875e184a412c8271049214e1b0842f07191f3e3568b2708f91f2e1ab852788be12ba1ffc06300ce2efc1ff89070972149a3d6c7cb155e09da1ffc3ff12451c4e1b08b008b73199c3388b5688e30074010847087ff018c03383ff0a4d165e389808487ff242c1ff854112562efc2cb84bf124e23fc05580a9174a16e434b46e186c2128a2dcc63f0cce2ebc48b8361153e1ab21ffcbbf1216114c2cb88a90136218c27883ff12561ac441b8839106a212c41d885510921f6442c87cf09a61afc361849d094208d42028167010a1c444228705124e214c35c891f026a29a21ffc6b11216114c41a88550f9e128424e8837109620ac3ec88491152026c43184f1124e1ae426884d307b60acc09a821707fe0c5408680b700c21c0c52c884311f6)) (q (ReplayFast.packedGroup 6 0x280c2de86ab16e626a41328267128a20bc025837b1656078a3d2c9cf106a2a8441e86f51142249447286c1059e288c38786ef14721d8c3d2862d049a251461b89a9101a2dcc5014c73937a258463989f899471ccc3ad81ed053202c408c4c7f838e078263ec04b072931ce50a84610d6220d455086bf0c7e20dc5778c87107e1fcc450892511ca182463e82b71416328c50185bd0d5609941338bd5105d31a60dc85a90cb232a2623c65518fd2b8e30e8a0e8c1306e45388bde87ef08bc571429188262e7a089cc730c1225f44b4896f10e222dc47a896d12f225c4279844d0a621ab441b88350f7a2a8426986c302260b3c14883f695a318fc568460993da31cc30488a511d224a44b189bf13c2113450b86b1106e27ec0dc8c548c1331cc6238a150c1214c463489ae9967141c2818a38990f09646434609988e26f43588837106a20fc55087f30c1231a64ea86b1106e2bbc3ff8259037231a4625c2790f631a7423c85ce8c131b0c16782d118da1afc3de8aab04b2113427987c318961efc268847d08fe1604003807d0c120f5c06f87b0996306bc0da8a3a954f2a9c13c4caf867e27da3e1c4f3089a096406e8a330f861f343c886f909a60a3413b4cad889e11443714c4784b2253c4a9895f151a255c298844d188d31ce4f68c7312f531e622d86e898e7286463c8961142a27e464f81b904b21abc41b8aef04ea20fc3f98835154220f437a845f0d860b3416882cf051a277c6398ca4995706e42d48b0f1953173c5118ca787ca28e2639c92511ca096413a82b3150e12ec4a289a9186e0924184817f15ea16142c08a230e1e10a46394ca595de09e406787bd091a2e74278869d09a5328e3ff81b90b5219142e783e518da328631e80611031327e29889de993b0c341b64c7d83721abc41b883515de2a8463e8bde9937245446a860c973b1ffc57785cf173a09e264cc5b7192f11643df4c95830e161a649c1cb03922892648c64f1731323e27a8c8d885215fa645cb7315062be420d817b0ae132263588a00990f0ad40da827498e713e451c81b518e532160f381e50322074251fca3f1069181630284d094ff29fc35f4c838b62193c3df8c7190ae1afa637ca870d860b3c16886bf0d3a1ac441a883f163a1fcc24e84a118da00fc18c85d3080a31c42cb81af18de1d0a63ccc7913f13206125868a98df1ba43048c6e98f331044ef89ed12f6285445089cf12c2286422986b1037231e263fca230c4628e263ec6c30d7e194c3118625056e31ee16882cf0c1931e641b8835107e2bbc3de8b1d15421fcc24e84a118e21b0a415c82b049931de08a8a2c98eb1c7c3834c7182ce31b401f82cf0d7e10143878c7318e2134a639c4f909ea2d6c15a8bde98e30a345ef4c6f816e136253ec03f059e1afc2028a7d06d531b6051809f0b0931ae4f189c50a5a2752485c90b0036005c00c87d898d32214464890912a627740dc86b118aa20da3cbc345001e1e721c4c31907f211fc23e80d707120f743cb4c678d6227da632c2590f7d318e35889dc98c318745084c499892045a098c15b016e04c408b4797868a1e5c3cf86e30b6a0daa62fc2cf177931763df885698b7061c62cc6ed0e811ec60c383b90f621d0262bc36b001e1e9262ac25915562bbc3df827917be16b42d780df01ae0ad43718b5b18a7140c628c34108f9313e4b6852d12d5313639d818698971134279857f0b022bcc3848741030e04c409c84d308fe1f1c3ed4c498e66288a623c8b310da23c436182d1059e1ab41fbc4f3106e20fc55587bd0f7e1fcc23f84d309a216b42d7857f01620fdc5124c4588a61282621c58115ea140c3064c419882310c4e985411385310e2988537138131064f789d10a5a278261fc1f30c2d30f64f584f713b930ee2b5856d003530e63fa8621103d30de02581e6986b27bc27b89e097e7022c043857097db08fc12181aa83ab07542f84b5f93ee2ce63108a0891d7080430a48e78826184a471c5f30bd1237e20b8413065d149603580690a4a212246dc047008612ca46bc4170709234e2d88b5e919f279c27b89d8919705dc09548c7941a18844fd48ad915a281c31089f4918710bc0258392917f02440468572917b05ec07d48b986960e9245ac349074922c62df85e88c8319044f348ad8c3e18ac4f948ab8c5627da0a9c48f02a6122244fc7d909ee20b2443cbb30c5625c2433c5eb0be20e742fd486180de04aa42ec047008a17c20e0c1a1038121560dc8a6e90971184246884589ba184a421c15b0e1d086e1e6832e8383086c0e0483b8b7e2ce2011c89b004520ce441883a906321fc419482f914620c2416c88b105d20a644f882c904f229c414481f912e209a409c87b103d1fee43988128ff321ac3fd47f791261fe23fac88f0fed1f9e43787f48fbb21dc3f347d9910e1f7204cc86701311f5e43387d8808321943eb402f805e010201bc85f006d1e3e012878e80a700bc029404f813a013a026c09d0099014604e8050809f00e4027404d80720132028c03900a1026643080988037006c04c40198032026200bc0170131008e46f80229077231c01148339186008a418c8e7004520be4678022905b238c011482991d6008a413c8db0045207e45f8022902722e401147fb9162008a3fcc8d700451fde46980228feb22d401147e7917a008a3eec8cb0045) (ReplayFast.packedGroup 6 0x15ec6898af710d1344e6878d130d622382406cc1f109a211c3b787771019345e60f8a1f1831345629d853d04b20ae4689884d108e1dbc3bb8aa104ee0a5414986c101a20fda689c53b0a7a096415c8bb30a122a2451c870b1446205c68986c110b2215c3b7877919f20a52689c25905721954117864d052618ec3bd876f10a92a2612c8a8898eb31d40704d11920221f426489bb0d62343e12c82b9106e20d45648aef0ef22a845d98c1f052a1b0c284853d19f134360898d0d1a1e257a646c5091919343e26487049847129424e80bb01e11c16459886d11e20b3c16882590572343c3588837106a20fc5648aef0ef22a843968bb3183e2f7c13b8509042a03446118a390dda2d6c38586bf14461cdc3ac88170e0a192c08c863b053206cc0f64d0f916621b447882b90d6220dc41a883f15922bbc55087f31766307c5ef8509042a316a686cce3000a044a685c0af08ae128262dca3918b6288a684c2550d35341e3278a009a0b1afc587863f140217cc2de86930bd6185411b825503ae080a67dc1b504f5316e29d8cb915e6142462d85848c0f181c0f64cd18052009c55d810698470b3c16882590a7614dc2bd870914462bdc39b87271472083414c811919a2308a002c00519e62132002cc89000a33ce3b78ae710aa319a644c2b912421824488400584b233cc0028029004e2aec54287730e5a041a002ccf310b21dec5d985090572307c16782d109920964644803b000a00e447086b1106e20fc577872d190e33e4084870b053215ec3b086bf0c0607b2644c4c91a061be442087710dea21643bd82b9176614242788c1f059e0b4435889bb1a0a1afc3828a09191218dc4fb4c8990b21afc31f877b059e0b4426482591472288c5878c890b7a18540f48cfb0531341616782d104b20ae4295853b144628e41068299021a2cf2681c8590ef62ecc2848c1f059e0b4412c82b917be321c67c81af14721c2c14c8a230ec214ec0f687050d7d33ce5d98509183e250c4578869059e0b446794d0197be321c67fc1af145933f622b80b7094133ce358883715de321c51c8a230a7633ca67dca390e161bb43a687651446205c39b8b0f0c960464126863b001206e40e881e099f3096464382770dda02c439b811888bb0024006845c99e721643f7873d19e6288a67bca71190d33ce57981870b09338e0898ce313de33cc4b14cf582ba1602679c50519e32ecc426876f19d721544fd4ce38226338c6758cee9513321c1068a890ed533be4aa8ced857227ac30489e299d7096415c8ad38a0a2ecc423877715420a4c36086c3045e14f42828bb3109a2b9c5698cdd8d62257a521c45114852b4e2828bb3109a1f1c569884f0fe6211c5508ae70ede096415c86b117be2cac643827711c224840d780d719b9338e671811295b7152456d4ce9880a127258fc549163e2c3a671cce312aa257c673c50519cb2d545d94ce3859e0b442648cdf119a222448689eb0d6216de12c82b9106e20d45648aef0ef22ecc6438bdf165609dc1f381af01ae11dc5ad87070dd21d1439887590b6e0464670c1ed0531337e2828bb3109e1fcc4238aa1109a2b9c3b787c7059e0b4412c82b917be2cac6438a8504ee06bc06b86b111c2248466ec337197314ec65c43378e1e0cdc5114113822625ea06ac70f144632cc6698b4908fa0d0419c8b5b01aa1b9266dc5f315f133663878a23196633646698b4899b3036c069833796b60cdc3724cd78f5e288a373ccd50e8a173c12f86e699ab16bc2d686e498ab14dc65a411393da044c62a896099a7113c22886e498ab315450a4cd1816e03ca2bec7730e5a2ad43b887ab14a20374025833f19922cd42be839498ab228449288e50d6220dc62a89f898bf0b4462f4ccf837227e2661c6b1106e2bbc6438b2b107e1fcc41a8aa1035e331466182d1059e1af42144a9f89e22a7a666c44b13a132ee0eb837d18e5310e19f8480885332ec0c38c4283bf0964358883715de09e406e80d7190e2cac542883f0fe620d4550883d0dea1de436086c30a7a14ec6638cc10e1e288c37e873b0ec62d6c3998cb3030e04642c3829b085210b40cb804f049a077a665c09d0142079a664c33f08fa1a745354cc7845208cc0f04739845e1832189c7bf09020c4c39c4cc18d6220dc5558cc0998b1ac441a8aa10d8614ec29e86c1106e2bbc5958779155606bc0158259198a1de455581b5035e06e401582590a0632cc658870b14461efc32a8659045e1ce4189829304e61202662ccbf198a113c23e83130f7d331637586e90e6e165c08c822f053532f60d986b1106e2bbc595877904b232fc662827319793316358883715562d242418cad06822d6a661c6b1106e2bbc595883515422aac35f86c10a7a14ec1678cc18e1e165c5118b5b19660cdc65f86e898ab2bbc3ff82590372312c62a4cbf88a2035c5a44337889e0cdc23e4cbd852a0fdc1494cbb8e761cf43878cb319732bcc2bf4cb78b8a07dc30a4cb588961282654c44b0f252cae12c82b701be09da089c113165628621c7c63f186e012c11481e31446071c51c85f1067a10a41ab838e98e7006c00b8044965731cc3d2c7a51379203613b81330529040e08181e48f4b14dc4e7853b0a7a14ac4b08a1508c21ac441b8aef190e20f437a87ff11422494472825913f206e430482b70f4a18fc6238c691416))) (q (q (ReplayFast.packedGroup 6 0x1e944ef429780960e4c64e8394845f096411741df83be27b2105c25904ee0a5414980d702ca0fda0efc1df193e258414b89bd0d861f0c39589dd0a0e140c14d41df994e077c4b0820b137a141c281829b14290c4e31f8c948537037436182cf05a21afc12c86b119ee20dc41f8aab15de1fcc543827918da06e40d78cc30e1601f4587865319620c4a105c20b137908be15b8c168417141c50a86c3059e0b4467b86b1106e20fc57787f3150e31b421441df89e20964295853d0a7614dc0ef88f110da22cc4af894f12a2119c274810d125a1ac406e883715de1de413b82b5196630d4360829b052a082c117857b9966288a0efc1df137a15ec06e8cc5013a24840858aeb0d6133162648cc483bf24cc4a188ed0a76132467b86b1106e2bbc5438cb303be22bc61a4ca7928a329c4b089bd0e571b0c16782d10e56285265ec1af04f11cae06e872b0d62330c41f87f31971329e26482590a7a14ec66e88f110da22cc4af894f0d62037441b8aab15de120c595827704f20ad465386c1197a255a653c53b194e30d266eccdd13792d7612c82b716b9337626480dd0e56331666e8a1501ba14ec29e82590d62330c41b807b15de331413c472b8146027c04e858702161cac3f74cdd859e14ec29e8a151987037412c86b119ee20dc41f8aab15de1cb45438279035e336401d8039020d0a5e4de829712422e4c6364297852e285264ac1e90c290a5e36182cf05a233dc14b86b1106e20fc57787f3150e10a6472842894bb2b9c38bc6b11429077e358883715de2a1c4728cc303bd0a5e3588a5d1655044e089871712fa0a5c4bc8a8d12f22d544b7896d0a6225e427b88f5116e21c435c82bd0d5e1bcc3994c818c9a320261ac2d1059e288a425caf3080a0e4a14bc717052e12a642c8ae705971ab44bc42978e2e25e4089828912fa32544b488f5116e21c44b7892f0d6220dc41a883f15ce2b2458e87f3052e1b0c5e482d1059e1ccc278850919ba25f435f863f0d860b344b783f515ea2c3c20286530c9605fc4b9897512ee16f461a8615043a0b2c0a8814b167a12a42b9809302f62cdc10144a98b7a159468181d90be212a44254c358b7a21cc184825304aa340c61a896b094a03ac59b82030c2930d6230856501f2139c59e8b37079a049404647338d860b3c16886b90afe32e415d83e10c190a5e4a486b1107a1bd441b8779099223d445b88710a5614f429d853712d630d4284850b1a3e1b046908a230e6628e415d820d05260a5c13081189a3f23d445b8871059e337668f8a22986b14dc4b5853b0a7a14ac4a486b1107a1bd441b8ac911ea22dc43886b905760af466e86c1186a34861148659046625cc0f28b730096259a66ec53b0a7a23d445b887119b9347e6788a388e772e4c39d4d1d85761ae264ac949192a25e2681c8f7002e006c00c87fa99e318dc4b84c9592de14143588837106a20fc3ff8aab15922a843f986b919720aec15e8cf115f61b04361896b0a7a3252081c6b1107e1fcc41e86f5106e2aac2828a230e1e021466c8a390ec62084004800d0c62189c1f083e5049a196c2c384831926040a64ac63f11ea22dc4388971110e18d43108d0312ee28e44ba8967144619644b985bd19b51cee65c870f18b61cec1f08c949a07332419f8635036228ec23e4cf191ea22dc43882d119bb0b3c61aca23147218d44b8471782261c5c66e8c3499db0ec42684c3592c630d46784cdd8e2e044c676895512a613dc5d9884d15ce3372676c1131a0633b268bc837106a1de45508295099a1b0a578c77915e1340e38b81131a062c8c44289091a1e318a626cc6d1972160438781391899340e16782d104b20ae453884f717662134423884f0ede2b9c3c88aa10fe62a145ef8c8704ee06bc35888e11242250c1eacd1701a214c465c857f144628e437283d508b21342538c9dd16aa2424464888514e22cb46814b2389ee14c45d98b230d85346e66f89af1376058627b8ce4816f058405b81188e2f1c5c0898ce392c6338c50b4d19844e079268ac42306ba0e4a686c16702ba042267cc16319f1338e15c860913f52bc605880b505321efc11686068e2f338c26481130e2e255468689ea8edb09645d983e70eda344c09e814118322bc40854d138a221bb43f1476d836a321c109876d03cd34365aa82b9121a222412c8bb3101a32260a08af794e209da406c3e70a221f9467b80608e2f338c26481131a1a1c5c4064a8980321f9a406c86d11e2096415c860b101a1b0c42c88570ede2b243bc8bdf04ee2ecc14a82930412064c05885090e0e1c2c37687490ec21cdc0de81190c4201fc0f6480d8c1622cc4788259057214f429d880d109a211c3b78777154209dc14a82930d8202c41fb480d8a7614f430588b310da23c415c8bb30a12337439cc259106e20d4577877915422f7c14986c1042a1ce23afc01910511c5e003860b84b20ae440640078992096415c8a89109a211c395876f0eee2a845428bdf190e09dc14a829315f61b0436181af016208bc29e81190e6a1cdc38f87250ebe038407981ed0c161e4c38b80071a2a027c04e81089513132412c82b9176614245448c8915ee1b0c42c885710b61cac3b787790fe62a145ef8277052a0a4c51c8b5b0dda06bc0588cf90f721d64390807f010205840ac80e103da187c2c28109009610ca57bcbb30572) (ReplayFast.packedGroup 6 0x66e38b883f0e5a20d45508b1d107a1eac37a883713522844450892511ca15dc36186bf05a20b3c325870914461c9c3a0894515de09640258b5d14e206242158109071e0e4c3d28499035e1efc0cd81e287ab040c1ea87468e7718244fa43d594221c5c41b883d106a2bbc55083d515ca1b04322864d14061cec4a24a27832e07b239dc52b04b21cec4e78b7315a626f239dc8a1124a23942a5873b14450f564a28aef190e296c450892511ca2d745138a0307aa100c5814a2796ba321c450892511ca289c1eac3d518f5289e29585450a92277c4e78467107712f451347478e8e2974361474794ba1afc4728925142a284432586af186a20dc3a38944905718244fc474795de2284492873b87aa29c22bcc3610953175c34e849c859718cc114863116b508a6285820f857a1ae20dfc79b0e0d044e3f78bc9191a2d6a081cd2319c625f44b78949022625e436f8685037e083c29585310a7a14ec29b896d12d6119c08189670d5a20d455086c10d5a20f43d586f5106e2b2429d853d11ea22dc114864f0cb2288c38787c10ec62be4497804b186e07942ea839107260f742bc86b90576173431d422991ea22dc497804b059608a411981e485971c3c2cb87630e9e2be4642410392f225bc1658837106a2b2455086c10c7e23d445b8871129220ac4b9864f0cb225d425489690a0a1ae415d82bd02061cea254c4bb0a4e12c41b7837301ee03e43fd8d0303a6094c16f81fd048d083e0df84a90d8506fe342897911ea22dc438896f12920b44167820f0a5614c429d85370d7a25b461a870f0b2e25ac23387470ec61d3c1658837107a20d441f8aab15921bd452d872d125e20ec4b3804b15f230dc64281e51a4233642d48215037d336602585d706ae0d6c25b8c9301d6098408380b50e892be6109824c9077252447a88b710e220ac4b98d21107625a42828d1d19b120ee25d852706ae175c2d48970905723dc2f9837710762d9c25b80f70ff5083e16782d112f223d445b887112de252410786ad106a20fc5738aa10fe62f24646882b0d5a20fc3f98ae7179220d45508c8d0d7e20f43d582d1182e347a107c949059620d4550820f0d7d20ae6788c5a841f259c4bc896f125e1abc41f87f3106e2b2457388f5116e21c45e487330a12083c32b8cf118f5083e43888f50d5e20fc3f988b715ce2f2441b8ac90e66142441a8b1d107a1bd431f82cf0d0a25cc2f98d2715ea194c2028d2512ea16f457c85eb12d6071c252810103c6083c4154d27859e0b443778c7b104618a432d4d258c7e2bd4329840512ea16f457c85eb12d6071c252810103c9348e671897a9a4316d40e485d89a371224688c3231a1f0fac1a74cf989d210a42484ce3800a338c67c4cfb942618ac4fd4cf9800a286262ccc59071933be2bf815f0b0d337e1ac8cb298bf117c25d84888c0f29c4511419d833a181a0efc25905722d1c286850f18f6077c06b8c5f196931363858761057209646264cdd87ce344a667c9e913da18ac4f14cc592ba18ac4ab4a1f943e2eca661ca1f04ed31365378cf9189932ce22a849c996318c45384ca78c5624ea652c029005609ea64ec0a10d152e865d98ba10afd325627b8bb297f707a431f864d03da1d84385891917f6245262ccb1d0f4d313614c81af03d930f6315899e96072c0c4fc4b2388961272569c0dd193929c65ae8c8714711ce664f848c8e0b232c276460b952a27e21eac62d13f1077e12c82b519f505861908399069d001e64a84e6800b077c0b089eb12be0ae412c8007000a2b4c4dd40079242238444e89eb12be0ae412c800713ba30f42988b2317660b44167884d108e213c3b7879115421fcc5378277190e06bc1ea8c4c82c3077c6778a8d03be29c4305816112a5182e459886d11e2132438286c315ca14f4358860b057220dc5648bb30a121ce2538c1df19ce29c40028b231a2226ba623cacb1765001668d8cdf000929c60ef8c470a62001c53886b1110a2424687400788e600143058473000a001a623c4730d8600140b08a70971f06e44fb440988de099c35543b594722d6c51186e30c960ed4204442d8c3a28220c3c5810afe056c0c3842d18b1077e0ef8a5d94ba2162451c48906622df44fb484b885e2e3c09e858483bf077c4f6472b84ca0fde2e286aa871f012c59a810901a203ca14dc4d307b213620efca15128a2584450892511ca0a6c0ef86b119ee20dc41e883f15de1eac3f98b5d1096277c1fb872b071e273a1fbc6bf0d86012c64783f690972584358883715de2d7467b87ff1142249447286c3059e0b4435f8ca715de2d7445088a3124a239431f82d1188e11842de86ab04ce09945ea885c871f277c358883715de2d743ff8cf71142249447286c3059e0b4465386b1106e2bbc5ae8cf71142249447286bf0d860b44623845f0d6220dc5778b5d107a1eac37a8cf71142249447286bf0d860b4412c85bd13f206e4304828d194a12ec4d4804b10960e3a655c04b0721329e5018cab13f1311e50589f90ca6311a64fc0cf193b333c13c4c9582ee13b2637c58507be160260bc04b109529f60ec85f08f8700e401e81e3037223423d2c0ed0dca11543df831909391cae358883f0fe631b441a8b1d106e1ef457786c305a21afc12c84530f7e127463785ad0ba629f2214c149018a039a1fbc84b18f50a6e29881df08e6)) (q (ReplayFast.packedGroup 6 0x96441b8aef05160c7461a8c7b0e3a0a6c22d845901c232f4372431d8802136426a844909e21ce2145c83715de26f412c8c9f099903ce35888590d7e1f6c145828d056a0adc16782d10d0a096441b8835107e2bbc58e872d01e60c741d88c3518f61bbc411829b0d3a116c22c86e5035e1c34649865b07660f9c26a43b190b21afc3ed828d05a2100426c84d50892116c22c84f10762033c24689bc87630adc12c857704f206bc3728424863b114c24e84d909a610141ec8c7a81e71afc15b82cf05a215dc1d889bd063a30d438487c10e4e1d040c486030d7e0ad4168868504b220dc5778279037220fc396810501e602ec3df85ff0c710c764de831d0c07033c26645bb83a209340f0431d8d0a194c32b883705a209642bb85bb063a1efa2ddc5770b750c7641b8aef04b209e40dc81af056a180c0058743063916ee41b8aef04b209e40dc883f0e5a0ad415b8603017604140c485bb0e79180e41b8aef04b209e40dc883f0e5a0ad415b84250b771f0431c44258e461cf4079818902090ec615a82b7059e0b4412c8577076230d438487410312109406789bd099b34944ef4425907e1cb441a8b1d106e2bbc13c8105035e1e921d8c835163a1afc3428653080a129424e80ed089211544de883715de0ec413c80cf091a145c4ef43b1835e06e4374831d902a18e20cdc19b00723312104c0dd15ed077e0c9820903d906560ca81bc822b1dec42c81148073066c08181df00710c6630f8a0883bf077c45582b904b21abc41b883d106a2b245778779104a2a845d98633194a09d4581822f0c62187c0d7831905261b043228bfa863308bc12c82b9194a1af464e8b5b189a1d642668ce083bf0ae412c8577141e237444c891d0c121ac467b8837106a2b24577877915422ecc11783e70e16205c31d80b7022b0a4c30186c0816f20dc5648bb307ce2bbc11782d1059e31ec2a285b7101900e60cd8103016e077c46480390efa0c6425f84b9134e27344a1804b022a192c212835d0d7e2aa41c941159242238408a8c3486330ae412c89bb168e250a08ac921113a045201cc2b90d5e18243be883515421b0c35f89110071077e15c8a0f11ba226448e86090d6233dc41b883515922bbc5508bb30d861afc11783e718f61c2c32988170c7502de0cd873b016e232416782b904b21df45428277190e033c0ef885910ae2b9c56487790d5e2ecc49089cd09e208bc318861f189a13ec53889ba83bf096415c877d04ee033c16782d10d7e2dc432281df1242241418e86af076220dc22f8ac9091a13c45d941df807222aa08accb1128500e63258645190e096454282cf0d5e20dc41e8ac90dea2ecc11786310d121c1c63d874f0072321205bc10303361cec15c82590efa2a1413b8c87022a077c361885910ae1f4c5738ac90ef21abc5d98295124226ec287850d08ee13ec5ad84a10e6202da0efca3f03be114c1d8831910b2215c5738ac90d5e2ecc27d89ba8763248448086af09f6311a18cc6bf0c9629bc0d78c8704b20ae413b8a850c5630d418c86af13762cac06b84fb18f61b945d983b1076b211c3c884d086331afc3258c350eb619145b882cf05a2096415c8277150a20dc41e8ac90f7e2ecc2dd8319045e13fc3438af10769077e1678c8704b22a140ef885910ae2b9c56487790d5e2ecc49089bb0a1e143430f8c4c83bf0b3c1688a3f0d7e2dc40ef8645063928fe01f88e111821dfe357844b147d0c7653781af190e248418e86af03a220dc548874c83bf1afc3258b71059e0b4453781af190e096415c8277150a30d454887d1106e1abc4dd8b2b03be328c5d9877f10a12a4612c82b904ee2b243bc8bb3045e328a3bec6f910821df208ac2b904b209dc0678d25022a232646486c2822b0454464c85915ce1df635788aa822b0b3c53781af190e096415c827708e618ac35f8b710c8a192c67688c908a604543a681d1063a30d401f803b11c21bdc253431d813a028449086af1522079208ac71d0eb607b408a82990ef61df43c987b50b760c7426c4115822a044407048c994de06bc6438259057209dc4ee88c90d5e08bc6234ced8d7e192c5b882cf05a229bc0d78c8704b20ae413b8a851832034446484531a5e21344238ae70f221abc47089210b2e31ec37484ff19d934be12c8c190c96321c542862b176613fc468891118f5232616782d113ba232448486af186a20dc3bc8ca28e77283c15c873a9a4f114c3578837106a2b2458e8aa11766127435f814109fe0d841ae8d269a5b1204695cab50f2934a6225894e9a4b118428b848c9a4704f40c44c4381ba310a38cc7190a99347e194841106fd347655884808337066c4b04cf18ab6155c6394cd981ba2cd264ec0a319392f3e05380ab00ca1682581c2cf15a719343604a5d999606e448846f194ba029c05586f10b4929c622f848c94bb029c05585a28e8f00fc01d84a28c0f0f7463d442b83ce0f560f1822504990e3e03087ba8337040c1ea8a110e2e26a441b883d106a20fc57787ab15421cb40cd8945190e228449288e50aee012c5ae8747139e29741c786c10c9a10ac4de80dd166a057c3848741031110ae025852b0972117c29384b106ae03ac1c981090856057c3034a5d95e6100c1c9474796ba012c643854b0a920e3c360864d0e12288c3a08a71031210ac5e78108871f31ec21583e518f9) (ReplayFast.packedGroup 6 0x175424e4b2d885e1a2a060c0d701812c0e0ff82b095f31d240de4af18806175a13fc67b04fd2ac60ff82ef05612aa60da8cfe952315241ae849c806b16b43744031806a00c425c845f091529c637284cc8afb03742be4a3f856613c435c4a358ca61c3a513c0b1022d247635b82748fab1f54251490988c212423c1c0dd10ca00945a6848102860f8c162c2c50dda1e0a476c45f17cd225e29c8cf490ff1bb43c182c290ef12dc25d838090df0054009801109e2139c44f484985a2306a1efc3dd07be2dd23b8c143027e2db2035c01500260044035427f8cfa0262035c82f002a004c0088771002a004c008882f00d609fc36e888a84ff0054009801110521ab413f883715921ae41318877057221ca3d8ccb90d7e1b0c432885f004a1af411a8bc911da1602292c3cb013111e60ff861484ff1aa400a8013002213c42828849106101ae00a8013002220a412b806b114e09fc333866f0cda19843fb8099112e16c417386d10ada15a444187d908a6287213fc27f0d9d01ae00a801300221aa4035884910fe20bc437888f002a004c00888290d6220d441b8aef04ae11e43a285c704ae1adc2e4827510e511e600a8013002220a4358883715de2b2455587ff04ae1ec435c86370c6a14942e684791211149634e886510be009424185cf027e14923d8c69d10ca217c012850d0a1e11d42e786370a4b06c451d427388f609e2035c4f1002a004c00882570a4a20dc41a87ff15562b24577806b10fe223c41786b90b8e1ec42e6848304e621ca3d8c2570f62242613c88729193197c66d45c795561efc2e3847c90f710cc0c285868a4b005400980110d6220a2035c015002600444178a6d15421aa45f384f1002a004c00888290d6220dc41e883f15ce2b2437a872d0fe61ae410b888f0c4218d440f887b11921afc292852b111e1aa45f38015002600444328025111601ac29b865f0cc620cc3fb84bb0b5217641c087f90bae08c425b860301d604ec09f810491931e4455086a917ce13c4353886510be009431f86bd046a184c1d788c91116160465c8bc911db057430648c989e2005400980110972145c44187d908a6134243dc6a917ce005400980110d861b0431f806b0a4b12e428b88830a821f62035c6a70c26223c3548be7002a004c008806b1116149429b83cb106612ec43d84430ff21a5c12487e7186e06e43fd48bd8b5a16bc371457d837215f413c48af83720cfc53582790d3a34723d6c7ad090522ae30e80229147176c0778c92905719bc40bc2f30d9d203631580228f4b037c3bec3410ee70ce45164771804618ac447476d882613b23b1cb1d0e8a128c250825d04b60c342018c568e870d941b38a248e7711041d5473985560874158422b82da16720f5c22b032e07aa393c69f04e91c8e17682a887af0f5c1a1471d921e006400b882c8dcf16bc12d87928c0f16bc12d87be8c0700fc51c84cc8bff09dc558847e8b6f15ac33d86d4899b100c0b58a22876716c451a42cf8032006c02140f38a8a2c3a05bc0f305720b3c0cd868504b2040c05b84cd0b6e08245a389f70c0e1b7422083b28b6f250c16782d10d6220dc5648bb309f6096415c8aef194a22bc47685b6899b02dc07982b90336040c2ff82b9059e1a1412c828904122d1c44e88e1124227dc3b586f90c0e1b74550885108822ecc5af84f10a1a143c31b859b18f614ac68240b781e60ae40cd8685020613342ff82b9059e09642bb8603097e12e43038855194a321c13b89f711a224444cf89c50d62012c41b80b71592349c3b646398cbe17aa266c0f3057213342ffc93b0c12250a266c10303361b7437880f305720b3c166868500a6180c2ff860710aa13344fb84f119c9181e15c82590ee21dac37c86f50eee21444208bb307ce1acc44e8921134e27dc02581b90c4218dc0f181e715f21d8c3b28759147204dc5138298899b0ae430182590aee21546528c8704ee27dc4688911133e033c359804b1a4a123426680b708be349c4e245ff8bfe33cc278884d1765180e4dd8609136517fe22086dd0de217fc2cd85a50a5606340c586030ee21dac37c8a511542210435f863f0d221a5c2f982550d5e280403988a31172117c23188d68c0714ac15c825910aa09dc0678d25092612341a486a50892117c2328575117a1fd420d8413166e184c4f88c8313e517fe0188035092513364ee890916aa1db2212c33f13f10c76198848881e7066c081831d01e50ece5a380dd0ed61dcc55a83b30d3a112c5c689cd097a269a1d9c745090216a459d833f14021a442f989a6863b0b3c3428a15128a1ac467b8837107a20d457786f50f562a845ae83b3063a26f21d9c8a1124a239416782d1097e12e44d489cf00960ecc1b0835d0b2e02143a7876907b3093464243b387260e445798606856b15044e240f3833603cc15a8a14876310fc2d242b584b20ad41048944856b0b3c34282b5063b27e412c81b90d5e20dc41e88350ffe2bbc37a8a8504f21f0c06b87b10dce1efc3a687650b5e16a42dd429b889a134a079c0f314290a3606180e681e7040c07989bd04b2239445089f903721abc41b883d15de1bd413c8ccb128a034412c8aef04f2033c69289df0a8a150461a89cf19aa117c5ce40f3924a066c08180f310550a2e12a869681e723944508b2d0d6203cc4de88590d7e1f6c14682b5056e)))) (q (q (q (ReplayFast.packedGroup 6 0x10141b54ad3844e2b4a655c6b90c620af45ad48a394da2c74254849d094a195c34e845508ae228a254ca6d163a12a263cc46f0aca04942744c7388b231e2384c7bd09a20a6c361840102c602c409982350e12165c51187370dd2335408b825f0f7d312626c84d102c604dc6244bdb90021dbc5acc7270b9d2d5622084bf0b352c9e15c82bf05a61e145ad4ab3991a15fc2c0842302761832538c67d102d291e22086dd0b49206603088190c75287e2e487268edb11843b68b3c8ff323bc00c801b002e1fe21a6c3a1069923b61868cb291b70224043808b0892118424e852d121500460088cf0859f004416748bf802232ea453c01118e5023e008808e913f004445f408d80220232021c011008502460088090808b0044022489b8022236a023c011008d2176008885c80e7004403948938a821afa447c14b0255222e19f87ce910716f42f848738a6e15fa059c69f01661afc36085d70bb20c340cc823114e11c56540836507761c52432c5a90ec6217c432486b888217cc1d348659926288c0f082131471217e0e58cc70bb11e0e2508b5902091d8e0db81b11459149600880450086095c12c8bdb0fb903fe0d9825b04f10266593848080d703743e04031943e29ba008c01110d500962de867508f100460088872802b19c43674013809631f45ce8390802334bc00880150026223c018889310ca217c01288290fce06e435a8837107a20d43ff8aef0dea01ac13e827501b21a7c35085cf07ca2d6c6658ce1102633dc310862b103e226c2de865f0be6336c2f58883038e1d8c07f81e280d7005400980111052223c3f386b5107a1bd441b8aef0ffe06e43c18031112601ac4328025013209e406c852508921a742e783e5062228e438387650f360d0c0258c3703c60894126861d1492207a292ccf7002a004c0088829111e1f9c35a88370f7a2bbc018889310aa1f7416b8011002a004c44788550fba0acc03586b70c56188444d881f05560aa432f85bd021a07fc30983af09ae1f64093852481330acc00a8013002220a444787e70d6a20dc3de87ff037200c4449806b10ca009434f86a104b2173c3ee83e505ae33dc35b862b0c420b0444d881f05560aa45ad865f0b7a04340ff8ccb19c20c3c40984d711c61f641ba812701311e0e44780150026004406e88290fce06e435a883715562bbc13c827d0d42096423f82170d6e1e0a3e0c33f156622ba344c3610737114c296849c837f0e0425b4069867e32aa018c5d100d601a400a8013002220a43fc86ad106e20d43ff8ac915de2a840df88330d120e6c3ec87c10fba0b5c445812d055620bc15986b909e2227c27d80311061222e0358013012603e45fd47c1914e03cc00a801300221f9c3fd80b71a3a1ec62a386c2873733dc0088015002606fc41984670ff61f9c44788290d5a20dc57785d100d618ac42a862111361f7440f82d70f621f040ff866507362d5415847c18022005400987fb0fce223c41486ad106e2bbc42a87dd05ae06fc41985d100d6076c3e0886f81f20a1a1cdc2d703fe199412982470d261a5c141839b0bf11f06008801500261fec3f3888f10521ab441b8aef10aa1f7416b87ff107a296c0df88330d12229c3fc883f0e5a20d455085d100d6076c04c828707ea03ac3e08c83020a042406e804b106223b440947b18022005400987fb0fce223c41486ad106e2bbc42a87dd05ae188440f87ff107a296c0df88330d12229c315889b0ff206e46978467152a0f9441f87f3106a2a84573806b0dba0c0444582a9055607fc093809907ea15841e587c110de14f43d8468985c6223c00a8013002220bc31586211136207c13fc6d9148d06fe44780150026004441487fb0fce06e43568837106a2c7441e8a5b0dea1fe424a81bf114e09fc69887d884ff0b8c44780150026004413f85690da233fc417427f85c6005400980110fce223c2d4806b01f60a1c0e3827f0bb2078436786890db2226a698c2e3111e16a422986070f7e097469984a101de34c2699c2e30a5614b436886db111534c62e8806b10ca217c0098025094212740758743050e088c0ed41bf911e0054009801110521ab441a8aa10ff61fe43f381b9106e341469887ff152a0f9441f872d163a20f452d8aef10ca00943e08d2f01de320c5f884a5196a04141b2834301b206fa698c0150026004441486ad106a2a8441e8a5b106e2bbc3ff87f90a92152c3e0c88f002a004c00885a90ff61f9c432885f1a3a34bc3e085d90d82072c3c547c18c8a1f02697c88f002a004c0088637105d1f06432885f0cb2288c3e0864f111e06e454a83e5004a31a431e8d278582036413e4d1d8d7600540098011111e1f9c3fd886510be009405b8b5d190e31a43604d058a922c3a67fc6d9101933de00a8013002220ba476c4bb11d933d616686c2998b114c66248af837222bc34f8a6a99e7193c3604ced883e092434a4ce1866a16b42e74ccb90be009412e825b0dc533162a084a0996310e43484ca58a821b0a623c4530a5a128213fc01304fe311a651c50516e9327e2738c9d8836184a642c6770ace1b52641c15d02be1b0a62bc6d50d1a1b42626c0fb050d311e12181da983709743df4bfb83b60a1a5f3c6d917112e761fc843487f7161c1fd843296bf0ccc5164b5982fe2d625aac4e50c2d2d1e27d86b89677113427d847e8bab) (ReplayFast.packedGroup 6 0x249c05580a700c6168449184bf11fe14ac3568835163a246a031c0651206145c0314b2f8d86059c2504adb8152029c41b883515922a8435c8b510d852b4622587ce94d3143c35c4a538a1a0cec23e45b9922616e42f840b394d21342032c499106e2aac5ab806511de02ac05380b30b4213c45c040b3955602cc49588ef00ca249c5d78b8081672d5c05580a9014e2ea448f80b30b4214ac5d6885915ce126248dcb4f1796245a059c923151a11cc5ab86f100ca12542618ba9123e112c05984998d5a248a059c4f1115202ac054809b10c620dc41e8aab14b611fc23e8499122e1a6c34b8b850c7e02cc3df48fb83460ac247bc46d0d55225e06e827c90ef03bc2a584a08faf101c67447c5963a2a8456d436b88de294a032c92312260dac032892a86d71b6c1b5406580ca249c05580a9014e1ab43158835123e2a8436e85a115a21a5a381c3cd09cd164659b868080cf019c49344ab830616020cfc6ad14be173a033c92300ce019424c819f1706240a24cc5d10e05067e03380630a2e243c48b89131246019c03284f1112e067c495432b82520aba0cfc62b123e03a636c849880cf248c59786a5033e019c481848912260cc42d38089010e022c2e784ab1a05019e03380a70156067c2ce890f0a0a0cac067892316920cac03384730d4a0224043808b089a242c07484e8865723bc03380a70156067c2ce890f0d4a1234481850512460cac3e289068657248c55c8067033e1a94257832b096223bc05380ab0b3a243c24689030a0a0224043808b155616443eb80c909d2242c2268a3311ed16462e28b44833f019c4918089010e022c5a285c50b861f5c356883715562bbc6818591120623bc06e8b3b1216067c47d8259057209da2c8c08b0112021c6818b450b8a164449189130b7a245c35688370c6e20d458e883d14b62bbc2e187d7015a019c35285a70922033c06280c301fe2cf44858877120e114c3df825911f618d448d48778b8616f4352887692372b2435385a708a6246c2ed849d038e150414382ed1255246e454809b10c60d841b288ff0dc612fc5ad8c1f121d164648989230d5a20dc3ff85a70662173c255c1b911e5067e3528a52814b218c04d8707115202940e486e8831f2bbc56482c1184209f2052c8a90136218c3838b5b0dd21d6412d81ef033d019e48980670b7a2efa033c0a912462e6c49580671226245c315891f015614ac356883515421afc31f86c30c9e246c34b85910116021c2b984ab0b8a0b34353808917f5019e0338923173624ac0c789070d4a022c4898621123616f45bb406792262efc05389130c56247c5238b9b1256244c315891f0b8617143eb8923031e241c29586a5015602a44878bf300ce122424680c5018613b453c860f07321a52033c5bd122e244c2e185c50fae02b449185a7115202ac052809b10c6019c4818b790d5a14141d28837107a20d441f8ae706ae2aac52d8aa10fe62f242eb85db11e62c3c36185810cb2072431b815d066d2e6e5d1891f0db22e6a5e7c139071f0e3c2194bb78f7210ca5d7c089010e022c28284fb121e154c4854ba59016175a5bbc5c50b861f5c1c08b7696f30c9c1a94b7781ee12ca545c12909d9126605580a90c422dda1fec327069d0dae4838559179d0c962298c5d19490c7612d8cbc831f0dac5bc849908aa115c350869d0892063c48986ad106a2a84381831d064a20dc3ff88ff155620f43d58a8b12061b0c35f823502ce2bbc04480870116340c5d283fd071a0cc424588f3019e2eba5d2c8a90136218c51186e50366173c19880ff019e122a5bcc18f12261ab441a8aa10e060c74192883711fe0dac58e86c30d7e08d40b38aef1152026c044808710c6022c548849d0b2e0d64681860711e61ba40dc80af04ba09e2545c33f11ee112c5bc848086d7063c381831d0d5a20d458e84a1196a112434e890311e6063c3568703106e1ffc244891306622eda192c18f122e22a405580a510c60e1c4898703063a0c942f986ad11e6247c41b88350ffe2c7454584a509422e941ab869d08ae115432583a506d60cc43d085cf03621b92545c18f064a1ab441a8aa1106e1ffc47780eb122e1c0c18e89130156029407780ed15162f4c1d24a8b8bc60dc45458cf5050d2f4e2f9891f11e60cc435f88a90136218c326864b144633545dbc5cf037223da192c18f0e060c7448988a9015602a4052809b10c60eac1d6835706621ac441b88350ffe2a8458e849d094a1a7422b84550d7e1b0c31f823502ce23cc2e781b10d2a1b9448f864b14450c7605580a70a5614dc2ce890e831f244c0c7831d09e2243c44b8926831f244c18e890f0a6e244c18e818f11dd0c765e986f0831f244c3568835163a20dc55586bb092a021c045890f0ae60c940c7831d0d5a20fc3f98835154220dc3ff8ae70b5222a404d88630b9e08544938b610c562f2431a8d0515f619640308a390f76288c0b38c8317e2236e2198584864b0224043808b00ce240c225849d176e0cc41a98b3f08fa0c9427984e71215063e3568835163a2a84454809b0112021c431808b08921194230846311b612843eb890b01de03b40c78ca5181608d43a148978a6e22a404d88630d5a20d441f8ae715421fcc5e48b611a0a2bec31b86350cb2225c3064ccb8b9e1a7c13c4bd38dba2f4a65dca1b1a1d32ce29b86bf093a)) (q (ReplayFast.packedGroup 6 0x118459e8d4389ce04841e280729a7f187c4e54acd85e631822c8c6ad08be2b344e784611382164469f89829a8320dc56482b904b2345c5d94d3f906e2b244e8895112d60ae412c8bb3016e345a69ec9c90c422712566c45f139e34f44e582e30db21b3c56689c49a7b117c69dc9cf0c5627120fec1fd0031164622f8591138934e61748018920f0b2416380728b231ac441a8aa108be1194231883308c21aa469c8d3f13a2241c4e58d3b0c3a27246a0863f0d820b34158814b025a025404981730b2134ee22f89cb13a21aa435282a9059a1b0431f86431a75241e22f8d3f13a211844e08d390d6220d4550883d14b620dc56486a90d4a273c48382b305520b34360863f1a7935063528614920f241446288810c421ae44e486370c6a140430a8b5b0c7e197c36086bf138e05ac2a289069a7f117c4e78d3908be2b3469ec6a50c4234ee30a89c89a73117c2328463106608044e48621139d2d0e3608ae5168534de0fa82a899370a9c64d4d358cc6199400b4035806a170c2e287e6806b184c30c823f0cc62a22008c03500210b3e01a82ce917f00d445f4019806a006200bc035002d006e01a801a987700d461d4a67806a299a029c03500a501ce01a80729a67085c43f4d3188962872697c27504f2173c09f8d1d87ca1c1a687c1bb042e09d267fc03510c6005c00d8019008e17ba67bc0350a3e1474039475f806a006c3af4be1806a159c2b48be099eb1b3c1218286951300d400d8a8899e31054674c46709de02242738ce3829a2dda612c17d1849148e01a85210a4601ca66dc6190c2608fc1014cd5806a006400b801b0fb932f630986170b8a326e11e8202879300841e48204992703dc1434c618cfa1b525bbc17316ed31760fc861498b308e434a4c2186e612ba602cbf312ed2fee327897497e72ebc4b84bd78c3e25d2513c4d709a205945134bd38cda1b325e8c5ab1439216e31a84328683141429b8a410896216442b885b0f8e1f4c56487f316ea2db424e86b910e60d0409f83670c6e0e3a5e5c18b0b3d2efe08189648b27164c34b40bd817a045a5ddc1d90bd52ebe315897a894f152c3618167094d2eb655087910d861afc268823508022d0a5d4c62112e92e8e1f683d0973726240dc894a970b13bc273814d02552e0e03685289703263c315898896ef032409541c5806a1b440e286cc96e318ac4bb4445806a005c167440b88160fa42224b63967e13bc273814d07e214a25abc23d0c292d161798b4496a315ac33b86cc968b19e43674b2788960d8419f842f18b22d3a571c0350032006c00b882e87530ea41d583ef06a52b6e30988ac838b05e40e242438486218a56cc0f90961218e01a8862959b188431589c90cc2272a477c8ef13f12a6e01a856d1876006400b8a75808a010c14343898d3a0e220cdc6bb0335061e636818692570b0459340398d7600e23b1c02b0ec51d0e01f8742924f00f46494923813e2eea48fc8911935239e20d88e6923716c45b144cd807e13320eac5c103a9245e2e28bd68e4719c444143d7861e0f5a106c2630e450676106819c814f1044053491393fa187c4ff490f8c5627fa47fc0350032005c00d87f691e718ac4ae48ef98c2282a454cae31411229e01a80170036006442e4241806a0902431c019114d1cbe39787cc806b00d4489457b84d21aaa24cc45f0d550ffe29884f70afd0f56068827880cf2b4c03340e98a6e2dc2052c6490af5026e29d8ad8811714ec587408988ce2a6a043c6610db22ec201ac92717a2247c01a80e91255018e2e6827c806b126441e86f5106e2bbc0458089010e340c491809b10c623bc47981b9006a1a74350819f04ea09e45c8821707ca0c4406c80610e161e743b48927068618ac02583d5186d00d60528917011602240438d0311e606e4031890f093220dc56487ff1152026c4318927183e18dc31a86070e0e00d412e86e90c56338448f83ff11fd00d6431809b011602240438d0300c6243c4778499106e2b244938637183e23cc31a87070c0e06e457788a904f21efc0688034814b249c0528499106e1ffc0458089010e340c47981b9152a0f942d488ef00c6243c41f87f3107a296c56488a90136218c60f86370c56181c3df8b5b00c2097437187bb061a33842eb865718d210cc0c1853d0b09029624c88370ffe022c04480871a0623cc0dc8a9507ca20f437a8a5b11de16a442f80630d76338c57788410d420c4413a8279042e03640688a750149241e38789038cb21b0411880aa8de32b3435645b9803e039a0f1c3410f9d02ae2d485d88153098c60240a786520e02033c64d0d15018e5ab806280cb1a0430a406380c602ac05480a70b4214ac49180670aa624ac03286fb123d019649380ab014e018c2d080670aa624ac03289030de2248c29588ef0d5a20fc39684c9097e23fc2bb809b10c62b6c31886331a26050409e810b009623ca033c06512061bc425c8907124612fc47f88ef0156029c03185a10a5622a404d8089010e218c045890b08a6246c48f86ad107a20d437a8b1d0942127466f80ef01da0d7403381c711e6012c0f181e50496288c68181af0dc9019e03289030de212e405580a700c6168404580870aea241c044890b08a614ac49186ad106a2c7424e8357097e23fc5a7891700ce16e248dc06512061bc425c8907010e0224045890b08a6) (ReplayFast.packedGroup 6 0x34440a48d9a9b6f2cfc6d58dc505f636dc27388e708362de46e3c07119790bee59f82fb003613b41a986a500e2336a6e2c245187e32f26e1c8270a561b0c54688289b270dac6e084e68827005c2098a8a91ef098c47b4a8b88de2a2a668ccd1132533ee4c8897904b20a52668c19b12f521a6668886898ef040c4ca4a87950e21d2152c2a508c233ec0748c770252370427382ed0a560b346c94dc1973e0c8c0484dbf973625926d7c4b91b7d2fee5fd897299f736bc15282cd1b2a33ea6dfc4b10a4e111407b8379008d36f62d5898c9b7735544fe4db59416193c5014daf854a03a463b81751b76159c36586c90aa60fbc6da8239847236ba1f7c39f07de110a6ddc2a519f731dc0ba814908c2139c1f5832319f536e60e182209b17226c44f4b57802e008a17ccd6b105d0a9607482f9054a2d5c1668d95167e0dac273846d187220ba5abcb3f1b5636e46da42a585f22cfc0748b5709da04a4152808f064e1aaa17cc0e905be2cfc6d582cd1b160be417d8db71b2a139a17cc321167e13b4275846d08ce11bc1a8889f07420be26c5cb3f1b720bec6c54db98ace139c6dbc46d08de02426c5cd8b1b6b006c430c01718722b8a17dc01b002e21841a942f985f60be20a4c0c5029136c66c281031b4e25925abc46d08de023a17cc2f90b490c861cf83ef06a906b61cc832106a103a65ab80e9035a36b469c4b5781d206b46d68b57003136b60be8175167936a60c6807296af36a42e28b569b53024c0d684610042007463b812b029201bc67dcd9b069d07ee0fd81aa8e0b0bbc1788018835b06b40748b3f0e0a05f469c442d941e10b44fb470589d6049c69c41ad804200740d686a506a62cfc037870509cd2d5e1228b56835b03a46d6839f073200841988353167e36ac0378da9003209143098db103aa06b2633ccfb143106b60d682cd0632341c0cf8c669b671b7434b4c6798ce27ea6d8c01d025613ac00c8239048a1b246d7c69711dd36b601083509b5336a46d5c17d02ea13aa6d4c01d00320904095823d09da1aa40d54d9d85ea0bcc00c40e985ae03a46ce83a1012a118400e876d029212326d3c0051b4b264c6d1c9890c4226326d0cd9f02062e020a4c1490255367e08189929b3b025416b80e9004200741a7806f02561db26cdc3a109192c6612c8b18813302643564d998b6217626cbc9b90896272a6bec467095d28263568a089aeb35f44d940e985ae025459f801d00420d4c037812b1b160d441cc8071059a0cc46ba84eb09da15842a8841b0d4a112465e8b6901d1362e2b384ea9aeb0d4c038806f167e0b341988d7509d613b4295855108361a942248d651b16361a6cac52b1b27362c6c24d91863236326c7c9f3138a27c44cf8361123536362e7862112ea06e44ad4d8b95ba341a17bc2fb05ee1a5a683ca0913ee188450a4c678632319c6c4819f1a0e28226c4c9f30c9e27c26c3ca17143226fc6c189ee9aff35fc4be4c678d8221644008ae70b9e319a6c2c8c7143135d62b3866d1ae935fe50b896313f634fe0dc819e978f28644e7853713d92bee6bf89c48c83279429b89c686332f1c4f985b113e103a618c8a11143228544e78a0b13da1ab455180e8863334fc6c283190d5a20dc41a8aab1542361c3608afb0c81361e4f78ca3137d36164dc8a0f13d2360e28287ce9b03273429b89ea9aff14dc4f14d7d8a0a278a6bdc5ab033d35e64d989b70c3a26e25ebc97b17ae25da6bbc91711dd35d6273846106a60d441f78399083923be45688ee9ae7282c30e89f89ae327dc6b7ca0f0c5628526b6c5170dba2d526b5c80d0fe9359603983c50c25357e0bc81730561357640380aa8e0711b43814d49830616040b481088ca3072c32885d8992700646ae43b18dba0ec263bc4610eda2e7c2764c3b8cc619942224c3183ee18625c4c2610e892bae33886d4946b04e44914111822231da461c17704c60ac4612821d04091b1e4a28a11118627b2142c04b06850116022856d0ad60a1436486c5059e2a6c35388a6859f15b42b582cf03b21b1c35382651abe17c2363c1d9050e2bac25681d4859f099c00b81d919250a16022856b0ada0a1407b8267002e0bcc67a4285971201142b6867d0cce19c461d8c3111550116142804516410a1600e8d5b050a0bcc17a8d50850b356c13386d50bce324a022c2850daa31846a48b371abe12dc51a86a9008a0a1a142c2f305ea1b1c6188d51059e02442df8d65050a17c2167c2cf19fd045e39881169ad3187c5014c21897630826b3c9bd181f303c4d94d6580360de451a4d3b9a76272a6afc37b008d352607c8d4891571fd4455881e95d721bc1438c931a922bac6af804290df0bd44374d6381f20b841434d5986fa0b8416f8d589ac327ec3158a189abf0dec2f848b585ae0aaa206cb730976103445a4d5d802e006c4134d5b81ee11ac25b4d59803235426abc6750ce611123a4c7490e0d355631089f09aa7199c36c86d29aa30dec1be8017008d30c60eb85c1003219ec61848338036005c00c883299ff33fc45385df0d4a12da6a7c1d9117e12da5cec391173a0e526a6c62b14052bae2e085bf0085268e31089a28d6b012c35a8aeb020d29de0258a769a97273c69fcd3f1391352633d867d088928d661d8469096d195632a8a348fab112c3ea86ac9a8f2fa4367866d0889350e6a184e89a8b))) (q (q (ReplayFast.packedGroup 6 0x8ee3388da08457379c27541fd825607f420d84ea81cb08ec6e180e50aaa375c27483a1073e08aa072c20301ca17da0f9c613047e1862072cdd5047637d46e485510406370c6ed85fb07420d2c072801700323354649819b0ff503962de86751bd218540f980e50919372611d8dc309ce372459f4df59b86154c6eb84e709d20e841cf8b3f0b3a05b46e44c3f8cf230fa6b5cd6b1be719e46f4808e9be3273c4de897b0eae25126f7c98f176625da6b5cae30d8b00646b5423b9baa080c07485fb0bee0e646d08aeb0b7a30ac00a85690d8a1c8c30a823b114d376e2de8c2b14c60d4c59f80710c32001c0fe8cda9bab080c4774d3589d616740b6812a973f1b5437d84e68a4f153c29346fb882a2e7a101c6fb0662080c352846114c60d4c1a88b3f00e217cc3098619179a336c330866303fa34d42aa8dda84070cc46ea820307e2370c1a785f31a69080e6ea83310406001c68883a10be634d46f6c18b148d34d608189911312297e6df8a5f13150bee15c82988407375437d82030c7e199469a86630032324c41482fb1b9236a62958b9884071bec6f0839f07320e846ea8203069637242468ddd079637a46f585730dba291c1458da89bd712cc061889a9bd317140fe861484070d4c59f806f00e2139c27686130c2e232c06485c5040612cc04b82531b6615ca618c5c51861379e0b98125050e068c0464a5f8d5e297c54a40e580e6080c072808e9bbb139c6ee84ec9bc334442fc865f1715377e65b808c9bab1bec5d5c66117cd1bee6ea86fb08c211bc531835306a20c8459f83a100de377c2958d851b62341c5cc86dd148e0c145d54ddf89d604ac0b6859d1b6137760bb81489b970d9424e46fb9baa37746ef8de107420e7c6838dc31b0a14ac37d834b0dba291c0c680731bca0a2a37dcdc30aaa15446c28b9f06a613b4037852b1b961b7412986fa9bcb18fc5cc4de19bba377c6e180e9069e01bc6f04de38cd6094c6d94de18aa22e7c2aa85f909da2ddc5e18dcb03b20a1a6efcdd51b6137766ea8dd71b621b746e18ddb87420e7c2cd4dd989722bb26ebcd11069e0fc42734dd581d2315c6e6866f0db21b3a6e9c1b912f5374612986969b9b159c2b48c389b97005c0954dc58aa61b5c2cd8dc38a2e298a6cec6211411366e4fb89b3138a35d45684d95837235ea321cd950c8a190c4fe4d9593fe193c503429d8d920a7220ec551083922a66bc8d4b1b6e2b4445448f783f21862473c32711ed1db64df8ad113a11b2e355826b04d2226a074c2d701d11b2613481c2890f159c33b8c28854705e4222429d85460a74110434d890a0d3217bc991176625e2152c51b00e50a064de844b139d09163e38ae71b2908e611c86b9132626f450a897b128a09641044239909a211c5738aa10d5a1b0450b41f7937a2b444e740e981d208e4122817d09ba37140fb8a1b0836006a0fbc23901d2091426e8dc502fa0a9467b81f7090e145c26f84db0eda0fc4198834f073e0bdc3648573113e373414080cc8d9305f42b38dca85ef05f417b857311ce169c0818989132236fc0cf42f78d921b2c14542a587e2298c5bc88e70035091611c80e907e20584152839f1b3611842438cf70692367417b824498672e044c942459b86374412281f705f2005c61585f683ef07dc00c85c5186537466148241110617da17bc51705ee199433182e1020633526e1c72b02f205d40468267019936760748239054a366c1a4839f07e205846e18d9c9b9f00646e54d9d99ee0bd41798dcf0cee36746e54dcf985232dc6e5cae3002e35aa6e1c0e904720a941cf83f10cc2286c1a98cf70db20a2a152c3f1054a0d523b6c23901d20fc40b0876d02fa13742b08dc5003611141a98a79069d1db607483f102c21db41d08d7c8edb119c1f88355090a12ba11cc76d047203a465dc5171b610a962308d1119760d3a11cc0e90eda145c152856707de159c36586c902fa08e461ccae30036006400b8c38854b1db423080e91b86007c19182a49b871db423080e919ee0fc41a7839f05ca372c6e14dcd84ca099c0484dcb91de1b64336828a9b87370c5cf80170549370e04a8175173e13ba6dbc9b315a227da6d5c80514a22ad441e8d958d5a26ec5ba89cc8edb03a45318321167e0b343b68d951b55366e59f8d9a9b5b26f44e78ad1142936ae59f80e91b37298c2368cbb803e0a9615284ee8edb007c152846d09de05f436486cb0ace08e400d42a5829a05d409540e99b56366c6d6876d1b6e370c20982a501d20b3465d8349104e02442958dd0997736b41668d11054e106c00d8cba9b870ba43b64db79b3636b43b682a501d20cc4381836b1a8a023c3fa809103f236ac6db86150b4e372c3af4db7904e023c04882cd0c7e2a3c3af4dab85da1db26cdc76d054a03a41668b3f1b562a2c6cd8db7054e1b2c20d801b1b850a9e30986170d4a0a9c2764db7848a286c0474d9b89ce13ac35282a70c3132ee00b8dc28edb0b7c07482a51b6e36b42308dc91b9a007c00b876d083605246cd8cba9b9b14ac16f80e9054a36dc6d68dcd08c20b346e783490122209c6e8cadd0ebd373e68884ed025601bc03683fd19b5373607482a51b6e36b416f84611452006c00b87f50482011c39188ff0b520cc44148dcb8036005c0cf87e70372340a6e3c28b00e532ee65d8dc7069d372623084e709d2) (ReplayFast.packedGroup 6 0x5c40a788ee838310b40fb824f1bfa1ab20a7c00707e20914128852902aa053c0b8834d09be03a40e085630aca292c15041c1800e0fc4122825102e20d3429584f1053e159c2b483ef03810a7e1988d871b5a0d5441685f30c42271c5044251848a05c400384f10662153c454800707e2146c039858d0b12162c1a681ad048a05c427880e90662094434b863f0aa6153c2aa852b1b5a361435f885715921ae4159829e848b05c44778171000e091428b8db10ace37341f78b9e848b03a400384df19ee07ce131873882e30d34193800709ba0cc450d8c9d03e618fc0d68399003605c412243eb8eda285a122c5690a5613c46c386bf048a21620b8c34d000e137419381f3193a006c2b48171035a28c40748cf7043a08641f584db8dbe0c221f5c34d000e137419381f3193a006c5188cf7043208740b880e9179a0c221a6c00701d203941f583f106a6137c1a684db19ee145c308873904d61392308c26903ea0ac2272c08f1b9a362a1f5c00701d2039413184df056207e467b8a6287632bec1cfc62113cd0e662b08565003506b62a885550035051e4d1899e806b2fb44f34007806a0c8c23684e7006a0c9c19181ad11de051c2a9856707de00d42368323000e07065cf801a828f00d41918327035a23bc0748035038211b41918007064e06b4276801f111e232c0a382a19b620a7e36e85510612094c00d429192d206e44a7427f8e9e073a0f8c2c703e1093e4dc8df515a2272a0f8c1f1049d091e32d881b022508ee4b88ba912f507064738034835b11b40038c9f03e6006a032cba912e100d60e0823b035a03940748247059200d413f8065053e2a2c003808f0122373a032c2a107d60b24032829105f109fe01a80e901ca070412382c904fe2a2c17c427f838200d407480e5048e0b2427282ab04d60be201ac03501d203940e08247059206b413f42c9922e139417f427f84fe1a9c14f8a8b14e90a7e35384e5178909fe15083eb0542139413182b103f20b2403940358382039407480cd006905463538286819b09a46044035848e070407280e9066203342d386a705520aac6128611025200d441487fb1a7e1fd2066c23b0bf20e641d08247038206b407280e904fe14ac1cf83eb09ca2cfc15582ad091a09ac0fc8deb113e01cc0c68a4680cb0a8427282ff193e14ac03282b103f207fc0398151053e0334209429f90521fdc0118ba7104d0196135829f011e01921cfca8b0c2620a46f28826854313b4150861885ff09a470140cd82f60332148c56904d604a45588412848f070407281ad1a8607e411d80e90bee0b1c1548b130d921a3c11041c1873e03940d68a61052213b409080070a5623bc11d87e704d20c6407483310bf236141d082470552304c0e081f5035207ec03985610aa20d2c1d84247852213b41508d850242001c1348331058e01cc1a5852b0d56069c17f8ab50ac2006412982470c7e2e646834ab586320ec66cd882d138e36746e242ff85fe0ec2530c0e50fce09a40d680e91a6e2982321c6430d7d0e7e477823b0bf20e7c55a8dcd173f19bc36c8dd0956b06b40748b9e8fcf08ec0d680e51b2614ac1488a8b10521fdc40f87e701ca06b46c982911516023c6e64a6189ce13a41f5812100e51f9e64888268af717cc6f0423b835a08ec07283518b7a2f0211dc1ad01ca23bc2f98d11151608ec1a844e39af618846e24351866208da11dc5c10af508de41487fb0fea1f9c6ca881e835b35dc230835107420d4c1e98b3f064211bc35280e501d20cc40d684e3046e245c3098bcd105208ec413863f100b36a42cd423781ca35dc0d6846106a601c41a8803308ce0e8459f832106620c64530880509d608da402c319105a366c6e28d91100a2ad43108dd49b8b374c4b042378d521a9436e8ddb046d2986237833110521fec3fa8d3f0fcd138e230835107420d4c1e9807100de0c8423786a90d4a0cc46e28c571bfe08ec2718a611b9906b66bb8461035a2cfc190846f0d4a03946fc8dfb11dd37e62308b3f08de1a94477891703e6121c6fc4d7788c20d442f98b3f08de35dc0724df59bea26e2702c0731a6f0b1c69b4e0384020ac25f6c505136d08de00c81fb17da08dc34b4d9b905a173c0cf8dab1376285428289ea905b366c4fc423b905220c43f387f7011e1fd401b8041105e0244046882d0b521ab4282823b106e067c227845115562b243b18483027e1ae2700c9030c1935de6bb82f889d7049c2aa84ea83f707ec00c4dff8cc235926fec8371556187c6ea4dfb922e0244340c61303e61a026fcc08d1b9d37de1328267004537d6508850513d136866d08a0290a7280c4e78a1113da214c4d44de7924e176a6edc5510b35271e41b883515562a8435f8dd50c9e280c4e389b5194627926eaca0b1392279c65189b695271ab45498c7c9b93263c0cd89769b8703240214abf88ce2afa6c3cccd1b0d360e6c08a16999b33344df4c9f8796327a127c24f044132761e58c9c9a6b261c29b898299b70a4c0b181188533084c34541ed85320a5411681ec950b2a14438423b8ebe006438e8ae31b0620c2115c0dd0131080e636890c83fb229c0ea885c8187030c02140e5840603a46ea80e50d4a11842378a6306a60d441908b3f00de01c41d086130c3207cc66d81fd0456155469a422b812a1aa411d86810ad208aa6d0c50513c9)) (q (ReplayFast.packedGroup 6 0x2b2434085b50b661a7c34e85a7107a296c37a8aab10822344488888d0a560e1c26481690d7a02dc0b589890b1217840e5822707fa17740f080a9036a271424d80c10dfa2d6c027850d16a5030639886e302360302340c2c114d1162668280a9138905a636081690c7e262436e861503f20c9c0c68d64866f26cc356883d14b620dc5648aab11a2244444683870b12278c6ba8c1f0a6e14ec29e8cbf0d720afc34086590b2e0cdc403c7a30f311a0641e8a5b106e2aac69085d903960cda2c4c6ad106a2c7441e8a5b106e2bbc564883f11a2244444685fd099215dc34086c115ca18fc32c85f5138a152c2258d310b2e1bbc12d825d0f66201c374805f057e06d438a85890d71201e2a58ac915561f9c02e850d066d1a0635e816b0bb2175c0e5868108060d9438c47fb80c228e43dd8a230866320c2c241c188c212fc0e047f7996a34c422581670172127404287430f1a097c16947338a0a2f243998d330d711f9e2a58a230ee228e206ac53d01a91dc628787710d711e6600681c906d2176a3bdc9f10c42280a3b6c403092e0c5c1b446df83721abc41b87ff0b9e0ce441e8a5b0dea217c340405b8e1e204431e805b1a1e097443246818d5e20f452d8d210bae176441a8aa1106e2e64360840302d613344938cd31835184622084bd0b3515ee3c682d281cf039c4728925140627e450589611b6a25ec3578b991aba20f441a81cb14b62a84308891a81cf0c642fc83870af611cc3408919112a27cc4fe897512b606e431b86350d5e001c41b883d106a1ffc5648aef0dea296c58e8d8d10aa217c4c686df13921c3431f876d01ce279c60f806111da104e3ce834281cf118436e8441097e145c6f68a471b662d54245818d04a6104c073476d8a5614dc6b689e68ebf145c5aa470d8d5e20d4550883d14b62e642eb86c1099a0c343cc83428dbf1abc41e8a5b107e1fcc41a8aa1106e2b243ff86350c6e225446c8919070e1a1436f863f0cae17d44f38c1f0b1a0184641853d0dc31eec46d46df97321b7c2eb46819aaa0c6431086808dbf0d5c295858a8d03193c48888d112ae25c43578b99107a20d452d8aa112361944308ccf3080617860b580b70f1515ee18c857b1232236444a89f313fa25d44ad89b703721abc31b8635106e20f441a87ff15922bbc37a8a5b1b1a215442f8339029e279c2f089c91a62096c12e818f1459178626484950bea18fc2f0414f8a0a307c65f870b0e0e1d8437481ef029d17d636e8441097a153c145821d0b3517863578835154220f452d883715562e642eb8d210d82100c0b580d50e31163632b8c688af7355418c857b0c42193c446891112ae25c44d989c50d5a34c42258b99107a20d412e87c50a96296c469891b06ca249a2bdcab915921634310864f111a255c4f18d750d5a20f441a8b9914b62a8429e86510af633ca2c6c467097a153c2578357100e246a2c5c4bb1af9162623d827c8af71ae43108627122224ac4b844e581d6042226dc0f706de011a25ac91314050e76287850d16b50e462d985d6862712dc1ce84b082d32b9c15c816885271bbc3dd839082d31dec42c829306261b020afc16902bd11e615c825905250ff60e58d1882bf057c084439187220e4c1ee843487df241c1f6c26311690e8e67b8b3c873f159c5e9439993520d844e743558cda1a5a1a9c2eb1a710cae135832a869b0dbc197415582520dac39c82ab09de33dc10e815507da14a2193c21d064716841d1859e855b09ac41442a5802e1d7a14fc44b0dc108de3328478843b14641524219814e12da0dfc01b088a06fa0f9c3cb0cc6184a0e0c517091105c615f86b882c306bc0a7c25b03921c32074c3c7003503960388b82800f03a40fa814f02c22bac36a86fb0cf617843688c5718c2001c278817101ca33a40e083490bf5070619886db038105c60b68a6308c213bc0938c3882db11b400d812709dd05860fa814f000e0fc427880e902c205c4072801f08da0c8c277814d16ee04ac039816d157e07cc518857b043a086411b851709b508de1988dad053e18ac1a641f387e20584236832309de05345bb801f02562afc2788cbb06620d542f988a882e3001c0a780e9055a118467b817109c21ce411b86a703e505c6156846103ea053c0038cf709de04a41a98171064e16f42e088aa86a70ab423081f5000e0fc42f983fd17810ab600383f103ea053c59f8b7906aa0d4c2f9846d055907ce0fc81f2864328044af89f716fa25e2156cb630a3605c403941f583ea001c1f8835308da007c1aa83a106422cfc0a78b6309de146c1cc82ad025605b436d85a28733001c1f881f506a611b40a78b630a362cfc277801f06aa0e841908b79055a04ac04a816d0b460e645e6868087331b7447742ad855a001c1f881f516f22cfc1a9846d029e2d8c28d807311ee13c41988dad1b5636441a6cdb713890ab600383f103ea2de4054429f941e26e46cb87ce84a31b6c59041f5800e0fc407481f50bea0d2407288ef19ee094414f42a1873e278a14fccf703f223dc27081f684a31a9c2e2873902520be2127c047008612d211bc4ef0c221ce41358dc083eb07d41a485f883eb001c67b83f101d20cc40728907048a098c15582a9025207d411b4245920e07e406681c3044107ce67b861909c207ca110c255120e08820fbc907055905c647b88ee829f) (ReplayFast.packedGroup 6 0x137c48685370b16241226fc40302d602142cb878d0f460b4c3b681f50e8a1c641308742893716a441e8a5b007a20dc3ff8b070dea2b2436081031b3e0cdc4b289870c6e307c29e858c87fb241c127863f0d820b3414ec2630209093e483852b00be351412a81f9196e36e202fc90719ee017c122825505390286295858b178d017e0508cf680b7039c2fc805f00b627c450189b51122235448a83870d0a093c35689e51b4220d441f8ae715421fcc5e486bf0d8632e431a8637046a1fea127c6ad0dba110441a824f154215542a886bf11fe18fc6e842bd802e2a22050c1f90c2e1384157405b80be039c2fc83870d0a016c446891111a226cc4fc80a113c635d43568837106a20fc5738bc915922a843f986b90d7e2c3c2bf82170cb20f843fd40a194e611040b488d1122222345508b1d0d7e2c3c361863f0cb217842a789c508961fdc2e9849c80b7017c07385f9070e1a1402d886d116623c44b080a112aa1ab441e8835107e2b9c5e4863514b62a843f98903161e18dc3fd40a1929e16a4220816911e222cc43686af173220d431f86570cb22a8458e85e10d86153c3fb895080b7017c050805b1726080a02dc0a100be17e41c3868500b623044de887d13621ab441e8835107e2b9c31a8a5b15421fcc5e486370dbe2c3c3fd41f5845231ea0dbc7b70865016e05085a900be039c2fc83870d0a1abc5cc8837107a20d441f863f0cae19643ff8a5b15422c743f98b0703ea00f436187f700b606dc037807107a60f1421e8d6507e61a9c27884df057a27b42c0857f190628aa15ec83515421b0c16685a9107a296c01e88370ffe2c1c41f87f315922b9c31b83fd0d721ccc15982ab130e0af463d41b7906a2a8436182cd070e126c4e785610aca2b8c6cf890703fe2c4a02dc5f9070e017c05086af106a2a8436182cd173218fc073805b00de01c41e98d650d4a1a9c2e285c3036e20bc0aa8d9e836f16a43578835163a20dc3ff8b07107a296c01e8b990cb2195c55086c30fee20fc3f98ac915ce06da02dc5f9070e017c05085a90d5e20d458e88370ffe2c1c41e8a5b007a2e6432c865715421b0c3fb82cd107e1fcc37a8aef01ce17f4342849b13da273c233897b1b3e371454a83e50672091402d8d4302ba304224dc835154216a441e8a5b007a20dc3ff8b07107e1fcc5648ae70c6a06de1fe873312dd028607385f9088205a42d4805f070e1abc41b883d106a1ffc52d8aa1160e00f40db854f01422e6458786c3093618fc4de86350c6e1b746e3812f18f6260409083ee89371abc41e8a5b0dbe16a401e88370ffe2c1c41a8b1d15422c3c36187f7139e0ff44b540a18d5e20d458e883d0dea02740508901120a079422585d5173106de07385f9088205a402f8b990c7e1782082c2ab055204842c440a98172041202fc0a901ce17e41c3868500be245446a889112b226d450186ad106e20f441a883f09362aac56486f515421fcc4f28da10a7614f435c86350c6e06dc3868799998e1b04113823103c11c360d885cd09061f3c09f8a3a836f235448a870f036e247a24dc52b049f20d45508837159211040b486dd0bc218fc34786630cca1b0447f82cd03160c2451f85a082d3001c24d405f8152039c2fc83870d0a017c43688b311e2253c4b0816912aa14ec29e86ad0a0a20dc41e8835107e2b2431a8a5b15421fcc481863714461c3c3868a390f6e21ea0b4c94f0d5a20d4550883d14b6240c41b863515922aac2bb88f1116621b429584c90c6e05a41278ae50fce2542127c4bd15da046e07c8c3b049d017e356811b0152039c02f85f88e1b14ec29e85050e1e316c35c81b78f6e04ec06ac4330b0d017e41e8a5b0dbe16a401e88370ffe2c1c37a8aef0bfa0e1c342870d124a26f44f6853b0a7a035402f81b70b9e0ce402d897a8e1b20fc3f9870d106e1ffc31b8635107a296c36f85a9007a2c1c41f87f315920e1c3cc89b10a7614f4511870f14721edc28584330d7204ec2c34799906e1ffc31b8635107a296c36f85a9007a2c1c41a8aa115922aac1c384c901aa05a457287e707fa25ba10dc5c30435093e2338d7d09620dcc1b780f71bd2093a06ac83d14b61b7c2d4803d106e1ffc5838aab0a6e14ec29e80d5100e165a386c0a3013e240448685050b0d046e35685f90152046c07346df8396196405545e188821b74145832780e60634193458983f201ca24dc3c50a320fca08dc5a9107a296c01e88370ffe2c1c37a8aef0bfa1a1419b811b12f626f46e286df10be173c31f865707ca0ce42fa805b0a96273a08dc5a9107a296c01e849b023500f601f803d0bb5126e41a8aa1099215dc41b87ff0c6e05a4360863f15ca18d441e8a5b12062c1c5648aab070e1f9c1fe85f512d50ff62d488370ffe18d431b8b07107a296c56481b90d02173c51c8b5b0e0e0ce43d08799195a306c37441698b5220dc3ff8635106a2a8441e8a5b12062c1c5648aab0d7a05ac05585d7007a100c0b4433794ba23d20b4c7e70e31046e41a8aa1107a296c48188370ffe11042d4852b070e0a4448086350b9e1c3431f86dd1b660a2c18283268153039c2fc89f10152255a060c5c504d203340f98237055e05d400c40a98d5a20d455089f913662344488888d12e21ab441b8aab15920cdc34e85b30b6a1a040548d75197e1ae423e86e9057e3472054c6ad106e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd450542a388ce0e8c189839f18ae19bc151421988ce158c1d1839f18ae19bc0df856302f205d410c84ee891706bc5ad87bf1a16291210cc313043111d60c685a0887b0ab404743fd88c213a40a4849087e70bb45da43eb8aa62c821d1c5630d990cae5d5805a843711b410d42af8c921a1c6778a2284433194638420b825202420d5c6c315ca082a0a7c0610fca144a02dc05b0bed046e10081aa820b35344ff40cf93fe35344f840b58a3210ec2cd40a1816a038202dc05b143202842fc8105132a033c08141058bf20e1c02d89631432028429589fb140a16a450b88a5125208844f7814f08e625f46c281b902a61abc31a8637120e20dc41e8835000e1ffc52d8b1d0b9e041408d89d111da063c60a411b8ac2159408d414f8512016c502814f137d088602d85f914320284067c5510aaa110464982530746231a050c05b019e028463b40cf819e1b743af85f8819f016c05089951432285c4df822113de141406742218442016c05089951432132436e89bf13f628142d48a1711d2229449485f90882166c4a384bd13a233343598837107a20d441f8aab0f7e296c58e86350c6e097c15783eb16da0ce406d80c116b50abe2d487bf04be098431a850f16b62d041fe86e30c421c52110c05b0142265450c8a1709e2033e672897c818332b45c486e28143016c50c80a1118e0dac0608703120e033c41340a180b628641f989bf19ee147446382c703f20284110832b0d920aba1f9c4f100b6286450b86f100b60a2450c8a0507e627bc0a7c9fb142e1ab441b8ac90c4216a431a883d14b61bd441a897d11d22294494863712c635fc0dc833910be053a1f9ca1907e6231a1fec33908ea1efc130825f0dc50cae27081291862209a060c36b0e06209c10080c08237046c649882703fe0caa1f9c21d07e607e405086630cca0cac6498827024e09a415743f383f2028465b832b104d0ede12c8744874719946d9433784a619942c9432789d2375c21489088647006c38e43218ffe2bbc62587be85931ac406e8b25106d09ee6c08a41139907ae3ad87af03d60eda051c2710131027e051809f0b0d04162308104813b028c04e890506c20e4a127c1b303d908e6138848083eb18dc0fa4237890611f406f8a3a83e725d415c898c82d302441e8411b8b8a07cc00c86651bd104162e183cd145e0cba073c987176625ba067c3c5122d02862e183cd03e608dc0b6405f82ba160a02dc05b13ee285459c805b142a001c4af89f70bf225e40dc80a108c2039c02f899102060ae412c84bf0a2e05a42458859019e1dbc13d405f8bf2016c4fb89790142039c0a98473142a001c50085a9124222741c3811b120e27ac02f885910ae200456483210c6e307c31a80610f3a0d0c188879304ae0b5c08241c1824e1ce41d141558b862f5208dc0070381039e230852b1ada360c25d811b0625028602d8979142a001c4fb8a0112be2484470889d0bf20e1c34289bb0142039c4f581030a0a18d431b8991049e08e43e387d310161b7c1918155139a112c1a08c55093a290c37386c302ce1d0a0aac467066e20a4233812904d6055456a82b10aca07fc00b42ad8b8a23aa11cc7ef109a216460f8b0f0d7e018451c86590f76288c21981ad9906160a073c5f900b602844dd8979142a27dc4af80e7139a112c0b486370c6a06b20b4c6c302d202dc4c841ad92f227dc50085a91242238444e885910ae2004373879315920c8412e86810ee505a62208169120e1afc361863f059a36cc2f082c9020a094c0d682ac81cf1b74220854f097a17d407385a30cca062c15240a1800e14ac11c81031b062644233833701ce028412288290647245c06683c5120d09161358154847314ac4bc8a1512be11040b486dd0bc20c9c31f86630cca0914152899103160ae405b832309e208e2122c0a104890a9e0308a390f760a9a1a6c65706ce175a153ca2308662daa127c9eb13762854490889d0d0a0b3405086c30796198c1a08917054e185c4e680e519362b52073c663086e0dcc61440a185d60ba4152405b800e028402d80e70bf2093c08189890d5e20d4550805f01421abc41a8aa101ce016c1278103131217e40a983fc869733dc6a243378b860f341a640a1814217e4073805b000e093c19b810313161abc41a8aa100bd0cde2fc80e700b6054c12783370206252c14ec90705ae0a7202fc6bf0d8618fc166805e866f17e4073805b0142001c12786ad02061a140a98387106e20f441a8aef0dea2a8419b86bf0d8618fc16683f300be367c41e8a5b0dbe16a401e88370ffe2c1c1a5405f82a6241c082805f048a0334353826b18be351430983cd113d0fce4b789870372241c082805f04ae2954484434b8c6e18d441a8aa1161e20fc3f98ae717921fea127c007038217e2050c5f901ce016c0a980a10a5635b412781031315093e2958d6d0c8212ec0a98461049e241c346868f0cc6199447f8b330961054e1e2843d069614741f940a1800e17e4073805b0a5635b405086ad12c2255429b8951097614f429d88f1116621b42308837107a20d4564863514b62a844818a23010a1e3424d894b045228e40a9820700e5126e5508289049e18fc16986c081432a3435685a90bf2039c02d852b1ada0e1c2648837107a20d43ff8ac914b62c1c01e86df07fa126c35e8d210bae0d5c05086370c6a) (ReplayFast.packedGroup 6 0x5410c85630ad2159c29580c911fe20cc40383610d5a20d424d84a8819319bc36c88a8802b00540648563078d032600a88ef0cce301c17a80150ac607044778667180e052428e80c908c205a43b68443048231620b4c563012e0df46ad81688483147412085bf0bbe0f443af4241980e090428f856308c217c41bd885b178612620a4c8ef038200543338c070ac611842738d110291070600a8563038103262b184611bb21dd429380c902e60df41bd8a67008e23f43828c06802b218400a83c78ce22bac2de8c2f159a075617388a6802b218433885bd0ace13140ea8015122619f200ac6710b7a00541e6837f047b2fe439140158b7a0f1c5e6823d002907562b3856903aa21842de8671122e0dfc00f885c922f17ec121486190c220e641c88ee922b052436a49138b7e2eea430c8ef0ace15a40ea88610cf71b6453844c58ace15a445342ef898a12220e0c2ef149a0bb4131867b038220b2482c90705512186475886091fb17841e8885b00de2dda33ec5670ad219f247bc66711dd05a65c280e9119605a2242c4611bae121438148eb8ace15a400d420b88c2159c33b83cb185e13bc2e1820a91d3159c2b487728cfb0dfc12143c78cea186a0a6c4ef09ce05341e341d5804200641bf867d03a90bbe1778c6091cf07642f748db8126023413588289187333446148d5882e106c2f4482990520ac242ecbd510b9232e20a84110eb5231e00d801910e5230e4df89ab12fa258c4a3806b13f5203640682a2848717b412185e88dbf273c4de89f9135225ec4b086df128922fe653894082db05b4093824505fe02320b6c093012a05b245ac2dd0da122a61298692913f221c6f7488f987a2692306c89511b22464306487b911a2344488860c90e7011c02184b690db1a8403543f784d20fda432c93f0c4224ea42dc4ef174613a2272c4e5096d087e10f803290a7330c35c484193f61af45b0482d90c611145f548298e720812413cb530eae03b4413439186ca0e420dac6fd16b6013c0da81e6904f140c3cb46cf85e21b42245c30d0b9d0fae17883ea887b10f4135812915610fae09382ff012615a41f5816d879a05b221ec67903fe10f42e183cd0c350d0635f863f055909ee5d7897683eb122c50b89911b0626ec50089f7142a273422587e513d62384490889d0a0a18ac13d83410d7e212436186590e1e1edc0fa87ed10b621ca0facaab1592314c0fa448b93ee35bc189c6d906260e7c5f0848b0d9d0c4e36c83130da1204e31589929003005c00d88008d9f19bc3674807802e006c00c88129003006441847fb88aa0d945c347f781be141c23f47ef81be11fa384c44d0e1119263198caa859f0bcc16740058aee00120bec17d0c911c260148708854f31b415347e798da2aca1c4c03f071102de35d80b68fcb0d9c58f477b88be36ba3b9c01b1b9d0b3e33e82ce8edb111467f46498126230a2cac56b153510362da8648866f165419b41fb84d207ea1b9c373081919462d886508ebf158c674443d8cf210f20b0c5b502c10bee12c82fa8a4f12e4293475b8b822da2399c45f18411c760ec88be89bf1b6426f43c9812e0f2238aca3916b6288c32486e28a732d6c66086e30a72372a324c649039a1762386c69b185a110a373c45714891b7e225806a8da716a419f8d2b08f91b266e48a128d8b28443228a188d7b27d432289fa8d1f00645ab40a593da273c22585a91422249447288a113520cfc1b0842f164e214c55685350a721ea43d387ff14da29ac389821501490a8e00b82a28d1b34a44a840a788ce12c425780a70bc119065fd897c8c2f36244fd45f58ef627f22f0c4e719c613ba2eac5b30dd1122e172848a8ba732a44e6459385e61b521e3c095003e0f1c09584ee8b1b25c42d489728b170254049867e8b13106467845838cee30ba289c2190bed138e00d80170d89138617186d489bf19bc17286d289170bd415243eb85e20234122c46f04890e8e68182b919a9052659e890902ea0522195cba51099086610c89f700b6285436c83a3065613845f043a38db20c4a195c6d30cc22ce2189c2f505e60e7c152421980b60cac18c86d904320c4c4f989f907d60e8a189c05b0db20fac02d83130db20864195848b0922159c2b4862109c22b8a248c6d91641122e356883f0fe620d458e883d14b620dc55586d906321a144fe8919112a26dc4e48a0b13ce00d46ea8635089611fc19f8a810c6e2c842958581179e15fa189c05b0db20864195831909220c4c4f889c513f20e8c2a9875f09be267a1d1c9c50db2278c24589891642159c2b482630745137e356883d14b6137a245c6ad106e2b244688911111a1b641148957164214ac245897089c319bc5f3448b8d5a20d458e883715de0ae412c8c8714de189c2458af689bf2c6c24dc63f17cd0c4e02d849b09221b643108b210ace15a4189449b95720cac02d86d90bf20e1c248847304320c6424d8993139e189449288a115de1ffc271897b1b8a096469786230f7e1e6c22a834289371884248c32b00b61b645058219139227cc23983190d0a1aec2fc838713fa1ab441b87ff12b618dc41a8b1d107a296c37a8895123225d46c681b9031e217c31a8a3900c220743ce834306220c34540865d0bad027648a809d11f90e8e1768d4719e90a8e00c801b0fe908662b182a304310c4e5f48ae2806b)) (q (ReplayFast.packedGroup 6 0x14ac43e8901118226c44d689b9137a26043568837106a2b245778b1d059629f41ab849d0dce25a44a781af14dd053622586ad106a2c740568d0b011e0264198821a8193130402983a8818f00d441a8b1d0b7a19e42958b2306ae08f201ac1d3006a0324216403583a603242b18d4b03a603240e9801505ca088c295820b006a23744f48a071bea28444ff85b108961ab441b883d106a20fc5738aab14b62c743f98bc916da2a0465a81a50b0100d606388d913ce27f401a86ad106e20d441f8aab163a1fcc5b68cb51646160407e836702b628d2063c6ad107a20d452d8b1d196a031c0a685b11ad10536225861f0299031e075861f018e280a105c0151af1074e33d88ee834b056c07e892282ab112c24f40c78766071c5ec4015818e2eac00a414984aa1a4a095c4370d21031e06384910029049609584ee818f15a42b38c39002a19bc33d80c58db2094c10c8692814f0bcc0e98265050d025647a8a5d11e1005604a8553002a1dd425f80a7018a3492053c8ef012a154c230851714521c0c0538773011a118439588ee814f024c6f94095814e02544778461018e049427040c78382029e4778567012a15a400b843d0ac614ac05681550662029c6b886ad106e20f441f8ac915de296c3f980cf040630cc20485a7007a031c4fa888d13c625c44fc89c512ae08a412c82b90c62052468040c7833e031c6e281b916e1031e4798960814f159c2b480170cf2005423085bd14922114063848d072e0e842f4409591de06941058461014e0252105c01502aa0d244778461053200540aa83491ad623ba0d2c8ef02aa00541a485690ace37cc474415993f22c04501415582b223bc0d2846102aa0704092c677002e0494277860f081105660d284e082ab056423088ef034a082c04a83c7038213c411281550c7e09041ab821b05331cac046424184821ab44fb8a1514020bdc2d4832a848320dc41e8ac914b6033c2eb85a913ea262444389f882ab05640d281c1041611844778095044a33dc0aa8dde844b0064571801b1019082e47781a50382029c24c4095812a0f2c5c241c1848223ba0acc159034b069426e8cf711de30fc47441a58ac606940e0846112123774105840b004600520d2c8ef0b7a19c426281c111de19c42de8461091224245248ddd018e0f3404781a510cd07062b48567038223ba095c4110652216a037c06f07820234095420b8652235a0aec3e307ba15fa0a6c993076e25ea074ca0b0b5627e204ec371065d008e2fb8053074d005600a83131ae20056011801508c203a428b8703064d0056074809d0cc2008c36a82f5013a057404e814d002a086407480230cc2082c28e84430db21a42105c4610e06375c1fe415d8db20e7a0a6c0e900460fca053c67707962994105409d868e008c074801508c20d2c04e849b0c7e19dc0df80cf0d5a20dc41e8ac915de209452d814d01d2005401180a7170212140ae815988c233e20a6c15712f6228449288e513da26a45088993128a2d744fc842f05322cb42d48d5d0c5a175c1128b5b06be1c3a04ec34b002a008c1a384610d76053424d863f0ee6055c17786ad106e20f456487790f5602741c1815910f226944ce896712fe0b2c5d9878509e213a40868b1905f608b416a41598d5a20f452d863f08e6111c356883d0f56027452d848702b2272c38989f482b31ab441b8ac9045220f452d87ab085e2c343158631138a0d841c88158890f270c38989e2888f18fc4c1871313110e0e52d89a9139e1c4c4fc414d804603a400a846114520f2c0a6851d0706111c243449b804613821a5c347004603a41a582dd058e05b4066820b105912661f5882c868f008c07482418cf2164a011c01500462f841208a0f0193086406442418046269c2a989eb085e005450080e917c210f44c88563139a0d841118a151242238444e852b08e60d1c1208978868f1ea43d387ab15922c7425487f10596129432388430b09090612c8149085e2e84285850906c205661c686330e0e18ac3cd8346829316cc3fd402381d22eac2b1855305de1ab441f87f3106a2c7441e8a5b106e2b242b485670a5603a4120814911d60c8c66a8017100e00644198ae3191a08a4020878f006e008c5f88b4f19be12642bc41498446158c2a982ef0a560dac447852b0ac6154c17780e90482088c1b580150d5a20f43d5809d106e2b241728679093605640a4815d89e2227a0acc6ad107a1eac04e836b093620fc3f988370ef22b241988a1b09ca220446289c3139625ac6468229085e18cc2c2838d14720d7c511815d02b22c62272c6ad107a1eac41a8b1d14b60d845f884a9169e0e34075869d0bb6071c14386871bed05262b185530291126e356883f0fe620d458e883d14b6261c43a88bb1306263c646836117e212a45a78cdf1096126621786470d3a115c2c2863302b61c521b5c6ad107e1fcc41a8b1d107a296c3d588e513da26a44e78a110af20d845f8884b085e191c1c9858502b6040449142ef802a033a120c5690ace070621e882c8293118417740e982920944074416986ae0e2c27240e981d2147400a851319ee23bc36c82550e1903a60748149092103a6230814909ce070400a814908c2139c274816901d20ff42c5891481d30b741b58121024e03a4455826900320ef470241c18df613820b4c14909be23ba0a4cd0711de) (ReplayFast.packedGroup 6 0x324c00c801b002e011c01788ff0fea1c8c112402380820af400d8019002e1f7401180b71a05008e00d801700320a943568835154200bc47f80470d821b0c31f852b0eda20cc2a087d903fa00bc47f801b00321a942de8022810f09e413a813f042e0b12037c15d08f900de0258292805f005c00d8019105e021c64982a50036006400b86ad005e20c401b8041888a218c01a4037906e2b246818681057a20d4550877915de006c00c8017008200dc3ee83a3016e35040d582ca80b71a7c12d825d0dd2249c2cb86590bb100be00d8017003200bc23982a5057a021c64986ad106e1de45778ac900821e3c22288631a06094434f80350fba0e8c00280b71a822c646438bb315ee04cc66e403585ae2f62017c69d054a0af40438c930d5a20d4550883d14b6006c00c801700821e3c08988331a0a115c22a802f0a96125c6f3402f8ba2021c00b80190036044c41984530fb2016c22a8457054a324c15e86ad106a2a84682883d14b6034401a869d008e0104017878f174e1b0c03781af100e054c0df8323048a212414e87dc848b006c00c8017005e011c2e88087022620cc22987d900b60a946498ba700de1e3c02082bd0d5a20f452d869d106a2a84682845708aa1b0c0d78807037e1afc32c8037010a1e3408182d2837f12fc39d41af86c22fc42ed8167124d044e152808719260af4356883d106a2a84224883f0fe61cb43d58ae70032006c00b804700821e3c01b8445048a29e443984b9100e1fe4295832300961afc36186591a1a044c31b82a281a311240438c930ba2006400d8017008e1114606891b0a56125c4198a79037d021e152801b0032005c00a890b0fea1acc41b81af089a20c457182f90c4203440438034835f006c00c80170fea16a468185250f7d034600a890b088a0bbc561883308a6005448582f30a0213fc00d801700321f7415286ad106e2bbc15e80410f1e00dc68183a30a4a321c5378af70ff21efc38381af01a21752179c01b002e00643ee82a50d5a20dc5648bb31a050bbe15286ad106e2b2400a890b06460e8c54c42d58fbe0f9c5ad8511042a225a165ca8f05490aee0c187e6853333142a08a7e84a331943df87dd04ae0b5c143424588be226a120c43b117108f622083a4844b188401a4113991a2f240898c5b182e1c3a10dc4bd15d10866256817b0485082e38486be83eb18ac4ef41d58d4209da0e9c01513b62eac4ec41799b0a00540e640c982f203244d641cd93aa277c31089d883832cec24081a5884a26a20bcc0c917f905d63168a4e82db0d6c1af8a24829b0c341b4412582f6033a090c9df13aa03ee31589da819f15bc00a85728193113422589c0818f116c3df40c584ba0f52044c0c7137501be00d868e807f189c3148706806b006c00b8019103d005600a855304a1008e00b885b170a005c03783d0802b005401a803f011216241718c06802b0054044803f08ce00d41768a4d0b6e19b420a8419081e139c27784af024214a426383f10045030633688ee811300fc23380c5006a030406483eb019e119c07c808906ae0bd460386610c7e090439584f10e0631e443940e58662120a067c035018a0704064c03f006a031423380c101921b4460380cf0db219fa067c045007d0326233817902ea049404440c1802e231a01fc01501f605b401f81f5185603ec0b68035002a00fc0fa80c5038100fe0b680fb007e321406086a50b0503061e58677002a28a40728cbc814b18cc1ce8648807f05b407d8015018a00d40e082e3176a1b5431f8d3b0d5a20dc564883d14b6033c5fb803f107e1fcc41a8b1d1556144c1c88ad7089630cc667814d014a14146518229013e2ecc35c82bb09c60f9451c8b5b02ae288c4b885a90156073406040a58d5a20f452d89f902b202941ab81a50191070657586710b7a07520d2c703153e086a0b6c0fb018a00d41768c8502da20b207dc0fb062610b207dc015018a00d40d282e316421b5436c863f0cfe162c20a8d4b1af20704225831903a61ab40e388370f7e095c14385e108de03ea0e0c1a5006a2c8436c82e30daa162c12281c1038e18fc0e9c3190d5a20f452d85d90969070613182e31899069601a8838830f1a14477414d86ce14d4591403f807e00ec3ea88c481cf0cfc04c40c7995e269a062c03509be070401ac5690ace00d4191801510022f84571882d19aa339c68140a780762ef201ac0350cf2158c5f38d3b006a031421e8563002a031c0fa82230a56039c05381550d59029e2958035002a158c063843d03ea0314073844b0cf22f9c1118a11124a280c45088e513261ab441b883506d62bbc58e8387164632d41ab80eb014e05344bd896104b2321c3df86ad106e2aac22587f7106a2c74591836506ce32d441f87f30b5216d441385390a06061a073c67917ce10f44f28889119a24344f6898713d21ab441b883515922bbc58e8b23196a0d5c1b280eb014e0534073896f12aa18c435b850f1a010556282844b106e20d441f8ae715562c743f98bc916da2c8c65a87470afe16041fc81a4818b00544de8bff006a031c33c80c4818f005401a85630cf210f4111852b0cf616f406388e1124227ac4e689bb141e28542828a7d06ae0bdc426884f0f8e1f4c3f98b6d02aa15fc2c080af02b603f42138bbc818f19ec2b18d3b0d5a031c01a85bd0cf600542b18679087a))) (q (q (ReplayFast.packedGroup 6 0x54c0728d3d0c7e05bc07c811f06f604020b7cd07115a054c0728d3d01f2199c6c2863f1ac6179c080cabf18160732072c8ad0cce361424a81530cd619a431f803b070e341c15a86210d5a20d45508b610d82224c35f82a1059a0734295816f131a11b4191403b915a051c2f9803b0cd204ac21b80bb860e1a5201dc1470076219445683710be622c43338d851a0e039469e863f0d62014c41b883515562a845b082a110d606fc1988c0f0eae019201dc8ad028e17cc01d80bb02a6239c00b40bb80a621940728d3d115a17cc03280bb1a0e040443581bf0662303c225822a8203039419188ad0be61ac441b8aef0202188442a898c82030a8469e838b06d502ee45685f316ce0bac1d4403b86ae051c0728d3d0646219408082a11a0e1ac441a883f15ce2a8458e872d0fe60e6c43481cd002a36141d8877f1792129424e8179040600ec05d869d08aa18dc31a876300c2104c0cf4101915a110408f85f31a0e040414cc6dd0d21040608088ad0c7e199c2f38d85043b0a1c1668a8e820304041ba835701d6039469e88ad0be60b7c683832d01e2110436e818b02f61a442d0869b1aa618fc12a8d85043a0a640e6432d81d634f445681251aa636141d88bee820322b42f98b670202010c2df82830bd9040645685f302a60a0c2f740e5915a17cc1bb8b6701ca03e408040e5915a17cc1bb8b670596014c4328a83096e12cc607852b097a0a8468385050d6220dc41f8aab0fe615fc032841f01ba039215ac3870d6220d455086c10d7e0b3429582b515f605bc237895682df098c093873910521dd410e8b3709d60cb40b783e909861672237c98908db02dc03243558db20d52235c5650ac2005a1ecc693185a1a0a1b5c91113e6189c44686290d622b9c1508bc916b620fc3f98835163a2a844568179007e0dac6c2841f0db22cc21c5c53718d600546c2417993e6189c3148911111a22b43428bc900c22d6c3dd836b08660fe4579839b02f10dae48888d113e615fc2c284f70306073400a8d850caa2d82078c6dd02a632c4078424786f6356408f85e5050d04060a9836b01ed03c60a988a9004500fe1d882a10d6220d441f8ae715421fcc1018bc9191a03c465c803e81e30ec435883e7107e1fcc101883515421afc58e883d0f56142c01f80810ca61f1457a835d112a27cc22b84a50c6e1c1c68a8725020203c201fc6b1106a2a8435f80190d8620fc3f98b1d107a1bd457388ad0d0a107464181670b0a12945f8838b048e27cc4468629007e28e43a7876507b20c8a123c6210c6e2254123441d877a27cc31b860c877b18a4310887a848b1b7421c841d0aa20a2c1de82448763125429b83b0848b01cc10e824488d3188431b891907c627f2170c54b165d0b7e16f82e1002d04ae2f9812a88cb1b643338bb088c72a8c562445b88b605cc00e445b9b8605cc00f444789720df42574443973e0b92204c4090886263431089928887110c5d589948887264452f88751326264435688370c6e110c47c844705821c2c3b487070e9e1a1441a8aa1107a1bd43ff85d1129636fc2e785af0f3216ea223c9910d5a20dc57787ff1b7e2d62222cb0f0cae2bc2221c63513250e5619f869d033e06e40dd81b3195a1bf45ad83e707c2120c1ca80dd009910f6641818888771ab45658680885b06cc2e744278cae2a5a212cd090a4509ce2e5827288332db423e8a430f49104607680d309021cbc083440f831a2dda205c11f0d550ff627b83fc8813204c4c743fd8a5a2dec34443f383660f1c30341e387ce078a1f8c50f01b62d221f5c50d07ca2b421f1c6351c010f7629e8c830b010f5629e84aa87a3097406b8278878f1a743508320818716fc2e080c28783148c24443b393da10bc508439d80520e72008c2cb00210ea609188da844b11a411242c584c60b12133c671171504b62318266823f0994096408d823e0232091c123011903de07b808c825304a404640cb81960232133c465011904b6133808c815b02b4046401f803e04b200ec01d02590e9e4b08a7713510e9636d83a3968a0be21d0c44b0f8909ae134826a82ab20d40aa8aa100310e7e09d81430b010e7626984d102660c3c516439780fe020432d4383961209d21b5c37b11610d9e178801681671ef4059434b8ad62f4a1a3c945146626f2197c6770cf2005a195c531181903d6621892c808301044b5404381ea010a15ac2b513a90c9e41582f88647256c310895686271ab43798b1685f30b9459042f58b6a1efc0cc85da85e72d445a28be3002d039607283a685df25ac6278537002a25f2173c4f109a50b962ae82e4819f106c06742e58abe005a135c26b0119038e084810b015e038a16dc6630cca005a165c46b08d20232162c2e916050af631589d483eb07d44ea42a58c8a224a151c56d002d0a7648382aa84a3113459d847d14a6036c0698b5e848b1b7423a42438b66325a017c2e705ca00ba112c5bf06f612bc2ab82198966086425741fd91aa090a0d7c6730cea005a048c541139d023e237846d011b0234048808f002d06ae21f869082bb241c16d830882a719ac3348016822716842cf84410985004600884b681a3369c63b40478b7a18e2020c93512a226644d6806b138900260d9800901fe09d409f8c7480371b94669830d0901006635f82350d85005e00c801b002e20bc011c8630046) (ReplayFast.packedGroup 6 0x1ae409f8b35064500be05c8621115a1b6405a852b17a600ba05ac0070542005435688371592233c35c88ad0db220fc3f9857f083e02d445a81f2818f0a8406880050632109c1af84231b0a175c00a8407119e15fa05cc0050632034403280070542051c356883d14b600f441f87f3106e2b2457e89f30c5202e46c28015039a13dc35c80d5018e020429787e681ab27cc06886ad107a296c3288322818f27cc0688065000e0a840a386ad106e2b2405c8d85002a073427b86b90c52001418c883d14b600f441f87f315fa031c15d8580818f001c1508065028e02e46c281010d5a00540e688ad0db220dc564852b0a6622d420e82291b4502e64f9862912221ab441a8aa1107a296c41b871115920344002831915fa04042138d8911a6246c6068cf3181608c41ad8603099a08a40f540658d5a01946c2800705420344002831915fa040441b883d106a20fc5738ac914b62a843f9803d011602e44f989110c5230344698cf3123614f4118860304521e2a05cc007054201946c280d101162b241c38afd020222b434286210c6e246405c8c8307c6142c09d86b88173240c04580b90a7a0f8c387850b0f6e035205ccbc9071e1612011c52d09ee008a032c6ad115a1b6405c88b51b46001c1508015039a13dc41b8ac917660192017c8ad0db2034401786d08173001c1508015039a13dc05a841f0a562e4c2bf40b58a56001c1508015039a13dc456800506322bf40808b9f013e34f43568023906e20d441f8ac9163a1fcc35c82170045027e2b582a280471ef422984a1073e160404f87bf09a6056c05c8b5b051e045a003c8ad016a031c2208443115a001436e80c708821abc41a8aa100a602d42958d850d7e18fc6d986910516094c28981cd000e303c29184bf0b4a37b40c6802300e6105c45c40c7816a051c3568835163a031c29580d1002a15640e68aaf1a7902d645680b501b71b7419340b5915a1b7406880050632361419186af106e20f441a8ac914b62a8401e8445018e051c22080b504aa0a2c34d863f0a262e6436085d9039a04f40e580db00aa1404107878a816b22b4063814708820014357883d14b60c646c280d1106a2a84222883715560c8c43286dd01e2303c05a80db027a2e640038138827b05ac2a386c10273073431f85130d21036e002831901a200f457e8101083a11a432889f2816b22b40788c0f025e01cc06d83f108962cec69e81cd097a02d2078c52316a9031e00286af107a296c18c8d8501a220d45508445007a1eac37a88370646219445686dd0aee2bf40808387009617e4078824904aa094c61b81e50322072c09c86910c7e2e643608ac10bae05ac20e805502da1c643c58261018d04e610a841f087e10e463e8073002e1734097815710f503c643286af107a296c00283191b0a034441a8aa1088a20fc39688ad0dba040434983d90c7e088c5cc86c102d6107409e806481cb140460e40d1800a36ea03dc28b0a45001e22684fb02022a843c886bf0d86006414d84d102c61004003841c807f10e41aa403b8dae2fa417286cc800f01542808acf026a1354269831b080218041dc88d919ad0016456803b01ca001469e80d11b0a341c359803f00f620d40ab854b15422c7407886c305c20b340b3844b08a6129460781cd06ae145c0038245002e29f40a880c3121101ee03d803b000a0c8c69e80d11b0a04043598835107e2a8458e872d00ca057c0b78139083905be1ae854915ca308c05b82d30e4a1e220afc6b3107e1cb441a8aa1107a1eac080804b027a10741ae8af3072504f616080d9159e04f459a407b80760c8c0688d851a0e01ec359883f0e5a019409cc2c1159e04f40a08b3510c901ee03d807702021acc41e883500ca1bd45508799005608540dc8b5b13e619543608227046207940258864820318d431389f281a303945f388ac800b0394002837b023e03440808d850daa0b3c2ca4101800a0dec08f80d1020203e414383230bc60d5c072803b023e03e414381c7115a341c359883d0dea1eac432804b03ca33b41c9410182020344002837b023e0df41ab803b0e3a005c143822301d62194683832300961acc35a883d106a20fc3d58aa10e5a0e4c0848d0d07c22bcc09c410181a200141bd811f06fa0d5c01d81010e3a005c143822301d62194683832300961acc35a883d106a20fc3d58aa10e5a0e4c57286c302120f840af813982721072080c00501a203e459b82cb048d03466ac800581ca1d6c00280f70b7e0a0c2f8400581ca1d6c16588ad096e12cc08082a1000a0b3416f82e30ac236140e68d0708c61aca002c8ad01ca1d6c16584b709660404150852b00ca054423581cd000a005c2b68d8502de098c068416f82ae019401d8d63064621940e38d070d6629dc41e8835107e2b9c5cc81b90f562a843f98bc9182e27cc00c816e800b22b4072875b059612dc25981010542054423581cd09ee0194295803b07ea15ac6c28005050e0c8c0e38d0710ca1acc0258a77106a20fc57381b915421cb43f98bc913e600646a4816f991e0ef2002c6a7023e098c46f8331000a10244c4415183b2054453e41018ab6155c2c78de3002d0396456866902a6039469e80f902020a842ad816f096e0b2c16f8b3682df039469e837b023e22b43338d851a0e054c0728d3d01f218fc2f3821c820322b43338d851a0e)) (q (ReplayFast.packedGroup 6 0xfe22084bf173e0b9407885a304aa062c01f801687bb20fc3f9883515420f7220ccce100b50d1620c834488db14c455087910d86006404584d302c60f3a235c65f000d043608683ec81eb03d44a6420b8fa21f4c555885916ea11fc19c820a8247048c15541b795e60a0c0db44698686173a231c43100c21eea178c09305e220a2209c14b08b50f8e06b80df07c50de61bc8c0083fb2dcc1bb856503f9003e34f825b04ba173c0078412886f1a9424643ab848e1da21bac375086e0eaa221c1b9156d10a631a89d4830b10a44ea40719b6610e421f8185002d0086038825503f200846dc44298c42277a211c62113a91086325828e85170a0c0ba427f84fe0a2a20ec5f308821a4214bc29708371e8c145441980c21e72204c4090771105e2b58732882b16f4339861a813b16fc04e44098f5e0a3a203c71f048910164e784b913d9100650b89fb1aba28121fdc9eb139a360c296801513b90fa660189b487c70a5411643d98c6a08b204ac283045901de04a8076843b025440c41f3843a02540f94395843a02541ca40ef843a025407743d5812a087420c43cf843a02543c543bd812a08741f1439d843a02541ce401b843a006a0bac09502e9002604a80088763025410e8aa881a3087404a80d08417087404a820a80b7025410e805a873f087404a877c85ab025416a4087812a021a01bc21d012a00da053c095014d0e4e10e8796871f025465041b5812a06d2157c21d012a0aba0a7c095029d0e2e04a887e854f0874153437d812a087438c4293812a08741494237812a087411b436b812a08745a14111843a02540884367843a22f21aec21d012a2eb21aac21d012a3122196c21d18e50c9e04a821d11450c8e10e80950ec50c6e04a8742860f087466942f9843a32b2177c21d012a30d216fc095043a31ea167c0951a250aee10e809518b50ad610e8922801f087400742a3843a1baa150c21d0dc90a6e10e86e8852b0874371428f843a0254511428b843a02542cb4283812a08743874277843a02543774085843a02540424251812a1bb2123c0950e15018604a8060848b02543834233812a28e2116c09516b5089e20d85748447155c2ad8016843b22cc47086af107a1bd43e188b6841f03744574203964220ac04f41df883e0e4a09ac09509ee1ae426884d3042e0f6c09a881883930bbc4b741bd840207e4091811d078601ca05cc50d18a100ee36b803b17d219b405c408d811a01ca0cec09f019d025649086af107a1bd404a419581f2355a0c9ca191b6a056208cc0551571045669081c915fe10141b440bf8b7a232203fc3fb0b0101f60c5859905b636ca02acaef04060154675896280eb12fc52340578e3a17aa02ac0550406040a02ac577033a00ac02b805515de2b2415c8259017e1ae41f3821500ea215405b822f0d5e2064573811480eb24b40ce8ac9042a0ae435c83e70056015457782590412306403a8d130e0e01f403f40bf92be2e3c0ce40a58372257a03ac19d1592085415c86b907ce00ac02a8aef04b230643578d131a2e02dc4598c7a80af2bbc15c8bdf00ae1de456482b904061a1430f86330d720f9c02a850100561c2c3b081df099e1d2c31582590f7e065401c89fa80af015c2398ac90572080c35c83e70c660154577819d0056040c11785771a25015e1078ac904061a1431586330572187c35c8779033a015c4df803900ea04dc17d81df03262be43ae407580562b2431582b90d720f9c319861f00aa1de412c86ed0e1601d439b874b0ec21efc0de81df017e046202bc19d00562b2415c861f00aa1de45778259014a1cc43ac81df00ae09da08cc19319b5015e564868105721ae43bc825908ee035c3df811902c6015a0cec2b915de2f7a02bc4791632015c0ce420f95920ae410186850d720f9c319805515de2d1c28089bf10fa2304383803917be01fe56482b90d7214041f380550ef2096403f820e83bf0ae412c829505f608b40ef420f80ea1efa080c6db0ce20402101c0590db60be410188ad00b21b6c5a24203800e016436b8661020101de470889d1449016602c8015159201da03fc4cf18e6064c17d4059802a016403ccbab000d016656482b90c56016203bc9e3192a275203ac2150e92065202cc9e91532276a02bc07f02310156577805900aa01dc03c805700ea21ec42a88f0832b17240ca41f38d5a20dc5558a430f9e1fdc3be41ed804a005a0f5c26f1771079615b81ec83b32b2434041cd8b5e097c3a24179827604fc0854021804217140bc41cb8b7a1b2a0dfc86d0af906160c5815c82f3185430c8415079d05c6154816f85d60ba400b40ef81de03b4512416d86ae28da0afc0f70965056e3628a0282a30afc10a8726828f1aa4244413d8c9615145cc413989ee05c208bc52f09ea10842bf40b985ca02e2080c6cd102e0b9206ac00713f1034627d8250818f001c50540bb926e03744d740b986ce1b4205ac429091d0196229854301de128201ec55b15b100be2ed82330bad001e6838865000a0c640688065000e0a840a386ad107a296c01e883f0fe620d45508ae715fa22b405c8621018e00bc6c280b50d7e2f2431f846919060f542c288cf083e144c05d8690816b034403280070542051c356883d14b620d455080b9005e361441f87f30c42031c0028319007a1cb441b8ac915fa14f4234850b030a) (ReplayFast.packedGroup 6 0x5ce1d38a1482cb00a41f140ef957603ba0a5c02d073d04ae01683928243088c3bd411d8b860de2075c5f306e9032e22f8446819319a409540c1897e090205ec4e70041025e27780208127094c34a406d89a2135c0b280bc803f25ec27b896e803b0d941c8802f0cb9005600e80150db223ba00ac093012e0bb41318015176233d411f811c803b007400f8bb1116a05ec172819c803f098c1768adf04c60054176801d003e03241a281a90d560684075802102e607ec0608a4d0a56027c2388d070d5e164441a8b1d1889007e414835f02f9007613182ed050e007435581a703b61194477401d84c60bb414381c7002a007c0ed81a3003a0ac40bb8a4d0c7e341c18c86af107a296c2ec85f4803f098c1768015166e20a4065806d040a0aa40a5801e80db0bb459b8263002a01b400fc01f024223dc526435f90520814036845a868b357c00ec2a9003a0ac2091c26b024502360468614865309dc4114305942a273c5e386f709390bfe00a80208193068c0648c128237171408d42f18b8a00cc08d42e38682190a15ec029005609f20fac233176d00fe18d825d007d033e1318bc1149217042df83a901ee353c14340998d3a172c04c40bb84ba0a6a010c9df0042108c4ec40598a7a0e5c35f402193be008431b89d4804325b44ef802113ba033c4eb80bb0d6220dc02a8985030a27842de81f513b6197c30988351542016430a849f13a60af45648c1f0bfa2214123821d0f1a0b8c169836a85c725b44ef89dd019e275c05d86b1106e01544c2818513c220d4550883d0dea254c0dc8798857b10a44ef418585ba2baa05dc2bd02ae14ac01089df12da274c44289d518c620dc41e88351592015437a8aa112a606e40c289e10c6a02ec3cc8637183e091c2bd42bd8a5600840c289e10ae20fd44ea80cf0042277c4ee896d13a6221463180bb173220dc11a8ac90c6e18d460f824710421884315865a821317642ee85b306d1033e4ef896d068a00844b689d3110a0af406789e118c620dc41e8835107e2b2452d8aa10e5a1fcc60f808b13aa18d431b83bd046614f464187b90d86059c2c28433126e04240258952858708c41e741d38032121a067c2bd13b6080c36c802103a62f9c45a85fd019d0abe32382ae841b085c3c087b710220b0c02e813f0276083431d42658b86184a106c483067e01fa046c08d0c2506164ef8185091d02be05782a084071b6410140fb841a29340ff809e80b3016417189d513be099402c86d50cc203ea02cc9d500b2275c4ef89e112da27743578835154200844e9808b107a296c41b8ac9110a18dc02a8c1f130a0ef429e8340854718dc1de426584ca033417f8177003b052c00e4265930a0bc44ef405980b200844ee89e104ca0b34358883515421b04361863f188235643ad426584ca2cdc4ef82f1130a0ab410082a285e32774358883700aa25b2090c17705e1016602c898508ca048202cc02113be2774358883700b225b2151cd5f1aad089e0e3886e83cf1894311822c82e30f841f28a92823b098c0b880c988260ac205dcadd13b900fe22b87be8043048401f84f113be25b4631883715de01544c280bb0a460b1c0108006817726bc4ee8953126e2d343508b910372275201fc9dd0d5e0ca44eb83051336110436e89df12a604744b6883700aa26140f380bb007e01d45aa818b044d02ee49b896d017603220f3c9dd060a266c22086dd023a18fc25e8805054503264ee89af107e1cb441a8b1d107a296c41b8aef12da047431f8885138203241c88abd0f06143428780ed0762079a194c9dd060a266c22086dd023a18fc333815313c2062c6d485a0860b277c4ee89d5023a18fc2bb830513c21abc5cc883d106a296c550832908d6275a194c6c102d616a43898903088a0df2182c11d0cce19844eb89d913ba1abc2d8811d0c7e27744b68577106e20f441a805514b62a844c28b1b1b32175c4e0835f05462e64360816b04620df20dec16b079d04764ef800712da277c24d81f513b627541828c63106e01544c2883d0dea06f436e8b13065207fc0fc8439087e0472194cb13019a275434886970492254c2fc81b903c216f40e38613011a0aac13583290be10c160de81f513b6277c36e849b12da254c0dc8c63106e20f402a86f50c4226144ec8305061209240f081c7019a2c4c13183ed011a184c2e18dc3050d0c160fa89db08821b741828696837b0acc4ef89dd12da15dc44289530d5e2b3c08c8837130a2bbc48383d313aa06e431b8a1f16ca063c0cf847b059d02360ff81f9037a005c1df83c90119127e0ff81f902ae005c1df83c9011a0fba08ec073002e04741f6449b93ba25b44ef86b1106e015416b8984893318d411944918b5211141de448f857a074a1a2c98500aa20dc63142a393c21b5c1a2417d88260aa2092c2a30e81033e17682630cda033c092817702f90a662f98441053112362da829a84d3275400a89fa812b1ac441a87c507d6025208dc2690235121e41f87f307ba32e41e7448583fe005a23bc8370f7a13dc302802288eb13dc5ca427f8b522bfc017827e88df071c53b434b817e001a0bec17d11f60a1a1a2c34b17d2005c04f86ce8003002c0008344844b0f9410e41e781ba2e44062827d04b60a5415f822c82bf12f40af4027804e00ac0f3415f86ee17cc5b382250596057a078c679013d)))) (q (q (q (ReplayFast.packedGroup 6 0xcc083c72b01ed03fe4bd887112d6049435687e5106e20f441a8aab1592296c5508b1d0ee20b8415140f58c6e18d40b240cf80aa36f43df40c995de2aac3ff89f913520fcc4b08dc5115e29ac6648ce10e4e0f9c10b8164812b1ac441a8b1d15420b8404a406b8cbe16f4023816d11c500ee1c9826506fe047c3ad803a808f197c2de85f311c6011c1b881d7023e00ee0478a488067082c0d084b0802327e445089611b8a1acc2098bd1106e188c312825b0ffe2aac57783d50b9e053c23d814316fd00160028bab1a0e00145d58d6705fe00ec5d580db089a001c074899304b22872002c005002226ec4a180c9017e269c4bc89f7142a00cc4af899100d6096415c869d171903266838011800a004406489b3137a1ac441b862100aa26dc01989808193057c06486b3106e00cc067898900aa27e2067c7ff019e01546df894b126225fc1e3806a8067197c2de835118ba0b2c01981d70235033e4a289a9041e2582064c15f01aa001c0644041808208b2064c8a1141625140d280dd0d660cf441b8993155612040e084490416033a008c00502be12542e885770d0a25ec4b88969125e259c19f86ad107a1eac31a823b0b7a197c4a480691526004c1ab83f90f6e220c53e875b0f3e00441b6830b01ed031e32f839e80831ac441b8aef1556037407f82f9090209cc08940058dba00144fb89791376250c4e680dd0896257c68387c10cbe10744d340058aee1a14002865f018e1b7c46186ad106e20f441f8aef0dea1cb443480c9008226cc4a789330522265c31b863500960ac2020c6df0d5a20fc3968869106a2c74550883715de2aac21d804112ae24ec4e2899f01ba1d5c22582e1063a0ccc08340418dbe10ec356883f0e5a21a441a8b1d154220f437a883715560eb407a8637017201040dc822d05c21f143cc828281931ab441e87ab106e2b2455586df12e225a4497896b12ce2524034863500961dc419f835706b205dc441832308dd031e32f8298800b031c00286de818f08ec6b380c9018d044e50e83f104b609740a540c9888217cc36e80070192378c34d89f912c2005c12a84130482062c0fe8112861301f4184433d8b561acc41b8aef07e610546324279837216ac3ff8aef0c4a173c5ef8279067a0adc20380a08813290c0a5402b8fee00aa1d6c68d03720f1a1aec53b0ca62e621a4cc87071d0c1e25f83ac80030004095425f83420da409341f389e20b92093c3b105ca049c00b409d833a0272034c92f129201a44b341898a820b84652801903360f3a092c969089625aa083c04b166a041c0c480ed0249079e55583df14f600aa0dbc243091a1efa07ec4f30c5e07ca04cc165013209e2079c52f069100b6298844d106e20d441f83dd15561ef4550835d0fe600b423e84d1003203cc1878408815f16a43588835154220dc04583f3143a0c1c147406f801206c45b7402d8a0601ba015c1e70c4a2aac2d583f305f21efc12e814b090209c46bd401b9542006458e8aab08960b8462a8b230f7e314c14783cf04c2097c05780a7003606dc07e8584805300b4014802b199621c220dcad711011056311862516560be4116423984ba052c11c85ce882706e422685ab0d662f4441b825b04ba1ffc55586250b9e052c1efc44d09fa1fba1bbc12704820b921bac3df08c5086e0d0820b095d06561ba81950cea088a0cac375032a086a1bac5bd06ee1d6c53e82cb044620ea1a2c34506e90b0e22586c105c20b0a0ccc199039d10463ff8aab0f7e08e453541cd817609d2057cb1d0896337c65a80e7039a02ba1fac1b918fd0dd6231868a86530ca432d4373811e0dd205dc25b017507965d58d068223096419681110eba07941224123865e12bc1b7812285db06cc0cf40f995062dcc1bb80f90eb60bb407b805306e502760d3809c8017002c18a835485d70064174c2e1079d033e5e085c11782033c2df82e905d603dc6a884b687c7068c01083ab8756049c16d41c588be12e42ac81c487a7082c0ce8d1b01790f3646584148797068c01041c58962071425743c98b52191c54b43498a660a3a04ec34901390f1612887e2876306d405e43ab84ca0ab40944265834e09921d4c1b502dd0e9e3158a0e873f00942de82ad0c2606d40d381a302de005c4838122872f193421043938b7a19cc0da861286fb114c449801905c232cc3eb841a86f300544c9437582520b92102c01702a629f20fec1fd040a01ca158cd27075610aa049c52b05620da42bf8153083e024a1b5c01513210da615881a9002d034e069814a82e705cc4a240b38a5602ca1afc42f162e132c2c3411d94360472059c4fb089a02ca06dc9790d620bfc06d8bf312ee2eac4ba897b040625bc438896b03920d7a06dc3a501b62f5a1afc4530c4e11da1a2c3e10d1505f62a0817c8007096c001406d8d4201b20aac53702a909ce34f8272838311340e0408d855a0232065c55701950bb62648570804313b401042e589d20082094c12900410b5628e8020857b147c0104127824e0082158c565004109062aa8020847f1544010420b8a9e0082102c51b004107f628c802083f7145c01041b5879600820d4c5610041069e1e6802083470f14010408f811e00820d0c46700410676230802082fb114c1054115857a0b52013c0270369002600681148007000c004417b83fa322a0bbc4510821) (ReplayFast.packedGroup 6 0x39a031c0a5142e2eac03140a58b5226ec35084111012109c3d48685014a1f044af40a584ba096c35085a91376285444e857701be09c45f2850d0c6e039a028c00103ca0142031c25906d50146000800500a226ea02dc25b0d420174340850f01be018c0764051942e28044bc89f7014a016c02840f585f20f62028ca150c6e28544bc805101df0b0428780df10a5014636e84bd092a11041c38a15113a03bc2268451089e082c2d1894302fe18d406e8233048a1bfc3d0829b07e61ca4404810b00120142077c3870b52285444e87bf0e8a1ca440488570ed61114481863504661bfc1478c83128603745c8810b03720142031c2c10a1e018c23f405b93ee285431b89f7140216a402d897881db2c1411b405b84ba096c3508a151286037402d814b0d02143c5a5405b80b61202053c2c10a1e037c2ff40638f9a1be403140a5939a112c50b8a010b52285444e87e500661f44404885705c2240c14180a50ba6213431b868107b1029622585a9113a096c12e831b00ee128c13f8339014e06e4401875680b71f2452880a50b9d00ce3ff8aab15920fcc3df86370d0208e2000c005000226cc4de83e90066016c342857710fa25a44de89b5132e034c4d686ad106e01544c08621136e20f452d88351542240c2228ac90c6e1eac31a80ed048e1d840f780ef08922f041fb85c3015a039c0b0894e81df1ab441e87ab106e2874303825d01cd03b607282c10416068456783ab03e5039e030822d0f760a5421a833506b60e32069c6ad107a296c41a8aa1088a18dc00886a1014600bc1de40a38a962b740b38bf0806700044d98005136a0fa44de89690066016e03c89be809b0eac1f6403f8c0e240c56486370c6a01543de854101ca329411683bd06aa0a5418a84a6806726f41c3887d0d5a20dc02a86210c6a18dc4c089b7007e1124350802f008226b425e8bc107ee170c05680f700261164019404188aa115c009403f937a1ab441a8aa1107a296c222887d106e18844db8055130200444d684bd007e068410d803307ee136a01fc9bd0d5a20f452d8835154221f441b8621136e2b2431b87bd01ca0ef42a38add0dba02a40b182e6805f0b046448ace80270184116879d052a0d0c17640118d5a20f452d88351542240c22288370c6e2c745778a1d0c0e0b8412e831b077a128c13f80a70372349a000c0011756036c008800705fe11340d2822b128900460008bab000e000417f844d0dae036c00885590c2213c45a68944802300045d58a0b000a0c6417f844d01b615dc00889ce80030014009804113f60004017893b13f2267c356883700aa262441e8a5b15de2aac21d89f1111a15dc34280dd0382082c0d0804d00b62d3401f84f106320eac172405b81ba27e444686a103aa2e4415f822d05f20644469821c809b143419d82c8807f1ab441b8aef155610ec5298b4d04562874199825b04ba02ec14a8245057e0452017c99f13e2271444689f908961f943568837107a296c1b082f512761ab441b8aab0896294c41a8b1d053e0d8441e8a5b15de10ec11580ed06660a54077822d02a200ba000c005002601044fd8001138a27e43568837155610ec44686851276037459d803f09e207f40038483040e17f4112403f84161b743084001870e27e44f8803f0b6616d449d86ad106e2bbc21d844b04560fac0a88000807f112c4fc86ad106a2c7455082e1107a296c41b805513e21f94446804d007e196416185d8807f112c50e825d04b61ab441b803f014e1f52026c44b13f2287412e825b0d5a20d458e8aa105c220dc02a8989107a296c555843b13e21f9406e8b4d04560fac59d84f102560c2c18688ed072200bc2ed852b1b1221ec0e38373040e0bc2020c6850aee001400980410146013435685a9106e1ffc585805a809b22444d0833f009a1a742d785ad01ea039a051c5770d0a22844d481a5140616a4026c6ad16de20dc41e81b9036606ec55584110f561a841ca82f900ba1bf43db8237173a050c104804c80df20dc02dc3f300d101061c38013000a15dc02d804100de1a140518944815312f422086110b4a0cdc11140a394061acc41a8aa1107a296c2d484bd092a0e1c22280a30bfa02a4068c6b3107a296c41b83f315de2aac2d480dd114228740f1848104ba0ce405d82a1102a1d343d0814d15fe00bc0cc8b7f042e18f2051c6b3107a296c41b819314160d5c0f3821a80b7016c020ca19114a010202dc05b00df1ab441b87ff1616010635688370c6e2aac21d83f300d21a7434f85a90172171c020893c80d318dc21d8635045a0be450e825d0296028c0cf405b914225141408a03139e03742d486b3143a2af441b883d106a20fc12d825d1556296c58e872d1be20d3443b833900b602ec150873f0dfe0144691810a802700144b8897d12e603fc037897312ce1634356883d14b6109c4b88b6f12f61ab441a8aa1107a296c4818635042a1a14497897b12ce1ab441f872d106a2a8441e87ab106e2aac19f88710aee252403481b11526004c06887b7041606841418c8302d101be4b8897d000a25cc07f84bd047601bc054c449089a086c019836f020d01be4be892f0b1a25ec50e86ad107a296c4b988351542111441f872d12e218d425e849510e225241f88637045a0ef43cf8157190601bc11d82db0226034c054814a82271f3c27d82650342)) (q (ReplayFast.packedGroup 6 0x85c0e6405b8282050c13e4051878a1452023c5311791004e0258012804f25c44bd862b12ee25f40138bbf12f6001c2de865f073e023400f86f107d9009e357883d0f56009c41a40338be612fc6f6805302a603ac34c802d84a6005a013c9770dba25244b8897b0ba2000400386210b7a197c20e8967004e1254002803a804f259c4b585910972032c01e8205125e005c1ab804b03be378a009c83f0e5a20d45508233048a1cf438f843d01c5001658e8aa108a6329444982e1152208d41944001800235c40008bf70002004c0028027111a27e46ba89e312e227d44f886ad0c6610ec41b8aab1592290c35c863103d6091401982ff005900ce22681b6805b27d441f87f3111a08cc15787a1106a2a8441e8a5b104a27ec42083dd154a026c43d823115a600ae5968108804f00040158001000a09ec0098717106e27b450888a1004e0bfc0234013802626f44d9800117e9004e0008005002625c44fc8d7513c627d43588ce7106e30cc0ec86330c62001c2de802d13f609a40c28671016500b64fc883715921ae41598007106a2a8404d83dd10f6006429880508027004c000802b806609ea009c001000a1c5c41b89ed1422228413d802705fe004a013c3f3089a03f2009c0130002001413d805b0342319c0168387004e33441a8802a80b71c5c41b8aab13da1134279834680270004009827a800b00040028bf680a30d4404780cd04020f341a94005800a1b6c000801b874623ba002c5770002001400d805b00a222344fc899f13ea27ec4f886ad0d7a2e9c21d8837107a20d45558055104a296c55086330c621b04030824702d61fa43c682d30d8205ac0418ad304621a2c2ec85dd06c20e2427d854c80a3006c002800100a1016e000801b000a15dc1c386af00a220dc41e8835111a27e44fa89fb13e22b244128aa100aa1a0431986310d7a2a9411986bf02d61e1c169808315a60d12028c033008f1abc41b87ff161620d4550883d14b62bbc0ad8a111432280c36081590d7e240c0b5840305162cac1e7401b8aee000402389fb13f2006c002899f087627d43568835154218cc446863104661cf421e883f0e5a255c66c893a808f006c002802d8d5e20dc01980c880370014000802d13f627d44fc888d070e15dc358883715921a043198957008e006c4e240478d6220f44128837155620d422583a106ea320404a402d800a0004009801b832a23ba009c6b1106a00cc58e8aa10002284450c8281139e18741d08a0b19a20b5c1a88189011e075c066821f023500166028001800200144dd801313ee269c4bc89eb12be06fc4a14013800a00044dd81e512f2004c342889d142a27dc4f583871402285c4af85a90a0a18dc0dc8635003603bc190824504661d543f6880910ae1c043b287b910be32e4215807f051e060c027401b8d42096c12e805b02962f72009c1e5142e28544f5850513ee341c05f8047139a05f40354005802626cc00089b1000a265c3428d67175626fc4de89690d5a20dc5648637183e21f431a82330eca091441f87f3106a2a8441e86f515de1ffc4a7829108561e64670804b057602ec48e83dc80270004342801313f235d44f189710d62339c41b89891592001c35c85fd17560acc4fd802d0099004e00080050026006c019c6b1106e2aac577863700661ffc014806e80671a7c031401b8002001435888370192004e4bd896f12ce1414358833f111620dc31a8acf0d3a11442278aab16de120c09f8323129100160028001136226cc1c386851ace2eac4df89bd12d21ac441b8ac9183e18d443e863704661d94122874f0e0208b441f87f3106a2a8441e8a5b0dea2bbc4a782910f3210ac126804f03c203141b38013001a074404583bd0a7a0a9a002c0010d0a001400d888d13f235d44f18ce70d62262441b883f159207643f986b9000e0acc15f85fd175608741f089fb07fe013200dc001000a0e1c028868500360bfc5d58007089a27b450586b309e620dc55586070c4a0f7c204847c80371ac441b8aab15de006c31b8033150a018c037c06f0d6100ce35888370d3e1a84019401b8d6220fc3f98835154220f452d883715de228450c8a0313da16a41f98903003602bc3df8d0f0a7a320c1ee82f918de141c116401b943227b435888351542022c350802b003617f424a80d112890146000800500a20bfc5d58465089a022404c80cf157102665e88a0a811309646d240638d3a16bc0314069818e001a028c05100021ac441b8aef150a00141c3802706961ac441b863715de2aac1f98069075a018e2d680b90131009e358883715de2a1441e86f5155627b44b08dc507e6110c13a832117220f1c1e880df0b5a314c1b3802704220592028c001000a1a1400d80bf00571a8434f86b1106e2bbc55587ff005200cc4f6802b1415006e35888371556106c350869f107e1fcc41a803314322f1c4f689cf15ba0e8400d400592de1ac44bd850501b625f441f87f3106a2a8465c883715921ae441e8a5b155625c431b8621000e0f74438868502aa25ac05f897312060ef414182290419000600089f7000a28044dd897900a2269c044806303ca28042d48a15113a15dc3428a17014a029c06b81b301ba06ec07a40dd8582143c3d640d7954e29aa053c0dd128502962d484110da6029c3a28d2d0f52202428687fd0c6e035c2138a6b0366) (ReplayFast.packedGroup 6 0x1ffc2e7883d0dea20d417f800108e6264c2158259076e110c64c8285014100160028d61000a009c000800b001a00d40c3804313c61abc41b883d106a2b2402a8825154218cc60f8989013601444cf842f00ce00ca01ac0430076000400581fb001a067401386af106e015401a40338c6200ca028c9e30d5e20d4550809d04d6014400c86c306820b3409482ab05662b3c284803390f6055c01940518a562dcc57d4043800a18ac006403b830e001201ac0431311003600289f90d5e00346b985bd107a1eac3428dc5006a17ec4d4896102e6309c3634035800a1a14668800b1ae600040ce809d006a273c25d81ca806b002c4fc8387001a040c4f680270a6e00ea006c001001607ec00289f90d0a0674668861d06ee00cc505400b800a009c006800b0d5e20dc56480e50c6618ac357883f0fe620d45508631111a278c11984f70a62302c1cb86870359002e0068005000227b43578c0b027a20dc41e88350c7e19343d58aa1163a1ef44f685310d0a17440818961001626a45ca83b3062613e464182b500a20a5a005c9ed0ba20e1c01a8ac50a62114c005839a801b01ac002862b000a1a1400685fb00d618c401386af106e2b2431980e5106a00040c385bd00b227142c880cb0972015a02ccaa108a6150400c805880d700344fc80050d0a1abc41a8b1d154204f401380010bf6066c30e8a0b0b7a15dc02889cf0b2210140658057843216f401e81af00ad0146229854105d63292006c0050d0a009c0cd800d0c56255c4c486af106e2b2431980e5107a209409e83870aee061c2de888d0d0a18c4012822d04661ee42188c810506055c0d7801715b602341df83ee801b27e400286af106e1ffc013861d141637143de8aef0d0a066c000847311420e1c2bb862d0c5e021c028869f0d42003c2e7830f032a02442684005800a00345098089143100ce1c981ec801b00040028027001a27e44fa8033020601a44c44059963a2a8417087c510f500ce4fc819d03f604644c48043000d003600280270ba200cc0068a1111321b244ae89e90d5e06e441b883d106a2b2437a8aa10c4218dc31a8c1f0f32281c116881b00b20a0c29d86bf0c7e0e7a006c033000a003403580898002067400385bd0cbe0994205406b82060004002802712c23714357883f0fe620f437a883715de1ffc4c989ed1142031c5058623010e01ac4d48ce10107228405d8767128a012c61b8213085501ae2f984bb02f62dcc54180c3012613c421b400d8066040c002802700d61ac441b8637106a2a8441e86f515de1ffc57385d1000211cc00386350cbe0e7c4c38d3512962a1c5e48247048a1d443b4879b001901ae01986b1106a2c74550883715de040c00280271b8a273c5e386bf00321b0c31f899311420e7c50586230ca6021c35082e880771ac441a8aa10d7e18fc6e28b1d106e2bbc3ff800108e6264c450839f01d2282c2e7862311da003c0434033800200140ce802703f601ac36e80330076082c25c84af0962166c2cf837b087e06341a7828d092501ae000800503f6067450886c90c42281c021c39f004a06bc1208126807700040fd80330086001c32f803a80871abc41b87ff15de00a441f872d106a20f437a81fb006625846e289a900d6251461b821302e2010a035c06b128a2dfc0258178809f2c7455084530a82224c3e282e100320ca2005c00b06f900d607c89ce800b009c01a89fb000227e400385bd13ea197c08c89890c260ebc35788371592039462e8025107e1fcc41a8aa10f7a17f444685d1000a278c27b8531181604e456284d5003208740b18117065100164fc80070bfa27d42e8852300c61b744cf8005138a12e406582231796005a01ac027000200d450c89630d5e20dc3108a0d0b7a284c32f8613075e2b2431a8637114a039411986ff048e1da4116883d0dea2bbc0dc8473085601fc4d5804f017e018c06289d113de0d9c011407f8d5e20dc3ff8ac90c6a18dc07282510e6e09143de8aef023206e4670804b0176000c2218275065a1adc513405b80ba0f941f383db0b9e332c34e85af0b5a289c26b873501620a6a028c8a100b60142037c6370d5e20dc56480e50c6a01261238769048a1e6c3a88835154220f437a8aef0ffe003201ac0270ba2000423986af106e20f441a87ff15922bbc37a8aa1005200d407280070c4218dc31a8055048e09143a887690f1a20843cd800d009225542988ac500b22b82024c04912b900360dc8799049a07840e8800d000616bc61b846880931b7432f85bd1296023401283ed05fa01c201ac6af106e1ffc5778029106a2a846e280350092040c4f6853103a62b12024c96114221abc41e86f5106e20d40248063135201bc0218213186e2512037c83f0e5a20dc577806b04fa04ec59a894480d703644a240638dba17cc01984410849012636e89610c460f941f08a0b0cbe10744d48a931289010e5088aef0ffe11cc1c78247048a16ac3b485cf08560cc402480431352338402580bb010e09e43a240438be6110418340359b8a258450886af106e1ffc5778029106a2a8441e86f50f7a0f9c02d8063020627b44c980870a62302c56286a104ba006431f806b14160e3c2de82ad011a0094109861307de07841df83c3038e005c021803480d714c41ae860106a9018e02d83e709e211cc2bb80331352338428a80510fc2))) (q (q (ReplayFast.packedGroup 6 0x2b240028b0b107e1fcc41a8aa1107a296c573868512fa25bc01f801f0452142c4b280070d720acc023804c807f16a4222863512de18dc0e4896b179212440308c8301461b8201ec1b5012d007e4b7897d0d5e18dc41a8aa1107a296c248853d10922e644b286410c6a0e2c56784f1003e097c1d582c48067002c0028a0500020014004897313ca11cc44886850066256201dcb99068218fc05681a70c36025c0ff836880671abc41b8ac90c6a18dc60f804880370eac41a8aa1090e13c41e583ee801728640028a0300121abc41e8a5b106a2a8448185a9088a2c7437a88370f7a2bbc3ff89ed12f62284342800108e625846e281031b3e182c1f280870d42096c12e801b08be00cc005803787560fbc01ac2d507c5002e45083e5010e09743508531158a0d54187800b001d006e50c88a1139e0c14170831a8013002436d801b00122eac00380090dae000400280db005207145d585a905fe273c22980270d6500a6501890f00f2280a009c26b12090046009802f0d420042009c6350c6e00d2006c4b904350026009803b001a001400080090d5e20dc3ff8a0512c618ac5098055132a2c2c41a8b1d107a296c37a85fd08e61b7401b802913a2164425c8039005b17e401e802c806f06740fd805106ee010a014c7ff037218ac2d4885f159218d431b845301ca1efc1168029103614fc32e400980020014006803b00261abc41b87ff0012243c315895d03722a541988055186620d4550883d14b600dc69d8591097200fc0fd820b04be051c05e81ff05b2068c482403f800212e4315895d0ffe06e454a833100aa30cc56486371616039424881570a8e0b8c0e1812103e20f0201bc1b90c6a18dc3ff8b0b08e6063c01a4009800a002400040358b52034c020801080131abc41b87ff161620d4550883d14b61b7400480370b52111401f82db006a010e2fc802c807f12e4564863702ae062c2ad83bd0b3e03940fd402d8dba0b6c3488693087200b201bc00909721b7434286af106e1ffc585805508e625644c5803900de015a004c6af106e1ffc5858835163a2a8441e8a5b0dea015401b85a9088a00244a58951007e0144069894c80131abc41b883d0dea20d455087ff161600dc31a85a914b6111436e868500aa2b242fe8473037201642c88983001217e44cc8ce1008607ec02d4043837218dc072822d04662d043b283b900fe10aa004c7ff03722a541988635159218dc3de8473070e010c0728491045a09142a3879f0f361b0c00483d702c60cb426c4059906e1ffc0dc8a9506621b745858835163a2a8441e8a5b00aa00fc0ce81fb008617e402c805b86ee0eac16d82e50d2608fc01640598b52034c4bf404383f6067425f8488807f16a422987bf04ba00fa01bc6850c6e01543ff847312b2262c0dc86350f3201bc0ce81fb06ee014416d89a119c2063c11982450eca1c7c05d82ad04ca093422180ad186e0382009c03b001a00140008c0512fa16344b986af0c6a18dc0218037002625aa02bc1fb07a500de4be86af107a296c41a8aa1120620f452d88351542111458e87ab0d0a25242bb803712ca014465283cf00ca24ba028c6dd033a07ec1bb8b5500ea08fc19b8016808700344be86af0c6e18d4602803b0086004e00084b908be00f416d894910e215dc00284730dba00d42fc8967035624bc009812f029201ca01ac6dd0069010e006800512e625f42c68c05007617f4000896b12921abc41a883d14b62a8422289030f5620dc3ff86850aee010c54a833100a200de4b38361014600dc49740518dba252458e8871097e24bc029823d06ae28dc19381fb008b14ac5aa40438d5e20d441e8a5b154211144818837163a1eac34285770362010c4b38361153a028c0ee829280871b7452d89030c6a21c402287bf0b9a010a022c45308aa115c0fd82a116aa0bbc56340438d420984170831b04ee0a3c51b87b305420eec18f403b800e003201cc0a90a46148412a803500fa057416d4035888201ec05440339416280c3118a9511421bd452d8193061a020c00740298b522b041c8800e801b001450185a9143225844bd80010d5e20dc41e88350ffe2bbc52d8aa1163a240c2228029001a284401c815b154a06f45cc400d92f625845018dc5152a0f942fe8685001a264c19888a1010e00cc22f84b9007a0b6c1568121016a0b12019c6a1140616a42228961152a22844e78033073226a425384188067273c19888a108e60e1c25f800f00a60c2c186823d146e0e1446b819d03f60ec2006c8a1001a0d22014ca030b52286422289031b6a2e64360816b016e0f3a005c8a10106016c0434005801600140148bab0ce216f417f89f90066278c27b80db0d5e046441b8adb13121ef40c28025075e14ac04f84d108a62712019c005020200a606a800b801618ac019800b0d5e20dc3ff8aef005220d458e800501b618745058dc505fe099c1d7804513da1ef43ff89cf08a614b41cd860709a2136427c8cfd02ea0d9c24582948067002c002861d0202282a005c0330016001406d82ff0d5e20dc02a8079131e27a431084f7140e2b3c2de86710566023452c4033801600140808006804f20d41db8378801700145088bab01b625840058379001b0adc304400b94222eac00a88a114222eac50580e90c461894122879b04a21c84123876901b637144b086af106e) (ReplayFast.packedGroup 6 0x361288737048a14c42d4800d0fda202442b844512061b0c0fa805f051d00363cd85a90ffe003412187bf068610b4196400d8f7a2bbc3ff806d04de09b41eb8cca8013117c00583ab02de06a401e40078b5225e450a889d132201544048857088a240c4248085051e1d8415c82590c6e001460f850b108e214c1c187770266093a002c6370931000e002800d000627e44b886af106e01544c483a50029001600189f9001227d4002800d05fe18c4446897113e21abc41b8ac90c660394128873700aa262441f87f3106a2c743de800113c613dc0038acf05ba0acc00d899f002634ec6238b2902622c5200dc9f909ee1abc41b8ac9111a18cc31880e5046620fc3f9883d104a11d407982af165a092c4ab4013819a04b425d8417002603c4091401394ae1214589400d800625c40028009000227c44fa89fb0d7a006c4f189f90d5e20d455086bf0a56187c4f98aa5059a20dc02a898900262714152819d0019004e4f889f513f61af400d89e3154a27e4357883515421afc0b5852b0c3e27cc166883700aa26245648633107a296c22f84b9001a18c4072813d10f608c43e585dc801b07ec0068127034e068c0ff801280372a944fc86af106a2a8435f816b106e2b24319883d14b62094446808b101e307c318887b048a2b4c11887a30055002600189f900f20022006c19d03f602f2004c6af106e000c4fc897100aa003400489c508a627ec2a0800513e21abc5cc88350cae19645508b1d194a0ba44e24009800627e40038009000627e4002897100021abc41b80551312004636e80390972117c016400d8012000c0028971000200340fd86dd13f227ec3578837107a015452d8989001e185c6c780451731003e0ce83ab00160ea4010400d83f61b7425c800d0416167c2cd8b55031a10e458883810b72124a004c00313c627e44fd8685000a27c44b8888d0002002457d89c50d62203c41b88351b12193c56487bd00aa2a844c486c306820b34096800b08a604d2005c0350756241c0fb82ab03f209ac03981a7057a0082004c00313c6000c4fc89fb0d0a00144f88971111a1abc41b8835107e2b2455087f3183e002409c832b043a0f841ff4009800627e43578971106e01544c4800108be00dc06a4003800a002c0148011003a284400489ed000a1abc41b87ff161620d458e85a90016036c17f800108e6000c69d839b0d12114c1b287bf0c5a3714007400388e60bfc47785fd0d5e20dc3ff8a110c5e2c2c3bc8aef0b52007c02e801b132609645ae87bf0486000c088401b8d5e20f452d801a803f1abc41b87ff14222c2c41e8a5b05fe11cc47785fd003e18b4357883704b2090c2d487bf0ffe18bc41f87f3107a296c3bc8aef048a08cc088879b0366103400185cf06860f241af8183051d007e4c9801b85e60c0400d401d800a002400886af106e1ffc585800b000e288417f86af106e2b242d4883d14b613dc31a862b1bde1ae401182b31396006e13180fb0c7e0cbc11380aa8023002c17f80db17561abc00385a9004e114c10189ce8017001400581050012002c63380050d5e20d4550883d14b6240c2d48445180a333c00886c517321b0429e801b05120f3a00dc009000a002c6028d9f0023319c3578835154220f452d89030b52111441b87ff16162b2466786350c6e307c31584910d5e20d4550853d0d8620dc3ff8b0b107e1fcc39688bf054e3434025895c801700240028001001600cc35788370ffe2b245858637003e015400889ef132a307c31a801b13a236141238821048a1abc41a8b1d107a296c41b85a90d0a17f400e844908a600da00ec7bf1502007405d401b8c6a1abc41b8ac9183e01544ca87ff0c6e2c2c41e8a5b0dea006c01789630b5206e442f402f8d5e20dc5648637183e18d41238761048a08b402a8d850b521abc41b87bf0e3e20d457787ff08e617f40f7803f12c5006e16b82570d5e20dc3ff8b0b107a296c37a85a9048a091c11980bb1042258c6c281b910be0c2c357883d14b6006c1478363153a2c040e3863f050e0ab407b401b8bfa1a140ab808105b61974156840101ee28f2008c6af106e01542d487ff159218dc0028b0b106a2a8441e8a5b0f7a2bbc004800108e618d422289030022307c2488245048e0184128822d0a7a320c38f874f0ec21ecc3618c0d03de059c0b1801b005e00fc4a580410076001a020c45909ee0ee426a403b88be1254357883515421b0c166847308ba0eac01a81cf120e2a7415583170d4e00ec38d403f8d42110c02080a0805f000400486af000a20dc3ff8b0b0b522b2431b80550c6a20d4550883d14b611144818011183e124429e8c830d86059c00d883f0fe61efc01f82570002117c36182cd16161a140178007075600d414e403f89ee11b2017c24501762e6c67082a71261006e41a8aa1181a1b0c41f87f30d0a121c2c284f703ea06745f889c90036260a008c6af107a296c41a8aa1120620dc31a80550b521ffc31b8aef08e618844f38011007e00bc3df8247045a1d840f7893912aa01060dc8161152a03141888294807f1abc41b8055130e2b2431b8835154220f452d86f5007e0b040728acf075613c4162825e807f01544c382d704ae240c31a868509220914123815701761da416d830b049a0ab407b828707ea2552008c5a90022270a00fc00b0066002435788370ffe)) (q (ReplayFast.packedGroup 5 0x25e450a80010c6e18d4005854108a60034009895f037200443ca83830f6a0acc08684d28023257c0dc89cd08a6150450a889d04b6097416b8015002202ec12282c101ca2134423876f17b61e441ce8b7e802b1b742918255058e0c22009c9cd08a6150450a86350c6e28042d4889d09e21adc280824512be06e400880bb172e1a8a008c95f1402273444e830b06ca00444d38ce10ffa0c9c4a140118dba12fc5aa844100ea37b446b818d05b6014c0608dc6801b114c2a085a912f2285444e8991001a09641108501064a195c16f400b800628544fb86350c6e16a4003857712f2000423981fb001e264412c80551012215c1a6890312be06e442a80b700621dac361800b0e8a125c2ed400b942a25e44c882b904b22274167822f026e1dac3bb874505f633ec22a8457032e0b4403b40098006341c0018a170002001c25c800312f227dc50a889d0c56283c36e8009001616f432f895f000a2644012808d18ba088c03883ed0a460c0c2cf40058372015401880b70eaa215c28086c30d822b940028547198e0a3a005c001000e000c50a89f70c56283c00486350c6e17f44bc8a010b52002c008800d92f2285444e899105ee0964018884d108e06cc3c9877708b20442005c9f7140228543158a0f0c6a18dc44e8501000a002c0088990801716a402a880910ae111448182df0f620a3a004c6dd0972117c0fd820b0012167c172840f0961001e00189f7142a0e9c00181e5000635c40018013139a0fec50b89eb12f227dc0008007020626442e8868513ee285444e8d070c4201a42de865f09ee114c30983af09a21f6c3de87b50fa6215c42780190d7e307c002881d0fae196a003c9791402001c1448a15113a341c006884715421b0c1a082cd025a0054005850b08a611b2006ca151a0e227460f80050c6a18dc144868508e60b5c00a88590fa6005c27b8689001a1ae200bc19d006d005631a8637045a18841448685011600641a08283025a320c00583fd0029001e50a8621000d004e0018a1513ee004c1d34015800a14c427b86350c6e022c00c81f5002a0a3c3f581ac8027000c6838003000227dc0098a01142e27ac4bc8017001214c44f58a1509ee197c2de89f7011a184c4af83af03720fb415983830d721a841da40178006040c4c840139a0e285c22f89eb12f217f4003800913d6285c29882890bfa16a450a889d00262134423885110162a8422289030d8600541e78a15058213dc0c0810f028a03644a140158a622a8436187910c6a18dc27b8061000a1ecc1478163008211b2009ca1513d613dc2e886b905660b5c13180cd055207fc0ed82871ac603dc16d811d002d) (q (ReplayFast.packedGroup 2 0x285c6b88003000e25e4000800b001a197c2de86dd139a27dc50a889d00c6257c0dc80051322009430980711a3e092432f85d10d0a17f444181c703c2013c3a9400d800e000c4bc8001001a264432f85bd13ee285430a895f03d2215405b876b0eee11e2006c1fb001d002e00189f7140216a42fe89cd000e) (ReplayFast.packedGroup 0 0xc6b8800303ca000c68380030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2293783 : (runProg 6 (evenMask 217) (s2293783,get4 s2293783 0) p2293783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h52 h54 h58 h59 h61 h64 h91 h92 h96 h114 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u28 := (R u92 Z1375 92)
  have u90 := (R u96 (R u92 (R u91 Z1402 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1406 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1407 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1408 91) 92) 96)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2293783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1048,(R Z4155 u124 124),Z1048,Z1048⟩,(R u7 Z1974 7),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z296 7),Z3919,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u92 (R u91 Z1354 91) 92),(R (R Z2141 u44 44) u58 58),Z2857⟩,⟨⟨Z532,Z3993,Z532,Z532⟩,(R u96 (R u92 Z1626 92) 96),Z2339,Z3353⟩,⟨⟨Z743,Z4079,Z743,Z743⟩,Z1795,(R (R Z2458 u44 44) u64 64),Z3598⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1105 u118 118),Z2013,(R u54 Z2758 54)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3935 u126 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1462,(R (R Z2193 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z616,(R Z4009 u124 124),Z616,Z616⟩,(R u65 Z1670 65),Z2366,Z3417⟩,⟨⟨(R u65 Z824 65),Z4107,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1839,Z2485,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1153 71),Z2054,Z2807⟩,⟨⟨Z391,Z3957,Z391,Z391⟩,Z1500,(R (R Z2272 u76 76) u124 124),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z651 6),(R Z4028 u76 76),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1710,Z2394,Z3472⟩,⟨⟨(R (R Z892 u84 84) u90 90),Z4123,(R (R Z892 u84 84) u90 90),(R (R Z892 u84 84) u90 90)⟩,Z1883,(R u121 Z2529 121),Z3703⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3898,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1235 57),(R u121 Z2096 121),Z2834⟩,⟨⟨Z443,(R Z3973 u124 124),Z443,Z443⟩,(R u96 (R u91 Z1566 91) 96),Z2311,Z3317⟩,⟨⟨(R u7 Z697 7),(R (R Z4046 u84 84) u126 126),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1754,Z2419,Z3524⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z4139,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u54 (R u6 Z1921 6) 54),Z2626,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1063 6),(R Z4159 u124 124),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1979,Z2712⟩,⟨⟨(R u71 Z302 71),Z3923,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1428,(R Z2164 u122 122),(R u54 Z2863 54)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3997,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u96 Z1637 96),Z2343,Z3376⟩,⟨⟨(R Z763 u32 32),(R Z4083 u114 114),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1800,Z2463,Z3609⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3833,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),Z2022,(R u54 Z2762 54)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3940,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1476 u125 125),Z2201,(R u121 Z2944 121)⟩,⟨⟨Z625,Z4013,Z625,Z625⟩,(R u65 Z1679 65),(R Z2381 u126 126),Z3433⟩,⟨⟨(R u65 Z837 65),(R Z4111 u126 126),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1849,(R u57 Z2490 57),Z3653⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,Z1163,Z2064,Z2813⟩,⟨⟨(R u65 Z405 65),Z3961,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1510 96),Z2276,Z3247⟩,⟨⟨(R u70 Z664 70),(R (R Z4032 u84 84) u90 90),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1721,Z2399,Z3491⟩,⟨⟨Z902,Z4127,Z902,Z902⟩,Z1890,(R u54 Z2548 54),Z3712⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3903 u76 76),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1260 121),(R u121 Z2104 121),Z2838⟩,⟨⟨(R Z472 u90 90),Z3977,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u91 Z1571 91),(R Z2325 u125 125),Z3321⟩,⟨⟨(R u7 Z704 7),(R Z4052 u90 90),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1768,Z2424,Z3550⟩,⟨⟨Z1004,Z4143,Z1004,Z1004⟩,(R u70 Z1935 70),(R Z2641 u123 123),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1071 6),(R Z4163 u126 126),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u71 Z1997 71),Z2745⟩,⟨⟨(R u71 Z310 71),Z3927,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1440,(R Z2168 u122 122),(R Z2906 u118 118)⟩,⟨⟨Z590,(R Z4001 u114 114),Z590,Z590⟩,(R u1 Z1649 1),Z2351,Z3384⟩,⟨⟨(R u1 Z795 1),(R Z4087 u124 124),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1823 u44 44) u52 52),Z2467,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3841,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1127 7),Z2033,(R u54 Z2767 54)⟩,⟨⟨(R u1 Z373 1),(R Z3944 u76 76),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1480 u125 125),(R Z2219 u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z635 6),(R Z4018 u76 76),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1693,Z2385,Z3441⟩,⟨⟨Z849,Z4115,Z849,Z849⟩,Z1857,(R u57 Z2499 57),Z3666⟩⟩,⟨⟨⟨Z164,Z3879,Z164,Z164⟩,Z1193,(R u57 Z2074 57),Z2819⟩,⟨⟨Z424,(R Z3965 u114 114),Z424,Z424⟩,Z1550,(R Z2297 u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),(R Z4038 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1743 u114 114),Z2410,Z3505⟩,⟨⟨(R Z924 u27 27),Z4131,(R Z924 u27 27),(R Z924 u27 27)⟩,(R Z1901 u69 69),Z2594,Z3718⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3907 u90 90),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1277,Z2112,Z2843⟩,⟨⟨(R Z495 u27 27),(R Z3981 u84 84),(R Z495 u27 27),(R Z495 u27 27)⟩,Z1576,Z2329,Z3331⟩,⟨⟨(R u71 Z721 71),(R (R Z4056 u90 90) u114 114),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1775,Z2432,Z3568⟩,⟨⟨Z1032,(R Z4147 u114 114),Z1032,Z1032⟩,(R u70 Z1949 70),(R Z2646 u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1086 70),(R Z4167 u126 126),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u71 Z2003 71),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3931,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1453 u61 61),Z2185,Z2910⟩,⟨⟨(R Z602 u5 5),Z4005,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u1 Z1656 1),Z2357,Z3390⟩,⟨⟨(R u1 Z806 1),Z4103,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1828,Z2476,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),Z2045,(R u54 Z2775 54)⟩,⟨⟨(R u1 Z382 1),(R Z3948 u90 90),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1488,Z2250,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z4024 u76 76),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1701,Z2389,Z3458⟩,⟨⟨Z860,Z4119,Z860,Z860⟩,(R Z1875 u5 5),(R u57 Z2506 57),Z3690⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3883,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1223 57),(R u57 Z2081 57),Z2824⟩,⟨⟨Z433,Z3969,Z433,Z433⟩,(R u96 Z1562 96),(R Z2302 u61 61),(R u96 Z3299 96)⟩,⟨⟨(R u7 Z688 7),(R Z4042 u84 84),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1748,Z2414,Z3517⟩,⟨⟨(R u91 Z942 91),Z4135,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u6 Z1914 6),(R (R Z2616 u52 52) u59 59),Z3735⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3915,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1293 u28 28) u58 58),Z2126,Z2847⟩,⟨⟨(R u91 Z519 91),Z3987,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u96 (R u92 Z1619 92) 96),Z2333,Z3339⟩,⟨⟨(R u71 Z729 71),(R (R Z4060 u90 90) u124 124),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1783,Z2437,Z3591⟩,⟨⟨Z1039,(R (R Z4151 u114 114) u126 126),Z1039,Z1039⟩,(R u7 Z1965 7),(R (R (R Z2697 u84 84) u114 114) u124 124),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1051 u69 69),(R Z4156 u126 126),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u7 Z1976 7),(R u54 Z2704 54)⟩,⟨⟨(R u7 Z297 7),Z3920,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u92 (R u91 Z1356 91) 92),(R (R Z2143 u44 44) u58 58),Z2858⟩,⟨⟨Z538,Z3994,Z538,Z538⟩,(R u96 Z1627 96),Z2340,Z3372⟩,⟨⟨Z746,Z4080,Z746,Z746⟩,Z1796,(R Z2459 u64 64),Z3602⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1110,Z2016,(R u54 Z2759 54)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3936 u126 126),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1465,(R (R Z2194 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z618,(R Z4010 u124 124),Z618,Z618⟩,(R u65 Z1673 65),Z2368,Z3424⟩,⟨⟨(R u65 Z830 65),Z4108,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1842,Z2486,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1155 71),Z2059,Z2808⟩,⟨⟨(R u65 Z396 65),Z3958,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1502 u32 32),(R (R Z2273 u76 76) u124 124),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z653 6),(R (R Z4029 u76 76) u124 124),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1715,Z2395,Z3477⟩,⟨⟨(R (R (R Z895 u84 84) u90 90) u114 114),Z4124,(R (R (R Z895 u84 84) u90 90) u114 114),(R (R (R Z895 u84 84) u90 90) u114 114)⟩,Z1884,(R u121 Z2531 121),Z3707⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3900,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 (R u91 Z1255 91) 121),(R u121 Z2098 121),Z2835⟩,⟨⟨Z446,(R Z3974 u124 124),Z446,Z446⟩,(R u96 (R u91 Z1567 91) 96),Z2315,Z3318⟩,⟨⟨(R u7 Z700 7),(R Z4047 u84 84),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1758,Z2420,Z3545⟩,⟨⟨(R (R Z975 u28 28) u52 52),(R Z4140 u114 114),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u6 Z1923 6),Z2630,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1065 6),(R Z4160 u126 126),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u71 Z1988 71),Z2713⟩,⟨⟨(R u71 Z303 71),Z3924,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1430,Z2165,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3998,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1640,Z2345,Z3378⟩,⟨⟨(R u96 Z775 96),Z4084,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1806,Z2464,Z3610⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3835,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1122 7),Z2023,(R u54 Z2764 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3941,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1477 u125 125),Z2203,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4014,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u65 Z1682 65),Z2382,Z3434⟩,⟨⟨Z840,Z4112,Z840,Z840⟩,Z1850,(R u57 Z2493 57),Z3656⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,Z1170,(R u57 Z2067 57),Z2814⟩,⟨⟨(R u65 Z412 65),Z3962,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1532 u90 90) u126 126),Z2277,Z3257⟩,⟨⟨(R u70 Z667 70),(R Z4034 u84 84),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1730,Z2401,Z3495⟩,⟨⟨Z905,Z4128,Z905,Z905⟩,Z1892,Z2551,Z3713⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3904 u76 76),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1261 121),(R u121 Z2106 121),Z2839⟩,⟨⟨Z474,Z3978,Z474,Z474⟩,(R u91 Z1572 91),(R Z2326 u125 125),Z3323⟩,⟨⟨(R u7 Z706 7),(R Z4053 u90 90),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1769,Z2425,Z3563⟩,⟨⟨(R Z1025 u5 5),(R Z4144 u124 124),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u70 Z1938 70),(R Z2642 u123 123),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4164,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u71 Z1999 71),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3928,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1450 u61 61),(R Z2169 u122 122),(R Z2907 u118 118)⟩,⟨⟨Z596,(R Z4002 u114 114),Z596,Z596⟩,(R u1 Z1650 1),Z2353,Z3385⟩,⟨⟨(R u1 Z798 1),(R Z4088 u126 126),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1824 u44 44) u52 52),Z2470,Z3627⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1129 7),Z2034,(R u54 Z2768 54)⟩,⟨⟨(R u1 Z376 1),(R Z3945 u84 84),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1481,(R Z2220 u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z638 6),(R Z4021 u76 76),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1695,Z2386,Z3443⟩,⟨⟨Z854,(R Z4116 u114 114),Z854,Z854⟩,Z1860,(R u57 Z2502 57),Z3670⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3880,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u96 Z1198 96),(R u57 Z2076 57),Z2820⟩,⟨⟨Z425,(R Z3966 u114 114),Z425,Z425⟩,(R (R Z1555 u27 27) u32 32),(R Z2299 u61 61),(R Z3262 u123 123)⟩,⟨⟨(R u70 Z677 70),(R Z4039 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1744 u114 114),Z2411,Z3508⟩,⟨⟨(R u91 Z935 91),Z4132,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1905,Z2606,Z3719⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3908 u90 90),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1286,Z2117,Z2844⟩,⟨⟨(R Z500 u27 27),(R Z3982 u84 84),(R Z500 u27 27),(R Z500 u27 27)⟩,(R u91 Z1578 91),Z2330,Z3333⟩,⟨⟨(R u71 Z723 71),(R Z4057 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1777,Z2433,Z3569⟩,⟨⟨Z1034,(R Z4148 u114 114),Z1034,Z1034⟩,(R Z1952 u118 118),Z2679,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨Z315,Z3932,Z315,Z315⟩,(R Z1454 u61 61),Z2188,(R Z2911 u118 118)⟩,⟨⟨(R Z604 u5 5),Z4006,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u1 Z1658 1),Z2359,Z3410⟩,⟨⟨(R u1 Z808 1),Z4104,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1830,Z2482,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1148 71),Z2048,(R u54 Z2776 54)⟩,⟨⟨(R u1 Z383 1),Z3951,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1490,Z2251,Z3211⟩,⟨⟨(R u6 Z647 6),(R (R Z4025 u76 76) u114 114),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1704,Z2390,Z3469⟩,⟨⟨Z863,(R Z4120 u124 124),Z863,Z863⟩,(R Z1876 u5 5),Z2511,Z3696⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3885,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1225 57),(R u57 Z2083 57),Z2829⟩,⟨⟨Z434,Z3970,Z434,Z434⟩,(R u96 Z1563 96),Z2303,(R u96 Z3300 96)⟩,⟨⟨(R u7 Z691 7),(R Z4043 u84 84),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1749,Z2415,Z3519⟩,⟨⟨(R Z947 u84 84),Z4136,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u54 (R u6 Z1915 6) 54),(R (R Z2618 u52 52) u59 59),Z3737⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3916,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1294 u58 58),Z2135,Z2849⟩,⟨⟨(R Z522 u76 76),Z3988,(R Z522 u76 76),(R Z522 u76 76)⟩,(R u96 (R u92 Z1620 92) 96),Z2335,Z3341⟩,⟨⟨(R u71 Z730 71),(R (R Z4061 u90 90) u126 126),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1786,Z2439,Z3593⟩,⟨⟨Z1041,(R Z4152 u114 114),Z1041,Z1041⟩,(R u7 Z1967 7),(R (R (R Z2699 u84 84) u114 114) u124 124),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3782,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1053 u69 69),Z4157,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u7 Z1977 7),(R u54 Z2706 54)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3921,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u91 Z1365 91),Z2154,Z2859⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3995,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u96 (R u92 Z1630 92) 96),Z2341,Z3373⟩,⟨⟨Z752,Z4081,Z752,Z752⟩,Z1798,(R (R Z2460 u44 44) u64 64),Z3606⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,(R u7 Z1116 7),Z2017,(R u54 Z2760 54)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3937,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1466,(R (R Z2195 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨Z619,(R Z4011 u126 126),Z619,Z619⟩,(R u65 Z1675 65),(R Z2379 u126 126),Z3425⟩,⟨⟨(R u65 Z832 65),Z4109,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1847,Z2487,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1156 71),Z2061,Z2811⟩,⟨⟨(R u65 Z399 65),Z3959,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1505 u32 32),(R (R Z2274 u76 76) u124 124),Z3245⟩,⟨⟨Z656,(R (R Z4030 u76 76) u126 126),Z656,Z656⟩,Z1716,Z2396,Z3486⟩,⟨⟨(R (R (R Z897 u84 84) u90 90) u114 114),(R Z4125 u114 114),(R (R (R Z897 u84 84) u90 90) u114 114),(R (R (R Z897 u84 84) u90 90) u114 114)⟩,Z1886,(R u121 Z2532 121),Z3708⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3901,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 (R u91 Z1257 91) 121),(R u121 Z2100 121),Z2836⟩,⟨⟨Z454,(R Z3975 u126 126),Z454,Z454⟩,(R u96 Z1569 96),Z2317,Z3319⟩,⟨⟨(R u7 Z701 7),(R Z4049 u90 90),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1760,Z2421,Z3546⟩,⟨⟨(R (R Z976 u28 28) u52 52),Z4141,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u54 (R u6 Z1924 6) 54),Z2636,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4161,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u71 Z1993 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z308 71),(R Z3925 u114 114),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1431,(R Z2166 u122 122),Z2890⟩,⟨⟨Z580,Z3999,Z580,Z580⟩,(R u1 Z1644 1),Z2346,Z3380⟩,⟨⟨(R u96 Z781 96),Z4085,(R u96 Z781 96),(R u96 Z781 96)⟩,(R (R Z1820 u44 44) u52 52),Z2465,Z3611⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3837,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1124 7),Z2025,(R u54 Z2765 54)⟩,⟨⟨Z368,Z3942,Z368,Z368⟩,(R Z1478 u125 125),Z2214,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z628 u69 69),(R (R Z4015 u76 76) u84 84),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u65 Z1684 65),Z2383,Z3437⟩,⟨⟨Z845,Z4113,Z845,Z845⟩,Z1851,(R u57 Z2496 57),Z3661⟩⟩,⟨⟨⟨Z162,Z3876,Z162,Z162⟩,(R Z1187 u32 32),(R u57 Z2070 57),Z2815⟩,⟨⟨Z417,Z3963,Z417,Z417⟩,Z1534,Z2280,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),(R Z4036 u84 84),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1741,Z2404,Z3500⟩,⟨⟨Z911,(R Z4129 u124 124),Z911,Z911⟩,Z1895,(R u54 Z2560 54),Z3715⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3905 u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1274,(R u121 Z2107 121),Z2840⟩,⟨⟨Z478,(R Z3979 u76 76),Z478,Z478⟩,(R u91 Z1573 91),(R Z2327 u125 125),Z3327⟩,⟨⟨(R u71 Z714 71),(R Z4054 u90 90),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1772,Z2427,Z3564⟩,⟨⟨(R Z1027 u5 5),(R Z4145 u126 126),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u70 Z1940 70),(R Z2644 u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R (R Z4165 u124 124) u126 126),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u71 Z2000 71),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3929,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1451 u61 61),Z2170,(R Z2908 u118 118)⟩,⟨⟨Z599,Z4003,Z599,Z599⟩,(R u1 Z1653 1),Z2355,Z3386⟩,⟨⟨(R u1 Z802 1),Z4089,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1825 u44 44) u52 52),Z2471,Z3629⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1130 7),Z2035,(R u54 Z2770 54)⟩,⟨⟨(R u1 Z377 1),(R Z3946 u84 84),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1486,(R Z2221 u123 123),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u6 Z641 6),(R Z4022 u76 76),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1696,Z2387,Z3445⟩,⟨⟨Z856,Z4117,Z856,Z856⟩,Z1863,(R u57 Z2503 57),Z3684⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3881,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u96 Z1204 96),(R u57 Z2078 57),Z2821⟩,⟨⟨Z428,Z3967,Z428,Z428⟩,(R (R Z1559 u27 27) u32 32),(R Z2300 u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),(R Z4040 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1745 u114 114),Z2412,Z3509⟩,⟨⟨Z937,(R Z4133 u114 114),Z937,Z937⟩,(R u6 Z1909 6),Z2613,Z3722⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3911,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1291 u28 28) u58 58),Z2122,Z2845⟩,⟨⟨(R u91 Z512 91),(R Z3983 u90 90),(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1579 91),Z2331,Z3335⟩,⟨⟨(R u71 Z726 71),(R Z4058 u90 90),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1778,Z2434,Z3570⟩,⟨⟨Z1035,(R Z4149 u114 114),Z1035,Z1035⟩,Z1958,(R (R Z2694 u114 114) u124 124),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z2005,(R u54 Z2754 54)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3933 u124 124),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1455,(R (R Z2191 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z609,Z4007,Z609,Z609⟩,(R u1 Z1659 1),Z2360,Z3413⟩,⟨⟨(R u1 Z811 1),Z4105,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1833,Z2483,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1150 71),Z2049,(R u54 Z2777 54)⟩,⟨⟨(R u1 Z385 1),Z3952,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1491,Z2254,Z3231⟩,⟨⟨(R u6 Z648 6),(R Z4026 u76 76),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1705,Z2392,Z3470⟩,⟨⟨Z868,(R Z4121 u126 126),Z868,Z868⟩,Z1880,(R u121 Z2525 121),Z3697⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3896,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1226 57),Z2086,Z2830⟩,⟨⟨Z437,Z3971,Z437,Z437⟩,(R u96 Z1564 96),Z2304,(R u96 Z3310 96)⟩,⟨⟨(R u7 Z694 7),(R Z4044 u84 84),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1751,Z2416,Z3521⟩,⟨⟨Z954,(R Z4137 u124 124),Z954,Z954⟩,(R u6 Z1918 6),(R (R Z2619 u52 52) u59 59),Z3739⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3917,(R u7 Z294 7),(R u7 Z294 7)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),Z2850⟩,⟨⟨Z528,Z3991,Z528,Z528⟩,(R u96 (R u92 Z1624 92) 96),Z2336,Z3351⟩,⟨⟨(R u71 Z732 71),(R Z4062 u90 90),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1789,Z2450,Z3595⟩,⟨⟨Z1043,Z4153,Z1043,Z1043⟩,(R u7 Z1968 7),Z2700,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3784,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1057,Z4158,Z1057,Z1057⟩,(R u7 Z1978 7),(R u54 Z2707 54)⟩,⟨⟨(R u71 Z301 71),Z3922,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u91 Z1374 91) u123 123),Z2161,(R u54 Z2862 54)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3996,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u96 (R u92 Z1631 92) 96),Z2342,Z3375⟩,⟨⟨(R Z760 u32 32),Z4082,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1799,(R (R Z2461 u44 44) u64 64),Z3608⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3830,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1118 7),Z2019,(R u54 Z2761 54)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3938,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1468,(R Z2196 u59 59),(R u121 Z2943 121)⟩,⟨⟨Z622,(R Z4012 u126 126),Z622,Z622⟩,(R u65 Z1676 65),(R Z2380 u126 126),Z3427⟩,⟨⟨(R u65 Z834 65),(R Z4110 u124 124),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1848,Z2488,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1158,Z2063,Z2812⟩,⟨⟨(R u65 Z402 65),Z3960,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 Z1509 96),(R (R Z2275 u76 76) u124 124),Z3246⟩,⟨⟨(R u70 Z661 70),(R Z4031 u76 76),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1718,Z2398,Z3489⟩,⟨⟨Z898,Z4126,Z898,Z898⟩,Z1889,(R u54 Z2547 54),Z3710⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3902,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 (R u91 Z1258 91) 121),(R u121 Z2102 121),Z2837⟩,⟨⟨(R (R Z468 u76 76) u90 90),(R Z3976 u126 126),(R (R Z468 u76 76) u90 90),(R (R Z468 u76 76) u90 90)⟩,(R u96 Z1570 96),(R Z2323 u125 125),Z3320⟩,⟨⟨(R u7 Z703 7),(R Z4051 u90 90),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1763,Z2422,Z3547⟩,⟨⟨(R (R Z977 u28 28) u52 52),Z4142,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u54 (R u6 Z1925 6) 54),Z2639,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3803,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1069 6),(R Z4162 u124 124),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u71 Z1994 71),Z2738⟩,⟨⟨(R u71 Z309 71),(R Z3926 u114 114),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1434,(R Z2167 u122 122),Z2892⟩,⟨⟨Z584,Z4000,Z584,Z584⟩,(R u1 Z1647 1),Z2348,Z3382⟩,⟨⟨Z792,Z4086,Z792,Z792⟩,(R Z1822 u52 52),Z2466,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3840,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1126 7),Z2028,(R u54 Z2766 54)⟩,⟨⟨(R u1 Z370 1),(R Z3943 u76 76),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1479 u125 125),(R Z2217 u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z633,(R (R Z4016 u76 76) u90 90),Z633,Z633⟩,Z1687,Z2384,Z3439⟩,⟨⟨Z847,Z4114,Z847,Z847⟩,Z1852,(R u57 Z2497 57),Z3663⟩⟩,⟨⟨⟨Z163,Z3878,Z163,Z163⟩,(R u96 Z1191 96),(R u57 Z2072 57),Z2817⟩,⟨⟨Z421,Z3964,Z421,Z421⟩,Z1549,Z2283,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),(R Z4037 u84 84),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1742 u114 114),Z2409,Z3501⟩,⟨⟨(R Z919 u27 27),(R Z4130 u126 126),(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1900 u69 69),(R (R Z2565 u52 52) u58 58),Z3716⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3906 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1275,(R u121 Z2109 121),Z2841⟩,⟨⟨Z481,(R Z3980 u76 76),Z481,Z481⟩,Z1575,(R Z2328 u125 125),Z3328⟩,⟨⟨(R u71 Z717 71),(R Z4055 u90 90),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1774,Z2430,Z3566⟩,⟨⟨(R Z1028 u5 5),Z4146,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u70 Z1944 70),(R Z2645 u123 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z4166 u124 124),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u71 Z2002 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3930,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1452 u61 61),Z2181,(R Z2909 u118 118)⟩,⟨⟨(R Z601 u5 5),Z4004,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u1 Z1655 1),Z2356,Z3388⟩,⟨⟨(R u1 Z804 1),Z4102,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1827,Z2473,Z3632⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,(R u71 Z1142 71),Z2043,(R u54 Z2771 54)⟩,⟨⟨(R u1 Z379 1),(R Z3947 u90 90),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1487,(R Z2222 u123 123),(R u54 Z3178 54)⟩,⟨⟨(R u6 Z642 6),(R Z4023 u76 76),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1698,Z2388,Z3446⟩,⟨⟨Z858,Z4118,Z858,Z858⟩,(R Z1874 u5 5),(R u57 Z2505 57),Z3689⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3882,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1216,(R u57 Z2080 57),Z2823⟩,⟨⟨Z431,Z3968,Z431,Z431⟩,(R u96 (R u91 Z1561 91) 96),(R Z2301 u61 61),Z3298⟩,⟨⟨Z686,(R (R Z4041 u84 84) u114 114),Z686,Z686⟩,Z1746,Z2413,Z3512⟩,⟨⟨(R u91 Z939 91),Z4134,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u6 Z1912 6),(R (R Z2615 u52 52) u59 59),Z3733⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3912,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1292 u28 28) u58 58),Z2124,Z2846⟩,⟨⟨(R u91 Z516 91),(R Z3984 u90 90),(R u91 Z516 91),(R u91 Z516 91)⟩,(R u96 (R u92 Z1618 92) 96),Z2332,Z3337⟩,⟨⟨(R u71 Z727 71),(R Z4059 u90 90),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1780,Z2435,Z3589⟩,⟨⟨Z1037,(R (R Z4150 u114 114) u124 124),Z1037,Z1037⟩,(R u7 Z1962 7),(R (R (R Z2695 u84 84) u114 114) u124 124),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),Z2011,(R u54 Z2755 54)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3934 u124 124),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1459,(R Z2192 u44 44),(R u57 Z2927 57)⟩,⟨⟨Z612,Z4008,Z612,Z612⟩,Z1661,Z2362,Z3415⟩,⟨⟨Z814,(R Z4106 u114 114),Z814,Z814⟩,Z1837,Z2484,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1152 71),Z2051,Z2806⟩,⟨⟨(R u1 Z386 1),Z3956,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1499,Z2260,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z4027 u76 76),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1707,Z2393,Z3471⟩,⟨⟨Z870,Z4122,Z870,Z870⟩,Z1881,(R u121 Z2528 121),Z3701⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3897,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1234 57),(R u121 Z2093 121),Z2833⟩,⟨⟨Z440,Z3972,Z440,Z440⟩,(R u96 (R u91 Z1565 91) 96),Z2306,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u7 Z695 7),(R (R Z4045 u84 84) u124 124),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1752,Z2418,Z3522⟩,⟨⟨(R Z972 u28 28),(R Z4138 u126 126),(R Z972 u28 28),(R Z972 u28 28)⟩,(R u6 Z1920 6),Z2623,Z3742⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3918,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u92 (R u91 Z1349 91) 92),(R (R Z2140 u44 44) u58 58),Z2855⟩,⟨⟨Z529,Z3992,Z529,Z529⟩,(R u96 (R u92 Z1625 92) 96),Z2337,Z3352⟩,⟨⟨Z739,Z4078,Z739,Z739⟩,Z1794,(R (R Z2456 u44 44) u64 64),Z3596⟩,⟨⟨Z1045,Z4154,Z1045,Z1045⟩,(R u7 Z1971 7),(R u54 Z2701 54),Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2293783 ok2293783)
