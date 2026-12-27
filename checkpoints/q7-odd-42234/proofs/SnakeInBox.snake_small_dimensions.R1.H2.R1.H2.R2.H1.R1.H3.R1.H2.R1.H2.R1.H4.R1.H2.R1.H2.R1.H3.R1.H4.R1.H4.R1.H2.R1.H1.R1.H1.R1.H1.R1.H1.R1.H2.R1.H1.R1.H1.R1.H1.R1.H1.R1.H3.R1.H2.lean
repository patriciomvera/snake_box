import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471306 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1728691) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 3473791) (lf 3422904355) (lf 3422904355)) (lf 1135011022429847708) (lf 16711885001)) (node (node (lf 918828892453732484) (lf 3195149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 16912449543) (lf 128104447402149) (lf 128104447402149)) (lf 98531217785703672605851654) (lf 6376054863)) (node (node (lf 99516339658901) (lf 3359031) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 1612349146650951718)) (node (node (lf 120407194820755) (lf 3342685) (lf 120407194820755) (lf 120407194820755)) (lf 3422871575) (lf 14295916739) (lf 16980484301))) (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 12080685108) (lf 55528894341157) (lf 55528894341157)) (lf 5033746499) (lf 122610379350227)) (node (node (lf 1695919) (lf 3162391) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 14630469649) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 14967054497)) (node (node (lf 5838725143) (lf 3473729) (lf 5838725143) (lf 5838725143)) (node (lf 97318524526761) (lf 125358553464916) (lf 97318524526761) (lf 97318524526761)) (lf 8707854109071898132676) (lf 132506789404873)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (lf 33539064422427) (lf 12544200348022960848916) (lf 7449927759))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 16107217008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55530505150531) (lf 51133398294605)) (node (node (lf 1812127763) (lf 3211553) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 116558433779736) (lf 3020251173) (lf 3020251173)) (lf 119311039013063) (lf 6913040483)) (node (node (lf 1261021641035644936) (lf 3408201) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 417811) (lf 126459138850916) (lf 417811) (lf 417811)) (lf 13893198023) (lf 9150666052579048063144)) (node (node (lf 2080595991) (lf 3408241) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 52232641470487) (lf 1657386792662171728))) (node (node (node (lf 237573) (lf 3227907) (lf 237573) (lf 237573)) (node (lf 127005338443943) (lf 13422362631) (lf 127005338443943) (lf 127005338443943)) (lf 125908377215173) (lf 121510733455517)) (node (node (lf 29138736029715) (lf 3522857) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 131952670539816) (lf 12684992677) (lf 12684992677)) (lf 1486230763086635074) (lf 130307766132933)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 132505178579145) (lf 62129722662989)) (node (node (lf 2214846489) (lf 3473785) (lf 2214846489) (lf 2214846489)) (lf 8389107765) (lf 14564384981) (lf 132507057856689)))) (node (node (node (node (lf 286739) (lf 3080313) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1105925) (lf 12013838499) (lf 12013838499)) (lf 105015844126878) (lf 9150562459341049888920)) (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 11274616849) (lf 97318121808009) (lf 97318121808009)) (lf 118210990497987) (lf 14967070927)) (node (node (lf 6641530511650192507012) (lf 3506487) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 981871590655615122) (lf 3277151) (lf 981871590655615122) (lf 981871590655615122)) (lf 20804059158) (lf 14430134419) (lf 132507057823917))) (node (node (node (lf 172037) (lf 208915598770268) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 13422862408) (lf 95119098552483) (lf 95119098552483)) (lf 13356277955) (lf 121510733439131)) (node (node (lf 270353) (lf 3375385) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 15435874321) (lf 102816082665643) (lf 102816082665643)) (lf 44535120453641) (lf 17248788697)) (node (node (lf 118208171548823) (lf 3391811) (lf 118208171548823) (lf 118208171548823)) (node (lf 797232803100295312) (lf 138552693194836) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376005711) (lf 128108608430249)) (node (node (lf 14832345243) (lf 3539303) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 121510330785989) (lf 16175194319))) (node (node (node (lf 1122313) (lf 25636487262) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 16912523388) (lf 2751782947) (lf 2751782947)) (lf 55531042054213) (lf 68725718605853)) (node (node (lf 82814444134824463330082835) (lf 3195173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 126454038577176) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 6913024035)) (node (node (lf 101715094462613) (lf 3539273) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170915) (lf 131956831289446) (lf 12148170915) (lf 12148170915)) (lf 16040714439) (lf 9150666052578913616040)) (node (node (lf 10805829787) (lf 3506545) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 1540278906820018198) (lf 1657386792661942320))) (node (node (node (lf 630813) (lf 3293443) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 14362001415) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8412670170696942895236) (lf 16980353237)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 129757943210180)) (node (node (lf 50031738707987) (lf 3424599) (lf 50031738707987) (lf 50031738707987)) (lf 101716973740197) (lf 1728595) (lf 68726792429645)) (node (node (lf 10805829789) (lf 3219847) (lf 10805829789) (lf 10805829789)) (lf 68723570810909) (lf 14564384969) (lf 141303419314353)))) (node (node (node (node (lf 1204357) (lf 141303956185305) (lf 1204357) (lf 1204357)) (node (lf 801734203301724323) (lf 1187845) (lf 801734203301724323) (lf 801734203301724323)) (lf 21475328032) (lf 52233044189211)) (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 101716705222793) (lf 12482723857) (lf 101716705222793) (lf 101716705222793)) (lf 127008023060679) (lf 122610245099727)) (node (node (lf 1237015) (lf 3440955) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 119860189937736) (lf 3288719401) (lf 3288719401)) (lf 14832738507) (lf 127558852591782)) (node (node (lf 1946378261) (lf 3309923) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 1744981) (lf 139104127590573))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 14362386518) (lf 125905692565667) (lf 125905692565667)) (lf 14161600707) (lf 122610245001371)) (node (node (lf 1319057) (lf 3490073) (lf 1319057) (lf 1319057)) (node (lf 12550774955) (lf 16643981329) (lf 12550774955) (lf 12550774955)) (lf 12101424440460528091144) (lf 17248755873)) (node (node (lf 963857191877664902) (lf 3195205) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1080961228892078224) (lf 131955757547606) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7449731147) (lf 136904835899593)) (node (node (lf 12684861589) (lf 3309933) (lf 12684861589) (lf 12684861589)) (lf 103916399648939) (lf 121510330671253) (lf 16040911055))) (node (node (node (lf 79791760605864921497911300) (lf 17249050873) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912548903) (lf 10200743943) (lf 6912548903) (lf 6912548903)) (lf 97926681115943859833552900) (lf 12839492372788972978204)) (node (node (lf 14161191059) (lf 3211559) (lf 14161191059) (lf 14161191059)) (node (lf 7315365933) (lf 98967321215016) (lf 7315365933) (lf 7315365933)) (lf 128107668971721) (lf 59930162520101)) (node (node (lf 101715631349909) (lf 3342667) (lf 101715631349909) (lf 101715631349909)) (node (lf 837768498751226002) (lf 138554572243056) (lf 837768498751226002) (lf 837768498751226002)) (lf 62127843434569) (lf 16040681643)) (node (node (lf 10671579287) (lf 3473779) (lf 10671579287) (lf 10671579287)) (lf 8389107771) (lf 122609976631495) (lf 132507192107217))) (node (node (node (lf 1417361) (lf 3482023) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 15301640199) (lf 26940786663433) (lf 26940786663433)) (lf 47833655337027) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 3244337) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 125356405981236) (lf 3154468903) (lf 3154468903)) (lf 13893198019) (lf 1062977070777794724)) (node (node (lf 10404369013426366930962) (lf 3359067) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916265447573) (lf 5704933395) (lf 13429788191944442740780)) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 119311441666201) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335431) (lf 140754200363224) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 10201636888) (lf 55528894275619) (lf 55528894275619)) (lf 1597507) (lf 12765570287955625001034)) (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 14227767313) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023109831) (lf 17248805085)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672361) (lf 136352864600136) (lf 62125695672361) (lf 62125695672361)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 4093911069) (lf 3457381) (lf 4093911069) (lf 4093911069)) (lf 136351858458776) (lf 51132995510293) (lf 62129856897103))) (node (node (node (lf 73735) (lf 140754468831452) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 15301910628) (lf 125906229469349) (lf 125906229469349)) (lf 42336097181763) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 3244315) (lf 1543675923) (lf 1543675923)) (node (lf 12550758563) (lf 92369177608216) (lf 12550758563) (lf 12550758563)) (lf 114912455614661) (lf 1153043565163249824)) (node (node (lf 13745439023113) (lf 3211591) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (lf 14027448523) (lf 136905372803241)) (node (node (lf 1302559) (lf 3285391) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 972894631594852500) (lf 62129856946257))) (node (node (node (lf 7379454313395251101828) (lf 3162371) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6912598055) (lf 12080021511) (lf 6912598055) (lf 6912598055)) (lf 125907840311491) (lf 16980353243)) (node (node (lf 12013756563) (lf 3408169) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 117659019165736) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769480) (lf 1603340847750594596)) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 14027448521) (lf 15839346858)) (node (node (lf 14966579351) (lf 3375481) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 999917878962176150) (lf 132507192074417))) (node (node (node (lf 1679493) (lf 3178761) (lf 1679493) (lf 1679493)) (node (lf 1333088032240467976) (lf 16107044871) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 56630687899719) (lf 6376087639)) (node (node (lf 117108257235091) (lf 3424565) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 61029808136231)) (node (node (lf 102814874558611) (lf 3178845) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 6107586627) (lf 16175177901)) (node (node (lf 6644080675) (lf 3359103) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 14564368537) (lf 811091))))) (node (node (node (node (node (lf 286725) (lf 1720498) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 3506559) (lf 6644129827) (lf 6644129827)) (lf 1135011022027194524) (lf 14564270233)) (node (node (lf 253969) (lf 3244301) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 16912539772) (lf 101716705222823) (lf 101716705222823)) (lf 98531217821735768226848774) (lf 6376054815)) (node (node (lf 117108525703317) (lf 3408183) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 131407277777095)) (node (node (lf 120409073901723) (lf 3162463) (lf 120409073901723) (lf 120409073901723)) (lf 20804157478) (lf 14295916691) (lf 16980484269))) (node (node (node (lf 873787397950718084) (lf 1153058409375531192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 12482723845) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5570617411) (lf 122610379350219)) (node (node (lf 927837191354318982) (lf 3211543) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 14630920282) (lf 32438747504683) (lf 32438747504683)) (lf 1646665) (lf 17248805073)) (node (node (lf 84023517438318590189256710) (lf 3522881) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 126458065109076) (lf 132503030849709) (lf 132503030849709)) (lf 1695823) (lf 132506789404841)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (lf 1414163272303001642) (lf 1531274456545656852) (lf 7449927727))) (node (node (node (lf 1237127) (lf 25636487262) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 16643981317) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021443) (lf 68725718605909)) (node (node (lf 3422740499) (lf 3277089) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 117657945423896) (lf 4094009387) (lf 4094009387)) (lf 128107132035271) (lf 6778806339)) (node (node (lf 1261025489527685128) (lf 3424585) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3959840803) (lf 131956697071716) (lf 3959840803) (lf 3959840803)) (lf 14966972619) (lf 8855486620552901755048)) (node (node (lf 6375596059) (lf 3441009) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 52232641372183) (lf 1657386792662171696))) (node (node (node (lf 368645) (lf 3252619) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 13422878792) (lf 127005338427555) (lf 127005338427555)) (lf 125908377247941) (lf 139103053766861)) (node (node (lf 46730922074131) (lf 3162411) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 136350717116456) (lf 15906218149) (lf 15906218149)) (lf 1486237360290627659) (lf 130307766132901)) (node (node (lf 50029859676187) (lf 3539285) (lf 50029859676187) (lf 50029859676187)) (lf 11363464594523139899412) (lf 16174948557) (lf 62129722662957)) (node (node (lf 2214830105) (lf 3506553) (lf 2214830105) (lf 2214830105)) (lf 8389107757) (lf 119311441764553) (lf 141303419347153)))) (node (node (node (node (lf 548883) (lf 3080313) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1089543) (lf 11476983971) (lf 11476983971)) (lf 12819218590) (lf 1794139)) (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 11275477032) (lf 128104984289445) (lf 128104984289445)) (lf 127007083520195) (lf 14967070879)) (node (node (lf 7822122132367603810436) (lf 3522871) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 130857454854342)) (node (node (lf 981886983952621714) (lf 3318163) (lf 981886983952621714) (lf 981886983952621714)) (lf 170427658059798) (lf 14698569923) (lf 139104396091597))) (node (node (node (lf 303109) (lf 208915598770236) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 14227767301) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 121510733373595)) (node (node (lf 401425) (lf 3408153) (lf 401425) (lf 401425)) (node (lf 11745468587) (lf 15436226662) (lf 11745468587) (lf 11745468587)) (lf 44535120437257) (lf 14832836769)) (node (node (lf 118208171532435) (lf 3457347) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855234388183685070992) (lf 119861129461846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449747535) (lf 136905372803301)) (node (node (lf 10805813397) (lf 3178861) (lf 10805813397) (lf 10805813397)) (lf 1414162721943142426) (lf 121510330785941) (lf 16175194287))) (node (node (node (lf 40134926082057) (lf 25636487262) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 1187847) (lf 56627600613411) (lf 56627600613411)) (lf 55531042086981) (lf 68725718556749)) (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 131951596797976) (lf 7315267629) (lf 7315267629)) (lf 128107668906181) (lf 13060754226330580041762)) (node (node (lf 101715631349911) (lf 3162443) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170899) (lf 136354877866086) (lf 12148170899) (lf 12148170899)) (lf 16040845519) (lf 16040960203)) (node (node (lf 10805829783) (lf 3359091) (lf 10805829783) (lf 10805829783)) (lf 4094124085) (lf 1540282755446259734) (lf 1657386792527724592))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 1035923583015338118) (lf 14362402902) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8412670172895966150788) (lf 14832803997)) (node (node (lf 46732801155093) (lf 3522863) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 116560312827956) (lf 3288719403) (lf 3288719403)) (lf 13758980291) (lf 129757943210148)) (node (node (lf 10404224882845128286226) (lf 3473751) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995749) (lf 5839167571) (lf 68726792429613)) (node (node (lf 10805829785) (lf 3375485) (lf 10805829785) (lf 10805829785)) (lf 95509714816837451367415836) (lf 16711885015) (lf 132506789224625)))) (node (node (node (node (lf 1335429) (lf 141303956185273) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 175925887369248) (lf 51133398278171)) (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 12483436602) (lf 128105521225897) (lf 128105521225897)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 1677910035) (lf 3522875) (lf 1677910035) (lf 1677910035)) (node (lf 62125695688745) (lf 125357748158536) (lf 62125695688745) (lf 62125695688745)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 4093878299) (lf 3375461) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 51132995625029) (lf 9298240007367613317292))) (node (node (node (lf 1351813) (lf 141304224653533) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 14630469637) (lf 125906229436579) (lf 125906229436579)) (lf 14161633475) (lf 120410684874907)) (node (node (lf 1450129) (lf 3522841) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 16644186232) (lf 102816082649251) (lf 102816082649251)) (lf 1477220814650114056) (lf 17248690337)) (node (node (lf 963857191810515078) (lf 3227973) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466419) (lf 136353804124246) (lf 1466419) (lf 1466419)) (lf 6375989319) (lf 136904835899561)) (node (node (lf 14832345237) (lf 3342701) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 990910679573217476) (lf 16040911023))) (node (node (node (lf 110512261243017) (lf 17249050865) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436131) (lf 10201653272) (lf 3154436131) (lf 3154436131)) (lf 117111478853827) (lf 12839492372788570325020)) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 102265856147496) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 55531981545509)) (node (node (lf 101715631349897) (lf 3178833) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (lf 62127843418185) (lf 15973843146)) (node (node (lf 12819095707) (lf 3506547) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 118211661586583) (lf 132507192107185))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 15301927012) (lf 26940786647049) (lf 26940786647049)) (lf 56629748359235) (lf 139103053717661)) (node (node (lf 83418980840616371454885892) (lf 3309873) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 126455917625396) (lf 7449468971) (lf 7449468971)) (lf 14698537163) (lf 1892455)) (node (node (lf 87421711769747) (lf 3391835) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 6107619411) (lf 16175177957)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 136903762043033) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597575) (lf 140754200363192) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 11274616837) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 12765570287955625000986)) (node (node (lf 1695879) (lf 3195157) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 14228267092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7896134315035445444742) (lf 14967087265)) (node (node (lf 5838675991) (lf 3375425) (lf 5838675991) (lf 5838675991)) (node (lf 7583703085) (lf 138551887888456) (lf 7583703085) (lf 7583703085)) (lf 14832738501) (lf 128108608659657)) (node (node (lf 6241394717) (lf 3506533) (lf 6241394717) (lf 6241394717)) (lf 136351858360472) (lf 1531274456545771588) (lf 62129856897071))) (node (node (node (lf 188423) (lf 140754468831420) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 15435874309) (lf 125906229502117) (lf 125906229502117)) (lf 46734143692867) (lf 990912328639266970)) (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 98966247473176) (lf 837765199746654370) (lf 837765199746654370)) (lf 119310502125765) (lf 1153043565163184288)) (node (node (lf 18143619768329) (lf 3227975) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187603) (lf 131956025983066) (lf 3557187603) (lf 3557187603)) (lf 14027448519) (lf 132506789159081)) (node (node (lf 2214846491) (lf 3309935) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 990909030104334484) (lf 62129856946225))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 12080701492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125908377182403) (lf 14832853149)) (node (node (lf 14161240211) (lf 3424553) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 119858042454056) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443753096) (lf 1603336999258325028)) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 132505178595529) (lf 15973564586)) (node (node (lf 14966841503) (lf 3408249) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 972895731106496662) (lf 141303419363537))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 1333091880732508168) (lf 16107233392) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 56630687883331) (lf 52232909938719)) (node (node (lf 99516339626131) (lf 3473717) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 5436448843) (lf 1612349146651181126)) (node (node (lf 120407060603027) (lf 3195229) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 6107586579) (lf 16980484325)) (node (node (lf 2886000675) (lf 3383707) (lf 2886000675) (lf 2886000675)) (lf 851282596235411612) (lf 136903762026697) (lf 811059))))) (node (node (node (node (node (lf 548869) (lf 2039929) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (lf 12819316910) (lf 16711884953)) (node (node (lf 385041) (lf 3260685) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 10200743953) (lf 128105521160359) (lf 128105521160359)) (lf 98531217821735768159698950) (lf 12913148743045081579550)) (node (node (lf 117110136316053) (lf 3424567) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 131407277777063)) (node (node (lf 120409073868947) (lf 3211615) (lf 120409073868947) (lf 120409073868947)) (lf 20804157462) (lf 14698602707) (lf 139104396091621))) (node (node (node (lf 1089541) (lf 2072701) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 12483338298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644392003) (lf 122610379350171)) (node (node (lf 1187857) (lf 3227927) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 15301640209) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120453701) (lf 17248805025)) (node (node (lf 87421443301523) (lf 3547567) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849705) (lf 131955623329876) (lf 132503030849705) (lf 132503030849705)) (lf 5436465227) (lf 136904835915977)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (lf 1414163272303001626) (lf 119311307530437) (lf 13503521126143398363182))) (node (node (node (lf 1368199) (lf 3129454) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 16644087928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734412161093) (lf 51133398294557)) (node (node (lf 3422773267) (lf 3326241) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 119856968712216) (lf 7315234859) (lf 7315234859)) (lf 119310502125705) (lf 6778806307)) (node (node (lf 1261025489527668744) (lf 3457353) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (lf 16040714443) (lf 9150634525732254580904)) (node (node (lf 6375596055) (lf 3457393) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 1540282755446358086) (lf 13577312605488510795824))) (node (node (node (lf 630789) (lf 3260675) (lf 630789) (lf 630789)) (node (lf 783718705347707014) (lf 14227767303) (lf 783718705347707014) (lf 783718705347707014)) (lf 7822338331541218279556) (lf 139103053766813)) (node (node (lf 46732801122323) (lf 3195179) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 138549740404776) (lf 15906349229) (lf 15906349229)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 50031738724379) (lf 3359063) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674136010772) (lf 16174948553) (lf 68727060930637)) (node (node (lf 10625473221738958618640) (lf 3539321) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8389107741) (lf 136903762043093) (lf 141303419347121)))) (node (node (node (node (lf 548899) (lf 3080313) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1106053) (lf 12013854883) (lf 12013854883)) (lf 4094042145) (lf 52233044189267)) (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 12080021521) (lf 128105521160357) (lf 128105521160357)) (lf 118211393167559) (lf 14967038159)) (node (node (lf 7822230220957683957892) (lf 3359035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 116561655005256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 130857454854310)) (node (node (lf 1286173) (lf 3342687) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 14698569875) (lf 139104396091565))) (node (node (node (lf 565253) (lf 208915598639164) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 14228168788) (lf 125905424130211) (lf 125905424130211)) (lf 14161584323) (lf 122610245066955)) (node (node (lf 663569) (lf 3424537) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 16107044881) (lf 102815948431523) (lf 102815948431523)) (lf 1477224663142154308) (lf 17248788689)) (node (node (lf 711652314142883974) (lf 3490115) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1080961229026328720) (lf 125358687682646) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5302214727) (lf 132506789388489)) (node (node (lf 12684894365) (lf 3195245) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 121510599237829) (lf 132507192058063))) (node (node (node (lf 79790579942186610048679940) (lf 25636487262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154452519) (lf 1105937) (lf 3154452519) (lf 3154452519)) (lf 97926090784102505085681668) (lf 68725718556701)) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 136349643374616) (lf 4094009381) (lf 4094009381)) (lf 119310502109321) (lf 1876069)) (node (node (lf 119309428007063) (lf 3195211) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824099) (lf 138553901154406) (lf 12550824099) (lf 12550824099)) (lf 8781650092566125297862) (lf 16040960171)) (node (node (lf 12819112095) (lf 3391859) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 12617996332616565440534) (lf 132507192107241))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 14630469639) (lf 1384489) (lf 1384489)) (lf 8412670172896167501956) (lf 16980353229)) (node (node (lf 46732801187861) (lf 3178801) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 14698520779) (lf 127558718357668)) (node (node (lf 10404368998033204142098) (lf 3490135) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996995733) (lf 6107603027) (lf 13429734148748914294828)) (node (node (lf 10805813401) (lf 3391869) (lf 10805813401) (lf 10805813401)) (lf 103916399665325) (lf 14564384921) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597573) (lf 141303956054201) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 1187973) (lf 29139809902627) (lf 29139809902627)) (lf 21475229728) (lf 51133398212635)) (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 13422362641) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 1004422578034032798)) (node (node (lf 47830433718291) (lf 3195197) (lf 47830433718291) (lf 47830433718291)) (node (lf 7583703087) (lf 126457259802696) (lf 7583703087) (lf 7583703087)) (lf 14027432133) (lf 130857387475110)) (node (node (lf 6241361947) (lf 3391845) (lf 6241361947) (lf 6241361947)) (lf 101716906541208) (lf 51132995624981) (lf 1957999))) (node (node (node (lf 1613957) (lf 141304224653501) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 14630821978) (lf 99517413531813) (lf 99517413531813)) (lf 945866985711370435) (lf 999920078253867210)) (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 11745452195) (lf 16912449553) (lf 11745452195) (lf 11745452195)) (lf 1477224663142154248) (lf 1153043565163249872)) (node (node (lf 1253401) (lf 3342661) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 138552827412566) (lf 434227) (lf 434227)) (lf 7449731143) (lf 128108474212521)) (node (node (lf 14832607389) (lf 3162479) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 8117540287063797563540) (lf 1080995317645164718))) (node (node (node (lf 6198790635083801870468) (lf 17249018097) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003266595) (lf 11274616839) (lf 56628003266595) (lf 56628003266595)) (lf 125907571876035) (lf 14832853205)) (node (node (lf 12013723795) (lf 3309863) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 109962437656616) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 12396576851988690042896) (lf 15973843114)) (node (node (lf 14966579355) (lf 3539315) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 122609976533143) (lf 141303419363561))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 10920688686960707141640) (lf 15435874311) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 47834058006599) (lf 9298154428528259072156)) (node (node (lf 86321931657363) (lf 3375413) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (lf 14698504387) (lf 61029808365607)) (node (node (lf 102815008792731) (lf 3440987) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 5839151171) (lf 16980517101)) (node (node (lf 2885984291) (lf 3506557) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 14564368585) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335443) (lf 140754200232120) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 11275378728) (lf 55528357437477) (lf 55528357437477)) (lf 5033730115) (lf 12765561280206010400794)) (node (node (lf 1433759) (lf 3227925) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 14362001425) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486430125394151096454) (lf 14967054545)) (node (node (lf 47830836371475) (lf 3408193) (lf 47830836371475) (lf 47830836371475)) (node (lf 7583703081) (lf 117661971955796) (lf 7583703081) (lf 7583703081)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 4093878293) (lf 3539301) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 1531274456545771540) (lf 7584211023))) (node (node (node (lf 319495) (lf 140754468700348) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 15436128358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530236715075) (lf 999919527894007962)) (node (node (lf 3422724115) (lf 3522847) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 102264782405656) (lf 1417261) (lf 1417261)) (lf 128106595147973) (lf 1153043564894748832)) (node (node (lf 18143619751945) (lf 3342663) (lf 18143619751945) (lf 18143619751945)) (node (lf 483379) (lf 136354072559706) (lf 483379) (lf 483379)) (lf 14966989007) (lf 136904835670185)) (node (node (lf 2214846487) (lf 3342703) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 990910679573102740) (lf 62129856716849))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 12482723847) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 121510733455565)) (node (node (lf 7748434236364146507923) (lf 3457321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 125355600674856) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387141674136125476) (lf 16174948559) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 3424633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074925) (lf 999917878962077846) (lf 141303419347177))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 1333091880732491784) (lf 16643981319) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 56630687948871) (lf 6376087631)) (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (lf 6241755211) (lf 1612349146651181094)) (node (node (lf 120409073885339) (lf 3244381) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 14430150867) (lf 15906676941)) (node (node (lf 3422871587) (lf 3408255) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913260) (lf 119311307448473) (lf 679987))))) (node (node (node (node (node (lf 286727) (lf 3080313) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 57349) (lf 11476967587) (lf 11476967587)) (lf 12819316894) (lf 136903761928345)) (node (node (lf 647185) (lf 3293453) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 10201735192) (lf 101716705222821) (lf 101716705222821)) (lf 113812943986883) (lf 14967070935)) (node (node (lf 117110136348821) (lf 3473719) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 128108608413863)) (node (node (lf 837756402579759250) (lf 3244383) (lf 837756402579759250) (lf 837756402579759250)) (lf 170427658059798) (lf 14430134467) (lf 132507057823949))) (node (node (node (lf 73733) (lf 68726792364093) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 13422362629) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 97322144410151951708749891) (lf 121510733439179)) (node (node (lf 139273) (lf 3277079) (lf 139273) (lf 139273)) (node (lf 1342097980676988962) (lf 15302008932) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 40136939708425) (lf 14832836817)) (node (node (lf 118207768879251) (lf 3359043) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 136353669906516) (lf 132503030833321) (lf 132503030833321)) (lf 5436465223) (lf 136904835915945)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (lf 1414163272302936090) (lf 119311307530389) (lf 16175194343))) (node (node (node (lf 1630343) (lf 3129438) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 68725718605901)) (node (node (lf 5570256915) (lf 3178789) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 125354526933016) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 6913024067)) (node (node (lf 88520954929301) (lf 3490121) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 138553766936676) (lf 12550840499) (lf 12550840499)) (lf 14966972615) (lf 9150666052579047833768)) (node (node (lf 10551960966121102983190) (lf 3482023) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 855786745484361882) (lf 1540282755446358038) (lf 13577312605488510795824))) (node (node (node (lf 368669) (lf 3285391) (lf 368669) (lf 368669)) (node (lf 1035920284480454790) (lf 14228185172) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8412634141899923931268) (lf 14832804045)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 102266661453876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13893214411) (lf 130307497435301)) (node (node (lf 50031738740763) (lf 3408215) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447603) (lf 8855378520966094717072) (lf 68727060930605)) (node (node (lf 88521357631641) (lf 3187075) (lf 88521357631641) (lf 88521357631641)) (lf 68723570810925) (lf 119311441764505) (lf 141303419314385)))) (node (node (node (node (lf 9518817198302440767492) (lf 3080313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013887651) (lf 139269) (lf 12013887651) (lf 12013887651)) (lf 21475328048) (lf 52233044189259)) (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 12080783412) (lf 128104447385737) (lf 128104447385737)) (lf 127007486189767) (lf 14967038111)) (node (node (lf 7822230220957885309060) (lf 3391803) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 117661166649416) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 2214830107) (lf 3514795) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 8043744303020015894674) (lf 139104127590605))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 14362001413) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 122610245066907)) (node (node (lf 1187977) (lf 3473689) (lf 1187977) (lf 1187977)) (node (lf 11611234467) (lf 16107315312) (lf 11611234467) (lf 11611234467)) (lf 12101424440460528091144) (lf 17248788641)) (node (node (lf 963853893275631750) (lf 3178821) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1080961229026295952) (lf 126458199326806) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6375989323) (lf 132506789388457)) (node (node (lf 14832378013) (lf 3244397) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 119311307415701) (lf 132507192058031))) (node (node (node (lf 79791760533807327459983364) (lf 141304224751857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 1187975) (lf 56628003282983) (lf 56628003282983)) (lf 97926681079912863791333380) (lf 12839352759550854397980)) (node (node (lf 12013707411) (lf 3162407) (lf 12013707411) (lf 12013707411)) (node (lf 7315234853) (lf 138548666662936) (lf 7315234853) (lf 7315234853)) (lf 128106595131529) (lf 59930162520133)) (node (node (lf 88520954912905) (lf 3244363) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824083) (lf 136355548954736) (lf 12550824083) (lf 12550824083)) (lf 1712209) (lf 15906463915)) (node (node (lf 14966595743) (lf 3424627) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 119311441748167) (lf 141303419363565))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 14630838362) (lf 26940786663461) (lf 26940786663461)) (lf 1630279) (lf 16980353181)) (node (node (lf 83417800140907063963435012) (lf 3211569) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 119858847760436) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 10404369013426501156891) (lf 3539287) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916265447589) (lf 5704933443) (lf 13429788193594314162220)) (node (node (lf 725166411895472272) (lf 3416479) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399665309) (lf 136903762043081) (lf 9445818464107210014896)))) (node (node (node (node (lf 1204359) (lf 136904835801273) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 10200743941) (lf 55528088969251) (lf 55528088969251)) (lf 175925887369248) (lf 52232909905947)) (node (node (lf 1302663) (lf 3490067) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 13422960712) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023044291) (lf 14967087321)) (node (node (lf 2080579607) (lf 3277117) (lf 2080579607) (lf 2080579607)) (node (lf 3288703017) (lf 131954818023496) (lf 3288703017) (lf 3288703017)) (lf 14832771277) (lf 132506789404901)) (node (node (lf 2214830101) (lf 3424613) (lf 2214830101) (lf 2214830101)) (lf 136351858458792) (lf 46734814781461) (lf 7584211047))) (node (node (node (lf 1105927) (lf 141304224522429) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 15301640197) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 999920078253867162)) (node (node (lf 1204243) (lf 3195163) (lf 1204243) (lf 1204243)) (node (lf 12550791339) (lf 16912621692) (lf 12550791339) (lf 12550791339)) (lf 1477224663142137864) (lf 999920078052524192)) (node (node (lf 18143619768341) (lf 3162439) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 136905372803273)) (node (node (lf 8117414157133615939732) (lf 3211631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 990910679573217428) (lf 1974385))) (node (node (node (lf 7379382255801213173892) (lf 141304157634800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912532515) (lf 11275395112) (lf 6912532515) (lf 6912532515)) (lf 117111747289283) (lf 14832853197)) (node (node (lf 14161207443) (lf 3375401) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 116559507521576) (lf 12684992683) (lf 12684992683)) (lf 8560262138234951729288) (lf 1603340847750594628)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834773) (lf 12396716465226540220432) (lf 130857723052202)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 999917878962176198) (lf 132507192074449))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (node (lf 1333091880732508196) (lf 15436144742) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 56630151028807) (lf 1826911)) (node (node (lf 99516071190675) (lf 3391797) (lf 99516071190675) (lf 99516071190675)) (node (lf 11142328842871013457958) (lf 136351522422836) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 981897982156300482) (lf 56631493189671)) (node (node (lf 120407194837147) (lf 3490139) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 5839151123) (lf 16175177933)) (node (node (lf 3422855203) (lf 3539325) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 16711885013) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 12080021509) (lf 55528894308389) (lf 55528894308389)) (lf 6644342851) (lf 12765570287405265141786)) (node (node (lf 1695903) (lf 3277077) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 14362484822) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466157489772093574) (lf 17248805081)) (node (node (lf 5838659603) (lf 3440961) (lf 5838659603) (lf 5838659603)) (node (lf 91882494582086001678942224) (lf 119860995244116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 6241361941) (lf 3359079) (lf 6241361941) (lf 6241361941)) (lf 33539064487963) (lf 1531270608053633044) (lf 7584210991))) (node (node (node (lf 581639) (lf 139104060407996) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 16107044869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734412128323) (lf 1810525)) (node (node (lf 5570207763) (lf 3178785) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 109961363914776) (lf 3288703019) (lf 3288703019)) (lf 110514274869385) (lf 1153042465383121056)) (node (node (lf 1261025489527685140) (lf 3375433) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 417827) (lf 138553095848026) (lf 417827) (lf 417827)) (lf 16040730831) (lf 9150666052579048063176)) (node (node (lf 6375612447) (lf 3375473) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 1761367) (lf 62129722499121))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 12483354682) (lf 127004935774371) (lf 127004935774371)) (lf 125907840344261) (lf 139103053766869)) (node (node (lf 1220629) (lf 3506473) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 126455112319016) (lf 15906250925) (lf 15906250925)) (lf 50032947060803) (lf 1603340847750348836)) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674136125460) (lf 14027432137) (lf 68727060930661)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 4094074909) (lf 999917328870719638) (lf 132507057856721))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 16644104312) (lf 101716168335525) (lf 101716168335525)) (lf 98530627489893313900199942) (lf 6376087583)) (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 1612345298024710182)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 14698586323) (lf 15906676909)) (node (node (lf 6644097059) (lf 3441023) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913244) (lf 136903762026649) (lf 203416228479026))))))
set_option maxRecDepth 524288 in
private def p2471306 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff4016802b0052009c601827511ae236443b886d13f2256c2cf8a2b191a2f92651c02b004e240443b88d7180609d2650c02d005600a4013827911ae236443b886d1202267c4ad83830ff61ff437f859f08de28ac2f28c9d8afa176a634cca1143e31a451d8727193932860158029066a0d841c18c9f96fa23d264ec5eb186d31a6016802b0bd631a43fd8335143e30dc3998739146e28fc36d8797132a1bf464dc86d134131a601580290706240443b88f506c2287c61b873d0e66289c51b86c118d1325651782a50222325264cc6770bb1305e60b8278987730ec46e4c978d26177a64acc8b0ffa202c649c02d005227644ed887710da27e44ad859f145632462be85e1191f1764646c677108d322e1c18c89985a2402643c57d0bc21762152c11b054932062bf8c80990b2f1c1ae4c8389ea18f2640c6550c6d31fe44687a3011d23fe43a88fe98fb17ac5fe4c7b8b3e31e6639895a98ef21dc63ac9f9108931ce4368c6d93b6202a431cc5910151dc640689db13de23dc1b042a5945e218c50d8247038204441c082a514861dc439e87330e4e289c51b8a3b0d8231b2638c59f18df21cc4b04c6d8bd631a2635c851103931a6016802b004e1b6c4c9899510ee21b44e589410ffe12cc2b48c6788de176a632c59f18c726644e3895e98c3258462ac98f11f9313e4a08c4b93de256a3b8c5eb0ee228ec5fc8a27186e287c016802b0052009c1b088f710da250462a4c37871e207a602c3e117c524365da88fa8ee317ac40f8819071e214442a8a1f148e28fc1f083a18f2e2f8c42242a5943628bc6278247180a28ec12c82a5144e00b4013880d13b2278443b887113f2251425986f910890a965178c051476312c51b806500c2283c0008a07094620344ec89dd10ee21bc48689f913860a9461b808f1116223442d885f12a626ac45b855502d60e8c1e4840d07a2291c1d0806500c61dc43e54c378f4221121d0ca3f10a61e1441d42a5945e018c5078003140e303c15283a1101a2774437891f00c6283c61b885b11da318418f840e98c3301451d880d13b221dc4fc87991089313e1238c4f1476312c51b872f147e317e3cb8c5d901e316e4228c5993b2315e4fd89f898971b046254c05805a009c6028a27101a2784438894518ab12cc629c46f0e2131463af8a36989f00b401480270e3a301451b8a27189620343fc89db13c221b4438895b128a167c2598a2b08de15f42f085da989b2fbc4ec4c4b805a00ac624c6db188f2f244064c4593ba310e4ef89c290cf219c0b64c4188ee1bea61fc6c10db530de0318003186d30f64a28c3b938e278261cc85b186f238c15348d393ae234a61ac3cb074530ce3d3870c90c7046c4314c31874630be43b890c985b21dc615c9d9101930a619b8c23805600a41b04c078922301a60bcc2311b92fee23084da90c7091c0e08251049a305c4318bfb148524ee1b08a1e91cf1c6440c486382220704123824d04a228ec5178c05144e239c507802d004e0014503808f111e218c49d880f090a278c613c4b3184b21cc4a348e791ce2514611c87113c22032608c77b10753016016802b0052304424889db180e21b4515895b132a167c3fc86db180930862fd8818983f11f42e285370df530764b489df13fd306e34786bc983312443884c17945e28ec507802d0056009c0028a0704fa237446f887110e627844a38c11144e239c259808f090a30564478c1393ae24ea608cbf91819303e0478c0b111930364068a429817217c47282a6981315b42cf4c078afa178c2ed4c05946e1c6c3884bc7901a2f1c47b4bfb945e300c51d48e7805a009c5fd48679176219c47382a698070c7451f8c018bd62ffe38f8bfd90aa20625fdc4b30a4e12da5fcc4910e4a1c42152c06300c2000c000816b054a22ec5fbc9b911cd2fd619b83d706b92fce19a825106c22fc637f88f517df27ec4cf4bed8a3602025f5c4490db52fa636086d897cf181440e4bcf8a222f3a5f2c57d0bca17625f1c33513f227fc43b886f11ea246c482835f082204dc1c24be18dda1bac28e878901012f7e37686eb0a3a11925ebc54917ad2f7615c875a97b7097c393871097b31e9c3ad4bd78616028a5eac24704212f4e289863a97a327ec46b4bcf8a2620e25e6c801076618da5e5c2a907852f264ca8bc793de276a5e2c121023e2dc25e1c9071783271c4d24bbf81be16725dec2130ddd2eee06a88029773160c4014bb7830a18da5dac87113312ece08d8384976311242cd4baf84a20e0a5d6c5c70b3a2eae5ce89649753147c3a94ba7877a200a5d2c3b710052e8e43688f706bd2e86436895b0b392e7e072859c973b21dc4ac4b9b8dde1ba4399823c9703003c1108b80973316342c58022972f198c0404b9587ea2de25c9c34d069e008a5c8c7550eb60b942898080971f0c1c1084b8d911a2206036885f11012e2e42d80e5171321640074b8789ea1d625c2c0ed1707003c5c0c06d10b2279c43f4b7f93b22df64fd890096f7222c4f3895296f31e0c3c0808096ef1d7c5bac3e110552dce24885d696e3095c12c8b6f801e023c42e89e911192db6446808e96d720a45b4c86f13e12d9e4e589fb13b12d96215875296c7161c2c4802296c3097c3884b5f81fe16e25aec05305352d6e115837a96b304142dc4b5784721bb25aac031019a06940c380910101) (ReplayFast.packedGroup 6 0x9926c9c6010bd62c3a6c8c51b08d5363e3d787f49b1b02c405a8a9f0bd61af26c5c04b02892e5e3328b969b13180c35e4d5b891e1c2a47bcd5b11ed32762f38c9c9b0f1e9c3854d6d9ada28aa6c2c7f71b070bfc3f64d8184ba0a6a6bfc93b100d25164e389449afb1eb43854d7b8eba1ba2662c02b005220244ed886d11ee33126bcc4290b6535de1a388029aeb091c38a4d738d4a05726b8c4610b7935be17784149adb202c6638c4b13b535ae17080809ad3091c3894d67848e1c326b2c7971a99358e1c8881c9ac30e4440d4d5f9052346e62b89ea99b317cc40f4cc38f2e31da446ca431986000450b888d143e357c5178be7005600a41c98a1b066a0d8447b88fd10da21cc46c896119b220642ff8d1a9abf000450b85f3103a000450b85f3111a287c01580290726286c19a836111ee21b446c881919b300ac0138cd89987290c4468a1f10a221545238cc3147d357643688f717e9356e4f788d89ab327ec4c94d57863a103a6aac02b004e094413c4d53983a17124b4c9df12d134de5d585c498d327ec4b2488d911a000450b894787222f9a446c88d1aa600ac01388551a6e28fc50d831d04fa235c4a38877144e27e43928c691475354e0008a171aa30e44302881e99b3336413c488d945e000450b83910be62074446881e9a872fbc4c94ceb8e3e1cac46dcd51147522360008a170be604445088a090056009c0128d371436223451f831d04fa235c46d887710de27e448f8ceb082a01640ef815c911b00ac013888d0e3e1cac13c8a3b1a8628da69bc7330e4e28dc51d8d2b1a6e31a26a8cd2b146d000608d8000922b27a448a4d4f8eea20e26a6c4790df534ce3ae8d0985421d52681c57f1005324e11c872f19231dcc3754a0f8a523422000c1110002290c08b8a0e9307279c4c14a0f9016276c436895b13b221dc4fc8901145e324c64887fd145630245078a07108a211c1c185370d0a0bd444ac98d10d7023c43588949a030f5c1d24cf7933e27ec49f4001823600024a3c02d004e235c46f887710e627e44a388470b8612ca677c5851a01000651785eb0001309e3fe859e800304440008a2f184e33dc5158cef144e340c0168029004e25644ad887710da25c44558941028a12cc25b81df08de153c2ee85db0d7e19dc34385690c7e34ca67bc57d17ca176c33b846f19ed352e214849c99ef00b40138cf719df2064392873d1476286c1288cee9a932d8c4014cc5866a0d82613ca2f0bd628bc0008111184e28ac4288855148e28fc681895910ee27e44b88a09004a3314423884507a219dc3ca8a230bb215a42c28b6314662f743218d4789ba1872681c02d0052340a613ca2f022215f45f285db0cee11bc6a38a27005a009c61388469a8f19dc2be802d0056124451d884713f221dc4c9885110aa1a645238a3f0b66118451b86c10ebe1b726a2c3f1107d350e68b8d2a9a8306141e34d3f8f0e0202470c87511c134f63b987f09a771e844214d3993be236a69bcc57132534d6692882c9a67186c5194d3193f221dc4c986da9a5f31945f54d2d8eba20aa695c02d005630fa694c4610dd1349e3c387f699fb1e2c67e400182360002692cb6911f1348e5b4895c9a431e5c68fc6c10df5347636086fe9a37331c5154d198d821e5c37e4d17932a236268ac4910e15344e18380a2973b2e744fc4d118e3e2062687c46f0df53436683891c9a1721cc4f1880a9a1314ac4214d0793de23da682c8631085340e2cf8c090ad228cc680c6870bb133fe23784b2932b27bc4ca4cfd8f1a020267dcb7d11ad33e64f188b1931e22c267bc847144e309e6138a02800300045174cef903a206439b872519de28fc51d8cf58f2e2112679c8b7101133c639b881899df00ac01389f913fe21dc43788d7120a09e41c18a1b066a0e3c50f4ced88c21bb2675cc69108e28ec33b8ce989221772673c45d0b65337e48089fb123524ee43789dc916b279c45a48b793ba277c48f488d8e3e1ce451d825114350a9639e8c3680030a94088802d0052009c0a288a9115622c443b886d10e624044fc895b13c6000466f485f83b6102a000c8ad10de247c454887713f207041c0893b148e01845078001140e104420a83d105da05ac45b885f111a023c672c8470a6e2112671c63f19c30f2441e4cdf908e0e0c40586770ffa290c2cf8be5145530361a383c0927722c443989e3181a202c52185eb12753376047816d111a336e4f488b6927722bc43888dd115621b447b802b0052207440c8cd914360e3c49d4cd98056009c128827d14760c7438f8a3e981b21446064cd78ebe2fa266ac80b19a731644234cd18b8a14d44214ccf8f3a210a666c87713f2211a152c11b0549332e1f883c0998700ac01483e106ca23d447b8cc311f1332646e840f10e22482663c02d005232ea662c95912b62574661c87710da21bc4fc891d13e2211420787bb1055330611c87350dd532fe4f08bc10df932f62318080997715ac2cf4cb987a220b265bc87111b932d63ff88f513f6272a659c4570b6532c63c88080995f23d443b89f9108532b633b884299572034654c82d194f276c64ac9ef13d9300e62b88f4854b28bc64a8a43054a04446014ca58bca207a651c5e51039328647b886d11b209e25e8cbd113f130260168029181131a642a88450f2e28fa601cc691436328451d8ca30706)) (q (ReplayFast.packedGroup 6 0x34de74a8ab300e601bc2fb86750c022a5c3028a8715362a8c2b98093012218fc33c8d37151e102c08d8e0912ce25b44f7898f12e6242430d838502c20ccc19e8e209a6f03ac6f78d3712b227ec4b289f90b8a11bc23c8aab1d4b391c3854ea387e23042750c01d0042163a74fcb7d12b13a7619b835e9d371c743744e998ff60e0a74bc385178a0e0a447c88f011d3a565518e938cf23352748c4790b913a3e4ff88469d1b1c5c3744e8b8f2a1fca744cdc307093a1e19a8e8599120e12741c57d16e53a0648e84109cff31cc6d64e7d900213d45c383bd0c7939ee15c83c69cf3037c1af4e77816202bc1c885ff1cc139d62fb88189ce715a44014e6f9a6a0d7272cc75d0dd521de2c0880290df267c43b89eb105114c64378531012a024432a869490df1a6472c8ab70a6219dc31f886f19aa2aca6ddc797108521c6404875f1b7521be2be85e5103221c42ed846f10de2a9c39587190e662abc5558a8b0f2e09444218e370e0121be42389f913fe21dc43789eb134620a43af8aaf0e721c7c5458aab1caf1b046ee48718bca20642be81111cde2a9c4388e571ac62a3c738c84707c2397a438c7371c7e2abc555875f0f2e20a44388bef13d539be39587190e662abc5558a8b0f2e094442189ff10de24144d183870ff61bf2736c9f711fe0d72735c7c11cd327e44fd89be9ccf2abc04a80930eba1d7c55387191ccb1ed43a94e6381260244205884713f221dc4f5882d07920f841e88a8f181a2a4a730c10502bd397e68d882c9cbb36ec4044c7398e627b272dc7971a09396633485309caf02445278073142a04b400f80cb08ce16e2633c11118cd395619a835c9ca70f243ae883a9c97037c7254e5181fe0df2727c39b06f539361cb81050735392e21b85b89ab3087c5f449019ab22402724c5f31ac5391e3ca88429c8b09bc3e14e438e321ed2720c75d0dad305623f8c15011d38fe05a80af1c7b124439285ef09b138be2f7881e973b03ac1b048718e621cf45538a8b0d821a5e12886fc8a6321c454d86770c7e1a5c34c8687154615b47128ab3103a20647178aab0a622a3c71e8aa71c7e2a2c1c9873d150e2a5c07584490b462e744234e3f95562a9c360821f1c7e2abc39b8a9717d6264c43b89cb066a1ffa71fcaab154e1b043cb8335193709443ff86fd1936273271ec73315160cd471dc2511c73211c70ec3831b8727fc436c9df120914c66b1838f150e2a2c2988aa70e621cac54b8aaf00961e5c70e8bd1109914c6128856d0d8238e45578737152e1124025859b12b2256c4fd886d120225c44cf88d90c321bf437f82790a621e8c2398dc29c731e5c42486fd1c6f27fc71ac9df134538be2b688190e4a2a5c38c8e2f154d38ce10f835d121a2faa718c8771c5538be2248847140631bc2cd4e2d98f21672715c97113f238a630c884309ba389e3ca87529c4b19dc66a4e238eea20ea710cccb1525387e4b6898f121138164b389ef13992eb62b5847908922eae2e28bab0b3521c654d8a9f0ad619dc31f80b1015e1a5c5d688711566202c4ec89db10ee21b44b2895b1bde037c0ab8e09150d21c634c8871103921ce1e4882c90e32eb454f8a9b0cee18fc05880af0d3221c45478e05150e055c1c980df15160cd440c8a9b153e34dc553821f06c223f443989611bdd34de2b587310e322a5c55584791a6e37ba702c871151e15ac7024e19843e0d92438c56b07220e3c5438a8b0236171c4b2896b10ee21c446b8959134a206470c8a97009638745d88aa69c3b1c643958aab155e094470dc31d04f5386605a80af0e621c945538aab0d8209442cd86ff086e11bc26a4bad953618fc33b8bad151e044454d8a9f0ad60cd41c289091c2f21cc4b685c6975b02c40578091149e2eb470b8ab302620e440af4e1782222a7c70ac56b1c0d2eb60888a9f01be15ac5d64e1398d22762708ce0313b1383e4b6811b067a21cc48483849c1b31e46f74e0b901a2aca704c11b0b8d381e2e38d0b9a1625b2702c0eb1bde2564701c11b1c0321dc4b285c69bef37dc1af4dff8eea1fca6fec31d0f8537ee3ca87f09bf315ac2cd4df798d223d26fac58d030d37ce1e4883e9be30e3c40d4def8ad616726f6cc470db12d9e3ff8b67101937ae32c883c92472814208887590ea248a6f4c33d07092da65b489969bcf111c36b4de5887a11c42594de38aea216a6f0c8531071377e3ae883e9bbb094437f4ddb8ade15c45c14dd986920d2c0114dd788961b5a6eac90113f622a26e9ca4b1422029407180e91705310e62188ac9ba3172425381409b9f078c073813e90bb27a442e4b8d971a023a6e6c46f0b91372e08d85c89b930cd41c24dc781ce0d7a65dc0eb197537161e584109b87292c50880a507060e240fb8341022e2dba6e0c33707960d726dfc7290e1521fe43f806c9b7b19dc35d4dbb96d627726dcc56b1b6f03ac2ce4db588921b5a6d9c33b10b52e2663286d690b7216c5c44db188f217126d7c80701d636bc4f149f593ea36be637859c9b5b0f844164dab81d60d7a6d4c4490dae318c2cd4da7811e1e94449898b1375252e4f3894a87ff10ac287846a87fb0ffc03d83fc9b4b15fc31b4da3905a368663b89ea9a4f158c6934d9f81aa04b26cec5190a2a1ba26cdc7af04c61c326cccbcf09ed35f624c8d7c9b2f146c2324d958042125c38587110f5e) (q (ReplayFast.packedGroup 6 0x2abc4fcc72113f126d64f389b498eb086c1ee833906b9269619b835c90df237432c88dd0caa21ba4cfc31d0f95265e31f8cb892bb0dcc376495b863a1f22437cab71d6e25745558531016a02c431f8a9b0ad621bc35e86050c022a1c54b8479132e2abc4cf87970df61b1c364895b13de259c6e5495b92b627b42cd859d105211143b38dd2933f15ac4d289c7133325ac6e54997955615ac23c8997154e02d4059872b0ee61fda4cbc0b501661b04224859b12b2256c4af89fb13de271c4cf894113321bec2598ee50f2a012c5578a8b0e721fd2437ceb712ba2aac2df80b5015e293c04a863f0d5221545578c75152e399c55386c10ebe21bc414846f13e213544ef8437132e1b5a733c73109b6136422a84a098eb25745558aaf0f2e3adc2b588dd0c7e11e44378aa718ea27ec4ac89eb0b3620a46d68cb9086e1d745478a930dd2399c1a386271005376650a8a4f1bb134f605a80b30f4e34f25ccc5fb1d85257678088dd1d6e02d40578a1500e618fc32c8655156e2a6c2b5895d152e180426c84db091610dc235881f1e0e2e624aeceb70a62237432c8ab70caa2a6c2b58f010b7e024c0388a4f012a18fc2518f030f2a1e9c5578b6b154e2574354881f1b422e6650a8a4f1731257605a80b1142a293c35e8605150e206c77a895d13be27c45ccc8290eba1bac5cc8edc9deb2854527859d0b3603ac21b8ef5151d2dae3af8b6a9e0f348c2cd4f0593be2572781c70b093600842c584f50eb618f45d382ba9e03237475b863f0e321c7c3928aa7155e2a5c69b8ab70ebe195454d856b16d711242cd8b6b12b93bfe4ef89969deb1bb45ccc36904662e6440148ad93be22b275bc8dd0cb23ada76acef514013ade76a8eb7156617ac54f4ed58a622a7c75b8ab311ba16142ec81110bae2adc05a80b10c7e1af442a8efd151e3bfc4228ed513f93bfe55785850f2e2aac24b8ede9dfb0cd477c8dac90df1d7c4378d209df727c44a1c9df12853ade54f8d371d6d3a0e2f18e829d6f2adc46e8585012601c450a8a4f0c7e202c4ed89dd13de277c4f689ff105221143ae87951d6d3be64f88ef790da0e12485c92512153ade40187530eaa13d41078eb69deb2f0437d4ef3812201bc778c0d9030d3bbe3bd8e7c9ddb007c24b812d0bbd3bae2c288029dd30cd40758ee787c20d7a772c6c10ebe36d2771c7950ea93b8622485a29dbf28545278dd910053b766d68a8e9d77277c759c9ff108934de32c88dd8a6202d4058806f00e618fc5518d3711ba19d435e88531d7620cc5578ab31d662a7c62e809500e61e5c7138aab09ee10cc76248dd8cd2237276dc4790b8a1bec76bcbc112d530b6616899e9da70d444014e319c6e210a715c4f70ea52e4e0ab8a8693f302d4059875d120b1e9c3f848dd8a6202d469b80b10d7a2a8c55b88dd0c7e241454f89f9156620244ed89ef13da20a43ae8e2a93f315cc55b8aa700e201cc42a8aaf0f261d7c33c88291c6227aa482c57d0a6202d469b80b100e61af455b88dd154e2854527863f120a2acc42a8be5155e175c3af846f105227c44f589ed13be27ec4f789a313f224746908aab1c7e125c5c98467152616e41e880cb108a103c0118795063a2a2c3938d8d84be1c325c9c57d142a293c24b8b92920b2adc31f880913b627bc4f68dad19723b4c54748dd9a6e237403780730cea2adc6c685310c7e241476b4ed993de27b46d64ed78c7e3b5a654c3c919513b5e5598ab71cfe3b5c5474b939726200a76bcab7156615f440489db1dab27bc4f68cb91da735dc5494ed190da0e22482c57d016a02c435e8855120a2f92765c795108924165578ecb152624146d68ecf9aee2a3a482c111120a2aba766c7190e193b2e0888cb9120b27c44f589df13f624144fc88450f2a1e5c55587190e1a3b2612383889d8f31cc65c4ec38e622fea731ceab1555363654f8aa30cf215cc46e8ab70c7e211c4fe89ef12e6186c0b08e6291bb34dc29880b5016223746c68aae9d67202c715c6790ae638c44ec4b639a16171246eceb315663b0c41988dd1a6e2a8c298863f0cd22a6c2b688071d2a27744ec843713be27ec4ff8e2b0cf22a7c4228a15149e0254039879715561d543778753040e13dc5b18ec5892e175a761cd370a623b0605a80b10d792fee05a80af17f53afe23785c49d6723747594ebd94021f244e2c9c713893aee42886bc9d67024c0388a15012a01cc3bd87550ea613dc010842b08660aec6bb8b9a91bb34dc04980951d66237455987b50e323ae642888189d6f2e4c15d48dd8ef63acc5578795154618fc75b8aab0cd22a6c2b688dd086e3a5246ec6e90dde1c6c38e8213152e2a2c18e880713b627844f789c712b6271446e859b0f9212ac13e4eb79d66024c04a86f30f693ad61a588029d6734dc29880b501623632758c72d1a51363642986bc9a9315f42eb4d37954614c403780730d5234dc54f8d8d0bc22acc33a86a90c7e178454d85e9152e17b4543856d1d5e35245534c5584721c74376496192c231541af4d498ada1dec4058daf13b62a3c4f78d4912b610dc2cd4d49942a293c41d86ef06d608cc6a44eaf88923a5663c859a9a6f2a8c31f85731d2a2acc2fb86050c022a6c5438a971a6e2a9c224859b12cb25644fd89650cf23822756c4791a3d3aae3cb84791d53354c4214ea782363824710ce1f0709) (ReplayFast.packedGroup 6 0x28744c8498f944a263a4c5ca351315028e50a80a292f728544bd4977942625da020c02f008100de50580369233009448c49df80663da24ebc2f91f650166017805880ab00bc02a4057805e015a027c0a7009d0136053804c80a3029c028404f8072013a026c0390099014601c805081472834051401b8036028a00cc0190145005e00b80a2804729ec01149d594d6008a4e9ca67004527465418022939f29fc01149cd94c6008a4e5ca5b0045271e5298022937329dc01149ad94e6008a4c8ca570045263e52f8022931729bc011497b949e008a4bbca4d0045026604c8022812f025c0114047808e008a022c045004501060208022806f00dc01149199412008a04dc09b0045010e021802280db246403648c592322312047c98b011d003e4c5800e910b26e44424869937221a2432c9b910c921864eb88609197275c46548a593ae229244ec9d7113921f64eb887c92e727a44d6497193d225ea4a6c9e9129923964f488e4919327a4464489b93d2226a471c9e711c5233e4f388ce9143279c45048eb93be23aa4b6c9ef1399224e4f78892925b27bc4b9490f93de243a45ec9fb117922264fd8888924b27ec4b842f7924a0bda0e3c925038d244e4928912916724944594891931e2242064c98f019124ae4c789769253263c4b64427938e109a3ffc9d50ffd249e4e987fe91d7273c3ff48bd93961ffa44bc9d10ffd1b2e4c886ca884f24ac21348939252109a448c92d084d2226493842685ef23ac17b41c7917a071a064c8970191023e449808e910b2244047406d911201b2441c88300d921a6442806c801f21a4007486590ca003a430c861001d350e3608d429b2b006c6ca4bc580762f125b8c03d16e13bb600d8eec90b300ac42c4c4d8d823132410c39310413ca638d8f289ec70e4c7b14ccb868e332a091c03b02450c7e055831e83cb02a40f240f1805203c2079c02901e5089e0158226844700ac11142258056089212dc03d04b511fe01f847e890b00fc2424483807e120a240c03f0901113e016844e889b00b42264555815a1552027c027009d0136013804c8aaf02b42ab4051804e0142077c02901dd3ee63988e2e9ed30b547b44fb381663eca69ec7171a79352e0238d4a9b2f00d46cb4d91806a36426cfc0431b3d128602384a08937011c24d449f808e127a24ec047093911a601a846880b3010402c4567816a159a084c0310211042e018810a821b00c4086432b81660caa194c0b306510cbe059832e866302cc19841ef816207ba02ac04100a9015e020805697af011c5eb412d808604b2098c043026104be021812e84d301141344265808a0992099c0430265119601a8464821f00c4087432d81660cb2122c0330489099e022826684d70114135446b806a11aa233c03508cd11b601a846c848700cc121423f806608fa120c033048108f6019823c87ff00d41ff4fb78e66207a6e6c389070a091c3fe8dcd0e25216636086c70d92003c112885913ce231a7dac7fb067e088c36c4fb385a60cb27d8c77d0dd53ebe03f84029f5b13cc31a4fab89321c527d4ce6910893e9e3f7853f0fed3e9627987b10ea53e8e02984d89f4313cc2a64f9f8b0a175a7cec4290e213e467c8880a9f3719dc35b4f9980a6057a629c24718a53e5e1ae88f993be23e27cac679163d3e4e3be87530a1e1ba27c8c9ed13b53e3e0ea83c09f1b15cc58e4f8b8eee1de40404f8996f220ea7c3c2b1077d3e160cf882c9117222c0474f4388f23d0a228c4b5096e106c2284f8387d220b27c0c2f507053dfe07383e906bd3df60cf835e910f01b44c588869ef719e42b985c49ef31fe436b4f7790020f027bac7ef0a321fd270fc33502360e1c70f85ca9ee717ac40e4f718d822c826dfc4911b7d217642e800e9267275c4994f6f85da0e0a7b6c2b7077d3dae3fe8e08926327a449848218e7a181c4104f69840e090a7b3c20d04160efa7b2ce690f853d8e029860702b93d8608d8ac09ebf014c26d4f5d8f2e2c8a4f6c9ef13da20aa7adc7950e153d6612b86c90df93d5e2af86b696f72dec0474f5585720efa7a9c4890bb53d4622a86e89e9f12242eb4f439e861bea7a6c73310353d2e3af882a9e931d7c79e4f4789e210d27a2c573163d3d0e3fc85c89e831ddc3a949dd93ba277c79fc9ff10853cf63e1882b1e7732544e04f3988be1ba279bc3c7077e069c5c84f358eba1f2a799c75d0ea934fe3c48d3e926f279c49b4f318db21b7c361844c9347277c4d186fc9e5f0cf41d24f2d8afe197c41e8da51e5718d417281a7179e0202794c48f0e2138867108dca880f075c0ed8be4880b101c04e84049e4f11e44038e130b953c9634188469e4739ac4224f218ff63b544224f1f8e023aee75d89a29e3b19cc33880809e3719b433780809e33149c2e24f1780fa01fc1fd4c4d9012313437f4f1586f60ddc0d8810a97bf2f7c789c0350dd936a63608da89e230cf41c14f0f8e7237c24e6c9cd0ffd3c3611686ea989f313c2594d13808a344a785c031006a16e2784c56d176133c62f78cf09e0f161431b4f038afa17942db4f01843e3b746ac4ef5834e18ea68bcd1704f1222e4f3888a9dbb24341ae4d438df6350c36b4e058ffe38142e24ec3806200d42dd4e67955634dc55b886f15662a9c75b88dd0c7e195454d856b100e3a544ed844913de2a5c4f688290ebe)))) (q (q (ReplayFast.packedGroup 6 0x3a160888e84a2630f246ef44fd8c3613f430f512f809612ca896c1d50c7544ae44288c2a25306940668108a24f06942dd5125921e2472891cd0721494486128880916fe3c427bec3371ef9447e38d8d1499bb0cdc1af83a5074603940e18cdca23b1dec41f4f7d87aa3df288dc50b1101446623784b4a22f0f2c1d24dc7866e0f546e34007800e0a9a88ac3d910560b141d150138f3e404a889ca0f0a6a12d2888c76b13dd443e07e81b6a21b0e8c1d3834502d9322e1288c8aa217111425b5109867a4292883ca8f002e006c00c89ca94f729ec4015105992a32e2881c57d0b71440668d8846a1ff2c8c3cb8b24a1fb0704060816ca1f7082440150f9866e0f5c6d6882b0a1630c43278195033e0e9487bc35f21eb23e4488464f8c9e21a44bf50f3833e43c65e3835ea1df00644c850ed8032273a618c337186143ae0fa82c1054d43a605c85770b8d439e06f8f02a1cb00a401380010281438e23086f0a0db41b45b650e188c216ca86fc9a507a6437610a8b82a1b7116c2d950d9866e0f4c1af88690176435e45d816ca1ab341c869ce790b6d43465e383d2a19f03941b150c9866e0f5c8668ce513fe27f447c8c95121e41d41e98dad074a192c86488b510fd433619b83d7110a222c45d90cd1b5a20ac325864d10fe30c61e982c5186223d2866c33713e227ac47c8c2f21920e92865c2a11dc5432619b907506be03940b64b9f8ae22e7a863cd19218b2f0444b50c38d8238ca668c68119a1430629a85c4a17f1a046a98d3aa163222c8588b6ca17b112c5c650bb95ea1e5c57950b982223a2285bc0e9028942d641e883b0f222e5a859c7211a2942c643f843f10b942be36286c310b942b61e5833711ea23f46838c2f18ae31bc48e83a5074621144238411081e070c1798537031e0c5c4458b6d10d622fc43f8cdb131a07940b6868501d615dc6f785070b3d42ae2b7857110b942a680b849717bd429e10582baa14b240c4fe8385108e32660888c98a1471dec37550898c0e4222850c5f10922176a84fc0a7015609f284ec3a502c218da84dc4490b361fe45f5509985de0bd413b509782c20e9221fc56f087e166a84ac93b122122961c28f81114a048a849c4370ddd4246072859ea11f41ec54f508d88921b7a845c5ef200542263988818a10f1bbc51c50858ef628e2841c77b107142063039002a0ff34341af507d855e1d5283dc56b0b8d41e608d8ab8a0ef15ac4755075866e0f54839c0ed06bd41c600d8017008941be025827aa06f1bb43748205206d41b666d88e5054e0ea405d816ca0d723945b650698ee6418a833c77f0ddd419602584b6a0c71c5c3755061843e417e5e389a4a0bb265482dc21f0dbd41665a88797169933761798cdc9e5720f441c8f2b0c6d3bd632f88390ef63bd2796d05507493bd632f883d10720b942bf8ec31e5a3bd40d88081179e18ec0668fce9deb0b942bf865f1d8616dc2dd85fb0a3a119c040842b1de9415e3208ff0a0ab244c50250538ef61bba1e9c33707a541461b085978ff2165c36d504f928a22ba64fcc9f14bd41362b7857110b5412e33b811117c941262bd8860a08f1dbc03689b2a08b179440c5043955229d45c65041843e392e4ca8d070db6392c1b0503f8af225b281ec24f04962dba81dc5e70b6540e637686e9206f0b8c11e50358f0a1fb2819cae31aae2d3a817d02f0b6d0f4e1e9903184360d726ccc77b1b323c7441c4d998f2220ec17082d70dde1d543ac845b0a8a3662817c5b301be1b841af83c9108140b621b82130dd940ae1329029804208145ef5027983a210a812c8751409408e38c8731162940863958818a03f227445c501d92da406e4fe8842a033152424d50178e321c2a80ac58108b610d2809c3130f9140465e38a5ea01f03c4432889ea01b1c7c40d500b867a3fda804c1691705401e285887ea00b17ec801c72510312a8e551801b002e00644c55001863a28327ffc8f514bd3ff619b896c9ff7202c59e4ff988861202452c8a5111d3fde4b689fc9feb0cdc3ff8ff391fe297a7f8c44b0b35253e2708861129d3fbe360896c94bf0f2c52f4fed85561d5a7f5c3d1081d3fa615c8f369fcf07540c44fe5809609f27f1cd3f01023f8623186ee9fbf0c1418482109fbb098c38a4fdb85723e2c3aa4fd99f161d4a7ebc0a10a861d6c52482ba9fab1c843854fd3808e010c2ed4fd1813e151c09685da9f9f07540c34f1380663c4a7e6c7d50fba1d4a7e5c1d902653f261a488029f8f0de41bf8349047d016605780589f8b046c5624fc38042083c27b875a9f8316e40d985b297730d2c5dc4fbf85a61d527dec42b08ae2a0a539c01d069629ca7ddcdad10523ed63af8af09f670f5c3af8a771ed334944154eed806600c41bf4e2b808e011438a4a838ea629243c94a7f8dde28d61038a3494f71d54375820f146929de10f8bf494e703fc537c37b06f20b8411f4a6b8afe13d4276862308ce16ca533c5fb14c71c9440f4a5f866e296e10f835c94af15fc22d8a5389ea10d2527c5fb149b1cc440f4a498ea60b643ad4a3585aa08f2506c33d04a20e0c504ccdf081d27ee5b284631c5527be10e8be893d30cd47da49e78b0e3bb2011ca410045275651889d493a728b44e949d1949227424e7ca45139d273651489cc939728844e549c79432271a4dcca3d137126b651c89ac9323) (ReplayFast.packedGroup 6 0xcdc6d691930c22191c32483a51102244c5b68a05238d40ce86890cb156229f452183d7066e2cf481989f113d623e4866835f164e037c8ec5033a1a2432c5588a7d148643e4866891b20653cb61eb83372192436479691c6a19b0f5c19b8c2f18ae0e948e38ce5038643328a0c75f0f81432e1eb83371012276c4ec8c95121e315c415875d1df70e8c86588448873223c5588a7d14860f5c2fa85f916322b34070914110c21d942a9843910563bec83250d187ae2d3c51f8aad20c2202c86889db192a341c6d6882b1efa142c8a8c88722a141b631f8daca05f244c4fb4147873a46948178ae515c221448368677028e17ac3008ad90cf2479c56d51a78b3e302e6378926828f19dc4288a5515120cdc1ce91e107962b6c33e867f0cf22b640a38ad70ada469c47a8d07185e315c45e891d0746471c101840f16da0c6c60551a787962954544833706be41d407580e5234e21b44528385108a048c50288a710ea22148e9c315081d469e48f89ff0822471c8b5506d866e0f2c42389ff11f241b430285f7157236ac56b506d87960cdc42389fd121e0e94502887513fe21b447c835f082241b406f8191017606ec56c91bd15ae03ac0f288bf1142048c1c2506d95c20f2c19b884713fa243c1d283a3140a21d44ff88f914aa0d7c4d28411081e037c0c880bb03ea0b040ef81bb062a41ac56b856b01d623ac0f28859117e233c12d8e38a0d7214433485bd0d7e1ae429e8515103213242b3502fa34a0cdc8e9902f15022ad45a883cb234d40be33b8337073a2144817906b0c0a17dc2f5860123ce41b458e8ac3079644fc6868daaa3cf196441c883d1e2e0b941fd81a7035a479631c86bb0a72159a835d02f10a219dc1ce91e120d6468668390ad923a44fa0a3c8510cd246f45f290ad028e1ae2856c8510cd246f45f286b9019606ac084506ba0da214419b90ad0cfa19fc83591e523420f2c52f913f06be36ac5388aa5123e246c072886d18ae229442251e5866e0f2c52f835f165a037c8de506b8cfe19f41e98851066e239c1e5913f134a247448d8215121e315c1d191c7108a1e5c1538a75155241aa8f1cc77123542b68cf913f11ce246c6618b38a0db0cdc34186810cf229b455083cb227e247c48e891b11f2243c62b89a506be0f4c1d291c7042a0644836502f866e29e451f8aad079640bc30285f70bd62b2c5928b311b5619e4856502f87962ab453c88510cee0cdc1ce91e1167619f433f8679166240bc47a8d07185e315c48e83a3074a2114207861705e60c5c45e8b6d0406302a817c85110320f2c5568a3f14f20cdc52f89a506be2d0c10a88e7205e2d24592856d01ca283412883111e222db4481885d0d8e25b28f0c6590d7220e441e81ad05ca0fea8efcf030b72199c8eec4bd23b710a423351d98afe19542db51d7a09e419244ac8950d0947562178541093540be334857d205d465e71a8969232d474e1e5884713fe281447c886d10ea2694207826f1e2146d6630859ea34b0cdc8d28ae5151229545718ae10796218c42391c7108a33943ca91b515ba1dec3aa909585420e8c84a8808a36b0f2c19b880913b6341c4878dc107460e9410c822123694746347868d20e1473e06f859ea34b0cdc8d251a7a34e44fa8e6cbb5112d472e10f8278a39302b405587c8a38f1e7c4224cb18f1e32c28e2d09f043e2a928e1c1ab0d7d470623785531d83111425645318a623b028dfc031006a28b433485bc8a6302c405a85310d7d46f633491bb8afa16da8dcc03f007617228dbc55500da255a8d9c61f0c3205a40b2864117052e2e5c5887ea353112c3b0905aa34b46b48d291b314fa2ac48d44989910a2db44c486850ada220422286410b3546d60e18c0ea36720248d189e4a34b0cdc5a78a79155a0f2c40489db13b2341c8d251ada35a46c689f91afa04a211a8d6ccd5169d46ae2768566a35340cc1e591a7923e247448d88f9234b243c62b83d3134a45861d291610745468e43a913ea343297c590519f94be2cda8cec0eb0b3d466e2fa86550afe43825b9c5e916e540ce1e59032a33320245a9519788f2465637d87f90b89464e1ec91918ece20aa722cd190ebe39145f4518f9192012c7f281130966089c21e885ca31b0bbc17a827aa31726f43d2518984a23c428c3c6c904961bf28c2c5b3230710ac798c50f08cd24c64988881043a3cc28c0d1290b7545fe38d8d28a2fb0a9c1d14ced8e6233b28bdc87d110545e68a784aca127084c84951778ada166a8bac0df21e1455e2389156a2e715f42f185b2a2e302e4091516f8bce16da8b6c57f0cbe16da8b5d12b03c945a645d88e9170e1d64276915d04260d8c072859502da23ac044916784060a9a87bc3370c7e184478183a501be43da8b2c8f906bd433e10f90cf215d458e3038a4ca2c33394422821503860bcc607515f8a1e18ea8aec6eb0dde1cc42324d259a4a36b28adcd2506bd3b563d084771daa34ea8acc4610b71455e2ba85c4a29b1d9c3af914d1101455664a90a4a2a70c643b387c2a2a326c43b6514f98d224fa8a6ca370e3228ea8a5c719103d45262b585c4a28b012c8a251478e4a3452531c60714c5451683284b5087612128a1c5ef16e545066e383d3110144fe1e58d56a27b1b04475513b9e0644a46d2512da25a18d289cc7730dd144de3779135946a1d62899ca350dd5)) (q (ReplayFast.packedGroup 6 0x87c18e9209123e103a93dc01100262144863883d06ce0d4400a927b179a262a93dc0130022005442890c7107a0d9c4e58333079220047618a2d146249d451c927b1322087c1ae927da4f223d293dc56b0666005400980110726271c33c8ea6a18f21445188015002600443348a2d24ea28e493d89cd0c02206480187370e7a26e401189910ad61b041998251218d49ee31f8a310cd228b42b58011002a004c32c898b24ea28e4224859b12b249e662b92778cf2211a93ac01500f200cc366908522b949ce51c877b22b949c6392849aa4df1bfc08c903ca4db1d7c011526b86ba3186630859aa4d3005400980110e3e1ce439b89b91322430c514526780ee01d41a3839108023bb2932c44b08862e0a931c31d1321498600a8013002232e44c783471b5a272a92fc75d0ebe421a92ec8bd13d5496e2a1863aa4b328841a3898ea4af20042f28f0aa4ab285400a80130022046c1c289091252382483d857313a63bd44c551bb8bc246ea929c77f0efa0202928c10506f1493e1e4837ca49b172476b86fea497094408d84791b9649264b7924792160e22922c73709b5490e23c804b1b96453c25a5241886214ec250523f88f611f45b7523d87ee0fe40404bed907620e41fb83f917d935ae41d88390dd606d46b5523b92b248e65be8384a46b0fcc1fa9234a46f242c3ff52359e3a020428e8838a4673bd432f883d10720fcc1fa851d010148c62b580eb245f25842cf522d8aca1362915c429094148a62b286bea44f1e543f75225870a2e8e5d18902a4470f0416b83c6a4430cd490fc3e11e0148761e89000a437046c77c52198f823114404521783921ada90ac2390dd5484e1f0821f2411484619a8ef916e948363af831d13fa280464a89c5241a1f2a498c55512622552907c3e503c6105a906c75f10560f8c1f283d11052482c281808b0a4a149c29585290c9e21fc6fe8573116a270c4e08969125a187c0b580c10b99482e415882907ca0f8c28191b6a4133bfc47c92078db248163fd835c94d715fc8ec8655225218dc535863aa0d719a441c883d05ca41ac040851924071ad435f81cf03dd41ae0d681b120d54806224856d239b473436b51ff84721dfc3be837706f606c404051fd8d8a0ce44754b8184322e028fdc3e70ed620aa8fcc6c5067225b2722c797108a1e5c360875f13fe27f45008eff1c6a32544e28be90dae34ac68c8e45105220ac8e482cd03e6141c0d08887119a2dd411151f78bc216ca8facb7d117a0e141c186c7022647ce08b8b70a3e30f5c32191ef86be31842ce51ed83a204b28f5c57508e217228f4c0e106760d7a073c3e111f23bfc1b2835d01ce03843fd83390db21b6c3b4876b087a2e0a65ec5b70b7206d465e51e788ba45ca8f0c6690d6946b600c801b008545a633e8d3aa2c300c401a85bca267176c2a38d4aa1f31cb464850f788c63a3286cc0ad014e12dc54a50cf8cf22cb2864c56d0c353aa606581089cb3214c41e4a7b8cd2195459f4147828e001c53d8ae098db43ac1d14a7b94aa2a241eb833714f631b45718e59108e471c4228ce50f2a1e5c56f8ea907ae20ac3ae875f15ba1d5438c91329cb3164450d8a8907ae0cdc4ff89fd11f232544878dad1056464c1d183a50c86192c326875d0ebe0a8456d8869110e45a456e4c6d94f633546398a5514362a241eb83371b5a464c325864d110235fc48889ff074a471c67281c316d9303e07590f094f7295450d8a8907ae0cdc56b8c6d15c6303c72c89fd238e211467287950f2e2b7c53d8ea993e227ac47c8c2f07460e940e1808f11d243ac5fa4a7b94aa286c54483d7105643243ae875f15b62b742bf871914f5303e50d8a8907ae0cdc607884698db295450d8a891d52211c72c8c6c9d530f5c19b8c0f93fe27f447c8c95121e36b4415919307460e943b2875f032a221c32788cd0c2623ac101822506b929de3ce84751d5110e60fc8224800f051c21c8c0f000e29da866d0cf16d939661eb8337192a243c6d6882b232643241d287651863065432740079cb2436461890f7000e246c89f40079b5a19348c9864b110e23a41eb8643066e30bc62b90cd0746471c0034c31a1ee396461850f7866e46846114e599f660f5c55290f715521c6489f891f123a23e464a8bf51056084c72c50f78f2e3ea48e44c31986243668d189f698630f5c6d690f90cf2432453290f714d129de6078aad147e29e486c83d7066e45841eb83371b5a20ac325864d1862221c44089b10eda29dc47a8c2f18ae0e8c1d2884519ca46960e182f316d9437e07290dea1b32ab453c83d7066e43648b0c9f113d623e46178c5717ea0f4c8b050d9964a2ab451f83d71b5a43e433c90f7166143460a19033916625ba607d1b1181d3cb63af87ca981f0f5c19b8a3f155a211c4ff89fd192a243c6d6882b222a0e940ca850b110e26c447c8a770ed910e60a391ad21a2303c21c90cb156229f452183d7066e19e48648b3313e217b42f088f9159a36ac5934439a1962ac453e8a4307ae0cdc79689f113d623e46178c57219a2fd41af83a5238e33945938215038610e45b64f2da1962ac453e8a4307ae0cdc6d690f90c9a192c86688f51b563cb456686830bda2cca607d0d121962ac453e8a4307ae0cdc819867d0cfe43244f889eb11f230bc62b8bf507a60e8c8e38215181d432633f867d07ae) (q (ReplayFast.packedGroup 6 0x28f44738725147228a40258449141a274441e863f0cb2262c2b6859b12b2257c5be8945070a319c25952739336288400a801300220e3c4c8831d1e260e444e3833304a20e0c4838cb7178209ec02589cd0e62346451c4fd19d86200400a8cf10e3e3f42506c3d1063a28347f58a3d123a239c64a8f4b14713c4e4cd8a21068e289476183331002005400980111e26206451c885110aa274401183d10ebe49a64f690a494b71b0c362885a93370044009801514b62744428899aa43f0a6c14f82fb0659266e761899b236b17ac40c499b8022004c00a8a5b13a23b0c92b80790066266c9394ce388922fac1b087f92369266e90f8a291d86495c51684490022004c00a8a5b13a20ccc934872713721b0494489c701d6266c36b875d107220ec31f83c912c2168a4cdc3331336267463788ff06be338c2d1528b8c7e20f2944c5f324d70e4c40e5269a43e28a47619257145a11240088013002a296c4e883331322087c934899b133a31bc47f835d079220f431f865922ee262a934c21f08920ccc82d8beb0eba1fe441c883b0c7e0f24935521f8022004c00a8a5b13a20ccc398873d0e4a1cdc51c89911372008c10f921f133a35643ae883b07920d7447d8251196e495618e8276a43f238418e8bf184a209da52dc333002a004c0088a5b17e22734398873d0e4a1cdc51c89911372008c3af921e97e3296c9448a3917e20054009801110aa008c722875f16ea28f44f88727242626425f8cbf1103a0f847619257145a4a2451c844914b60ccc00a8013002249a4011875f24aa1c9c4c8821f1dbb3b7482d5255802a004c00880231d86495c5169289147211242518a5b13721d0c77283931336271c63780eb24a94a2652d8ec324ae00540098079002200cc8ae87190e661cac3ae89b92512008a7e8cfd10bb2175c6cf809f09393f46400801500223f44347849d1b3e176a944c015002600444c883e124c30c74819c7971e793c061f0883097e317ac7614a5b9e2628e47619257145a0ccc01a802f002a004c0088a5b0bde135c40f846f092226e43608f0101d628641c98991043e0f841288bf106b93c063608015002600447808991043e2fca780cec324ae28b41998801002a004c008839307c20d7c47c89f124c218fc321898b0d0e18dc8f68cee94b73c4c51c8ec324ae28b4514844914b623ec47e8bb518de3c048198a1d24aa49ee2f5881ea4ab3b0c92b8a2d1002005400980110726168c31f864313161a1c31b85eb23da1762819cf1314723b0c92b8a2d1452112410f86db1f971fe42cf4f019452296c47c89f111f62ed47898a391d86495c51684490666284c50580150026009400880eb01ca03b450c85f3103e0e4c4c883e124c2416c719864b0ed63b9e36186c51705296e7898a391d86495c5168333002a004c0088ee701d628642f9881f072626441f08a5a9dcf0ccc7734ec386660054009801114623b0c4e8927b145a49544e58f01138e40cc51c8fcb1482215494488190c0228a422483e124614a2607580150026004438f87370e7226e45148991043e4a241b050338026004400a9255139649ec5168f01138e03ac518856b006a00cc37687310e321ccc51489b91322012c23c811b1b9640cc0a0528988f2012c075856b11f623d447e894518d231bc45884b51b6216746c5854f0cee18fc0ef92878d76204435b4fcb8026004400a9255139649ec5168f01138e03ac76189d106661d7c7e58f699ed20d7a93ac9f110553f2e008801500263b0c4e8925507c2272a780c0130022005492a89cb24f628b476189d1066600c401780790c0a0f849448819250e008c93a81df02ae3f2c09986bd013e159c84487251e014a1e3959269147149d694380130022005492a89cb1d8627441f08393132249ec199807900660c7420b891f123a23e464a835d043e49d2944c0130022005492a89cb1d86274494383e10726264442a881300463c4c51c875f24fd4a1e3029285802200c4017815f24cf056c0f58132a4ab3b0c92a9267143149565188347144a49ec51680110026005476189d1066601dc03a811b24aa2154200802307a23bb41c2838f10da264448f8d56a4f720042fb8f0aa4ab0ccc518811b24f60e1448489291206312c4858015002600441c789911d8627442b587ff0b9211bc942881924aa28e439887191452492c4dc5255802a004c00892550d8227343928a3ca50b00540098011132228c440b86011452492c51e92838e164a0638887b304c949ee0088013002a3b0c4e88a31066601e40198eed103620741e485f70c0228b4514927b12b227ac92a9275947234b48ae52558ad6284c505801500260094008844924aa28f4393871f1322008c3af91cd0d861b1493a86df043a167c6fc80e901c6192c5c1527b82360ccc91c5275823648e44c952558d8211e4863c9271252372a780ca391c8a26e2761ca31002a004c0088851218e3c0440e8605138e20f41e4833310020054009801102363b0c5108347144a49541c286790cee240c4c5890f0c6e05847974ec3879220047618a2d06660054009801106a637dc1a88677179a19e44c54f0190a2431c41e83c910721d744008ec3145a28c41998015002600441b389cb24f619dc93a8a391bee286430283931322087c780835d147a23ec8018bb51452112482d4df78ad603ac6fb8e08a4ff) (ReplayFast.packedGroup 6 0x111c28184aca58b202c70985c8a58715fc2dd491790d2245a95dcc4b0ada167c369896ca37f004400a801313a617e48df52b98cf224244948e08a55b1794785c57d1e154aa600a80130022274c2fb91bea53b192c414527385e2222a92fc90b070d47c62b691f0a4b31bec38086c7178947c607591f0997f094465f880886570bfc19551f5802a004c008863f0cb2262c843c56d0b39323e3ce868110950d9e19980150026004494e89d916fa0e14088927313ca21d44ed8c4b06ce28b464792b9210e10440f192bf14324aa44ea5087802a004c00892589c4710540cc840e991f0ccc00a80130022388c011929d13c227144ec8b7d23ea4aec9398385255a0d9c51689db132a497c5098a0b006a00cc84387c125862db49599087191e282c0128dd7a15e375a843c015002600447118023006a00cc3ae8761210d4ae61998015002600447118023253a27844e289d916fa47d495d9273070a4ab495c8a131416009443f888b2586316c94e52c3802a004c0088e230f3a008a95dc3151f021f228fac015002600441b38a2d25724a744ec8b7d06660e0c4f2887513c227144ed8c4b24be388c0118a13141600d4012803323ea0c5495b825325761054207875d0a0a28a41e481990dde20fc43f8a390c7e41345d851f5a4e60ccc00a801300224a744ec8b7d070a4ab41b38a2d257204444f2887513c622c44ed8c4b1c46008c4008a13141600948fa89d50bb24aa42f489c71452154c2a88b6d1102078c0748411028a068425585a2a3eb49cc199929d13b22df41c292ad06ce28b495c89e510ea31a44ed8c4b24be284c505802523ea4afc960887f111614a478c52c18a02140c6fc52bfa57a10440cd81971bdd4af60d0819d1bdd4aa640092a8a55b04444008015002600440908117255949661e783df24b14aee1238077005e00cc174824d04b20cb450e8a3d0e520a62898d131081d4ae600a801300224a744f288751c46008c18d92b9081d49ce33b9272a57300540098011079a0f7492c52b7862a3e043e1525f8022005400989d1256e263c1a389cb253a276c64a925f16e929de3408a76a56f4adc4f8893b25394ade92f92b587a220aa958c3d71f21323e95881131432004400a8013023e27540888801253a276462b85ed191d4ace8298a38a5634a741999239a47227621b3c015002600441b389cf100200d401885bb0c7e19a44e8925f1cb94abe072835ea55b275450c92a98bda176292fc015002600447118023234b00d4019925e9c47005400980111c46469442989d0a54b08841ee835ca34b388c4008035006200540098011234a274c78586a90b754696939929d13ca21d44ec8b7d18ae276c4878d07192a005400980110666284c5058025234a263c1a389cb07c236b45ba838507060d74208819b0c96211467281bd05ea4a661678b8ca34b284c505802507a2211465c911519ca0e941d184110336192c44091a4a5233e04422528f856e1d528fac801006a00c400a8013002215cc2b5898b13a6197c2dd4eed86061d6a711c03500664a3c77680150026004494e89d916fa315c4f0894513b632544ca83331002284c50580350062388c1c2838325320d1c5128847108a33940e28f8116da21ac4de91f513a616ec948863f197227428facb7d1f020e0c3db8015002600448fa92a5132147d65098a0b002a004c01280110e460e344dc89c704ae42ac8fa5299a55a3bb400a801300220d9c4e5839725320a4c39d8723145a28a44dc84490d821b5c3ae87f30a9e12b437c92a89c4700540088013255a3bb494e89d916fa4abc38689b913ca21d462b89db18960ccc0178033070a0e0c1288259143a0a641878415081e0f24958838d1c46272a958c1df256206f40cc8015002600441b38a13141600944e3839902360d1c4ea8a250bc217a442383cd145a28a46728988a563044400a801300222004018802f02ae271c08d8c8f13a94abe199824707054ab694e92ab8f2a316a954c46f16fa315c00a801300220ccc40083851096044433b85c30bbe275294fcc95253e20a2953c6d30b3d4a9612887a4a54716641b052a18f4e42ca94fcc4b12da1b3c2cd529d802a004c00883672527202c4e74eed802a004c0088eed13964a4c94c89d2a53709345b65299802a004c0088367139e00d401888010b7618fc40589db192a36b494889d0a527005400980111dda272c94983c91c470f8471189d0a52f087c6f6529583b607541e152938026004400a8eed13960054009801106ce273c1998c0f14320054009801106ce273c1998031005e202c4ec89e516fa21d41c284110222077c0aa4eed80ee01d41a38eed144a0f242009273252228b400a801300220d9c4e783331426282c012880b13b627644f28c4b121e315c5be88751e5e0e8c4228ce51e220e14208840f03860bcc0fd80c1031e0afc5b688812162336c32090fca523200401a80310cd216ea947ca39251b1dcc3775273802a004c00883671d8733544e7499b99e610421b3c99b14420d9c77683471d8601dc03a84010bd631aa92bd04d118e088a1b3cec30bd60d9a7e8c70b1e271c443d78264941b1b041288f111206241c4ca8cb7128a2f0436b827b096e1bf43ae830f0a9e3a2a1b3cf131026266c5108347144a00540098011071e26441c889c706ce3b0c92b8a2d066620047e8802324e6))))) (q (q (q (ReplayFast.packedGroup 6 0x273c74a8c5f0892290451c872f206926ee00880150026258450c825313aa17b419a835300f2028417484f71376273c1cb826d101245365098a0b13b627644b68c5716fa2114672838325a21bd444790cd83fe34d6469825a937702841a98015002600441c989911376001c4c78a15856e1d6a4ddccf11a2212722c7c9611432004400a801304a627542f6836700ea00c401787951376055c67785dd0b1e077c0f581890a92028c1828845078e281451288751b8926ee19a8111070a21b44ff8eca92e70c2c205458f8bda2854018802f02ae17740f58bd684a7498400a80130022258450c82530b7e18149428393132234d4516856b066a163c4e8928b108a3394792897313760e0a4b9ca1314162db44b983e1004a240c4368c951a0e25b448f8b75105a0d74866912b0f760b3c325876c93770054009801112c228642df9285072626441288a3d048e284c505928b19ca3c9404789bb16da21143ca83e1066a00c401791f502ae077c208891f123a23e464a8dd70f4a2dd4386876522994a2e1f0833513fe2814842c8f910da21d41ae838304de44aa738c6430cf239c22c7c015002216fc69a90850b1e48e2842c25310a20054009801112c228642df8605250a0e4c4c883350cb24b7441c875d210a0e0c1288a3d11ce344451c927f00454216428865910724b744818d0706ba087c8425261802a004c00889611432094c2df8605250a0e4c4c88335062209341c1886d123e44ac4e892611316196496e840ea4c30044009801512c228642df92850726264419a824d226319e471c512b87c2103a885c33521bb04841c25073843643726ebc3df20e5094e4b08a191bae180c5148d35145a00540098011139e15ac19a8a131416202c4ed89d913ca312c5be8c6910ea0e1495f8121221610fc1298411081e07947b7912a84a715ac40589d918d210fc0088013002a276c64a8d0718ae2df462589e510ea4afc19a8385024244c44e88a13141600941e483dd04a62db44408445251637e221fc68108ea1712129c3dd0792004400980151016276c64a8d0713b2315c5be8c4b13ca21d495f8335070a048489889d1023e0e0c4f0894512c2284c50580251ede3e041298415109607942e188bf1182304442d888114724b1c21f510b8022004c00a8d35145a273c40589db192a341c4ec8c5716fa312c4f28875257e0cd41c281212262442c4e85131866a284c505802507c221145ba8dad06ba33947c0864b2531442e1a983351a6a28b400a80130022273c40589d916fa0e14088803112c228640178dd70d6205541cb826d0d5204844f2887518ae27844a289c513b6312c3018a2910a6008c647910b062a44c495b510ba57e284c505802516da222c43c88bf009a079420883dd11024b048854dd79a6a28b400a80130022273c2df896114320cd45098a0b006200bc01292390b1e202c4ed89d913ca26546258c5716fa21d41c292bf0222047c090815703be104420a83c907c20f747b789d10cb237ac429883f00461d74647911d16da28e46eb8880a4730d9c40151f5866a04441c24d3592c2286400a8013002216442fc91bf13a2258450c85bf250a458431f83e1066a00d400a8013002200cc73f8a451a6a0d741c98991043e28e437786ed0e561c643ae802324c226e2638c727103d2586638863f00220054009833512c2273c91c89d11ca6274c8fa8035006217842be85b4a477110c4305239802200540098961139e31c431f833524720f24018883d107e214c3ae80231012276c4f089d91a0e271462b8b7d256e0e14964811b13aa46ec51680eb06c248ec5098a0b2553211c6728894a4774aec8425239866a00c400a80130022303c4e991bb23eb28c4405811b247131c600a8013002225844e78c71145a03ac8fa898b0ada38b28fac0110026005419a8961139e31c45168e5313a2196407581351016303c71689db079215a42b58c4b13aa1a1c31b91ed23ea27342f48ceea3eb3b8488e8a389ca70f846074c71802a004c0088035006231c44c5857f0caa16ea638cc71002a004c00889611d8531c600a8013002219e44ea85e11e15258619a8015002600446388a310236394c42892a901d647d46fb896106be374433b863f11fa27344588601027e077c35c51f598e228c472992a901d6046c19a92dd247647d2729cc711462046c19a8015002600444e883e11ca617dc3008a2d14523746075856b24620d7c47a88fd18d222c46e84e538022004c00a89d118e228c408d8e530c7e3bf2970c7390729258607589611b71394e1f08c711462046c19a8035006216f451680eb244931c62f58f0b145a394c31f80eb066a31c496e912306bd4b7e40e88190e660e5296ec015002600441e483e113a2214441e4c718bd63c2c5168e530c7e03ac09a833506a6005400980110ad216144c5864313a2214440e8819107a0e541e487330e7a0d7c51c8a2911fa11246384e538022004c00a8e5313a24b6e1f0833501d64b66692835e90631d7c4184e538bd604d419a8353002a004c00888512552207440c80eb072a1ccc39e8727147228a44dc84490d82168c4af8963176a23fc36b8e5306bd25962b689651b714b5e0a08dd5070d4b5612884791c3d338e10f8ce2a5a7099438a52d1870a4b3e0e28846a59b141c41452cb817605aa8c8c3e723214b2608b8384a58f) (ReplayFast.packedGroup 6 0xcf44e3813b0709165e00a8013002237344e791a524c2202c4f288750822103c2cb923913a5498600a8013002237344e7880b13b22df44ed8c9500ee2884788898f105a490e8a689d0a473284c0129239110223bc1b38031006601dc510837b006a373403a82ed063e09b42fc839aa47301d40f185f91431165e00a8013002237344e7880b13ca21d48d2841113b22df44ed8c4b132a284c50580250892168c2cd81970ffa15c42b7859711060e0c0f98860a34b01dc5108367006200cc9274035802a004c0088dcd139e00d44e8807714420d9c018803306fa4694514c3c91f211efe05c8b82806b005400980111b9a273c03a807714420d9c01a8031006645341bd837d144a203c1e4833d13b627844ec89e5132a312c4a28b7d10ea0e142078411063a28741c689c7023604dc09d89d50bc217a45168a29247228f462a8a3908923f2c3df84b6a473005400980111b9a317c4e751bf88762e0a7e5c4491f9636d28d9c1111d91458601a803325193dbe32c8d4e9b9b0054008801300ea37347b780150022004c03b8a2106ce00c4019837b0722271c1c7899100ea205c40a8a13141600d4012811b0d021a0c2fb8601145a28a402586ed147211245228389070a09241268341111e21846f2914f23d53dbe00a8011002601dc5108367006200cc1bd8391138e01d442389ff12d217ac2fb8a31145a3b4608d907a9b9b17ac4ea4dbd8ad6492a522c04b1206241c4848c4b128a22c44948df920ca050c83d863f0a9e077c6de441f90da25a46e640758022004c00a80771442107c19e898f229a27441b3803100660dec1be83c900ea008c52291a51055291603b8a2113e227dc49d88751016103c522831d071e287203ac07714420d9c018803306fa0f240088013002a107c19e898f229a274419f83410ff6284c505802500ea20b44f889eb13ee38d449d8c5710ea202c6728845108e10442078a4505de19dc0df81df10aa34447b78b6d0d7a26e442e85650dfe11cc514407580ee28841b3803100660df41e4837b0022004c00a841f067a263c8a689d10c7e45845168643131646cc522838f072221546888991138e26e412880750cee1a1c4238a3113fe046c7684075802a004400989c7067a263c3fe80750d721ad40f7854f0aca060c5148637248616144ea51b38022004c00a80771442107c19e898f229a274431f9161145a192c3268a131416009440589db13b2279464a8c5710ea20ac4228ce5108e104420782ef037e0b2c5c6514d86ce00c4019910387e20df285cc9c72043046c1c44f0b8886166a30ac63f0d69107e03b8a2106ce00c400a8013002200cc20f8903120e21b4485899518962f0448f89e5101629141bd837d071e0e441e48991138e10442078311063a0c5c0f081e314823dbc42a8d111372408451c86c10dfe3c2c30a89d29e17284c50580250dfe1bf429a8b6d1102112c61f86d7042e142c855859a8c2b005400880131a2226e49568a3108f2206439b89cc883f00540098011083e247c49d9293083e247464a8383048e0e14088807714420d9c018801500260044019837b06fa0e3c1c883c91322271c1248251023628f44ea8bf91e1628a45168cef131618544e890358c8620b230ac56d002a004c008807714420d9c018803306f60e3c4c88391138e012c1be83c9123a24b4487891f1a723c145098a0b004a0fc44289035144a239c0118a39063a0e941d1844904fa0b044b6859b0d86184430a91b2a06b213c688441f8706107c7b78a44883f0e141c1811100ee28841b38a13141600c4017801500260094008803306fa0f24208840f03be055c40789c713b6046c09b8c4b121e24b44ea8f0b145a40d44e883f1144a48e42b485850b3a167c4c5896d074a0e8c0ff841f0c22185415f91b2a06b004400a801313aa40c4677898aa06315b4321859c9edf01dc510836700620054009801100660dec1be838f079226442078251063a28f45ff8a409bff11e412887971e3d33861ee903093770f741ae8961858e103a389c2610e251a6e69a888e8b1f0b045c142538bce440a051c5330df501e676c891c80ef0044009801500ee27441f089611432094c4ea85ed066a284c5058031005e01e41c2811102ae077c208891f123623e462b835f108a339496880b9114901e61f08a1314160094481886d192a341c48f89ff16ea36b41ae912b0822211c4228ce5059e142c0cd82ef037e2e3203bc9611432004400a801304a627542f68335006200bc03b867700f21a9442390b902ad01e600880150026094c4ea80770cee258450c85ed066a00c4017884713fe28144368875070a04440ab81df0d363384208407792c2286400880150026094c4ea85ed066a0d4c018802f00ee21444e7880913b227945be8875070a04440ab815b03be0e5c20a826d1ede17642b4914c80ef48e419a807702220e1448589e51206163c4b08a1900220054009825313aa17b403c85690ba625b405186c1147a1c2c38a89bb1012291440e8393228e052c13286bd0142159a4ddc7750e4609941808754814700d401992b280ef163c4b08a19237e004400a801304a627542f68031005e055c0ad8cef0bb217740f5856908de26ec05184990a7612344dc86b50c7e28a44b08a1900ee00540098011206a264419482511e3e1e5c6ff8a40a06b005400980110726)) (q (ReplayFast.packedGroup 6 0x2d560388073107e36945aa83f122514d8632a88dca6bf04142db535d8db61fec1b0535b89b248ac26d53598efa11643a9854908693cc65b28f30a6af28149aac875081d4d4e0d98d9726a3007c0855125867a103c89283a2a69f0ae43ac534786f60ddc0d89346a69b0d1c1bb934b87da0fbc040534986920dec1bb86eb0dda06c428e934785ca02025c7c74b05c62e3c79b5345878a18c43ac53438e4e30da937c829105a1d941ed887ea32b2fbc63491950b8a172c3d087f90aea15dc937519597de31a48ca5341871e0e4402a533f8da21db299ec43b0b320d941af82cf03ee0cec5c1492b9256280a99dc57d0bca16ca99cc51f036a0202824c57920914cde0d18188a66b4ccc3378f1b19fa0fcc41d5333907a20e41fa8cfca6632de41fc883ca65f3bfc47c932da40a1b6a995c5650bea1ad2994c723264f098438653258ed2379a991c1d902594c864228ce500ea0bbc5b6531f805a00ac36f531d944a0cfc430531b8da248126bac84507061e546ba531981fe041c0c4525b8afe496c6d25317950e006400d8017138d4c5619a8382a483136c92084d6a6274c441c1838504a2046c5645311965e462457f530f8996365a986c37b01a23c525f6c31b171900460088beca46700449195235802248d291ec0112479474600891d0a35b00448d64cb1802232c2929c01124a53e260088f88a3ff00448ff4d6b802235aa65ec011197941ae008906a9e57004479550b5802242d2838c01120e13f8e0088fe29b3300446cc4fdb80223f6a7f4c0111fd1026600880989fb300447ec40978022025a021c0110085026e008809a808b00440224fd380223f4a023c011008d38ae0088e2a9e3b004478e4d3f802234fa78dc0111e353cde0088f369f1700447c54f1580223c5267ec01119f92e5e0088b9697c300445f04b9b80222e6a040c01101012e460088b9096f300445bc4b9580222e52985c1b503520f0a984c51d08cd4c1e23385baa60b19e442152ff8022200497f53038a1e13da980c2dd06594bfe2f28fd2a5fb0b5c3ac52fb8cd2378297cc2d505754bd600892f4a5ef06a40c44c85866a3212978d2f1139e3174008877500464bd63ca87971c5626e2979c37906fa0e3c11f52f180221e0c4bd8b7907f2214478d883ca5df15ac75352ed83f6096a975c68310952e0622584431701307e3d3870e9123307c23d84e3112140f636092e713de4bac81e52e58b9214cc2e349ef97d227bc972503da07a2db413b82cb11014bae12790990df94ba6792888aa5cf0874972c21717054b8e10c833906c14b7608d813ea58f1cdc94250038c02400a95dc0eb18c94ace39c8bfc9a4b34945fa52ad8f664a3a94cc24722c14536025914d20c94a4e3e886ba98cb11246328a2ca51b1e546b352858c022062921c3dd04420d928d2c119234948e60b381c6a34b19ec83d5161862e087413b50b9828609c420a50078dae393e27f84e29b9b11e4671c449225d282e0258a0a948319fc4234a3d8d0234ea51cce45004528c63218e94943315cc50c4a2d843e338c3fd8bea944310f436186da943b0c3c2074a198cf2171a509ca0f0aad282e23984b28b2f15ac2e443678c6a01de2a5875280eb06fc42340358876167a019c31d07c23cf2018c40f105600be64a891c804b0aec3ad401583fa07cc1ae401385da103a008c035148200448b08a388023005400980111b9a273c01a8a4100ee28840178033101627644f28b7d10ea4694207830f0b2e273491c8a31004a1cec50e829f048e0e3485c4025802a004c0088dcd139e01d440589e510ea46942088597139a48e451889d916fa393c2078367059631a44ed8c4b132200c41888a2d147a00943018a18804b15ac5098a0b004a046c0f08e090712172429982491116401c85852398bd201d2727c0150026004403a8341070a044c08f8a190be2275251ec015002600446e689cf00ea202c4f2887513b6312c95f85e913a928961a0857112d90d9e00a80110026165c4e68dcd139e01d440589e510ea4694207830f006a29049218247143a26441288a3d0e421e9c7c8870f13a213043ba87f08063373403a807714420d9c01880330bfa393a50ec02f00661cec14c4597802a004c0088dcd139e202c4f28875234a103c4ed8995006a289492182ed143a165c22386df0dae07cc13786c104b60c7c46988f0943b005400980111b9a273c8d28a252486091c40589e510ea103c18789db132a00d4520802f00660b1c18b8be9143a28f439182988b2f005400980111b9a273c40589e510ea46942078a2524860bb420889db132a00d450980250b2e066c44088ef24720c7c516826f2119490e00a8013002237344e7880b13b22df403b8a211e22263c7c89242944b005400980111b9a273c40589e510ea4694208840f13b22df44f0894513b6265403b8a13141600941658a250336142c441887f11964a141c48383037a1fec1a0833f10c210f436d822304e60c4425b84b30a4e222a942ca13144a142c0128015002600446e689cf1016279443a91a5081e0b2c208819b1102255447789e1128a00d41769239063e28b4138844924c312dc8a6c4b30a4e155a512c015002600446e689cf1016279443a91a5081e0b2c20889d916fa27844a2807714420d9c018803324c2165c22385050ed212dc4e88271229a28741bd8a25071a) (q (ReplayFast.packedGroup 6 0xf248e384111bb2103a5aace0310a62abc4288ab3016234dc05a8cd50cee1adc4be8a9f0bda2a1c40589e510ea276462b89db189626542f48a970bc22a6c52580a514222d5498383c9238e3394208840f037e37660f1831b13112d562248a8701221d7441a8db51f961b7c36080df01d6084c5558a8f06fa279c6ec497d816234dc05a8e0310a22acc4298cd50cee1adc0498091012a01cc33c8aa3212625f454d85f91b4a17d42bf863509ea119c2dd8edf225125f6701885115660254049809110a6335433c8aa3212625f4557880713b2315c5aa8844a54f4a9c5ce497d9c06214455980b11a6e02d44298cd50cee1adc55786830d02024404980950cf22a8c8498aa70eba20d49ca8603150e201c4ec8b7d12fa4e666f687fb176525f67018851156602c469b80b510a6335433b86b7155e1a0c34080910126025433c8aa321262a9c3ae8835272a180c543856b100e276c4f2887513b22df4625882504264e642cf859d0896110c3698c4b1496284495f8bb30ca24c744be539981be03ac9cc53958b222acc40389db132a279443a8c4b0b7e2a5c30484491f9604d436f80df04264e549ccca8f06fa20046ec939789ea18d29cac35b2729380e7018ab3016a02c469b8e250d753a9e75088029c0714c42fb8a9b0bd62a7c3028a870c022a5c9cb875d016a02c469b86bb0cee1dec55384490ad6380c36b87fb1d4d380e2b58e0313254e5e69b8838a7271c5438582850e914c1e69b883e96ab34dc41f80b11a6e02d433b86b7100e279443a89db18960f245aa81350bda17e454f939315352d5669b8aa7100e276c4ca8e2709ea279443a89d918ae312c52580a514222a1c9c4840f08220c6c18e932103c623244408b551536112c36b8c270dbe1b141114b55816234dc05a86b700e617d42bf8b55260d424e69b8cd50cee424c54d8da502c2202c4ed89d9121e315c3bd911d079221143ca875505420ed41d38a92a1273354557860b1a6e292c0528093012202543bd911d0792202c4ed89d913ca312c6838c5710ea103c2088315063a06fc54588450a6e1e5c4358aab131a1c7434292152726424c8835395949602942078411257e0c548b553938d021a0c52580a50f3e104495f916aa72322fc0f2538f816a02c49c786b6a12703ac613909306c94e3e34389dd153d4e362248c48984f303c0758c26a7170b2c20753898eba1eec41f93878792103a9c2c7751bc14e0e0f08410a70306141e24f859a0e32541f48f8506c94dfe65c8a92a6df1d7c9b7537d830a2a4a9bdcc9526f3190c4144edb8ad63b6a9bbc02f08214dd64288e45156d4dce0c2863aa6e311249b7c6d726d72ed44f98828a6d316cc54d4d798bd614c25fdc96d12062eca5ddc5731fee49da06bc0d717752e4e2b592c493bb4da45558b931af21c5c557871d151627745fd8a97149602945088121023e203c4ec8c5716fa31a4809936f22ae333c9b58b6ea6df203c4ed8c4b13ba044405780b102362a1c0ab80df1f3618fc9b08def15354dae3cf884aa0270cfc1248382999f315c66742f78f3e0c4c12682f69af34da49b74b9397f62a5c9b48aab13ba202c4ec8c5713b6312c2df809517262a9c7338f9b20262a6c42187950e16126c2c08d78a027044405880af0ad611242cf80df02ae046c5434b939016276462b8b931f36211a752c58121b5380624d870a9727202c4ec8c57108e2e4c55b89dd101627644ed8c950c7e20a43ae88dd18d2170c32a8a9b26d637ce21b86e897271dec5fd936915562774088880b13b2315c4f08cb713b6341c62585bf0126024404a86e90dd610dc1098e01220e2e4c54d845b09363a9406f85b11be60d92752c093012202548b68aa30cf23a925c9c0b1015e15ac2cf80df01d62e4a700c6eb04261ba421b8111152e02c40578073242a08cc5458e01153611942b5859f0852037c0ab8a87009609e412387109c03116c4bd858301fe16dc8b688dc93bb277454d8e0126d2404c405507b82be05740658132a02715ac0498091012a276c4ec8c4b192a31a42e38a191f362a8c31f8e670cb2166c55b8e07886e35ec41449dda6c238049b48aab1f36342c2e5846f10163d6c4ee4e019c02404c54d93610b663e6c2b48e06a0274da4555907b0e2e2abc38e8a8b17f62a5c52580a50126024450880950ad6201c4ed89e113b2312c64a89c518d2171c50c85c925ca1a0c7cd8aa30c7e196474a8ab7088a1294416882905a24af4440901316d9380621b937126e62a6c74a88070c7e27647cd8e00a6e74dc49b08f9b1c0d4dc60498091012a15ac2b98a9b15464dc432a8f9aa6e34da4555880713c622c483d856b1536116c0488093012a15cc55186e10e2e1c745fd8a9713ba1e543aa91d91516037c9b88a87009605029b8c0930122025408280f9220e051c4bd82b9152541ee5fd936900e62a9c7338f9b100e27744ed89d90f2a265463485c720f615a43fc8a9b0b6610dc2338e4116c92fee9b48bfb26df399c9b6ccd51f3702d40588f9a97f74da455580b5015e1c6c5fd84d909b62a6c23784371a164dae2b580b50162171433b86b70c7e3a529b4ccd5100e276462b80910126025433c8aa3016219dc05a86b70caa2a6c2b58659156e18fc34086831496029450888071d2a276c6258c950b3a20a4416819d0a120b449b3c88126cb2db49b1c7a31089) (ReplayFast.packedGroup 6 0x32e486483c9151e2a4c0b08c0ca18302cc0498091012a1a0c33f8a9f1d6e2a8c2f6938ea173230c7cdc1e508292fb618a8bec9ccf1d9c18d87c29c2303bc0f281bf21d1374e63c8df89757186441484dd0eba1d4a09cc7191035036694f844e816704e429880d90ad62a1c05a80b301622eac5578dd30d7619dc73388430f2a1fd47cd8e111c153e6e06c8a871496029450886010e561ce438f8a97154e2a2c5558dcd08f2465449f4e6781b202d405881391ba61aec33b8bab155e14c42b589ff12d224ec2e2846f1c16180454b8db11556398e38f8d869ba721bc5598863027221bc5d58aaf12fa2adc705863f016a02cc4ed8c9510521d7476587f2975725f455b80d9027214c42b58a870b7e164405a80b1014a28446e98ab30c12202c4ed89d91896325462b8c69176e35e470486770d7618fc7318829105a2aac3b283e511022eaa731c6f30c7e399c414859b0e3635ea6e9c0d9027202d4058886f0d7615ac6e94e279c06441a6e9c677150e237642389ff12d2382209cc0d90ad62a1c4be8ab70b22024c048806f012a04e432686430c962a8c6e98ab310aa2abc2058e03151e23741e483d115260d1c1e083bf030a042c1be820712f637ce2c5880291bb046c52580a5142237cc64a882b0eba1d7c3b38aa71102237490a8a8b063a103c48f891b10da25a41d48389176e4a6a46ec8dd0e622a5a6f9c11b1156240c48e896713fa0e2420792e5108a004c18d87971be5380e07583e1066a2e8e5d18bb29ba725f455b81390c96193406c856b150e292c0528a111016276c4ec89e313ca315c5be8c69116221d408d85c925ca374c1f18883070a1fec98e847b1be60e2417a88449be702945258a11070a0cfc44388d511022db41c481e12172096a6e9c97d156e3e4440589e510ea276462b80a51422103c16588811496029499084109af30f8c3b38f9099a303ac1b24bb782321a0c2e349f98a6e43021d4cc6918ae33420e3c58d176d05c6119837c82730ea406c856b150e16fc4be8ab70b2202945088139155e215455989dd1016182471689db13b2279407180e91896325462b859b105a20a465c850905a221a444088bb02e2071c5d589f915552eae52580a5147a4d920e3c1190d0601d40e34139827235e454b8bab100e2acc3988725154e4dd45554bab81b215ac05a80af10162acc43786011f36136c26c843708de2eaa6bcc1390122024c04a83a9154603642b58a8712fa2adc2c884a310122dac5598aa710de23747038d79105227c47828d390b3636e421b8a8f1c061bb26bcc0730eba1ba4232858b09ea18d47138cac91bb21bc40887191f36398a09cc0d90ad62a1c4be8ab7014a28444ed89e113b2312c64a8cb718d216742cd8db9105a20a407484370a122a3c168875d0ebe01b455389350dde084c11c8a8b063a3f9413e844f0272106c2e443a98162182c46e80b501b216fc04a80910d2a1adc33c897d156e15ac1d48aa719aa2acc3008855152e2dac55743a992fa0364058860b11ba02d42df809501221a5435b86790ad616441d48ab30c12215c405872d13b6312c2cd87731be50ea606c856b12fa2adc408909281b32a1c4be8ab7016a02c40498091012a2a7c75b80d9156617ac6bc86b710aa19dc3438aaf1546190c2b683a9154e15b432190930e621c643998a9715562a2c3cb884313fe28047828e35138a40c42cd918722a6111421d8dd2a127211c703c9ff13fa3c1464a8e070b3535ee21b8d7a984f348c81843a992fa2adc6bc8855155e4dd45558e3f16d62a5a06cca8701b22a9c7128eb7153e25f455b80b50162024c04880950d6e17a454b8449101e276c4f089d9132a312c64a894518ae424c3b4876b184e4cf49c683a915464df63219176875325f455b8a9f01623adc05a86b70bd22a5c2248c4b0ed21dac99e875f121e292c0528a110b0a18dc31a816109ea4dfc770859f0c9a209c3fe856f0ae2220c43081f103ea25ec1d4937ca6ff32544be8ab7014a2844074806d110e255c4668a1320ca088c0f881f712f625b40c2859526fd4cf63fc86c30d8a374c2cf5093889236d47e5882b10521b7c36186c50c960b346e940d99d6e2a7c05a80b101b217a476fce250d6d036654b8a870122024c04a80d9153e38948498aa30b0a3adc4be8ab7184e3b7c5474c279016276c6838c951896292c0528a1107c2309c6d68b75088a193499e509392fa2adc2b68643101638b44ed89e113b203ac6258c95196e2a3c2cd9035105210dc222843b05a21bbc6e9821304722a2c025827903fe07f445e4edf8c6a13d476f40d981b20f24849537b979a200a849c75d12fa3e4455b4ef38c86397206cc0d90ee62aba06cc75d1d6e2a7c4be8ab7016a02c40498091012a036454b85e90d6e1a1c4078aa326f6276a06cca870eba25f475b8a9f156e024c0488095101e276c6259093220e03ac8188aa30d0e161431b863509ea200c06c8ef3260f0d344bd5093950e164440789db192a25f455b806f21264c1c4018347256a2a4a983c8010b12042c1be5093901e278465b8e03842608e45458dd9863a3f9269bc3e3081d2d5629485370f8125f605a80b10126024404a8d371c0621444298ab3155e335433b86b712fa2a7c2f685e10bd22a1c54d8a971016276c4ec89e51896315c43a8b55154e424c551867d0cfe447452580a51422)))) (q (q (ReplayFast.packedGroup 6 0x350a9eac0b710b54f4e10082a6a7a32b9c9e7d10125694f3664a92b4a4e349c438653cb88924f2623c8d42a78f1cdc30084d2a78b0cf45734a9b960e2c0c5698a9b16094f0e581821f15a54f067da8af4a77f2c1c3af8b02a77b034c0c34ee595ea2bac5798ee515d146b6037801723594eee36086d6a77315bc10c8b84a343468452f53b780de006400d801713a14dc626b84d90a2a11aa8c7c30920e301bc83840018002463a6bac33d1ae9001e13680069bef0cd46fb50a98e3242a29acc06f034a02028c7c03b231d24c60568930a63b1fec98e53298d824dc2973c02b25cd2e060158b80a47f00fc91f414786a6051a272c4e526b147c619b91f0a153447c85450439476410a87bc78721ed3f5e2a58fd6a37b1ebc99451678bc246f2162c2c522cd429e18090a68123150404852f9840e4be28f6c0d323d94ed60378019002e006c4dc4d5b9ab64ece0378017003600647154d1380de344a838c01920e14ec611e86eea75f22cc4b153ad8ff2166a9d5c01d04663c529d4c3e11ca94e9e1a68802a74b15f440153a386ba0d9419d80f0a74303841b0539f803a0422650c04b19422e729ceca350ea94e6e1eb8f68a72b0f446ab538f8e66497a9bfcbe3108d4dd640589db26db32545ba5369820a4d861c6837a9cdb0f84736534587ae20aa99ec3d11f21497e2ff92138726207a7e1c34f10053ea616682c904ed3de610682649dbf497c4d44ecf938a267a73bc3d1256a00bc6ab4e3f841a09aa687c207047d245e48b83ea99ff343c26a4ca981be0dfa5ccc2b90ea92ade08f8386956704141be4aaf87c2484c93a4a93989626545494aab803a0432553c38d0bfa04147cc4a9f932a341c9034a9b8ebe488254bc73d09b52a4e7bc859a951f0cd41c34a8b8d8a07cc36c4a879952201a508c38719f609e24eec335176525f600f810892f7491491584d88a63112c74a40b585960b4420b40b385920c7a058c6c10df902be3b1887e814b1b041288ebb0df902567d48dfc812709444d14091885e1272037c0b501620294508897d156e02bc54d80b30a6201bc54b85f50d6e19dc0488ab310aa2e645578aa71c8a2aac71f8a9f108e27f49068c9515162ddc1528a8e812302bc54d806f152e17d4059936c80e71d745de407183361042037c071156625f455b806f152601cc6798fea80e701bc549833d00e22acc4be8ab707a202945088073153e3e4440582cb13b6276464a890f16fa32e41d28bb30a16065443488c3133606ec0f2407380e22acc05980af153602d405885e11dbd01c64be8ab700de2a4c1e880b3015e2a6c05a80b10bee1adc33b8071153e4cec2be8437108e0cf44ff8a0511f221b44a18875267a0e142088111027633fc2ed407180de2a4c05880b3016a02bc54d85f70d6e19dc4be8ab7108e27fc43688f9012a02442df869523b2037c1e88093067a01c41af910680e339dc5d98a8680df02c405980b5015e2a6c4ee8ab30bee1adc33b8073012202540378071153e1a542bf884313fe21b47e14071816202cc05a80af1536277455985f70d6e19dc4be8ab700e6024c04880951e06037c42189ff11f23b3c0578a9b0afa35da037c0b1016602d40578a9b0bee1adc33b884312fa2adc04a8093012202bc54d8a871cee441c1f0806f00e2100c2988855155e02c405980b50bee1adc4ff89fd11f232545bb8b75154e1d7499e85bf0d2a15fc8ec85b301be03e422d835f12f60ccc15c9344a67b02540498091015e2a6c5438e77220e02cc54f8f03066a39e2798c6771a093b3e8838eb787c227ee19a835e93bb3174039c7951d6e14c442a8ab312fa2adc0578a9b00e620244ed8c9513ba1d745ba8ece93bb1e544fd80af153601cc25187531e624cf42f089dd153d4cf605980af26d127ee2988eb710aa2acc0578a9b0f2a01cc05980950ee6277454f85e1271e27ec2d949dd8a623adc42a8ab3015e2a6c3ca807313ba17e4543880b13b22df47e1cfc310054c1e2b986791b613f0e1998bb280e70254039857f0b06160427b8bdd12f53ade3ca8531016602bc54d897d016a02c4048809510ae17dc35b8eb70d2a15fc8ec85b31006033c70593069d6f02c405980b50d6e02bc54d857d0d0e3adc4014fbd8c92191c4404eb7816602bc54d897d012a01cc7e1834f0b6625ec705c45b1f7921be3da87548a6302d405880b30d7602bc54d85310bee389455940b3815e4d8454d40af92fa2adc0598eb70bda180c54f8a970ad602bc4ed8c951a7a312c847886e9a7b0f94525c64d105921be05789e510ea02cc75b85ed153e15ac4be8ab713b20ea462b886f026a292c0528a11267a34f4434888b118635be0f28d6f108902be0578e0a9a7b0f8c52580a513b6276464a8c57075220ac445876b0ece2a9c55788451a7a1e8c555533d816602bc559886f12fa2adc09a80a5142222fc43f929b83ca0f8c4058f9113ca0b2c860c875082d423e32584450b353ade0578ab3016a02c44ee8eb70d6e19dc42380af10c62aca437c0af1566430466a40af816202cc30280af12fa2adc2c8886f016a1adc33b933d07220574088884713fe27f44b4908f125a325494d533d8126024404a9107267a0e4c5459365a516211a99ec0b1015e01bc0af815d0196043294dc0b110de02d405986050d6e19dc4be8ab70126024404a868708162a8c32190351b5a) (ReplayFast.packedGroup 6 0x15f42d28aff0b522cb482f8b310afe2cac2c1858113aa07c454e8a69145e15a440489db13b2279462b8b7d10ea211c8e38ce50cfe222c5b688bf067a1a6c1c2896d063a42bc20a8e230226079282fc77525f53f8648883a28b5315f42d28aff0b0616044ea85a904662bb410982311e3a1dec41f83c920bd16a67f0877b107e16a43774fe78e2a1c3438d849a9fc315f42d28aff1f522bb41e483370b0616044ea88011fc242541084fe1848e203c4ec8b7d26293ea67d483f707f23f827d4c80106fa521c2d58cb1107d16962be880913b6276464a8d0718ae4cdc5968fa929160f242d283ad108a4cd43ca8b351e6620aa2d2c80913b6341c4ec8c570afa4cdc5968fa92916160c2c089d5100216940d38e7a8b4b20244ed8d0713b2315c2be9337165a3ea4a4583c90afe32542c1858113aa2004a4883c7266a06247f38b35039220b431f85a5042608cc72a8aec8b4b34fc5f086ef291216943f3c7e70d71522e2be85830b0227542bf8801291652341df9491840e0ab47f1548d85720f140e98188a91715f42c1858113aa200403d948d108e19dc99a9437166a0ae41e281d30346522c109823327522bb2a47c0a10815522e4008211060e522c00c548d8afa160c2c089d510023d52a45c55d29131adc35d85a50dde1f7437654879002041c1be5485907e520e1fa947987e60202a39c669107a20e41fa8cb09fc302046588fe09f5315f42bf8b2b16624cdc596880913b2315c4f08cb713b632542c1858113aa2a745348a2f0572211467288470f2a1e5c3cf867f17ba1d54597888b0eba494c3bd877d031a2cd4a14882b10521c54323824704be21fc7d48ad8a66f20244ec8c570afa160c2c089d50d9a51e499b94731d9652065ee8755172a0b942898792a8e715f4598857f0b0616044ea8801078a0efc0e98189108a01f43ca8797165e2f74a148fdd08154cde2be857f28f220244ec8c5713b632542c18801266a2cd4a4083c925ee0f141df81d303124cdc422884700fa1e5433b857d0b0616044ea857f17ba1d54a1484f70fc6157435d87dd0e1651cc597548190561d74a3fcecb0ea951f61098c84a8f710dc2de54798afa160c2c082b913a951de1bb8e4d06f94cd64299334a8eb0ae410854738afa160c2c089d50572169c400856918ba1b043ca87970eaa2cc43ae8775166a201c6f689db042632544b6882b07920d541be8aeca8e311e433c8b109b4f21146728da6a7170b449c54961859a2582a37cb79107d51b63d487ab002d2e3e3a98759060a1ea4877406f80de2e3a99cc06f26714d060379340a68f01bc9a3534d80de4d3299ac06f26694cce0379332a69301bc9a4401180de0042919c06f246548d60379234a47b01bc91e51d180de4742658c06f1961494e03792529f1301bc7c451ff80de47fa6b5c06f1ad532f60378cbca0d701bc8354f2b80de3caa85ac06f21693bd60378ef49fc701bc7f14d9980de36627edc06f1fb53fa60378fe89fb301bc7ec401980de006200bc06f002d006e037801a9e3b01bc78e4d3f80de34fa78dc06f1e353cde0378f369f1701bc7c54cfd80de33f25cbc06f172d2f860378be080ab01bc02a405780de015a5ebc06f17ad02060378080972301bc5c84b7980de2de25cac06f17294bde1e283bf03a64bdaa35c56b16cd51a62b7857116e1519e39087ad091e1c3aa32d277167d518e0379071002e006c00c80470e1d518603786610cba0202a2fc105035a06bc92888010b6d51761708242a8b7069c0c4545980de48f441d945785c60df2876c06f003643b263ac85d18ea2202a2ac06f04724854376851d268d514e3fd8386a8a31ae435e85170acd33c642a8cf0a69701bc9a5544f85c251360da8400a8970b94171837ea89300bc95a469b908a1e5c8e388470a6e0cf478892d10d35226e44d88c0a88f30e4405544580de2de43aa52938f9e4a4a877c06f003643baa21c1a927795106a1f85d90afa1624085543f819604b27c7c1db1f1d50f668b8c3ea8770944360821f0db6264c5be8382a2f345e42e454398b6e16ec2fa8466a86f01bc333866b010150d671b80b0a867197431d54318eb21d4c18282baa85f01bc00c80170036263aa16c06f0cc6199491e8f88a66301bc9988838a85701bc23090e10dd21bb47e0851f05c60202a14c541085e13daa13c06f09da020432d81770c6d5096393870c98331ca460c5423845a3f7aa10c34f069a272aa0fc6b90d7617a42b353bd83a24ef23f1c6b90fc61adaa0ec63d28370eec3ac54198d8236d2a0bc1ab03dd505618583030ea9504e38b870ca8231124256540f8e361c32a06c17d0789502e1588754a813014c83d54078a1a14643a948cf919e231aa02c3e30636103aa01c553088e12b2a00c87f1106222c46589e9256d4ffe46582269873279443a89d916fa276c4878c9507a20cf465c92b523263c441d283a30a16065443f801303f630e2965c61d0c32070c96553fd8d1a1a3c883412b8256025a9fdc9f11e0a37e29fcc1d701b925ee3ae854f0fd90a464bd806f052201529fbc3931f314fd64b690a4a7e727f442253f1867a0e2a9f7c56b16d504960928096a7db159c35a53eba20220a29f4ce4515e94f9e1698328a7cb03140b553e39c8a2bca627c04b189d4f86224936ea7bf21149eecd1b25694f6e12f829aa7b317ac2eb53d78892)) (q (ReplayFast.packedGroup 6 0x560e33b8ec2ab03005c2a193738b1a4dca00ac015002539461a58e50aaff2024aaacb092aaa2b8aabec50f08561192abdcb0b15ca001c57c5311a6222b62abccb0915ee0cdc1d2557795fe051c5765575a1ca285a88bc337222d30a66148a22a7874f0c57355738afe18e4aa585b6aae31a7434f87f2aadf10a424d527f87c249faab6c38d06f14b4e39392d2aad7005c011556990da3722ab3c58b0b1a026aab2c1a72779552e066954aaac71b5c8e68bb52a8627cc95a55618b16163404c555f9c8a2d3aaaec4c90a2a11b2aadc07d00fe1002aacc3e115e154de11782e6aa5f54dca979553282a006296acb4915c22c5c56592d51661554e0ed81d31b4954bea9b80212a5e554c37295570032060c0ed863909da0ae423287550e361cb43da5557869a0c1caa6c2b3042154bea9b954d0992132ca0a952f003155560038af6aaa754dc1ff954f003255461858752aa9b008423484650dca01f4287954d2a9f076c0e98638aa9b007400c8d13030e0c0c31d88010421552e0d2818680ef150c03b4d01866e3402aa4cadf160a44fc579554782b605740d5810caa8b2c942b58b30aa6f54dc04f80a10811550e57f856b15f9550626584bd0bad52261c79488aa7f0e3c1bb553d968e2d345728af928770cd4a1d553b969211e458b55399c8a2bc2a9bc4f3269d54d601084650a1e4d3aa99c335191554c61fa8080aa5f1a2c0e686b6898f131ca96c51508c954ae2d290e0aa53026404b809b21da20943db84a30f2a15fc32a880913b2315c42186770c6a13b42b388570d690b263e187c1105620a42a981a10592193aa93c5030c9d54960be81b10789548e5b88382947328e44d65521810213b47ec551f868e1d543bb8f8b281b4d2ca06551d83ae07441e3551b860e102aa8cc1d101a604caa8bcb4d0c862ce2a8ac4790ad612b46128926aa27057c7db8058985b30b40585511869e0f1a9cbc58b272d4ee65f58b9f0b464ee42cd478d87ee1e3441d5103868e440a8bad1750b75543e32f9082aa1b1fcc3f682f905a61cbc194550b9bf2166c2b68b2aaa1308ac9ed550798e62dda6c4c5651b1154163979454aa0717d4a74550190060d241a58046a9ff037c0af54fd84be5362a7dc70b0e2a1c7413254f98e3a53de1168bdea9eb0d2c1a494dea9e716942f3c5e726bd53c62f394ed020a16dc28d8f1d247a53be11a837e975732544968baaa9db041412954eb8e3a1c32804c165201153a638d942aa9cf0f5c9a294e5a05e0e92a71c5b91f820422a70c69f0d3216caa6fc497008d53761f08410a9b7463c38854d98e3a1c42a6bc4970e2953562b386bea9a70bf43f954d183b2532aa67c54b03b60c2c00c54cd92c20c5c13e50b783c642daa65c7b30f6246b2a64c7ad0f5e46b2a63c7f50fda0b7c19454c59196220aa61c4f5286153069aa89f6a97f07845c654bd892e126400b8046a977006c00b801913a952e602a84d8a96f0a7414d82db065952d604084630b6552c603e81ab296152ce0d681b52963159c35b4cf98096203c67c8140a95f012c60b54ad8a76126aa55c5f9286e16daa54c23306f5529e02c815b0d620552a13c68b284d52963d594a3864a1fc2467c1f305e20b0446754a1841a082414c4ec1a5823b02a4fc10106f15276321861ca9373c0c99d81b10a3a020288dd11b0c6d52662bf8da5223718d40be84ed0101004e1f08013081e0d744dd826f119f096c46782248f7f1bd436387be85970f8448f89f113fe44ac2088b751b5a0b2c990819b2235525e3ad8a49214d4f762c5858d137134362078d0d06b94cde2f28d489f0f0fcc7c34fe1907620e4338923c8f7f0f8419a884513fe27f450288f910da325443a8383070a36b45ba89bb06be00540cf850b0f7d2e0e1d583a706860d141ed83d9170532d611686ec922715f42bf85a51666160c2c089d50ad232d459a83d1266e4f7442386771fc2525c598833d1225525e2be85a51666215440c87df0d6a19ac7c549138eba2cac423867f108a1e546728a9d14d228bc8e3879716da2cbca4a8b2d1056244c4f883a511d605a485754958efa1c6480b870d2852082c3ad4fe18afa15fc59593dd0ad232d459a83d1266e1694599833d1fc1524e5988797165d3f86422879519ca524c59888551a222064597872b165a1b043aa88eb05423f82a49c795153a29a45178913292334241d153dd8afa32d459a93dd0eba15a42be857f196a2cd44fe910507a2169459985830b0227540f8833d1656192432389fd121e32544ff8a9d14d228bc1d183a511d644541508169110621843ac87550d861b1c2a28b2d165e4c0ca46c7190dd132d62be85a5166617dc65a857d0b4a31ac599548b8a1e1d62a44c22b06ed32d62be85a5166632d4576933710a219a41c8906b0f1720f441c878b24794cde2be85a50bee2cca65ac57d0b4a2ccc42885f7066e15f42d28b330ad2206499b872b0e721c7c5968ad9165e297c3608cb4a66f15f42d28b33028e0e4c83550198e1a406438845a984661bba2d2c80913ca21d44ec8c5713b632542be85a9166a169457f857f16562a745348a2f25f70f4465c92b50822103c3238649271622049904fbd93b2315c8e389db192a464c4238ce50cfe222c5b68fbd24dd244e487891313fa27dc8e38847232620b433f86470c922e3284ac2b500311a6e15082108b53) (q (ReplayFast.packedGroup 6 0x161404f95ed0d2618daae7c1090e6a132426583fd2b9a1afc0d6840105ae1d6431688031f920ccc1a595ceac37586434595ed0c6d586627986890c69554e3aa918f2aa61ed2b0bc05707320a52b0acb2f1c122b22b09c751055e18e40bb8080ac2343b400c942f276e008c48c8977288d583e6118a1e82ab0e5c0aa560d88f23772b05ca9914562bf461c8b24ac1301ec0bd8099057558060758c7aabc72c245718b4b243a2d3a90bd57d2b0a579400c41098212571490b857f0b1a11ac234955d07fe01f426595e32c01581ea628222ac0b31ec0cf8e94ac070c7456e5601a42e15fc235807f00fa0ffc2c681092b8a1d4c3ac9433286156269d98fdd1c55485e08495c52b1244b48c184cb09921a2c90b8636ab130424ae29601107e20e4ac683c90d3e19dc8ec80df2bb206c42768081247a0b5ca2287951a0a5622b00c1092b8a11ac23483ff00fa132c26786350c7657649de86770d0e20e435281572bff33545998b27159a15ac46e55fd8196010aafdc39b14dd0426084857f0b1a364423584692aba0ffc03e807f09961d4c3ac94312bf350ccaf1c68b2bc550ce0c390950a9618e2084d5c102121a2cae486370996132490b4109821257e433b868928661cfc2658a392b8257941ff8a392abe16dcafb95ddabca13b4ab8875505565772af2c753060a1d62a19d5f90d120424ae095e528661d24265845d2bf6563e00b80192b1d57ee3d995710eaa0aacaee85b6abf3570431a958d07fd28e600b8a38abef1e546824a39a76e4ed400c8a38abe7311caf955f584ba0842af9c017276e4ed400c89ad00461d7c9dd55f1966a2ca457c8cbb159d57be1148210abdb02743da8e4caba718d427985b72b1a574caf5c09d0f6957a61558754abcf060404b54338e523e94af2918308ce57243a9943300fa1ecc0ea95c2abcb3e946c8846b07fe01fc3ac912d212a50c2af1c6390d6e07240c355e18d0e3522aefc8570d7607240f74109821257149c24109821215fc6c8846b08d20ffc03f87530eb23f34a1887a9212a1a2cae655d58bb6032c7e95571a12a1d52084d5c102113f3e157875882130424add873b00fa01fc28784692b9218ecaec912d1f9e0074a368757057616dc1929570aba344b42768e4d0d163692726c177030257440404109abae133c26595d5225a0ffc2db8e4d0d1618dc0d280cd277a07240ae95ab02115756aeb87212baa1e543d5946d0f52006487793b521da26b41288c2cabab575c26595df08ba16dcac695d90cee13ccaea55df87fe1d4aaedcbc9187d57563aa95db212a577415595d5276d577604082bb01fa0262aedc10701fe020483e8ec2abb318d4933863aabaf460c3a287a70ea5575600b90ef285e43b488389ad07a24182ae9c6372b1a4d6406695d1a0fa025aae7c9b91322322c4e753c5866a4f12933c1d52a9529ce0af8a7324cd573626584c90d69572e31c86b7039255caae4d18308ce146c31a55c7843e2be2ae2c65f1b21570e00b8186ab8319546c84ba5868e2e92a97c72b0e6e119a204c4052a5e1022adfc30305fa0b9aa97c42b0b161d64a0a8b65077618f40ed952eab7b0ac43ac55bb8e5e1cec23355b990060d3c1a68fd2ab6f47b42ee4ba5869a0902204c4090caa2e92adacb3515f22774567541b868e506a5d2c409080a36446cb871b0e5a2e92a0ed41505621d543ac84f30f692e965d2858d0c4e50549a7875301361ed25d2d4152b622e94279941c974b50545d255b3972e0fcc85a55b18c461d4c2a587b4a61f16b498755af9b5a2bdaad6cdd313a556ae4018fc90696025a25ec4bd1f3d56a632d8080ab4f2ca42b58b34ab4b0d241a58fd2ab472bf40a38aeaab4306cc0da837cab3b0e14acdcaff02362af2ac1cafd2a863a52aa9c211013154be2a5801aa05f0f5c6d6902f0745534e5858b4d16a64484572548b99722c0a8afc30b29a53b4e91e8ed29c872c846e98b44881354bc204915f282a390c22d857f2aa6566cac0809b2aa21cac38c8ba58f6a2e943aa43ada23a0fcc1fa83ad29160202721d15f282a1024a97959d03b65604721873108aa560a721d59d03b6457ca0a952f2afa1d4c2a5801b1c865542aced15f282a1b94204952f272e071c7d69593013613b4abe915d0e361cb487693b52b2f317c011541ba6960df28afc4092b2e15fca0d883f07e60fd41d7915f0101506eacb955308125674a0a95812a5e506c22989ad01362744ac787370e4a008c72293b4ab1f026c33b958ea83715fc8c1941b0c75567e570928b15e95676acb84092b3736941dc8d02ab2f1024a9783ff2a9e4dcc7d695970ea6152c00d867708d2026c76195998e6e1c943da559786162d9404c4fada83618e2204cfad2aa650542045551802e560a721c72b1c853f5e445876510fd3eb6aa894152a5e3eb40ed8fd70036561439881db2b23005c00d95829f5b5544a0a952f272e561426584c90e6a1cc439695931f5a26444e780232b2244741e49595901e22dc6ab4fad8b1a3eb400b559383a6025c2c68636ab2327444c789cf100e279443a86b703be0f442085585aafa56142325551a82a54bcaa895530811563e66a90ecab1b15fc31a86372306552cac5c4cb0b6d56265848af7108e0cdcac3d16513fd557e5a28b532abe2d2aaa8c3ff2a9e5544ac395671fae18d2ac3c3ff003611acac2c07f2861) (ReplayFast.packedGroup 6 0x571417b84cb08d21b9421b966106424dcc1a3934f0eb2273c4e9809b13aa597c2b5867718f618e406f83b506f958c600c825d2a990bde08484092b8a597423482f70e6e1c94b31489184261b7a17bd65d1122042420495c52cc20c8423487290e4211ac27c93731a8a10dc7d2934f255a52ec3a98759139e274c4c88037123225dc01189d10ad61e5415088072c0a27844ec89e5138a315c1d482f71e4a58c25c7c9cf0132026c04b95f29123597423584f90212351423484092b8a4dcc21b83212cc2599439d860b269e2e3c4e789d3137226b401b891912ee27444ea86c11ba6201c2b58c490c9a276c4f089d913c60874441806d12da2f04634895111224c72b32c10908125714b2e96639a8a4dcc9a7964eacc3060c3458638acbb042420495c52cba1cac38c965aacbb042420495c51a8a597438d84650a2a1b94831885702124dcc35a8cd30cee1a24b2f554daa9a0062b2fc7532bca1e5468290ecacbb042420495c52cba1cb4232807d0a2a01fc9b995211f9a57943ca87a90d6a334c79890ecacbb042420495c52cb74dccb2cd34f01365952b2bc6892cab1d4caf287b4aca70ed43ac4a9b8dca0d1c22f934b153557161a3850f07fe4d2c3728a9b877e3034a0d82b126b10426084919715365714b28c8511071593e04c809b012e28e2b23cb4d168e2d4457295f98f2e0292a19ce4516052a6e08494330afe465cae085f723b22a6c39295d295370424a1985f723b2465cae0857f15361cdcae94a9b821250cc2fb91d9232e57042bf8a9b2ba7460caec4a9ba32e042439e95f9286611742fb95c10afe574c33b88472c9a27fc4369647153557e608494330bee476407f857f232e570422e961b2c323f2404c8a38a86704248cb84690e4a1cdc265846b00fe01f41ff955d1b2239943a994310eb21634afc51978212465ca1988512a1d465ea198655232d59369e28b4d16a22b94b25c2512c931e5c70ece1d108958d634b8ad0a32f58d4a19846302121cc439987190e56465aaf0caf320022b428cbc57f06ce12748cb85e52bc157b60a4881ca32f17dc2bf83670b6e57b46d286771a06033c1a8820f0eaa1e54abb884713fe21b4b238afb232e2c12b23c14715e6462456856458ace027c29e95729ccb57941b38e64ac6b0424395871928661ccc2bf8bb91f9258d2a19c1090e621c643958d9728652a6e54d8ae6ac87087c692564196822b7c52f8af2ac7f2da436b563da43a2b7296ad2d515e958d64c8898f004626e490e89d0ac130c747a442c186fa0ddc1c8810a82130b0432c82c10212582438d9634ac130b0408496090e5a58d2b1dd10119715826160960916962d3c3cb8b53161218fcb1b5639961258de6d08cb8ac130b0408496092c6b19546cb5633893a1772b17cb4d2c3f33d45a856098c7e10dc23096090b0a1a1caa05609aaca560e7639582abbf20b41e88dad15cd573e1e883e115cd4fee9fd8cb8aacb2ca46e98b348643161434386348583042419082c10e2e1c74ab28ae3169e2c2441f83c9063a577aab2c2c102121c7438b8321107e573c41f83c92aca118c91e95c2abbf355c892891b0542577662b947eab87485c40489e510ea570c6ab8ad2ab87051c6ab8ad0aacb55f43a9916d8f2a3172160c109064220e441f95cf07925774136872f286615fc2318367247a1274ab295c314fa2c2458c8b4b169e2bdc5998797066e11e442289ff13fa23e44b48e35121e3534abc83a30ff2058431b86770d3e17348b680c101be0d8c1608858ab8715fc41f961b2b853bc6404880313b23bc462b8c8d0c6d570e2bf880706ce276462b88470cee18dc0d395c301020aac7659444abbb20e441f95cf10a61d1aae7c71b0e6a117c396923d2aaa552640489e510ea485c62e87972a9156162fc935eaaa3066c20b550d8a8e127261ecc3d20c9505ea0b86b8a42f2c1c0a38af481a7034c02149c9984a272264bc585192d3f8e0ec81d10c710c86a868109242e0c843728fe2aa1b042490b84631c9a0c827f1c57f06ce56143aa95711fc63694a8685b72bba5542a86c69f0d3a54327f1d6091fc60aacae155858f2a1eaca368c5d21d95436a8687549c9b1a2c6d28e4d039255fe3ea87d70d75485e08483210e5a55f423295850ea61d647e685150f52334c84a432182121b94ae783210e361c747d2921708c6159c2bf961f2afe276462b8c8d2bbd587eb0f9476a42f55f423292170a2a58bab18d153171958be42b8cd38d1618e40e486ba8643573c08486e519a61d1ca198463064158a608185b6864358a41905611a3da177a190c57f2c32159caef88032c3e584406780170b6e1a8419056118afe0d44b08820f041a55c417f82e72c2e58b6040962b820652aaaefc8572bbe17e435a56298afe586a1b3c4f306cd334e084873510ae573433b868b0d1258a4401961f19a655fab14c58d0c5a5794b085627a12a0842af6d5ed2a950c86af28631036e0204155832105cd577e42b8da50d76068caef4f7d9efa193aab2c6870bc25592a19d57d08ca56143a987592bca01f400e9433013e1ed2778c1a71de158963439564ab9f0424aad83fd2b9e1c6c7d284650afe587c4015623863a4492b0fc349069656acb0f5621a9560e6aae7c3fd2ab6573c232857f1a060d241a595ab0136587e04c9610ab9f215cae755658b0a18dcab285dcac3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc32a846caa5f2bec56a91891629188631082c90c4654a6af29152a8f355945a95421869a0ab41e3462185921024084930f0c46188431f84372aa64dec1a78759139e3f4c15889d528c256b29bdc62110054d962fb87e6a2a71a24345801a9e2b2c945988df715952e961d98ba505cd1f9e3f386b69c8f142c41542c9859210ac17b4ba795d6087c56b4b8f907e115ca3c47d987c238ca1dad34b077d0d9e2b58db085ef162c89683672bca006a164d15302120bdc9bd84090212554c1da82f70212454ca948b8f08120424aa982c922a6150c8c187250fb12e3e20481092aa60b248a9871906ce1f669aa880285ef0b248a9810908123d543ec883f05ee071c31a911b0132026c1588755138f1ed4acc871923050bde3ec840902123d54164915305ee271c31d8ba70eb1271e318918307821c941a7964e85ef1f6420481091eaa0b248a982f70e321ccc1b38e650c620f041e1834f056e025c9b247d9881204247aa83b585921cac084873723064dcc4d6873913221c7c4dc843705ee272c10f8c3f1326315c8a995c90cee54bc03f807d1c8d0b261649153021210243ec83b52bae0b241da915306ce59541648f15076a102408487d92aa610dc318883f07820d3c5c743b5881204243ec95530cee454c4e394212b76143c9b9863b139e0ed4afb8756a843271c20481090fb2554c78a82c922a60bdca105553a69e18c473d5421886e54a41ff95290c6219dcaa983c7056e1d44a1095d12b01271e3ec8677021210247aa89c72b7601f403f850f26e6273c40489d918ae391e72395209eab0d347aa49c785923c543ec810905ee102433b8437138e18c41e0834f2841575ea94850f20bb54a43188e7b06ce19dc9aa83c705620adc04081b12bae4174ac055d7939e26e4ae3ce5b00454d561a783b110df02644374f7f8cee59543188f7f07813c5637287d90592454c08484092b8e4d543968f15069a0ae47b382109e2b19dc4e3850f0c6255f41e083c3069e0ac404086872c563c524e3d373138e1d4aae3c7d922a6042420495290c6239ec33b88032aa70d3c1d889cf2bee1d52a94d6530c754d563ec82c922a6042420483672caa18c4a948e7b869a39ea82ec1d901b91f6616491530212102421b81c70c6a18dc88d905d0a1e13cc0c182b126aa1f64add9553077e0d344e780992be5554e1588183038e2f3417095528fb34d5417b810922a6446c1588637030618d427982c9081210dc3a095c7077e1d545d287d905cd571e0e38bcd05c250847f48fdf003150864e789cb135a26e44c8880f043e576a9aac2f720ba04248a9911b0562071c20486e526f60efc173834d28420c3c4e789d1100e0f849aa89e4872f0ca43f942c9821210247d292ad05922a6c1cb834d057200640c183c695371c8454d4397a2a604241cb952920bb454c084911b07e620fa1cbc2c90212454c1cb8729230657249b987530cee271eafb89ce872f0b24084915305ee10dca9481c720b90b268a98109274e454c08492ad0e361c7402c8fa505ee0b2488e883907920fcc1fa83972236020433b869f0d4a1a1c34584632b02441ca5d907b13a637dc4e342c9a2a6042438b82c92a5319dca9453658cee560488393b726ca43baa94c8031eff0d3c4e7802325ea3412164d15302121c5c17b871b0c16071c31a911b008e273c4e58043006e24644bb8023139a2744abe82bd0562202419a85910eaa276c4f089d90f2a325468389c518ae2df468285df238e4b444ea868105922db4a948765110217e47bf89c6ab8b012c08d8a10aa6b0d34aa6925984c600628a9c10905ee10dc2bf858d22a64964a9a846907fe1cf49a789cb135a4f74a1d8990aa6b15fc8a992590b1a042439587312afa596292cc7190e4a11a28a9c57f22a611a426583ff2aba16340849259269e1d4c7e689cf0f2a3cc435a54a7ab8e2b9292cd2590afe454c1ff858d2cb2042292cc57f22a60ffc234858d02120bdc3949259107e0f24b308fa5269e4ab487789cf139626b410f8c84a4b3454c2bf82f708d21ca439083ff0b1a042421b934f20bb273c4e589ad13a2008c4c888070ebe41744ed51538b1a16142bf8569086e5714265846509f2496438b871d294e54d44e789d3006e24644bb89d113aa38ac01189910f2a2024b0289e113b2271462b915310fe0ea48e392e8a4b315fcae284cb2afa16142c68569086e54d44e789cd123225dc9ee89d508f220344f089d9128a2f0463484ad1b623a4429487530f2a4962a9ac1092b8a132c2bf9534ab8b16342bf856905ee10dcae2871d0e360164b2e95d6a94f15fc17b858d0e36119403e810d0e3a15a421b88392cbe273c4e989cb008631ec1cb80eb294e271ab2fc1090afe1c6ca9a55c58b1a16142bf82f7086e5714232807d021a597cb3189cf0082274c4e5804313a2275440689db189632ec4e3815703be0f844cd56638afe55f49a78108acbf15fcae2957d0b1a042499a9658ac632004b18565d8afe0424a9a95c58afe1cd4267858d0ad20bdc21b95c52baf273c4e989cb008631ec07589c7072e551aae2c10908124d3c40086331cf53c9e8c1934e9e2b19dc4e789cd138e26e44ea811b1e4d2a6e39195d685ef0bdc2bf8d7702110bde084840905ee364454d8d9685ef0bdc26584690dca042420495c526e60d1cb2e88170c0a3c52b2ec4090212) (ReplayFast.packedGroup 6 0x341c64a934500e62fd2b37d5832b6659bc9e2880713b2315c42290bb20b259de4ed8c9512760f5c9a296758eba59aab37d5b3160a560cb36cc5f160d560e3b995b32c1a560c377823b046650c427a966f2cda273ab37d60d2b061dcc377823b2b6608cc397943109ea59bcb3991212cda2642b39d3dd1d6a26e29bdc57f020e4deab38c17b0c6d59be4c7966d8b1a3ad2ac1d5b30ee65834ac1966d16a5599643589572cc959b657b8b09066e0f5cb3588f9177a2fd2b35c91113fe3beaac1c7730e5e5834ac15667838a599ab34c3d7066e0e8ab33c1bf0285599625984b50a02155ab31c1e31719597e2bf86552b0958363708408ab6701dc371877d24a61dfcb0695b29d870f143a78ec2ac1b05f41a3934b2b420f14b2d874f0cee3b0aad9c07724a61dfc3be95b30eba583439a965f0eba20244ec8c572cc605f442b88470cee284eb2d81ad1425598e40489db192a18fc41493faac1b1d74b06965f96962d3c5a98af72cbb1e5c6d08b749d874dcc31d88010b160f1415c8ec2acb7446c31c88010e9e0f12b06d5a91012276462b885702fa58343a784f30ace211c33b817d223620041e29657835a1aeab06cc8d0c7156ce3b980769b4b51846d25479866a2ba4b068ad0a6ab2c6c23c8b3480ef042403b86ef20ba51e4acb8f7f26aa2e5c88e83f5010213b4b2d535585c250749aa911cab2f1cbc3ea939ca8f356cc41c4c85990a272a9c0c34f270141766a2823b172d055696888a480ef04240aa959720ba01da7bfc58b2bed01dea3c80771efe594ea0a81db2b75565e1a6934f0572564427684f30eaa08c404087b502fa505473d5479a8f2162cac7c58d139d51e6afb9479139d41760aa810920ba0d1c37782331006162c2c6959727b941760aa965300ee595427a8f7f282a076cac74f7f80ee595427a86310c5a188c2768e7b20ba3dfab29c80d02aa276462b96572ca658bab2bc58b0b1a596427986332cae0ae473d8755282a1ed2b2bc58b0b1a26e467a8022aca704240aa86ef13b63254afb94792cb2594c27684f3057208c43aa911b01021ed4a0a930aa8f30d3c0c28a7f038e18f4a0e941509da13cc0409479002d594e08495f71396026c04c87b50eaa0ac4836911aabef13d421a87530a925952ac8d34f05720844279875506121ed2a8ecd5f10894deea3085ba9e63122421a44e98b1618dc31a817d09d2020253fc185038e488cad44a13ab520b2635d84d10d71055694795ad0e5e04240aa8a132b76060c0ed8e7b05920d1c60692231e610b260ed86ef146a0b2411e4a1382aa1cbc0848a13068e1bbc11d823314fe3e3c798c3ef2696548427687d726f6148253fd28f2b5a5642509ca7f0eaa1e547984155a51e56b4396872f0212284cadd8155068e1bbc11995f6a8f3075cb294155ab5a4a3cadd86ef0306084c51a8b870eb2595c276823d010259741a68e7b2a4a5264a8e81cd02aa51e2b2eca352cae08f4040834d036a0f12b2bc2e104620f141a789ceab77005c8764a138e5a1cbc08495bb0dde08ec11983472cae284cafbc8030b16163404b4a13a51e0d1cad687b7276a006c00b94bb12ee26444e6803708f2201c4ed89e113b2312c4a28c57147a200c2bf8f252bee274c3ca87a31d821d4ca90886b2b5218cc1f78957142612d4025931703da04040db56578b0a35dab29c1b301b9590e3ca907cabef27845e095d6abe720041e355d784a21c02947c7ab251d3db6a0a8f6cab53195cad455bb8e5e0424ac1c80713b2315cac155ad89e61ea43a955838dde28d4a3f55538caa16caa99c23b283551e65a58b2715c62c6457b8acd066a094465053fb969a2b945a9953315f1325e17084029537161431e8185055a0aa402384930c410b2617083c28213102408482c90a361954ab246218b16006c0c1863c82130b2432c84090c420b2428d8c9727f6042400f858b085618f40d4818703922a6c32a955d08da132c42b86bca7f70b2432a8c970592146ca3c4c9785921954204871b0c420b2428d863f086e55f4232801f0b1610a431e81a92bae4ef40c38c9727f5279e2eb85ed13cd3f365918dd3165d1026164851b2b761024235858b0c42196c1ff863d003e11b4265955d2aa6061c04f81c90d7a3f34b2a55538592146cadd840928f3196c04083ff2b7950861f08af6a32f027c0e5945088130b2428d86212b7610248cb858b085651e4aa9801f0c7a06a4a10547985921964ad6415580b205529fdd4792b062c9c58493fb1665576e4169478ab5b10248cb842b0b16188431e82c92b7610a431f843716ca1e54ad694792b0658e2ad6c1a9277a177a314c8010c52488a204c6e52b761884164851b08121cc48ae957d2bb54c3e9a5834705811026add86210592146c31f8409086e57cc040817d036a4c2c1e08801069a0d3c31e84f509e60adc9878fd3012e56b2af9d5f305921024afb845526a956b687680192b5a52eaafbd5bb2afa56f2af9d5bb0592146c396957d0c421194aedc58b0c7a06a4aebd5bd010157461288ad6ab7719541645599846a0deaa10c187013e59521dad41b068e0b541da5355ab7a0ac431584f32842488c9aa83c2ab03011c02185dcaacb1c64392846caaa71cac39b846caa532b845a88b43160e590c57a46218c420b2431195292b81188631087192aa60b243119656aaa70b24310872b0a36)) (q (ReplayFast.packedGroup 6 0x53c5a98b2716124ad4a9b89eb0c96315cb544a1387162d4c2b087dd0eba2b8c03b8b4516961d143bc8f8b0eee284cac5922115ed284e03b874516962d145718b8502fa56a450986871d862bdc10f8b532d4a50845b44ec3868e4d2c7614b858cee284e0be95a914251586227856117093fa61a68fe8970b01dc1c590ec96d32c9c5a986c1156229f45218b330ad62da436082cb11f24cbc8fe88eb06ca110c19d8b84abb70d3c53f50ed95c62d1457b821f16a650848764b698896192cb448b692bb543b65588a7d148639547d6c8f90595158603b81090e8a554c2b049b78f4211f437d4561871601dc5a28b4b0e8a2b8c2b089b7161243b442349b78aca26dca988fad0d12594a2b0d6ab0ac226dab55cb53164e19dc7d68b092a6e193432596a921db43b44ff56a987a22ac453e8a4319ca21143d196a32d4f240c8c456a5a2222da4b4f56a3932a243c8888887110223a45b681c327a70e9c9e983a4aa6f2c241e8882d13e243b643691889f5b4d2ca9883472a6e071c9cb8fad139e13cc15c928f078a060c8765537ab520ac45c39381078a273c315934ea9335184a4c5385855e54da798c4f51e610e2e03b874507164e143bc87dd0fbe3e2ca3096a2ab1751842bf937b020e562ab51c5f50d7e06ac8ec5385a70a0e2ab50d37b010154c61a3934b13094e1608480772aa61d122dac0a9015610520a7c57f0bea1954640932b0fce58649cb87dd0faa068c0e48109029e07bcab885b501f2011a877c01721dd3e1e4c28f872a613fe691e883e9f9b03341be438b871633524c2c3c1077e05f4b4b438b889e0e2c03b8745270a2b7c5a68985100d26de3bb81092d1d26164ec8b7d18ae276c64a8995164628ec53a8aa909461edc3058d3d2d3e3f342df884519ca26dc0448f810d0a1fec7fc8984936f27645be8c5713b6265444a87a525a226dc3fd8ff9ad1222027e6c9db192a5a7c5918d3d13ca21d44ec8c5713c232dc6258a3b14ea2aa459786810d0615ac7e688812d1a230449c8311082a21140f282f504f604f409d8c7b1ff22e4a7e6cb230896192c7e6538587164e145728ad71512295450d87b7037f20244ec8c5726c6279443a89db259a325469e969f110e220467288f316da0c7c0df8414ad3f1dac1f1882aa70b201c1c589e1196e5a649c2569d849e1e8c058569b8a161b5ab4cc0ab014e094413d569785620202b47c77709da195c290568793ca21d44ed8c9507ca01c441652cd992a26543b492cd27754e1636089e117824e14aebc03f007a1bfa9c2c9d918ae182c67286c113c22f049b18b7d2d0d4a6eb468894871701dc3a28b4115ba113c1c54e43972e446a227c65927090e2e40389d918ae2d1c4ed89e113b22f045be968f26c61b2436387f90c160e2c22785372bad0e2e3fd81c5108a1bd41c5444f964229c45528a370946225444788851c8624cc43088c300ce01ac2278c7b01c64a6ab47c8450f4633944f2887513b65a3c69b8e42ad2b13b42904d37862e34dab47c677165a17a4b474e43992a312c5908a71154a28dcb46864b1c865a4e284882894970fa452555d78a66575aaa9c57f0bea554ab48c4371c821022687c2d51a1d5a3e4ec8b7d13c22f0412886ff071211bc08885dcad1b1a0c5b688812d171934b45568784a25a1ab45d2bd10595a2622587690dad5a1e37f83890b86071444a568583925a0e0d181eeab87195499555978d2e2b720a7c57f190215942fa865526561f9c3ee81c9034604240f784d5029e16d2778c1110285321607f92c2870f5a0cb424077870e5834acb80770ef63dfc3778c8516962d3c3cb8ef10e6a08b411b8b19139e50c45cb858d09da447404081b1034e2114961863713fe2c9c33b868712d20d9c5994ef195c62c245a7877b2cfe2114b418a0523462bda642d60d070e1dec37782132b2e3dfc03b95c3047208b411b9431172e44741e48b97190a1634a138ef0ab8758341c3877b0dde565c03b95c2ad0b08ec5cb911cab871decb3f83c92b865a0e170877b046648f42769430ad030cf488b8385038203045b8567f8cb220fa03bc3870ef601daacbc3872c1a1e1403b95970dde08ec1198b9728624474276923cab2f0e1cb0687850dde565c41c90b505c22e5ab37c7850cb23782ad9c64d0c9621faad7c4f52bee4e5cac1c63d0352494a1c3c3871696560c5a787972b662c245a9960d108a27fc4fe8e35192a243c7ac966f2b5e08e460a86eeab5f2c245a98b4f1562290c57b95af23264d1468096690a161d740ca82a10eaa1d6444384f311d21ed417482a6acdf0e1cac195b32bc62d4a62dc5fd16b130563ae92b4870f59bcad995832c1a30542518735070e316c403567d82020dfa62dc9d918ae58bc4ec8c5718b6211c29b879513b22df462b89db121e325419e91152cfa1d74929877f105206349bd967f0f2e1e7c591864b25a2410ab3fcae119162d22b3ec33d13b22df44ed890f1efe1bbc3aa8753047608cc15092f909da0eacab08099010205841a580fb01ba59ee0888de8a79b1b1c37d4387960a2c1c5698797197e20243fd89e113b22f0462b8b7d070d2d662bf8b58982b59bcad995832c1a1d1c60a93cd2cf32d34b36cc5f16a14f3611c86ef100e1d749e689da982b59b4582438794ba2a445828ad30f2e32fc12891c725a2210c36383870e02170c2998c1480e7) (q (ReplayFast.packedGroup 6 0x36b44f88eff1e0a4c949dc4ddb8b46166c0768ddaac87503431f81c7179a273c83e94c30faa1f5c0c186bb039a488a145c14f0cee0e2c14587dd0fbe30b47c5428b8516053a1c5c779071557a6158938128da273a4d7c561010226bcb3889ce911311243608a4b043221fc826894b117a0cec42d8473111214bc27154198afe16ca783c1eb2a95284e3b583d9105508061008f8b0ef21f7c3ee867700ee053c39d8a130afe51846d28635034a460c9614a138cee0aaead486b50d7607b40d18f070c110806509867700ee0aac8768201283215fca3095e91b495066509807704022c0c5a38807283259dc57854198402284c1558677283157a631a84ed010205dc0bd94c3135950660a7807721da04242b095a9010226bcb3889ac935f1cec1158349298607a40bb87e70c6e1614b564201855604245098677029e1cec13687b72bd208045238a81169a2c6c5948b0b0d824e3440389db13b22654a0c82cf2c860d4c19b8219135e22f4826850b13561dbab21c80713b62654b219418a1af1ff42b8925703e607d405887a307560e8c442819321ad590e5948b1b169a1b049c682cf156a291c3db860b0ac25a3c040850b031a411aaf4c57f28c2369431a84ed26b24b0a100c201100d1d160f680808403284c155814f0e7609b410090ed021219dc2b095a9010259c40c689d918ae276c33b95e90e8a530c0bb86370b0a590cb3bc3372ced590e64a8c4b132a2bcc5748aeb151a287c52c964315d91d163db8744abd3276462b89db192a2b9c5118a5d15222c144c791fb259a4d8ca61887f0372339444542018556284c100814ea98756b4af480189953084c65450ed8042530a100c353021219dc39d826d0ac256a4040939721da0804b38c58d2ce1080633b95a9272e04242b080810e760804b5496af0faa1f5c35a86bb03da1822b57d5ad069208ac39d957103d21f9cb56c60902024d82b54c9d918ae276c64a8c4b132a274c4dc8037139a25dc48c89d52c87112436092cd26c61a0462493bb059e5a32100c18d2b524e5c4ec8c5713b6243c64a85850642586431b942702c24ad41e8969f108a1da41d383a50f2a0bcc10082a72ae223a44bb8919110d57a63d59570a1db06344ec8c5713b6325462589950cee2bec57e8a2314ba2a4458284490d824b349b18c4927760b3c4438ce5119a5a341118aff03e21614b38898e8557284c33b807705562d1c40389db13b2325462b90ed272e06044229643135943b631f948a8557284c33b8077055639362bf807f0caa32049cb8e4d2a9650e2155c677055643b440389d918ae4e5c0c088452c862742876c2ab21da053a3a2c745137151b611482af05cd43b640389d918ae19dc9cb87b7030243b4b5441818b1a18dcb0c8181002e51b4af456a984da26e44e9803712ee24640df42ab857a284c0a7873b04da1edc31f82ab135e2e1663996a8935f291c5408b4d16362ca457c86c108924e344038e950432276c4f085710ade21848268c4b152625144d788790b461dbc0758b84ad57013425b56a98c7e577a155cc7305554a6e27a8a489f9b03dc9b042ab8c16053c136873b14260af41a9968f046a0c9c4398fcd05ce0aacad6929b00355a3e5238a81156a2d3458d8b2916161b04224938d100e374c74a89db13c21ff44878bc124ae07cc0fa80b10a6e1e8c1d5947f838622527e6c235064e0af433b860b10e60b9c15782ab28fe16347e6863d09e6005c94dc1b92ca64a6c403565399722c1294dd29b2a6f32e457e529baa6e27845e086c12bae276462b936313b626546958945189620a43b4844921b2339494d553799722bea7e6c34b1f9951fe65c898e942719dc03b814f0e76284c3ae87791f1652640be880713b6265464a947f28322d1aa3fc75d105220ac31f83c92cb550665a68b1b28322ca2616c17d2b52595cb2d4a1380ee284c33b8c2d100d4fe6276934e985b276462b940d27f256a40e38c2d13594fe6158947e851719dc1454b6983660202509c14f142615fc2c88677281a182c32a8c812c32071c88d8183057a0e2c5b48919139625dc4e88c7316ea36b43b488092d0e193a53fc34f14fe4fe400b540d89ea56b49478620a55701f4a905221950e13b43ac4a87868e50340404a138cee053c39d8a13100e2a1cad49397038e30b44dc4a8796462c5440389d918ae2d3422482b1064e2e1c54381c7137243b6765907c950f0ac45c3880713b6312c31f859b0ff22a1a509c677029e1cec360828b142656a49cb81c7223615a42c2880713b627844ec8995189632545e08c571a56575c61689cb12ee27444e989d523f64b349b183a92d1930b615c92ab0ea9284e360867704da1edc1588327170e284c0e3874504520d3483e82110f2a091c6164b69a51e0062509c2b1170e18fc5b48a129d87189cade4a13857a09b45238a81156a2c6c5948af9271a1124509880704323a541e489db13c21ff48268d07152625146eb8c0f10f221fc5c2c04d0a0a12da5b4ca871cfe2baa543ca8714270b9c9c0821304524e344e6428b82120a2c2b0c5632d1d0a2e2b0828b05264d321c5c3ed064e0e2a3a2c037123225dc4e881bf13a515861a3953126960e2c04095a902fa4e5c1e282b90606564c205438b856208d4173414f8ac21dd41c58a1316122d4c03b85610eba2d145a587451f164f3c0c68ae30cee) (ReplayFast.packedGroup 6 0xa140df860b0212585ca41955318be5a3ab50cdc915cd5a3e5548a7515e62c8c5828337101243c44ed89d901da341c4878c57108a211c6728cdcad1b56049ee8285037e01dc0a7873f16922bd4360880913b6276449d899518ae5a443019677106a2de40f68c8d0d7159deb0b94832ce312f4583558b8d8237b2ac0d3dd050a06fc0a7958128de07b441f875d2b1659ac84bcaf3160a0f2c19b880921e2276c06f890f212e06dab35c077029e1cfc301874100a657feaff8806acaf040c8ec55ff8f2e276c4f08995138a2f0467fc7c10a9e33faac5c07b02fa3894b2d4cff8d821e5cb488cfeab0320943058aad14f22d2457a86c11012276c4ec89951896341c4878c5728de063441f875d0db24eec1109581160e0f2c19b8845108e33941d28cdd0cee05846408b24ab0307b403d818d147e2ab4305817d2cb606dc34380df02062cc4592844b29ce37ba9eec659037d12f61e583372cd50a1625e93dd1696053c5a787970d8206fc03b873f0e821964b2b807d00f63fe4ac5875d108a27fc77f96910db256041098284a7bb01dc0a7873f0e8259c40df44bd837e01dc0a7873f097a17d48ec81072cad12f603b84bd029e1d0439f81bf2ce2201c4ec8c5713b6265432c965700fa3fe43ae8285042608ac5f493dd108e19dc9cb863702f64bc2142c07d1ff257fc33b9397050a0d2c1a492f0850b4e5c03e8ff907f20ddc1be828501f6069497886390e9e0842b38cf992caf19645bc81092cae20fa7ccc603071a04040f68f98acaf1964998923d106a585e2af9694ab9b20fcab6810116f112f60df8077029e1cfc25e8740a85b50b499844bdab9a17a434384bd2aa5573632c832107fe56062c285e90d0e3d3c32c863706423cc4276923d1ff21e0c5bc935902f60df4115958098b7512ca3044098afe4ee40828c5b08125182ad2c3590db5539e0368f9f930219420dfc14f10ae01dcaaf873f037e569433b95cd1f3e539c72d8b42a9cf1b04a738806ab9b17d432a857f2cbe47642d981070992480aad2c6552b9a554a0dfc14f00ee06fc33b8cd52abd3e7e5a48b41169a541c57944c389863e7a0dfc14f10ae01dcaaf873f094606fc5a48b41169a2c8c438863f0c9656943af8b23147629d45548807165e276c4f089d90ad6312c64a89c518ae0ea4b4f920b0f821e7cb468846837f053c03b955f037e585ab21c1ab035a0de20dfc14f00ee557c0df8806ab4b17a42c286b50986175a0dfc14f00ee1d04aaf81bf2bd13d3e7a795a4837f276462b826d108e587c36089e11782575c4ed89951a56391455681beac2f317c5a155e9964a3914594557f9662391459a54e793b62654b489552a77317f49af4409a896102292bc77727f147de11f82072441455e31f882ca1af0d341e250918fbe595c67e507d86060f02828c337117937d631a8df50c713fb615483be9c9b197c6a74d31932a5a425c1cf8b0f563fb24e7c9951a0e41444b649979532112486c444f90f65aaa155c35918f5053e227814e84030f2c2074181859a20aa0a7c14f0e760aac58c8b4b00ee06044cb8b3308f208045a286c11daa2ac4521884713fe25a471a8d1d22ae2f142e549978caa0c848c186550afe47da0c0c20100ee053c39d860b0556290c53e8ab116962d1458c8b53164e1b0476a818115ee2e0c22486c1132a32545f5968923f6292c10c887f1106252c82684e312da0cec4308473112506065a98b27139e2e0c59386c10e762c642248995192a1b5c3ae884713fe25a41b38b330d0e06044cb49cf939e2e0e4fe8846939f0e2c39d8b190d8211244ca86d70eba211c4ff896906ce2ccc343957e935f14d4295941091134c943fc908e8fbb0d642cf42ab84023352145c77702121582100c20116a601dc5a28b4b0d8219dc0a7828b0afe0aac57b888916120cdc3ee94611b4a4e5c31a816109da02040bb817b139e530c3ae94e68fbb01dc33b87dc91132bdc5a98ab114fa290c33b873b29321de41938109281a57a41e482e1066a0b2cab488f910da23ac2e0835f262a2ccc06f824704a6585a155c28b0afe19dc0a7873b00ee0aaca3093970c6a572427696a08557053c33b828b055601dc3eec7791c990aae1c59498851708045a98077168a2d2c360814f0e762c64593844905160aac57b87dd23f61dacb1f47dd948629f45588b09066e1b043ee89f11dfe3c14475932517d615c42b7821910c2220c32680ed1dc11f76584833707ae1124360882d0c961f7436d8993133a22f447f859506c51f765588a4b148621fc45a833707ae11243608a7d0c16222410c8959209a23ac48883a5038642440b642ab829e1cec33b82ab0402053c14586770fba265e87681092b5226ba3eec20105162d4c15e83531612053c39d8b1900ee2d14593844916961b045588a7d148619dc136860b030227c44f58eff1e0a38d4617932517d61f742cd88eb0c9a0d0cb0347dda4ae15bc0f981f5016214dc5c181c321ad060615e835316121cec58c8b2708922ac4521826d132e4e5c0c092b51a7a273c3b4888703e241f44668795044634c4422428b84022c9c5a9814f0e7619dc14593b905571f743ef877905563e2a9dcd3b92aff503408485612b5202040e3817d139e39ec15c94c3039a55fc3aa53b9a81a2bdc0a7873b163201dc5a2844916961b045588a7d14860af419395e92c86)))) (q (q (ReplayFast.packedGroup 6 0x4a9c30a4a73820a0e442ff8a729e63370c1c44dcd8bca3cea30ac0770e6e5b4439587390c2a28dc5388b13154a2c845818add165a15ac6e68af1066e0f5c1658f0511f223ac847835f20ea1b1c86f4dcd8e562c84596856b0e6e2c4c23c873915ba21541288b89128e2b1a5c4cdcb0236492230ac0770e6e5b4439587391e6218545118a9115fa297457d8ae7278611241f0932f0595185636087390e6e185456a8b891ffe2ba230ac739218e0f4436088550892473c2b593c51b9a23aca8a860513e2153c30a95dea39f2b6457683371c65431e5158a9914ca2b5c5758fad14bd3cc603b86c10e6e5b4439c80591e622bfc5698afd2a862bec128924b08f2112492686ff157a04444d083910c0a056c62591ce9e6301dc39c87372da21b048638b0d161e54bc2b58f311205431e36090c715b22a745348b1d08920cf49bd91892ac611cc4818769132a32545128beb1a7a4b9a863c6c110aa11e4b6989472b8a2ae419e90c6ab8b11e4360937a9b9b1b0439c84792b8a11242b590bf2db622f46e6895919762b42ae2cad72ba22e9cae28ac09b9b15ac22486c11b9a250449f899518963ff45f78c6919d64c9436b8df914b22a34b4e8db10c9a209cb5156db95762ae419b821f2db322f44c98beaadaf196c0864d2f88922832654c4491a5e0ccc45e899312b22fac654859e9a5f11241bc837701be084c69756d5840a0112b69c56b2d9d28360258a0ca887312ca218df8a6cb007c09652a78afe195464085f726ca4a9c2db5443a886167ab68c5eb1e77161467785d701223cea9eecb0b16364f7457256cf961a4f7456b566b8f1e59aaa21c19f29cd3cee31a94430c7920be1e88dfd1e7620ba211c0ed0845489608f80e524495b3619e88ea9753189c5d48a82a9cb0cf41e894e5256941de83b8b32ad971e4411886eead9308ec37756c7960e37f456956c596925b0e8c48ae0830f027c00f84ef030e18f2b60d11d0c6e0b840d3808090cf02ec175c40f08220bac0dd8866ad7f11bc267569b8a0e5a6ab5ecaf10d822bcab5dc3cb15e95ae62a48545086a026ab5bc9f125695ad646081e4ad63494c3a5865b2d615acead494270c695ac60bb8638ad5f4f141c156ad8afe560c3bf906705aa2e1aac1c4f5272e560c87656ab89e62922b54c23720cd5a3e36088bcad1b13cc541567f97220b5c2005677839a075c0ae5625946e2a945a194471605586e3af92b4a77b18dc35b93bd03da47b2b0bc829105a0f449df526d802e006493689acabff55147984ba989da2ea2aecd2b5160d563603e851f1be956065948b351b722be2abcd18916954f7623c937ba3122f0c6ee52a78392552a84bcb0507a23cba828cafd2ba23c427cfc75525f21bba699c3d1192a243c95a8d3307453cc619e896c9c87048491f4cff8032006c4d64cad8dfe0e0445e4b89961a2c3c574856b20a1294eac6857f0c6e552c2dd42f789ea0bda39fc58d1f85199603d937a899f162c52944c3824e010a211c0e517010bb60de81e4837f5764961414f93fe21b45d94077837e01dc0a78b451012276462b8b4119ea2d0a142cb790cca2e5441e41bf89862d2c0a78b4f0f2e0a1457b8423037e01dc39f8f310eba1e0c72182ed0bea4764aa99129099e320467f8cac85db2ccc5bc818d0eba2b345588a7d148620943058b2701d61b042b58b8908961e5c7cf8967134227045db8d190f860bb418d887f136e222a7cfc0eb1896341c6dc924329cd390e57b85850d0e390c58483cb05e13cc60df865909862d2c0a78b4f050a01dc39f81092c2e20fc1e4948305e1130e0df93dd029e130c03b873f050a108c7988b79031a2bcc5648a3b14ea2aa43ae88250c163e7c591857f0bea4764aa981b1035603f42299097274e26e27cfc80913b6341c62580eb1f3e1fe43fd92a69f3f20244ed8c4b132a37b436b82211f3d4f760a780770e7e06fc14284c30eba2de40c6957909465604403879713b627844ca89c5178234ac5f493bb23921f0469082210a024f72ac0c6c1104a182c5568a3f14f220244ed899518965a445f493bb2aa608845928f9f88962e040368f9f173d55e657a90bb143e2a34251957915d617d4aa984cf2bfd55e636088071bda276c4f08995138a2f049dd87c30f82348422582c727bb149c8db4f318f062e5a5eac2a117a9130e0848423050a06fc03b814f0e7e3cc45798ac91012276c32c84c3165e341c62596172aa62c8c65d856b290a2c1419b8ffd0da62e72798c077029e1cfc0df828502124f7440389d91276315c41f8cf52cee2bd2261c077029e1cfc9ee84230212161479896170d0e17a4b0d86372d06130c35b501b85624e02331c663290620ea3a0cffd2035108e14281bf00ee053c39f958116962d3c57b96250e810bc63cb86c115ee29f45218b09066e21144ff89fd11f238d4475890f1a32348421195790746031c0fd82f1001e23a48758e54acd7198c41c56258f2e196430196250eba20d45bc81ed0d7e153c79156258cb21e5c36081092c2e554ca418b2716120cdc42289ff1c6a23ac690856b08de58945994741ab02053c5a78b4b0f2e01dc39f874100a6180cb35875d108a33fe4ff8a011dfe38d44e28cfeacd759fc0df5581ad1a56041e48285037e01dc0a7873f0c16180cb54875d16f22e54b2b966b2d1d5aa603b814f0e7e5a34ac083c927ba) (ReplayFast.packedGroup 6 0x473c5874a0d867a0f445348a9d145e21540c38ac305222c3c22495ff141a2bb41c78ad8912f1b04b398855030e15acb69839107264f144b689031342054c44b952e82a721542b28d890d6a054c92284d908525702b69c855030e5b7c148c8550aca1af435a81af2b5207bc04f82910ef21fdab67d6a32ce621540c386010c0a5b3cb708a2f153a29a41e8833d2da657fc1c78aecadc3215430086052dbf5b3c19e96dd8ad61b045fd567395fa21540c388190c0217ac302860b2ce55b6e2b592baada7364c6978ad8ad9f0cf4b5356ad8d82240c483886d12da2f044ff85750aee26dc68e8f2516e15a9e3608abf158615ac862d0c5112d5a8e0c38855103559ce5918a2b15322c845608b0d163a1b041e8833d1766240c4ca8c95121e4c9465c8c31a22a30c41d24fb396422bac5928fb315ad593619e9237231159161c79646ac7b57a4590560d91d60b2a77bcef7059557fe0759165a2ca0b2aaf5c33d17f5572e2b588471ffa27f24bdc2e10101225e2b586c1112e2ed42248ead2a2a1b5c3ca897aab1b03340d2810aaaef17cc9094bbf86661ff45df8378aaa74be43ac542d8d82112460550b595fa2c8458e86c12d9d42464a284b6993f2b845838b4916862bd464f96c2a10737f4568502385c620ea5bdc8510cb2420a164d0b52cd648f20c3c077030e2dec42886591bd620e484882e51e2e0fec0d381ad0c721aec27982c90acd3fd64228e7787962f8a605cc0b0b35334e3608ff496f7061c03b8a5390a219646f58839247a144c28c8cd32b191856428942c830f01dc30a818716922d34529960d0e662dec56f8af3160a0f5c039891d1aad2dee529818716f658342bf8fc92d5a59ca529c61516f601dc32a85f72ad6294c8c181090a3a5914ae54c85863a34325bdc18716462dec5798615030e2c1403b8c851682367e3998146990b061c5a68b050c2a2d245548a75147601dc3af934513e23bfc78281470e7a2c54b688449211a2cbc36b82210ad64fbc847859f0c9a03947734b7b8c2a061c5a68b23160a2d2403b833d16f6583439890231b3e2cbc642856b031a510c53b8ac91766240c484886d1896325449489ff211e464c5db91c720852dee0c38b050c2a01dc5bd873d1cee5b445974e77830e2c8c5a080770c2a2c145a68b7b0e7a2c542248b490ebe0cf45548a75147615ac8e68a770d861b149ef94e5279e4ad43cf81c313e2223c78288610176167a5bdcb4d16922d043af8e7715bd28265049314830f061c03b8b7b0e625b420c3c07716f65834ab5807716f61ccc0c386152af6061c03b8b7b0e661cc430a8fff242e55dc3cb9553028e2b4c57d825108f23c7aaa9c56b15ce42ec5688ae9143e296454683d119ea4f7cb1b847913fe27f479087670eca19344b48e3511d6243c44185c9230e1b1c1d280c110c12e268628d4c96f701dc5bd8b8914a71954aa984c9250e32040e48a5297132dec5c48076ab932f0c4ee42eb84320baa5c4c57f0caa55ac529918322592dee03b8b7b171157165238ab516a22d1c58d8b352b324a9aad7c14715e156663cb8b50a43b1b04722921cab031e5c5a152499b42577a7bfc09f2bd53b967728af09ca356045674dcd8a3e1e4a5c4c1870c2a485cb268e452491199611d9066830f2e240c3960d0cca1854642d60d24a63dfa0c3ce51171201dc1c7873d0afe18540c391832b92042431a84570f2616c4a25418780ee1cf46e6838f0afe185433281872b8a32141a580ff2b3251820c3c4cf030e127a728cb890c2a1d0c2bf95af02121174229879305ca0b8c72895c59f92593aad7c0772ad715fc32a95638bee16ca7ffcfff15f94f7600c956a9e771ad476bc5390a1a159a5c4c07727ba1ccc398960d0c2a367c76b8f7f16522cd458d8ae524a615ac23c82511712510c5674d9f8b0a3cecad795ab100617cca808d9f0bbd3b5e30a93dd00ee1cc4399960d1efe494ca2195630f2e1d7476b93df15f53b5e3cb873128861ccc7cf8aff2a862b4c55e847904a2372c76b8700a7570d249d5556396625514570953b159609445c454438722181408081ed2a253e7e3cb93de9eff1bbc7bf823b046650c42798f9f2ac23ad404c4f9f8f6a3e7aa19d5fd14dd4f7603b93dd16f71cf4b688b7aa7bb2dec30a87430b0a01dc2f793c99e9e200a939c2db05ba0df25bdcb7b16522cd45a3861516a22ad452380770c161e5c9538b1b0e7a49ca953c56b08923ab49e489a10ec61d84a2152738c2a591a5bdcb7b24e62c82710c479158e046c7105273965a15ac30a8b4300ee4a9c39e8b1308f23aac53b86830f2e2c0c5528a71146e0f449ef88452c6e3c843b3876513fe27f43268e35121e21fc380927307454a9e30a8b43249358f4581521d960e2cc4aa2953b1596372caff896696f701dc90e873d0d8218545228e45166229e45568b252a8a2c5ca9d8449217e57fc19e89a113fa4734a8a8ead1e4a1da42ab87a316f537d603e807f09da195cb598df4a43b185452290df8d82431e72290c699ff005c67f50c795c257fcb534fff964a487456b4a45a8662c1a30ac077254e18545a68a4500ee1cac39c8fad95e62aa453a8a3b160a3eb4b204a4580ee1cac30a8b410e6e2c5459184490e722b7c42a96d1128e2c1419e8b2f1592046c52293128c2b185403b872b168e1b0439b87392da24f7459a461580ee)) (q (ReplayFast.packedGroup 6 0x279a4e3c545138d28e600d8a38a9030ae4a4054b1836652c28b1d1632a25516603f945880df0ae4037400786a6001a12ac6c904a949b600d926cad631a2cb5843b580fe0ed2ac9c1db2b2555361a6954ca9f30084a7c54f18afa53c2b76c02125054e6e19b939a9e9f20047a756578bf2595a5c1c07b170552261a49488a9370b94a4d54f38b7e53ca9e3c565278d506632f9418a9530d24a5453538b624d4a981c42b26054ce61729338ab5b02a4055841684ab1e6c12a86fc8f331e645b64f6f8f0a20e2529c7732b59054e0c381531ede214432c8a531bd620e478b8b79034e06b440c86390d7618042798566add71dec3749097a12e1baab68c77b070e1baa82ac84520aa445a9e4c58b17bd4ef658e95c115813dbe0a98f61909e3dba0accf611639054e0ac85850bd6054c9e496d082a705642c285eb0bb2054c0c393d92da2200c06a835104121bb437584b90efe56a49de5583863a28226f1c5771bc54d261199348a7ef57c428394e6974703ac5d153d38c0e4fda0acc153030e05645858b4d16522cd42b593d32b06566442289ff10da5b8eae09189159e2b943028c36ab072cd45a688552b06358458d8057159e4f54b0ed24b15c94f4e0ac8b352c3a2c2c57c83cb066e2ca42b58b4d15024894b0f800713fe281447c88eb10ea26944dd8858a18f4f4cb70509d8c0a59120acc15302b25b8c0c3909d160a2c1c3cb884513fe21b471a90c715a65ba61288e990d2d42760c3815302b25b8c863909d16922b7c19e9395123a246c699926398ae3b2a84ec33d213a16342c596e907a221149ef89ff140a1d7443688750dd65b0c207823324c5427684e96e98f2a1e5c69989032d8542761e8909ca18f0e3c86396e78c020a92b71c1872b0651fa9eac239071e4d2414f829b064a09aa913c3d1123e27c44ff840f256a2114187875d244d35ee0758f0511f232ec816836482b358740a993c502b2288c5488b0514ba550cb718ae682b30f440c381591af628bc5988a9d14d22bb43cb93df05961d7447c86eb1efb084c72a415987a24f1451d8a7515522c8c5799673028e2b2477b82cb0c0a0e4c08888f91caa0d7c10980df0dd605640f692529af70f449e281870c163df42b58d7b15ea287c52c8a8d0f2e400442293df2c6e2b444ff875d0eca1d9c31f864d11d61bac9cb887f0d8e1b2411693d5139535ee3058f7d0ad60f449e281871af65b9a84ec8452c6e27f431f890f21395b9e0a396d32dcb285c5288a852dc70b2c43688eb0f7e4c527bec3d114562a645328aeb164a1e5c6d182cb27be142c47c87671ef95a0e35d96830c715876b0e8152adc31dcc89ac6e90dd655f489a561d830e560cb0e56dfa78a2c7457f8a2f153a29a457683d12bfe0b2c561886d0c0a4c44b22c3931045587642a881b103218149e98394ab0721549425553920e32dc13b547f8ee61ba4375957d047608cca1853d38ee61ba4375957d046e08b4a185245aafa1ba26bdc0eb246235ec9cd50c78472431a90ec23317bd431ea2a921517be20043bf9582a18b1ba484bd57d1df35794aa94e578722458a2c7c39322c5054e2c781530b0a4f6423785eb168e2d340c38bfd0fb32d44acc8ebb1a41054e2c78b29166a15ac5a68b470d822c2c0c3860b02a6587c4fe95c51ffa180457c9645103d054e59a8b47169a21540a98b1b067a0a462b586c12189054e42a86011046054c148458f8b1e1f642c290c71cae28dc5a08b43154a2c841e895812c6e4f7c422863f0c9a192c3ae876713fa4e5cb0c8df5110e243cb0e926d0c6e23a4174816127a5395e2c796d10b1e16fc3ec860b1cae2d243af92b513d6315c6178b49155229d44239097238e3394a3f4e578b1e16149ec85eb0bb2044423787d9030e57a472b875f256a0cf477c4e57947e29e45568e5715963bdc57a8391103d3bde19e8ef69caf2ab453c8a3f2ce62bd46f482a5120e2b845e08e568b1f49142c78b2d0ad62d0458183d10fb22d0c5528a370c16560442293df2c6e27fc4fe87650ece193448790df90d2221c45d88e910da0cf479788eb074643f4162825927e1163e3ec858f218f2914582458fa48a1f6486390df147629d45548b49165e2c543af856b08924fbc95a864d0c9627c477f8f05211a1b5c2cf87fb0d861b1495a89eb185e0f44a7283a30176163a86fd0c70fb2061c90e90df2da7181490950c78fb2061c86396d316921d7c95a89f710ea18049ca921315bd5b4e86386010fb2061c90990dea18f1f648638b49165e2b24b67c75f2d470f4441589f12ceb21b4ae0567387a20cdcaff55c1867a2eca863c7d92afe1b0430092450fb2061cae08c37218d57062b593c511d627c495a875f1596380c57a52458fb2473eb1e8b228fb321540c391b50fb13eb635e86b5035e225e0e581ee8fb35a8cb398187112e2c1458195430d823eb430283910726054c57393c515a61f6457d4fad95fe2c140c38abd1f5a2bec30082909f5b112423c924b1b962b4c4b3838f189632ec5734897ad46225c597833d1b122ecc564839107263eb26c4c3d1120621b464a96751055225eb519673030e225c51b8a71154a0cf46c4839107262bc456e91891c4321b41654d89965a15ac5068ac702362ecc48489290b9211e41488b12941b18043028e211625225eb519673030e1b04b67889707a228341c8839302a6) (q (ReplayFast.packedGroup 6 0x18546c24dbb90a24cc26c2c1530d121a2c33b8d85166a2cb4a5d93cf108e55fc3ae89ff10aa21b43d584bd23122b626c2c1531b0a19dc305856b1b761fec3608b47154a28dc1e8963b279e211c325864d13fe27f464a890f222a437a6ddcd8502a619dc9144d858c2a054c345868921da19dc594963d279e21543d5875d097a361485a48e382a61a243458677143e2a345798aeb220e0ba495787fb0d821b24b5e8b7b1b762be457a90bb07a258ec9e788490ece192c32689fd10fe243c471917ca55f054c576867715d648a62b58e0ea44f08e49a4829b853e0a6c17d826aa0172c14707d00b108d2efe3628a5b10c221fc45c83cd113343f479748739c1e38223a0cc4b192a25b44398bbe86c7226407742f185e219dc34586890e821fec1b18b05285e1b0436386c916062dec5858afd1522288c52e83531b762c1c3cb884313fe27f447c8c95218f0f845ba8d3d1b5a464428592ae9b7736ec8634c318d821fe49148b2c86c71fec344867706a60d8c32c88511bd620e41e482e51e2e0fec0d68d4f18622c8c423814713fe23e46d58ac90c0a2084a6a4c3190a21fec3608c31244e159c35f860527a61dec36087f924532d0c7558b12a44f2144914877b2b0221244ff814711f22084b604c318ef62c821b1c7fb0d121a2c33b860b18620d8c51d8aa9276a2d34174963b279e211c325864d13fa325448791152cd237de44388e905890d8e305867718621a241a986c106c6431c42381471bee27fc3998969244e2cd4915c3671635489e42389fd192a4ad43ae86e92afa5952863d0c71bef2cb47478b129af730741b343638d82182c33b8c3106a60ff43fd87f90d121a2c3009227108e051c4ff89fd0e7a23e464a890f1af61a9434c86a31bee0d8c1e58dab159e0e4ca04436387ae4ad43ae86e90dd6117c9158455042608dc11684d906c6020402080df02f606da6fbc6c90d8e1b043fd8353168e2a945388a3716863eec1eb8a4b222a192c9574d7b91f21cf41a988212b9635ecb6f8b349af737dc1eb8d7b2dc9572e5a383d72d81489e1a988550e6e489c3b9860110aa1cdc41185651b0a1fdc375801905b60a1c11e52278d821fec5a38aa5146e489c43690bd8f7e0e0a6ddc7731b091d0617886770e822c8c59795cb1609359639c96448e830bc4344868b0cee1d0457f9543285e0ba457e83531b7619644288839107a0b941fd818d035a42f457d836712d62f043ba8d65160d42f63ae88511522288c52e860124521afc583854f0f2e1dec58187c1138626fc77f8e3518ae1b5ca8789b725d642f26ddcdbb1ec32bec747c3671c0b25a47474dbb86a638145838797108636ec4ff4e0596160d4c6c2875d16ea27c46ddd3c511d51d0617886890cee38144288659107220f417283c906a63c5c1fd81ad03623d84b778dbb0ace1afc302874127a70cdc5988ac30f2e32bc6d54dbbadde0cdc6dd856b2a8a1e5c424814713fe4f4c47c8dab15853c5639e88189b770cdc3ff896d121627f478a8dbb2d853c569e98dbb1e295bbe58e8b250f2e21344ff8a0510da38d443a913f15ae5bbc6a68b0caddf4f4c9de52298c0248a2702c2f10cee5bba3a0c3370ad638143a0953aaddf0cdc3058c312b962a745178a69166a58ec1e5864b0c9a211c4ff89fd11f223ac64a890f0ae215bc2ca911507460d8c44181f510c1361642a87370aca3612b60cdab158d12f619284bc98630cdc54c8a2b16520f2cb1d93cf108e142c4fe8c95121e30c2863c72b218d37de56783cb1bed43b600b801b21d959be2ca835eabff005c00d80191399563e9c486d6aa470e4c7a650ed8032274a807ce5506be08648074cc387960cdc6d58a5f15710d4600f802106a112f639c87ee85e3054c5a5818706a612f432c82f10d822d14b3790a3223a4e5c78b95552d8208b4ac742f1897a054c5848b33164e15ac5a582f1168a59bc5a78ffd0f2e4fca178c4bd02a62c245998b271696061c66182f09f47180c0f586b885e32d3c58483cb06a60bc2661c65907960cdc2b58853052222f458c88f50aca36ac35a8603159912f60a99523097a2d4a4fac65b24a512f60a98b4b0d921b1c3608b0916662c9c2b58a7d1562290c30584bd169e330c076864d13ea34f2661c6c90d8e330c3b38f9e99870f2c19b8fa30c964abc66188f49f470f2c19b856b1b5a27c44f58f0512d230bc5cf886111720e9487e816d0386171a25ec153168a2c245998b270ad62d2c53e8ab114861dcc23e84bd1e0a23e47d190ed01da19342ce50ed87960cdc957864b2c6e2e7cb1d87a30d0642c27d1c77302a62c240c384bd11f22c9c5588a4314fa59cc5668a53066e0d4c15e8ce121da2b8c25090c70c0615947d152af90fe4abc42d552382a62c9c5848b53066e2ccc2b588bd13d623ac1e5882b0eba12f23a0c7970e81544e076859caa1f1d8c1108be8a9e30f84aff526fa32649ba1d6c77b075941ae428906a97470cd45d149e78b0e279a037c34d00dd52761c694f0a93715b4a4e4d99a672526a3c6d50f1b311e2e429878d1e361e2aa3cc3850242047ca915401a63e500266ec53719b927be98f89ee92634c7c498520b815a482a769d4831da529fe0c28a7e8f7f00f43df532181564c8285fc7fb28f130b603d8c2ca05f0cdc8174ccf8d02333a835c5f720d511f623e90be93d34c7c4f449e7892e) (ReplayFast.packedGroup 6 0x18149358743103126e639f867713720a1430591cf2b8a30c437b856b108e27fc4b48e0913aa0e4430283470d1637cc2348d630d461a9440f907b0e860a3ca9f934d07925a543ae922a9863473c42386f713fe27f42b58eff192a3b9419a88eb18622d045bb8b48850b2144142522b908e27fc4fe8969192a20ac59a8b2924562d324dcd42f0e7e1a2cad889b9068e5644a9888032ac2102aa17c851285e20f24dcd6b910064e9c732834f09ea26e2b5cc58b0b1a18bc31689b917ba25cc73d565997521ba428980808def1bdc5974da1866a36aa4eacac91596391456349cda72e071cb2c96f90c71272ead4911a9373272c4e989d1139a008c48c8037137227544bb879708f215ac7b087bf1e3d21be27a93972b524ce4ade473f8e7e198c437860b239e5714b5c88010b161634b2782b91b4225cc205875b290218cc83e4da18b1a162c73d8fe91eaa18cc3ca83c92cb21d746d0882aad734e9c7e196b8a6531d7c99456b9ac9e13d49cb865708da2a0c26796b9093d587642289ff13fa3bfc64a8b751dc921be437865b2b52494c76195bd056250749d384f309ea1d54aed80990f6921be0e3939710de58740be863324a65962b0ec86f100256c49cb84650e7e198c31c84f30ace5cd4a8d897308160adca0a956120fa0844929822d035a1adc302961cae7b01d420857359cf654c491183c70e9e2e6a437d397038e586431b911b274e200c1de877f10dd2ea637682e30dd11cfe39f809f013a1ed433186212e6e5cd4b9d8ba90cae196cad493a70562593c9c08a7f2696043ab9dc6210306071caa786372b26238c400948107895cd633197370c42182c39f91cf2b8a027c04e87b50c0a46ac31f8ba92b524e9c158964f270229fc07b83c901be5cd28d5c1cd013e553c8d586b6ae6b20b44f88eff1dca5cc619a92d8ab8b57145a6473f8cc65cc404f809d0f6a060cad8862108ca5cd4134961d0e7e025ab0ec34d05724e9cac88755078a08442b4875d0792084cb0e882b2e7327c44f588f918ae211472a90baac3b2cd45a68b1b2c3a2b3ab9bc6210306576c73d8096ae6b18843998bdf2d5208b4ad481c7012d188604e809f0c415cc630281eb2e615cce1c98fb6ae63027c04e87b52b62159c35b865b2b52494ca05466390a219646f5866307ea520c28c8bcf0d761ad4b30860503dd4fa65798af927d22bc2b97c07d00f61e4ab96c3090eb55cae51b8a71154a2e32b94c0470086177ab93caf9066a2be45ce8ace85d726944dd911705d60e8ab92cb0b23122b92b91cb4d168e1b045f557218e7255da83ed07d07895c7e3fb87ed05fe0ca2b8ecb29168e2c6c224953c9ea73f4c0968f52ae370c9414e566f866a0f848528c951a0e25b4b37882cae3303ac0a2571795822ca46028aeaae0b16142eb85d901225c12b8ac33529e15b16b628b06ae27462456e571195a60294581570f87223362b86c73d2aed5c2e399838f244d5c2683894b69de33bc42ef5707846e1bc296bc0eb25ad5c168f6863cae070b8412257018b0a175c0488634adff397c423440385ca100a5e9c2e517a55bf628e846cadf7094470e4e659cca5be431d56f79a1e0efaad8d6f72b615be60be9252ab631df427695b12ace5952b7bc77d27f148ee78288eb0b360d0419f923aaa3f0d044305257868e0ae4b7a951f0f5200640c183c524ae4d2ab7ac7ab056e547a5e9c7931b9a2f4ab79c7871e715bc61a3823328e95bbe03d823b17c15b961c896deab631df427695e52caa3994ad884e50c7a0614b2c56e38e660e3ca2a56df868e4d2c9a68379047604040405591868e08cc15c95910efe59ae3be8a86a0bb1dec82e960d8dde042437555cb872a206aabfc31508294f3623d93ccaa5f05f41e354d58e5644e285ec335217a3d82a61c33511d551feae89314a85f59aca415229a38a2a22909c33528f10a1614286638cc620e28bec60721bf1cf4909462189ea188285ac4f50eb5113623d844c9fff1e547f44f61866a58326c2d10116e9238e27a82b9012d1bdeabf8b2c8c2b048408f8b6e8593054c34582c9160a2b9caa18afd0c2a1bdc33b8aff160e1e5c42189ff12d20d9c57d87310c0221b47048abd07223584352907b11c6014c3fd8baf15a5238e71a88eb0666515434b8ad28def054c86f861582a62bf434486770c2a2c1457f8b0b148a3d8439b90b48593054c344867711c6361416486f7169a58ec9e788470c7e1d74502887522fa2d2417b965509da457411c8df7a72a2b7a164c85105911bde914917d02a619dc42389fd121e32544ff886d0ff61a243458fff0dee2a745178b35297632e495a83d11a7a4454174864b1bee0e8a37bc677108e27fc4b4886d0d120d9ca1796e30cee211c4fe89ff12d221b437b542f8e621ccca9746f7921e32543fd87f90cee32e495a83d11a6618fc3ae83a50f6a0bdcb2a86eb02c218b4276823b0466020404c80fb0696037408885cd0dee4fc2914d17d02a619dc42389ff10da3ffc9148b35279e46243ae8ad928131ccc90a4fff96524ef47ff93d38c0a4abe3998c36a2fb054c86fc6890e5651fc85ac8550c021594411934126b5402e3008a4c9b0b238c6c2900b0c2a2d32805cb231682054c597856b0d161a249da8aa9147629d433b963b279e18fc325864d0eba1d7c3b5887f1692530c17b8099016e296c8054d8591c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a24b278241090e4e5c7d0886f0c7e56a43ca82b105ce21143ae8d5e93734e9c04c449f8c02214432c883d07ea520c2af920285e30a1c3988dbd093e0bc404e8e3e893f0a1c24f82f08d4f2dd45768ed11575127e15b849f2ac21a9c6a080988d4f13d422a95f713ea399224fc34d28463fa2178c2f11b7a0ebc35389b885e336f4143873105e20ebc24f8e3f81420adc71f83091d1e3dd46a0c34f1a813a3e7478f549eeb40e422a80989c7f0adc79b834f1c7d3a3e1a685612a9938fe15b8fe90eb640e421580989b7b1964a17449f875e127c353c68909e62734311c65b245656a22b0ca352a5e325a24fc01b0032441c9da801721de008c234c3352c950ebe345973685e31cc43008053213a0e4c178809d20f61a94aed81332a8d0bc6a5b826b045a3d9c980829e850f201416482f1050e5bd423442fda6960ebc99c85130c710a2e1a38c0d077e05f40c28d0f05810a1e23482f10f5611a414382f1266a188c2b086770d4e0bf418383032e3a38fc42389fd192a1d54050849f0eba20ac1e49381051611b46de4e3f90aa38fa618c3c90e7f211c68d882a8d4f11a4050849f05e2188c15b87550eee3e2c236817d2a223a3a2b0c46905e221542b086a706061cfc3ef87548e7f30c48af46a78ac211a4050849f050e0bc431195db0d4e557474746a7813a215439f95a905520c8c3f9830d26723dd22b0c4690142127c14382f10c4621542b0856308da1a9c17e83070fde3e2c3bc8dbd0cb6163488d4dbd813a0284267877901320914aa646a78ac2158c99a88551b7a1a9c40c4dbd9b7a45e40be808106461fbc18684031eeb3d9c1334e8f9fd2133c04c4561813a21543fa82fd064656a439f44bd82fa100a234c2870c460bc442a84bd08d215841a38e8f0fae3dd420595db0e7e195c32d934b2dee4c3a7bac7cd02121f5c04f9737093e073492b828b099e4a1c9a58097203656a2747c2f1050e158425e84691d1e158c3ef8f75081654c27bad34b068e060c3fb83c5056256a2747c8551d1d3b0e171930e9d1f495c1458c31269654c43f9940d08160ca480d80968ac30bc425e846910aa158474787d70f9a102c04f81cd250e1af4310865b2b5218140878ec3274e29fc04b4e8f8ac20bc425e8469081607347ba92871d1e3e9cad44f7585e212f4234856108161f7c3fb940b2b511fde0e3966111c61d522b0c2f10c460a1c25e85610f2a5cdc3d487f68ac30bc431182870ac23dd41948fa785be3efa7bacf750a9e157467f94bb2bfe43b49da91070d82112419a95149eeb12f4747c85518621fca39fc73f0c0a1ad2618cc2d1f151586b9b84bd8cee1a2434584bc88d3188c1788fa71862102c310925708d2564c04b85612b524d2c80d4c3185e221547d38d61068e0a1c7478f752e6e1ea46184f759eea54c27d3c28705e221547d395caaa9f2cd45948b4716362be457296db159d3e9e17888550c0a2062747c32905a60b741df47f7a1de33fc05293b4850f0bc442a8739213a015c14386770d121a2c25e83250fee0e3c411829d0d3a0c243fa47f785e2215439c909d050e19dc344868b097a0c9402b86230fee25cc71fc7f50d3a20623fbc3250d161a2439c933510aa206434e87f50fee463c71f8299069a2f2e1718242897b52ecaff90ed1d1e4ed2143c2f110aa1ce484e8057050e027419284bd071e0a7414f951b04ba08d4aed8099141b56a427444bd85e20a1c192809d10aa1ce484e80570c464cd45e589732a3612f43fa8f750532153c17195a9010205f488d965b0ad20f24506881897970bc414388550e72427402b933510322f2c0be8f8b10aa1eac25e4bcb9f4e45e4ad49339179545e66de95f30c6d3e9e192873910aa12f43fb83051c7e1a9c5e683c29c7f02740508305231e0f1c1df829902fa325a143c2f110aa3c3c17888550e72427402b9335050e102c4dc855d0e7e196cad483271f4e0b641718403053238fc1df428785e25cdc0e6818310aa1ce484e8623266a0a1c3bc8f8b2b525acc61686b92cb615a42a79178850f5cdc31082f110aa1ce484e8623266a206440d954f064e0a1c14195a92d66071cb3095931002238c108554f8c4211a42b0818310aa1fbc3fb854f0d4e18dcac996130ad220041e29179879228366c18a0d164628ac54c8a6516422bac7bbc6c11ec128365068a2f153a29a4576971515852836506833515762ba45798af1023611e42249178941b283451d8a7515522bcca788ac8941b215450696dd2d4d360e59a8b2915f2349e5d18ace8c470bc442a872b0c461a243458f772a9e30c4ac88d8312e60bf41818d270fde1e245434d83ab8a05f4ac68d3f076a02042b18d831a4d57161a38c0d078e4d2c17c8d26ab231cac42a95caaa9f3ddc178872b10aa3584b70553f804240e27bbc2f1266a188c345868910aa1cac84e80572e1626e4713c773251d1cfe35d968503de18dc0d68f768c470bc4311873e9b7b071c15982a909d20262618d4bb2bfe43b49da93171b7a43ba4dcd3b7297643b471393168e7f2154a6a87732afa50346cb84650ac61ad430296828c47535431097372afa365caa742f1900a188c164c2f1059118965818b05160e391458546238e7e1a2c34486770c1626e431f86250cb2188c51c91cf2b8a5bfc61883c9068e41f2311c9b92b521cfc32d862324570ac492987589dcb) (ReplayFast.packedGroup 6 0x180424d42c982a60b2400e802109d21c949d3858509360bf400c84bd8f66562217ec153059213a49d385850e4a1c64393866314720ae41a68021003a060c1e283c929021e5438284bd04220bf41f691f689d3054c33182c914720ae41a689cd0b0a2f5c0c183c5079239943ca84e90c4e0bf49fc934a8c4f054c5eb81cd03ae008400e860b097a189c3538e7d1d3e2bc273ece7d1d3f21144fe959f1d1f32547a54e7d9b062b72353cb5115ca2be45a394a7066a3212313c25f1ec608443538213108a27fc4fe88f9192a20ac72a93c0897b07340eb8153097a0164313860523565b5c0ab4627aa9e21144fe959f192a20ac3af8b21165a2bc45d18ac689d3054c51c8bd7039a1614010801d09d25ac4300934f0dd61ba431382050d6e12e43884e6585720d3451c8bd703060f140e6858500422f74385870d2902189c24d82050dda180471fc4b90d6d28e6b9b8a38939b4e9c164c66302a6273439387190592162c2c68e2b004627444d689910f2a1d7c04a428b8b16163404b8991135a55843af8033063a441c7a483c905150b260a989cd0e321c9c33182c9139635dc71f8e65038e406c00b93392559399673287950f66441c9db801b21de49b401980229ccb38ac27a8a82939b198c0a98d5b0592272c7328bd72bb62734022877f09ea006c3d98a829ccb054c6ad8e3f8c423f0c04b4dbd80fa3eba6c1d28b1089357e27987b117b9356e2c5858d00892f5e3f58d1317ae1c325e6d07d14fd011602280470e212e9600d80192e512a6e19a8af0939b576cb9b92ad0036006402389cc950f1fe49b74a399fd21ecc00c49cda9b656224c2c48b2dd91fde3c1883e8fd71c448c7870a897b1c9c24d8bdb09791f7e3d88d5a89d3126c2748bde8c5315142a0870a8c471c342a487108ac3117ca4144e9adaa1c4225ec49b008a1c42197c8550e724272164c07f0cae446a0a9c2410d0e054c2c2832f1aee0b22197c6870b0a17ac2ec93d910aa33c440c881d2e02024439587392b5218f454d970502961af43ef87eb174a200a164c2410d0e054c33185850bd617649ec82c9239e4fa4197848d091204442c293a72c9e57f41a78185024e29fc19a907d070a0f244818d07093f3684143432f84821a1c0a9858527b2024431e81850bd65c04ad48a9b0cc60b248e7846f274e593c5c3875b0eba1e54b0e8b1b169a4f5c5a342c98b0a1a1c9ec93a7059212247e180468593161434393d90bd65c0404886228483201412082c8850f27545674241850e180412083038e6e2ff2120c24106060cba1d7ce45014a2b82181c285075e0c0c24f934b0f2601ec80d8ec2893f195c276966112e63bb420543afab620c0c3bf95a9150e0adc3a7966108150c0ea0a941d0606488420595a90b1a238cb30432f865e09041d7828b07920fc49a583ed0cae591c2769373093e1d7439f882b0cee27ac2748c572c9e3ffc422449f89da4dcc9fc82f72c9d0ebe12095b12a610cbe12096e7050d0c0ea0a941d081656a4345911a84830a1c120849f065e0c0c14291cf13721bdc2b585610c521fdc1d790bb16ea0cd41f089f111f221b44758e55097a1b0410f8ade8fef1d74a0a46298cee15ac205809f0f6a5cec31f95a905623ccc1d78829217627c44fb83351dfa0f8478288f910da21d47b4835d007637e425e85b50845127e18182870c16127c35386292ab20f849f18af4860709046de898513721fdc1858303282a1d6c3ae877f24a613d4ad4817d13ea0f2439f882b0cee27c44f5911b11f2315cab088452aae3df485d47f7881609a404f868b030618843da87f70eba1dfcad496b3139a596cac988010e9e0f24108882b04265ce24dccb4d15f22b94acc83352df5261630582411b7a0a1c19786a7130a0c2c18194150eb61d743bf925309ea56a40be89b90c6e19dc61889f5a0fa4e041a68098937302740509561045a58c24c2c60b048236f4143832f0d4e102c04f868b030618843da87f70eba1dfcad496b32cc2564cb2d88010e9e08b41e48211048e20ac4f889eb10da315c422931521751fde345941d2b521fda353cb35148e2ad457c8acf1b0627741ef83dd1206312c9fb8e50865f180402983932cee102c050832e875f21144fe8a01192a271441583e121062bd2178c3351fed090617883af050e127c8e7862907921bdc2b58241056e261433b8f552702211cb2789ff13fa2e1c4b48c950eba38243538ace930b0a1c1d7849f2bb6090415b82f10dee18a41e48f55077e593c19993971cfa18fc3ae89f5159e3944437ce9f176518a637b91cf1b0627545d18af52a722bca1d7c241013a02841788287050a473c19796470dee15ac2b08677075d1586b23884713fe567c43684bd0ebe391439f83e115e512f65a08a3714e22a9485e8af0875f0adcaed83af1eaa0efcb2784f5272e39f43ad863f090f1d743ca951c875f576c15b83af2b524ce43148b8713710ebeaed9397179a02642b08fdf1fd10cbe300873d00a642741c9935b0d6641ea120c2870482127c17883af14721a2427995db065e593c7aa8e7b097a4d3a197c4f30d120a1c24f82f1090e4e5c267886f0c7e195cad48437130a56f4199875d065e27d637b89d5243620a2197cb4d168e39443608c630dad09061788287050a45f41349647065e0ebc51c86892bb609041a68f550572158410842418ab2)) (q (ReplayFast.packedGroup 6 0x215440c8f130c0252b424d978904ca188abc4c2fb1b1d3c4e789926eaf0f1c7c6195785a4de1eb4ac857839e622112bbfc71f2efe0112bc0c68f0bd61762bbfc5891d69485678787cf24295df639c8c36aef75db46a5809f287d371619a8dc4a61f19a49875779a6961174a765777908e5dd6ab489feaee721fc52d86d6aed72144bb5550d9236315c48f886d108e412c1c254e38afa176c2eb81d929c541fea86943e9b8b0f2c83f8dc4aee341f4205576f9b922bd2bb6c5e50afa5db2bb5c5e50afa39f4822881d1dda1ccc393838f01965dacbb6d13317c95dae2f2857d29c6543604f81d91a964cdaa71d43f025a16dc00f867108cd032e2be85b929c6032c00f8be52a1a176a7e1c5ff0b063f0abb4c83b107a1e0c78e40af8ec202babb3c83d0f063c6a9fbc96910da4fdabb2c5f71d715d8e1098364aec3087c3af9208aebf11cc23b8b6e858f2fa43e18a8b058e09bcb03575d9002161cb6a8376aeb720ec41c83f31e355d6652d876ca2cb0f848b25757a6723f82baad4e515fd598e20784110622598ab96d0a72e595d4e4008434aea3473caaf8b930ded5d3e2b6856b16551236010822b2692360400c8133091a4dc2ba6c01f02655d2e3d887eaa7430cec9d057498e361ba2ba3c8390a321afaba2d4370b75517e08383910bfe517c0af574390a220ec41c97418cda48f2b9fc39318e12e962ec812917495cee1a38379269a041c1718080ae731c643118fe6ae6f1decb7597370a921c0c3da80912bc95cde3a98755085e0244abe871d0dde081c51a94df0b125402b9ac8471a36577ab8ec80121b501e61f0831d00f2103a842c3e11b5a0b2c84289f6ae0b38845d956fb841a2004311870d0f661d2c8968018adf3494c377823b046650c42888080a657214c99556f7837a0e12b7ace230f92149cb5956e1abb62c9a7dfc7791f7e1fbab6ec23b0dd53d7e2ac8f5ea7bb006c9ee56db8c7e4412b6bc71d24290e066bc8380837706ec0c7916aad73153c4cf56a7957a36845734381901627645be89e11782276c64a8381253b1d9494e4381992a34f42b588832d4e4c743fd847b0701482e905899ead670c74126916b0829359e6b38382ad570f4457356a7a8d61b1c36496609f673ecc57e55a18e4e37c2160d5a105815a56217849aa03f407c07755b38f121fc2937c7170e152e9600b8ba4a327464cad9926ead07082c13256619106218408f8384acb7037cab6564184720e341bb5631a392331c3e187c125822fb2b0ec33528d5165e01f803b0b2e29a2b09c2132bef037c88155f3889231eaaedcb1908922d12ae5c33d253d57165f0823701010e0696283810dfd56c62da8bed11020f342075593879a2202ac8c7190fd555966ab8d33123955763938e5eaab3342c8a44b639612550c5b18afeaa9f0c7457254798ffa51e2389c7290e2554e6237870eaa5f2c5c6da8b42aa2b0be43aa510f82f6443aa88c26129b7014c14c54b78e4201da914d229151952063af8af8a8af4ce4a2b5463968e347c5a6542f87320a5a65ac73519694ac65a68af325622c12a11c71b175150762458434a81b2bec5818ead15fd378e6f1896ca7f31ff41d2402fa32600bca02532796924c9c58253f788f2372c3fe8bb29de323245b644a988de12a477853e3864e08d414f53d7a3562be29e0c2310dd54e066588081107e0b843754bc9900e2f249dd5373871a5152993ca3b1552511c5a6530fa46a20f292bcb4715f24a5c572523396a237f4572521b8dc204228fbcd5715a946ae88b8b0aa343116c9d38803069e01128bcc26129d5457e24584d2a2b743545a8511b868e506c1f682d5078943b6217870aa1ab2b945a38b0b23422be280dc3e12e613c061f08f01066a456a7ffc6c11dbd3f7631f90d490cf07d44334fc381f216e262dc5ff0afe4d7c082839118b617fc1c88b590212207a4f6c3d113da240a7d7c5fb28553e9e2fd82a49f4317fc1ca4f6987c23da27bad1830eb53bb62ff926a99bf0e1466f94dc9dbf39943fe924a9d8759045824e9fa466506273ec5fb1e2930863988c209ccb11e4128811b1dbe377272fc7b3264d38ae24d87ea9abf2f7c81c823d00fe11926adcae715fa380c55e428b82a60a2c0844d418f661d6a5e9cf11160d28e61c88a62939b580c20749cb9b360062317ce5f108500ce164815300661c7c17e862f1b3628e400c462f82a60b24019871f05fa1e9c6c3868b17ae2734a3142fd8a8e152c3854033850a00ca159cb312a8a1712145c51d2ac900ce17e82c902a600cc400858b0b0a18bc14589cb00320acc1e38bd706161c9424d8fdc851700cc2c6858b05fa054cab08d5b1c56274404b80230e4e1c643ca840b051500ce9d380329473060c4e5c1db1cf500ce0a989cb0e321c9c6bb82fd059200cc95687b3056e1d6c31884f517a627d2019c68b22a6005c88393b3276e43bc011879524da00ca4e5c15305fa0b2434587eb17ae27344e54a0d8c0a5cca4e6c7b3056e1d6c6a084f5008d272e345915305ff005c02242fb85fe0bec386469d8d3a1a8c40c46a786020c1438642fd82a6357c0a982c90a8e152c38580a125a50b260a982fd0591198e5788b2d13ba2b1a313ceff0dba0d6447542fd9abe13cc3d896ab2ace56a431a42c982a60b2442a871f0f4e361c27489cb141a161417e44e985621de43aa42fd9032) (q (ReplayFast.packedGroup 6 0xa44011831d0c2a52ec4bb8037066a4bd45ac89ad154615cc33c9277226226444ff8a01140a04844b489c510ea5bd42e249ad802e006400d829117f243bc01192f516b24c5c302881918c25e9c74f97c9135931860198147131d2fe61a98019002e006c1488023008246b497a8b59262e0e4c77686052a8d2d6630a94bb13ba21b47594991943219e4813484f8ae619e475546158bd6006400b801b0522008c7e992f5008e46b42ee86770ad25f444e9884b13fe3c1471a86152bfe2644427863f16b22ec44d64b598e321ccc9da90ef04a21a5c3fd8e1c9323006c00b80191fa6161455185692fa2274c14880451d724edcb2786431c0d213e30a95ff002e006400d829100464bd402391ad0bba19dc4258a0510ea27fc71a88f91e0a3bfc4278cff0e321ccc9da90ef04a21a5c3fd8e38909f006c00b80191fa6161455185692fa2274c4bb8919006e11242cd859f0c86191432089d110a24cc441c91070eba0cd44dd80e52ee5185600c801700360a4401192f5008e46b42ee97d1008241c45fc93b505fe26b49b880a50e7a264217fd00b0e625f1c40c42918032006c00b804700825f3c00d8019002e0a4417f8cff109e4c5c30a938f13211856148884f262e17fc00b801900365f44a5d804705fe33fcbc293b508f21cac128861526f637744c789a7135224a44859307262a262c8838b5908c65b9230ac25108f2006c00c801712ee246401b87f90ff61b243638383120e24243b98cb7178224a437587010b9210fc10990990c29213e00c801b002e011c17f8cff2f0a4ed414897d12976213c8778bc39dbe1fe492542ff802e006400d82912fa252ec17f9317109e43bc7ff93b50e3e011c6c3484f8522006c00c8017178627444278e4d154615cc33c88732f792f0e39c82910036006400b8977123200dc42a85f710460e3c8838785866a5c1217fc855052217fc68893b50d82005c00c801b052217fcbe594bb1a224ed423c8eed1ac643bc88382511bba2f0c98a42918032006c00b89d305221c7c0a98aa30ada1e144d693b50d821ce487782ff13a2213c630863f266659344c74c618ada006c00c8017285a0cf4bde42ff8ada1b04224801b0032005c4bb8919006e190c0528da90b3650b43d0876912b2257c782834118ae2fbc5da8cb713e2211c6ee8d3d0cfe11cc81e429190aa31841488f0f220d0a4600d8019002e1e144d689d305fe4ed419a829118fa52ea17fc01900360bfa630c01b0032005c0238c6113163f440a94c618032006c00b89d30ada43bc63089d1266a263c6cb878b220d365e19e801b0032005c3c289ad13a64aec1e593172186181468893b498c3006400d801713a615b43c289ad21de1124321859b12be258c5da88ff18c2441c10f83e1265931864af894512b22fbc00d8019002e1e144d690ef13a611247318d61276a4c5c12880b120ca1e542a794c68f0b128ca6a80190036005c02397850f0a441c395804127aa119428a851d00fe2154b8f47858032006c00b80472f0a054c55189d30f0a18fc32189d1109e3dba3c2c0190036005c63089d1109e1e1441c8d9729a9318600c801b002e274c023978502a62a8c2b6872b07c22f7c10994d51caa10dc6304c918e563242be8c5e52f955f3eaff922d8c0248b2be6c33522c95f2e2be8fd2ab070f84ac157c9a4fe4eda916c73724595f1e40986a309b15f1608181ed02ad5f0e33485b69d7b19e43cb8ebd10855f062fa866921c15efe03d82b12889502e3bf940aaf7b4cd44c757bb822219dcbbb4ce98bd233a2bdcc1b50ce95ede2fc90da9eaf199c7ab448d89224dc4010842d0e161c445b9830923a1049e2f88053071a04a4093848d008d5ed6bc69177167d010e09481271396010a2eac5d503b21faa5c5c31d043e211c19a8e3913fe34341248eff11f223ac1ee83df23520d843618b8a950f2a1c5b55449a8923faa940d281202d5ece11c86e72993015426d50a1a14242cc09494c8af631ff41af57af8d6a1af40d781eeaf5b0e1419a833f07120934b0352fd8b4a16da8f9c33516fa22f46e483830af615e48f9476da67206d43b64935a67206d4377876d8a3610ac97e808086af160422d85bb26721bba06ccc95189615b481a88290b360b440ce850910fe21a4036889f126a26cc3b680d901de0d5cbac896c81b3002c05e80d88edb312c2b6859b0a1211243b657ab801602eca4d90c90a5f14bc27057a98afa2ee47e488031aee3f4c22d96f92e395e9e90d956aa4eb482493a527f8ebe49fabd2d017092e447c38c90a9040a09fc6af55938bee47627b3c20b068e102c7b383c707de0622884cc95221143b61e795929c0343b43148e00af47162c2c6804504be40627b5cf6b17655e860109018af3f0c4420a579d81822292bcdc86d11495e6660e91489cc71c7c42a8df11cc600847e8842f0f4e1c3413286a70eb5453e58d8acf15ca2ca459a978d0096372c8a784b2af2f1e9c3f752158ad657aa731c71f10aa37c463e88190c0248547315795878a0efc0e98972a42b126ca5680a124293d167a2974f16395e4e788959b07115e467e28b2aaf1f40c42cf978d963611245a3578b82b20e22bc4c6432a395dfe2b1971ea42b1eb4a634f139e2608cc8344f13aefe5e2438f926f242a3c4a7a2d74f1e895e2621494d4aeab5d5459a577f8e3e01141a596e32efe) (ReplayFast.packedGroup 6 0x5f249f48eff1e0a1b6c2d0821301be4d82be5cb1716362c4c7228b14af933bfc78288eb17d65f1e1ac85a0af7b0f141df81d308155e163cb9304aee71444a145521869a3a9a86dc5f7296a16dc86d91bf81fa025a86bc33517393ffe8e38ce5074a070c7ff8b6c838f4e5c0e38096984f309c9bc4e278dda1bac28e9346990715b4818859b211e03a407191be94ff162c6414a538572435a471ca530ee6389c27487530eaa005ca9088e30b1a071c0d98a7ea07f1b1c81f55ef8b06160404b8461196933fe1148cff2bdd5d9e245845309a558e6b1c8b52aeb7005c13190950f660c32b94c2631fbe1c32b8fc4972e13175c346970496bf119c5af8096ae0b176c2ea85d6a96b50dca5a56f5ac9e5a3e92996778dd61ba411d84630101593e08395ff8cd616daae3cf1b266156ee171823eaa8f0bf43f554558e3a5152986c8012619009605087b1004950be2899429285d54c698f8a36a9b71ec4a63c7b3002d0a0638582810e29354e2c6858b012d02662b98d52812f025c04c409b98d2315c93b8fc50b91026604d8099002d52ee4ed89d9192a315c4149465166950be3a5870a93db27b478853dd82ee18ea9eac6431cfd4ede639863f10514ed63bb85630fd94ece8538c32921b03ac10f8335173a243451653738c0a2ffa9b8c7af0f5a005a999c679167d4cb69758b6ca62f2b441288c4c9fab123c7ea52f7992a2db44358881137a1da496687a510524bd6281899ea5e7536ca1752f1867a2bfa95dcdc324ed4aae0838080a4db17d487051f3848e38728e1cc5716fa211c2e08de893a3180c02989d0a35b470c901519f840a099289bc105220f17e4be150efa4ee307450c4d538cf2354c93b50c382021002093c489024d1bd619e8b7d27e21bd412b9049117941c642e90ab0836167a022c38d00a61cd411c93732692489c376834b08aa01120dfd461037d40f601d803d151d409e38f8727028d3ffe42e816907493f4e347812c907b5d6c658866f07ea20f27b7ccb7128a386c62984b292bb1cc4527846118424d0426d86ad12ba16f278ac335108a300c1ae4d6b8ef620e4374851b1ad5390658b8acb10422b826c9ca8515122ac44108a9491fb3c544288e4d0792171419a8dab11fa31bc47a8b7d11f62ed407583531c822bec7b795c11b263ae2720c8511c813f462f58eb89edf2df409a85911c8257046c9881d072a1c9c0a98f6e9c831124770863f0b3e20e43fc8e409edf2c4458a856d2d1d3c5642886011e2a04d41a983951039393641e866f1f11330e1a983cb06ba39346618ba69da7467c56d4eab90a2353e3ba8d4f0cda19bc32c883b1e360b5c5c887a90eb213dc00f802108663b4a726d6c1164137fe28e85b2858321441604d9788922afa60fc5870bb12a5e37385bc85b316cc2db851d26b10b061f8883d05b20b0432f803285b30fc441e8ea3068e00747c4807b03664bca160c3f1107620f428f8ea3068e4bdc16c8f1d01020b040d9820725e528761a3818920fa102c60649d3868e161c4014977acee102a023c053152d00de80c84310e21006e94e8880802f006c00b8019052256ec40589d918ae00dc9da8047108a1e54ac44919822a2172020c04b2cc900de14895bb008243bc40789d916fa315c4f08bc10032006c00b804712ee246401b91ad04a2404c1c483830ff60d044238533108a1bfc33b85c3038a1e8ca5d8b6d0bba217423985e92bfd14ce69d87a10a661c024c7c7fd1915262e3bd9136931327645be825113c22f0474c86fc90830b7c19645c58b8a5d6a30ac61d09fe20a2020c0190036005c60f804125ea008a020c40b10824edc60f8d97276a1e8c30a89d918ae339442389e510ea2df44ed890f192a006c00c801712ee246401b8041131e0cf41e892fb25a210441d28895131206ea020c6151276006c00c801712ee246401b8841276e0b2c8839687183e365c9da87a313b2315c3ca838b008249dc4c592ab2a6126266348b7d1766046c3fe8341067e48fc2e4404190824edc30a89d918ae211c33b8ce513b6325462580190036005c0238977123200dc8d694bb00821774b9495ff0bc216144e98aa326f240d433f82d11311210630a89e510ea27645be8c5713c22f04148801b0032005c4bb8919006e37fc9da8e4d27ba1dd43c59107066a4c546e488450f2a1e8437a86f910822a8c8f9927725a232b42bd88a49083214c32c807710821fbc1e48a1c9c9b0a4462f95ba9bff18544ec8c571d964eca6cbc0190036005c0239071135933fe1698298983f0a4462e95ba96b30eac79782c3054d010614895bb0032006c00b8047008246b483885e90bba19dc60c93b52b8e27462b2873b09b126b63918c1e8c2b0a4440595ba8b8b2e54bb342918032005c00d85c5220e0a444e892f12e850a4600c801700360a440118047104a26b48778b590c2a4a049da8c618f2e2fe612888451c3a024e4ff87fb012518565ac8825135a43bc30a94bb0032005c00d829100461c6439893b51bfe57fa5acc825135a43bc00c801700360a44011926d25ea02524d6c5c5220e0a4400d8019002e01041c797090e661c9cb2745c58c2a52ec00d8019002e25dc0208919006e46b42e28851276e26b419a97cd2e0a037c98b83930c0a056a4d6c5c510a24edc00c801700360a4401190ef25164bd442245c597f243bc00c80170036)))) (q (q (ReplayFast.packedGroup 6 0x325a5d0d3c51742349478a864324913c565198a6d154253c45774ba195d60f8478a410b8b1217ac408857d2fb607c42c2871f0e321c9cb798395103a21445d087030ba65f8c15c93c522b63ecc32195df2a5227c44fb8f051a7223e443a92292c1e50140858a551572320c56a410b8b0a15f4b798fb30c86042c03c831d0ebe51245734ba18e4e15f438c871f0b1220442c297db0bba04b48f681d717421c5410597e297435bcc3ca8e7b22b63ecc5d0864307c2368a408c09f102106be0d781cd28a12e8657a96ab15a2582457848aba16e19145d088aaa0671d9c1f190329b6f55ecad181ef2646577c4f889eb1e0a315c6db90bb108934965628abb157a190c69241ef9576051c55e41afa8a206bc0f753238c8628cc5368aa115de59cc58052ff893a14ec04f97aea5c32064970881c938f5f6c84a97e29023126409685dc841f60b4107881110a224d2408c20f1fa23aac160801110262044b9b93ab2fb6200c2eb85db06964c8a107cfd10e321dec75585e50afa200c107933b01963f0416096f8841f1c6422d976d01aa4bfc107812d0eb21d5404e89c6b05b1ccc7e84f538b0e008400f85ef0912175c2ed81d91ea5306612f8c18a9bf0d2ca6f9282b0571c7c42a85eb1cc60e54411506b9d5641aac14cb390ada2c8ac13cb370ada2c82c12cac10ada2b12c11c5d70bb6538c0ec943f0b7139963fe87f90ae62c4456d8ac51cca2ce2c0dd33515cd129e4838bc1196e240c4ca86c104a2377410f91cb094e30fa669cb1315d22bec56a8cd3162934be59b8b1115b62b145808b1f1a5e2ce2b79cb3716222b6c5778ac5121a2c7ab53caef0ada2baaae3d27715d9562606e8096a9835a9c57e5459965e19e459c50cfa19e2cda8d7cabb15de2b9c57691438cf221ca778c5ef0e4a12448a1854b2e09042e3a18b43158e2c4c08585dd0bb619dc346868f10025f6c2c38589002e56247ef821317a2211a085c7490e862c4c7788b4710a220745a1846f0932042c2ec867716262b1c025831d072a211c1a982c113fe2c0c4368943067a12d496485513035042e40085890afa17440d7810b072a5164ae34ef1958e2d0c18e8cef166e3bc45908643235e190c18e807915e25f849f6c3c9298240d28d7cb0329160f44a604ef1863a15f45f297810bb619dc2a3801705d23bc43ae92ad16060f448d7840e9de3012c18e8aa514e2211c4ff8a01140a4a2c69c886d138a21d413e94cd20261f0c20a82270f3a078477841afa8a201f40d793ecacfb1cb4b794d979b2e2b028dbc38d2cf9149629291b6b04356f4bdf85452605607e3ca8b90b03b5d0c99c9330afa32074be8881ab00f2144c03581b80962a9453889ff140a34e443688751bb209ec80994cd044e0934778581987923932c03d7432b8e0b94726509d90a2427249ad8071269487e02b829f871e08e4b6b829f05be08e490f5501892e540290ec021243924ae4958618b02f3a847e44bd197a23762c0ac7331be1604e19487f09d470d24608c34b012d135678d911c8093012426a40119d461dec9988c11002206d4b7c58118ef65b5a07dc0fb012d1e463c896dcaa5b12e4a96580fa072206c1ca90812502357c24a956eb01b0e44302914a829f053c4224cc9863a0f446648dd8b0175f6c6bb549f8722527a913c733244e3edc37684cd00ad24d63bd8c11107206d404082e1126a4572c04c7272aed601e3c08839179e146c4c549f593ea41f4107834f869e025ac02c5f717f9600e37486eb1df228d4c00d3030a8a1d52bffc2b90dd25f94981934eaffb4e9c4019039069e116c04b57fba34240e2079c143028a02e4079553f8c461c4480c956f2a7d073e3eb87d50d7e073c35a57f980420074b6a87050dd55fde3d487ab002d5fd6a13912cafe7490c1b092e306ca0cec1ef9264afe31b04362825a8037247c4f894051a7a006abf7c75f13fe27f477f886d12d232545d992e5176e34f494e969f0ff60cfc1a0888124ca2db4bd686dcafd72b2c59897e9823643ba7a5c8451b4627f43218c9516763d2c59b548f813e523abf3caef15da2bac949c6790c864faa6accfc524212406bed85d8888321742208880852f1dcc3ba875d0f2a1eac3a687a90f4e1f343e787d30e96005c0e997e925262d1c5a697ef15f2101452983c504d62f2c1a78901012e2b9414b97eb2fcd240619a8d5912022ebabf7c4052fdb0d1c1e257eb898a2062949c7ab0f52005c0e681db0f2a1d74a8e863f252513161c9829900ae13142669752a46f0cf491b8f10a6db4db44fe57e9839a076c99c9292afcf31745a957e58eaa15143ac4fab8f623eaabf0d7e1068e028415b83bf0616200cbf1c5870b0a144e3aa875b0a2613dabf0c3472f7a5f7e15c97ddafb6200a178c2f1108d5f6e2c48587012d33461f08cd086e34d2c1b885b70a3616e2becc103036a16dabebc5ff072204140ad57d589320bf499b57d39c164a6ca30933a929f1b04221844b005a38d42b68d190f2e348447595d7108607f44fe892d21921864062852d129d543e0fe86c10c82191416392652fa61b6a163d50f0ec60b1abe9c1fd066a581abe8c8112f9f4cc4ba08e4c9b6731c42b6844904da1edc3668851148e2ad45408acf169a1e5c360884513fe3bfc71a88eb0dae1b6ca3181f70ec61d8423997cf0c8a02bc6d99606af9f23ac19984490d9a) (ReplayFast.packedGroup 6 0x554598856b0566166c5f3908190a22d425f3c59106a6190c59d860500665cfc90b42b382aa2ab453c8a3f20522d0c5f3839307222b8457a8335043e516c5a89081162e18142e28b07147e29e45568af5066a087ca2d8b511662297c47d88f5176a2df46348a212ede404c788910b023e2184126888f08ea1a0421f82b30ae63a7c59d5109843e516a631cc6320b540a647395230e3242242ff8d61301e40a4a9f415582aa442439287f4a21305542f994b31ac64d0c02c94df10a24422a6fc3910be64d7c3578e60a21352ccb87871916a217cc0aa8b252212190c59d86870066175c5838703067a34cc852510996a235dc58391092c2d52ce57a833502aa17cc5568a79147e52cc8a58b4329be2d4416583e1214a23e464a924910562c9498d966ea9bf17cc63554b3872617cc0aa92172b72125c2eb85db0cee04448ad545b85960f847cb5323afaa56e424b9704a5ff125cb7652499b5a5f3431f90e68ba7008424b928082ab174c1c88af5066a1bcc0aa91f38e4a124468a8a638e221e548f945d3afb616244008a63249204a42e994cb0e2a081410592ff2eba0dec0d88b90a5ff1bcc0aa524994c617ccc048059103a207c0ae86a50bba126438181eb138d44ee32a85f70d0e55dc61b913aa46f4dc43874ef18bfe5cfa3facef11a290a0e38682830fe939b67368b74a38b0d24a6f515baeee2bd2863cf050b3d2d6e1c78b5a9f67125c3854f7783620b841ba83fa99a745f47724c1b860e09a21cbc80104221b8cbf2428d82aa042c2f9857d0b0e5f6c2b4828d072e5c8493585d115ea28fc53c8aad168621443608f6116a10e5e0aa86f3021617cc2be83971d56431a1cbc155051a15f42c2839715ea2cec51f8a79155a2c945a88fb315c10e5e08585f30ad231f442a872b103a0e5c50d8a5515a22a245728f7715b90e5e12885850de6161cbed8569072e2bc4b5e80a5246e1e545738fdb1fd22f7403e948f09ed0e5e1cb97f70fae07ac60d43978de6161c1cb849d138e1f9e094868f0bb90e5e2b486f32fb61a34a4783971fd2334a1cbc6f30afa16142c387e70bba127429d80a10a921af435a81ed0cea01fc28f83968fcf0944088814b151e1f9c253863f168e28dc5388aa51e290a3608585f3051a456c8cbc85124d5456e146857d0f6e0554379810b0be6431e4288bf89a1b1edcb24814704a22b4a5fcc819126a1d0a146c28d02a92f563798bf8851b15a4bed85870afa0a343db86f317aa2fe656890bb17f12f562c285692fb6161c2be828d0f6e1e5c25ec3350de626e470e83e12ba209446d1864315b50a363db86f303e217449f491cf066a1e5c4228e1d13fe27f4500803d11f223ac64a89c52c1e1b0436391c9218e2d1a0aac10b0be604d42be85850b0e5f6c2df81552e4249ac2e8980907262d045798b3916462d2458a8a3b155229d44288db32a2e0f84b7f8b772f9a0cd46d1867d0cfe27c4072979a82ab15f4bed880102aa3aac7e88851051a2b8458b8b2516921c645a184bd08922f542e28b0697ab2bd410f83352d76297c99788f512222df41d18bd526290a364288eab22b60a340a385c515a50a368ad8fd110a23aac686883d0e320a32686c335028e606418e8d0d0b8a4f0a8adc8511fa25f6c4008af315a21c6418e84bd0b8a393457383c91aae449448f82a110da0844811c2471e21055608581350afa16142c485872fb620040aa8aef15e62b4457c937315ea0c74575864314b22a347fa882d1052577c1e4875f24922bc27fac9eb13ee315c43a884719ca211420a8e230cfe1e7c8b54155821604d42be85850b7e3fd452a8ad715122b6c56f8ae5066a190c9b983e115c240d496c89f113d603946d1886d18ae1e740aa4ff58216456c7fa857d0b0a408c08581350afa161cbed8801063a465cabd91c51b6e0f247aa82b9291e5e54bf152498e322f7cb6a82072f2a3b328e2c213043e2d1c38c8bdea32f0c7419a85bf07c249fc945912b1b6e28246728845123e084c01e87951a7223e443690a9238a0d7c96888a501ca2c828adc57d0b0a4dcc811cb23169a28ec5548a752a2e3c527fac57d0b0a2cec51f8a79155a2c945a88fb38c863c5619a90849b6f0cd46864d25a91e5f8a64bd7db17b6173c63845d18e6653da25ec2452e06408a196c703138d0a360a38b04821717ac08585d10d1e0a3463e8fd12a8e207c1ca857d0b0e5f6ca7b832c851b042c346868f002e17acbed8801097a1c9c399873904ba0cb4428881d051a589a25ec5eb097a204642a92e0897b042c346868f097a1d0c1078810897b042c346868f002e17442c48587097920462be85850ad236dc2c285892fb6271ca678e7b28b63d52085c5eb0afa16142c485872fb615a40858811072a207442a88511b6e325c2ee8091093a15245ee4c97825a47b40eb8e7a9023204408585eb0b12161c3998739065a214497f85dd232e04b2196c28727d215f48e785850ad20cb2408c10b0bd615f42c285872fb615a463e8fd1103e0e54a7b91cf27d20a1c196c811065a2e86bed8801108a0ae43ca97e3291e3cda408d1cf050e4fa4075832d2c5e0f849919730865b03ac4ff8be31e0a0f84bc78b3e82175f6c2f5810b103e0e5412f94250f2a15f4400805719fe3f4463e858910221614aae832d0532084c1038c972f7a2e845678af91fea2c2a64bcdbd2966)) (q (ReplayFast.packedGroup 6 0x5f453f834f0efe071c0d48097267206cc2c68bcc89cb494c0be877f0efa4d2c3ef8a530e9e139431e8a7f0b1a025a272d25302fa1df49a58a53068e41f47c784e5002d1f7eb35922089cb0d1cab388028353071cab384f30c7a06a40c2808109ca025a37ac56b07510d3e1a6834e8b270f24bb1458988aa457a1cbc7df002d0d2e3fc88290b261b5a024d4fd29f5008e302834b10a20d2c0118047009249ac6b18bf88697011c01181531676012458b8b490b12259c1a5930716610d2e1cb970f06962bd22c4cc4b008e008c0a98b3b164a2d44321856d026a2ab453c8a3f01b216721cbc0470046054c59d8b2516a2190c0248b1716920d2c57a83910de22cc41cb88472dfe58ec4fe83c9160e24b41a390c906f2058407b8a5313a6025a1cbc04700922c5c0118b2502a62cec5a8864316921bc4598834b15ea2ab453c8a3f0cee19f433f820b0bb204446bb8b072c6e0e5c3d1888e872f32e4b1b86f513d5082e40085872fb6082c24e85dd0252005c4e38fdf045608cc3a1420bafb60e441058801072e0abc10382b906f6430c1bb439790020e5c108822b0e85082e050809f0b125f6c2c3880102a65b541058f672eba556c9a397e48de319e46bd92768697011c011815316762c945a886430ada2d245568a79147e36b44f8886d2179008e2ff834b15ea008c59d8aad14f228fc8ec80df2f9a2d444288e9e80470d2c57a8023066a011c5a485ff00922ab453c8a3f14e61bc459885730cf2211c47b89ff15c221b484e90bd16a129ce011834b0bfe01240238af5066a2d243788b310ae619e493b88f713fa2b843998fef16851bc657a8335155a29e451f857d2eda42940888c9522b6492433b8b510bae352c29d885123c1008e2ff8b5b16a231ac539834b15ea011c37889031a0e008a378cae11692094498a402396b62d441a58af514e62b8419a85ff00463f042dc80df06be0d84b5d8213043e2c1c5a194731962204c37840238bfe2d6c5a8941906962bd47e183350b02008c5af85bd01be040c1af83c928dd2d7e2c086711e3a1e0c7e782af2fca13da5adca7315c20d2c57a8aad14f228fc5ad863f1e292d6e1a58af50bfe2ab453c8a3f17ce16f2539c34b15ea17fc53985b3271e2d0c0238b490d8216e406f863f066a2d6c5a8976b28322cc45dd8b3a96b70d2c80d8af494e70e4c1a58af5066a011c5a485ff0afa15fc7db8b3116762d0c4bdc6c117750d2e2ff8049020a04cc1a5897b0b7220042c08b5b004525ee0248133069604141c885ff12f620041a4935f186e025c28d8a730eda0dfa539c235051e517c040497b820a0e442ff936924a22d6c11a8097085a115cbec8080869717fc00e801f0696160c7e18fcd26be08e428d8b5e826704141c885ff00b2517c73097d70396316c64f813314e60d2c231925112f60dea64fc57d29be392262dd7d7072217fc73081cb1f8653b40994a1da306382c984875282ab0cd43609040809345f45708047169209440248aad14f228fc0aa84091cae2bd2204ce2126290556024882515c2011c5a4825102aa2ab453c8a3f16861b0405287a10f4623ec57a83470722316c2048b3b17e61bdc64f95e919b20f241bc8377293e03dc6878a1d1a2f0274bde4cd98c8615b4b7f882d0cfe27c491d888e993f0d1cbbc925098b728fc53c8aad00922b845a188fb15ea011c5a480a50f46094466c8b3117e62cecb2f815297e71b0493b8bbb13fe0cfc1a0886d1c6a0e247218d1c91f70cd4884415580922c1c1e88047026a0552204c40902a505565838ae116922ab453c96c5067a094470e890310da1e843d1890f123e0e940dd841080932d440aa8b3100922bd44288e4880932d44428804891ef38ec5a445179b862eba024c15516625c3457083530c0e011c5a4813521122d0c64f833504a223dca1d843716a2087c36084a302be2c942258c5b031a375c0768f8916f223ec5f99483107232dc23785170092472a62dcaad147e220c823887d17d2013c68b48f799c223dc8b0415596a2128c0238b49026a16fc1598af502aa551442888211c82094457a83350706240c4b686c1126a2d0a159c8510c0e358a0aac15506a6011c4288821193e057ebb483f3172a3c7441c41558c0e1cc475c4047808e3c144ac8c570566055459881350c0a21445a8815f164a55141d48c5b301a4d0c57094b300664202a59cf0513e22d0cb4f8d3d12c621d44ac8c57155a29e451f8b072c2e0f44423864b0d0621fc440888b11820c440f2841298b72c944f88af516ea0f843ae9035167600ccb38415f856621445a8860502be53fc57a415f9de2011c4ac8c6902aa2cc451c839118b6041402c8b3b2966056a023c155008e2bd451c83910c0a6034638805914e6011c57a8a39072218146388059301a2d0c58b8155164a5514224859f01be057c0ad81eb026600741a58a6ea967044450c404786a60554598804716861c64a598b252b3e2cec3028eb91ce22d42acfc033141a485aa94c6051f6d52ce38c835302aa2cc42ff8ef11d7252cc5a85081a4ee2cea023c2b3008e2c9484094ff9de20d4c0aa8b31296752cc59d86792b3e211aa59c5ff155a29e451f91d917cf037cbe6404786a60acc0aa8b31155a29e451f859117ce10dc2248b170c0e52cc5a88e71167600cc90b8393008e014c35994ff2f9952ce42882b297cf) (q (ReplayFast.packedGroup 6 0x6426387730eba12f44dc8c2d147e29e45568b4915ea2b841288408985b12ec5eacbd515e512ee5ba921107c227ac088873f18ae19dc4228be5097512f660a89b9097a42ec3cb833514ea2aa451d8adf0fbe421225ed51d0fbe12f45ea4c15947e29e45568b5100462bd45659715164930466ab8ade97f3037c088815a97cf05d473d412f95de4e6c58040d781ae04ba5e6c63f0b792ee6b0a85c71b62046c55f4b5f8cd6436a5adc2332de23fa4aab8268952f08cc1084919977221dc04b44c7898e0d1cb71877d2dca4d2c00c92530ef61dcc3ae88dd3016246454b48158d6e205435d4a97837e27d43cb884513fa280464a89c514ff37f4539cae515ae4de456d49f5969a2c8ca8b945927d5274e0d181e92ee12466083866b0bee2a5ca0d48dd868e0ae41198f552aae5ef2263c4c70032494c3bd8773020e1d7433585f7123216f48dd964f056a1b9ca4383c910561cfc4f889eb28b221b462b88dd24ee4c42263c77b00321dcc3ae84c712330e3c11c9529244d1b8e5a88b35169a2cfc4278b1a898f0ad437187df098e190c46e44c7aba2131a46ecb3b15b61e5c04a47dfaa2e2c8a371c8292a3a27c44fb886d10ea5b143cb8df7160912ee3cb945887b32cd446e8ace856b2d34b928dc32c5d06febf58b3a82f73bac7e48c1081fb13cc01240dd9cbe0e5a00cc77b01ba1dfc92987730eba56a4098801909760f642bf919b2cae586437187df11ee005c17480fd15ee2d4c53e8a4315622c245a58b3316322b349a2879708f227c44f589691c6a315c66793cd0e0235347a1932d03fe246207ec77f2b520f643bd87df24a603740df82b5012e05ec07e8c8123b21a841fe910e856b1dfcad483d90afe586447b80170fbe1dcc3bd925301ba04c400c919b2cae1b8c03b875d13a6082415a49d39a060f6215ac057056a0e646c042b58666201c9588797056a262456948f7ab525fd23efc77f01ba0f64311c1bf0afe2ee431146e38eba2d445a7933d160d188e7e480968627471c1898f6489cb317c59743d9897604c400c877b0ee60374929818d0eba139451f8a79155a2d445928b4f16922c1c639882b10520f64325887f1016276462b936316621bd4974458d82f6025a272c019026213945a58c7300321dec5a680dd182a2c12272c13101ba139462f8b0889cb1d743b9877b02623e7c272458ba69203ec1bc44e5acda2d4a263cafd164a2c8c19e9648897704c43bf95a924a61df43bd87730b0a1a1cb0c86370346215ca0f4321845a57d215ac14703532b446458af280331dec3b981310efe56a406e860b24a606343be875d0352131c15a84f30e9e1d2c190801905d2098c25d85bf0b0a1a1c5b987150c6e159c7e491790e1a11bc0d186b72af61b8c2f6821106665554ad192171012276c4f089d9192a341c4e2894518ae2df494e92d103de13946f48ad315f62b9c0758cf889cb583c01d811309ca2a445698afb15ce012c5ce84b3087641ca272ccd5028e2d54546889489770064131858a86430ad43a584f3098e06a401081310efe56a4929877d0ef61dcc0f4868b284e16147f3820506422f7c376870b097212ec35b43218e36159c2c642b583521dec3b981310efe56a406e925306420ad4272875b214e162c344863903461c5429d858d90ae1aea2c5c0211fcd13960d487b12d62006215ac2b51a81131e0d4877f2b52494c2bf9619098e4f74260c4c10031131e3bf95a90afe58640d48021284e1d3c3a5801904c6131c2d985e11fcd131e90d86e72df608420d4c77f2b52037492981a90afe466cb0c81bf012e05ec07e863b258646eca13921b1c5506fe2bf84f508b606fa0d4c1310efe56a406e81a9012e162c9cb84f522a619dc343863b2e5a1ecc0b084c7099e486c38744c781ba1dec3b9846f098e2c9c5999799108d131e3ae88072eaa5564b058b2883531dfcad4858d24a605ec31b81310cee1dec06e875d1c4a2d4c9e78b0882631dfcad480dd24a61dec098801d003e16340bd86372c32436c343868b02a61c6475a8e2b1006400c06786a507fa06da098c77f2b5204c404b858b272e13d48a990db02a61c643538d4082630374929877d035204c41a48233268e0e4420284c702a6041cac944c784660d2440187192e523bac2bf84e5279204bc1cb81e903b906a63bf95a901ba494c3be935902ee564c0a987192df6200c31984c70f62525c31141318efe56a492981310afe16140a9871909ca18e4279874b1c023b3480b81a90c02081400c86ed03d238fa272c68b0d1218b4263c291098342546a041318efe56a4929863b0c6e5864a13874b0cee1a1c00b81a902a6595c09895928353008413197388263037c06e877b0eba04c49e88af88263211c19a89ff1ed221b4ada40dd81ba130401940dd83521a2c344925302fa1dfcad480170fbe13d41a782b70e963cdc68989f507925494316868709ca1dec3b98677098e2d4457c8b530262037404b954d042608b4aa78db682632cd408881311c2a2ca42fc91d88fbf1344ab0863a89a339eca678bdc898f1d7427a874f069e30c41e244c1a4a605f43bf857f28c20b2631d84f5036b0d3c40141a9a4a605f40d48a53036a18e4279874b0ef61dcc3bf8da505921df442b81ad079229fc272875d185a1ae42b384c1098e134465a870b0dda4fec1098f9115ee0cd473641a9a4a6) (ReplayFast.packedGroup 6 0x2c1c55e8b0515ce4b7c42883a12b9e2c2a4b7cabd15f6053c57e8057160a054c580856d05662bfcacd847917861724569896f2e16242c4ee8ae69e9b084c6484c218e562ff20a7c14f15a6308458282b30bee257457d8133157a2f0c57f8edb8afa593cbd44c21960a053c5698c21160e11a45734c219db62b9c42a82b30e562c140a78ad3208a308457f8afb02662f0c55e4edb9d562c2c582814f1d7f2b4c1288c7f94462a4452e8408829f053c57f8c7f1d7e2c1a63fcc7f071e2b9c0a78aff2ed62c2cae78393157a0e84582414f98fe0e3c9e28393157a2c141598733300a2c1c3cb814e98ff31fc42a82b30e66329457f8a4f15f62c145838821157a1e5c42293f713fd31fe7a682b2948b5da4bab9330856731fc57f8a451d562c2c1598a23152229742fb88551db61ce41978823157a0e3c3c28ae69db7291442a82b30bee31fc7558b0b160a2b4c12891090e6e3b6c41189ff251621b457383912f2544265828b03056617dc63f8aff0d822bec23c8ddd134e24a49838b011fcf15fc8ec956b0caa574a76dca4510aa0acc63f8aff108e49dc8844c7f948a3afc63f8ad29d7f1ce463e4c7f85662c14581825118fe19dc99b8be508de044468e9247135131fe5828251056617942be8b0318fe04442ed846f1a3a2f04500884698ff2c141288f31108d29165828a4516162c145838797056641ac58288212e210ace582815316020acc5818afd0ada1b045118a9114ba3b6c7558b0b0c863afc4148d3d2d3e1da44418881247627fc8b48847108a19fc63f4edb957a2bf42b68b030d82288c5488a5d160e1e5c42295f913fe27f45008eff1e0a38d44758a25138a34647ac950f0b3a166c07482c724c90ace0a98afd160215b458182b30be62c143608a23152229744108ad32bf22c1c75588551616358c7b08ae685672bfc5828b0315fa054c5808edb15f6181c33c856d0d820bc457383911fce0acc5854fe7948a1cdc42a88229db719e43608bad1db6190c3cb8fe7161548862ff881e90432c141978b070f2e48845858851213a211494488210e6627fc71a940ca4430cbc30283931f6e291229ec567013e14f4a0b4fef84323fbc8fc4531ad3614c2862c719218a583290dc53705de222a903c553096d4786751837c89af1d8c10e908c891b17bc1528055211638f4392849109ae12343519336811715b430d86192f5605ac04584e09d7f2bf4321856d13e23c144b4859b086e112457d91e119e24f1c75f8afea3c333c433c8afea39708dc78d5161a26e3ea67d4823301fd457e347812919d1456e326915381d238b28a7c0df2b11443e40589db192a192cb498dd2a2132c0433b95c2a1b74b349b350c3a38e3c945c650818ec60f741109206a0eb4efc41440d9989603648185041867603941b04fef8ff21ff44e74fe79d562c1a7f1c8d504b5110685786d90dae08642204fd38bc233bc34386551fc655ca7e6c5e92e113f0e2fc85b71d4a03e27d7c5670a761a346a44f9f81fe200a5dfc03b177d337683a8cdc858f01ac1634f67ab4e453a7b2c57528f122ae07488aa800b0014bac4cdf866a337a5dcc5bf17713d8e07f90da9e870cd49124eef9d4650ca5afc0ff16bd174601085d09d6b0084a7b4e778b0a5e8a736d7db2ba93986777834e952f0d2454b45838b0e5c7a086c669265503fe2c0810c812f03fc04b417982f2025a0b9c173012d05fe0bf809681eb03d404b40f981f2025a07bc0f7012d06160c28096819f033c04b40db81b6025a06ac0d5012d03460688096821b160c04b40cd819a025a05bc0b7012d007e00f810c8313007c0c4418b803e062a00ec01d031104b600e812c9c872b94a578b1a9c832d445728dd9163538fe5608ac5206a2b3a71dcadb0c862b5a710d2532fc937de0758f009b87077c35b4d818ef61dcc1b3967916a535c611997da93eb04441c444458ada19042228e94898f15b432085011d2912ee081866b1ae10d9e00c92530ef61dcc3ae84c7185a04bc25d89f515f22d3459f8b29166a566433c930513fe25a41b38b1b2eee316c08881ed1ec530c647c93a893eb3054bf3965d13e92e861098e6e897730b43999577025e09b426380190ef61dcc3ae86cd09762004bed81f1045a36046188dc326da2e826e1cc31278a573c4158e6d13e227ac4fb88f910da315c43a89bb207a1044207822511924c826c0caf9169a566456783351c3a21141238be304220f2c15c8b0a897730b4399877b0ee655dc26384bb1ea606d46c08b0b2c5e2be473b8ace9b03131c61685eb0e6655dc25d8f53036a4f143ae95cf24d112ee61687330bd604bc3bd8773003255dc263877d0eba12ec37682131b8630c46c088029b872be459497271b4b0cd48914d81866639b26bdd727165112ee2f58465003e10a49ec8fd30bb504be6168733098e494c6bd812f2aee1794065976d0cd641fc8dd412f985a4e3c6c08c2d1af6131c00c877f24a61dec3b9875d0cd617dc5af85b705b2037c0d88a530dc64f147b4812f097615cc5764d81985a4e3c2be85691af6131c00c877b0ee61d7437184bb9b022bb425d8b309b03360433c8d5915dd360642389ff12d22ee26bdc7332bde3eba67cc1ad0346294a66cc023159532d606f9030993f2b6cb258b3898b73d1459f95b5159e4ae459a4c3195de42ecbc48aea92cb190c4b24c2d8ef6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c57f8db912c623fcae794c098d717dc5ff4623829e31ac38c97650c45412eaf7942a8c47188c5738b0b20ea2af408e8a23152229748254c6ba0ea2af43118ae7023a288c5488a5d18d62c2c825c7852e6a3bf48258afe98d7053c63587272ec931ae58190750c46053c9e1839514ce44242fb8c6aa21341d455e862315ce2c2c88489f114462a4452e80e715f544263118ae7023a36b458550c3848e30ca676c21319d941d60a78ef115a617fc3118ae726e62c1c18e8fd31616214447393c31b6e0f24bb44fd3823a288c5488a5d1e29188e0a786231de23b3e51c81328c47188c6ddc6691b75188e0a78e631d9e0e3c9a08b0b1fa61c647eb877f1d9e4d041c7814f1cc62c2c7e987191fae41d437684630bee188c0408b012c9e15f457f959b21dd41d62fb837304761b9c832d4370b793f5e3759677047608cc5af4487863a121c46c88d7196e325462b89211052471c672938b241e3f5a243c04b0e32376470d8213048e1bac2438ecc9fa72b4c583831d157a164408e8a231522297458193bf2c2e27c44f989f71dfe34e443689c510ea5b1c4cf920f0a563b9c69b8fd3126222040258b6d049a386a7e9c54f023a053c2a9850115f64dbc71e87fb2b393b9e0f084149d9f053c5338afb1cc62c1c55e811d14462a4452e85f72686452c40e8ad310a20c740258b0b277e547483a879d0f3e27c44f989f71a72271443a94cd133e10547118553297d047608e8afd0c7e053c5118a9114ba3b3c4288b0b1dce2b9cbe680df0596564c8dd886d16022bfc6e492772b364a2c7788ad29dcf053c08e8afd0bee3b9c2be964f1fa6406638c968e9fa7053c08e8afd0bee4d0c5ff8ee70c7e15f49af9019157a4cec21b8ecf15a621445858a9114ba2c0c9df91831fa62c04324864720ca27fc77f886d0dae1b7c3fd86c325ce044c1c25065a67617dc5ff88450f2a287280cc5f712ba1232773c14f023a2bf42fb934315a63b3c4288b0b17fe2c1c31f8a2315222bfc77384a312ba2c0c906884724ee19dc58093970afe47647cecfc9012d3b9e57f8ecf029e047457e85f726862b4c5ff8b07063a21445858a2315222bec0998abd2b36012c8778b0123b255ac06f8437028222bc4568945123e41947118d370aa6193a767c14f023a2bf42fb8bff160e18fc801881911ce2bec3938ad31dce04cc55e804b1ede566c7ce85bd01be041c835814124062c2c457854f277e3b3a7cec4371f3a16042338ff580fa14549014f9d8096593c2db920301be153c8eb81409edf17dc2be933b2c9e480c28a8fae9dcf047457e85f7029e239c57388190e4e4f0c9e28ad317fe2c1c7738b0b2ed20f246424ee7829e047457e85f710321c9c56988e716062ffc93f8b069c2f17fc4be4c53840a08f2159c3c9082504762c8814f0566398c583811d0e4a28e43008eb91616190c58083a115fe550cacd8de513fe21b44b4979318a617226f2c14f14462a4452e8f25238e21146478b6d0f2a107c00d411d829e0acc08e85eb0c7e36ec58586431602161434385d7092e37467518eea823b053c159863f023a4d0c1c787272b42181434f885100ae2c2ca8486431602354c9cb8bb59d46200a08ecafb15fe16440a782b31cc62c1c569831d023a1c64c06921d157a012c5da8dd11bb209ec109824717be3e743764dd1829e2b4c38c980d157a012c46f8c25096611bc9404bb5829e0acc7318b0715a61c64c068abd140622bc0258599023605025aec01b16d9280e0258cb71ede40b46ec411d95a62bfc2c89543029e0acc7318b0714462a4452e8b0308922d744288b0b0c9a192c9df8a771ab62ed44e284d70dae5b1c440887f0f3e2db452d86831e4a047470b8a029ab727cc500969f21852d7658182b315a62bfc4a38abd02360acc6ad8aff0b22550c224814f128e2af4025896f1cc62c1c5118a9114ba20840cf8b5d12d637446ec88d9132a135c77386da9ba32bfc5488a5d23d64b9a6adc63f0c964cc45854b5d809632dc4a28dd91bca41942a992e692df045407188218b3e4ebc0a042b3829e2b9c159871f0e321c9c5838b0327862b4c93f831d1616214472683c91b6d0ace5738a23152229741598aff0bd63f445858643160233bc088956905950ace4108605157a0acc57d8ae712de2c2c42893c5023660646e8496f8b22356a410c2b30b7e2b9c0a78a231522297475c8b0b0c9a192c9e28c7f0596516c12381f311f221b438690190f2a1064b308845204a26ea159c6011d720acc58543a18922161434385d685672b9c0a78a23152229749e2840928b653c41238213157a1c343ca884525162b4c1c98b5c829f3fd4159896f0e622c143008797029e21144ff886d1c6a5ba461b8ad2829f25bc30083a112de0acc410814f1cae2b9a0a7c96f05661cc40a7815306a630b4c014ff5960e25bc686c855258d25be57d814f02a62c0457e8b0512de1bc457f496f92de208430282b3160a30845838ff515ce4f146864ff592de208456982b30c0a3084583831d160a094457d8135029e054c5808afd14462a4452e8e4910a22c2c3cb96491fea40cc78f8341067e34f494e887f08e6216a4b7cb0515f6053c57e8153160215b41598a231522297455e805712de17ac6108b0707425c2c569804b04a2386c46c8c4b192a083c5858643206a0f8c64186c9067e25b21d0c2b31842) (ReplayFast.packedGroup 6 0x2b94b0d89f1065b21b4196414b826a16fc0a583d1079e2a0455a832d10da247c4ff841519ca471c03a916a865b0cf41c18de9048e04447d5825302ba1a940f5832d0bb9052e207891f123a246c4368c95121e315cb0d8a81156a0cf46f48ba11e5d007e01181350bd616fc146801f029611dc4288ee525121f6408e93c5105e2b4452c8a8d063a42944878e4d0792103c1d2891f123621b462b838517434b444228ce52f3920be813811c8fb321442e24477803e052c417872727d20a3419a85eb214a007c0a5882f0e4e0a3423b93e90bd632543ec93d90bb211bc0488111025237244838bc1274e130c2498017056e57943ad875d0f2a2dd4a3147d99a0e0cd46118c95004617ac33b884713fe281471c886d0fb221d401e8b770b6a2d046d690bd24925f342ca91ce8fb338d44368b47169a348423791f50bb511de00f814b105e1c9c9f48023023a2e845a38a47156a2c6c5a6962f0fb227fc4fe847708e621b471a890f2d0234625d0c01f029620bc39393e90bd60a34ae7811d066e008c5d090a50ebe32545528a71146e2d04924958102a63d2c590482f803e20bc6b9c11d2af6357e0a38fd2905f0a3400f814b0e8617acadc8803092e0ccc2eb85db0cee1a3ca658715048e38e20a5c01f051a17ac7e89577029620bc25e9646905f17ac146801f1fa2008cabb814b105e357c7228d73097a2bca6b9c82f17430cd45d04d5f95e22d1c54d8ba1a2aa2dd2417c4bd27d226e43af8add08d22d0225ec5832b71052e011811d278a55ec8aa92b50ebe56ba00fc28d004617acb99801f1fa2206425e97090b0612649138ba1029618fc34c94370bb2044409484c3002e4f0411882630eba5ca4a9a8ecd066604743ca882f1ae600a408e8d5f1512295477b8ae49abf357c08e482f95a220bc57c414b9fa217ac40f8583051a5c2424c97331e06052c06f810301f21a3ca5a8017278208c4131875d2e5254d476683330f2a35cc04a8ad09ae704747b48ae51abf543489f4ba1803e17acb9984bd0b060a346af90fb17bd2e6e0d883c2829717ac2ec814b102912f62f58fd1051a4a8c25e86872e0219540a944bdaffa12f43ae9134803f17acb998059051a008c38c801f10a2204c1298111185a0a346b9871917aa17ac4dc8b9b07c206d4401971d08b60ccc31f8ba10ddd35ce38c89b9051a200c1998d7315e6592c5684d7382a63bf471d84690fbd2e6e08e957b028e0f44af042539ae6176200fc7190bd65ccc02c828d103a4ae467785d90bb61a340488d4b093a008496f801f03da054412992e9173656f495152e98eba32c425e401f8e32055c35f81b3003e50dc9518c2d2b794b7e2b3851900fe2e6a95cc5eb103a0a340a592b90cee514435e853b27b14ae62f587192e662f540889776a5633a2442352a3823a051c5ea479b83be1af23ccc79b0f3149ee9b2849ca4d32ce49128b2290e719dc439525182a25d1a923d56f0dd9489e6ce8566a44b190c65c4935802224d28ebd53f2056028404e82631c565644884c429207140ae815953e9907190c64150a9ab4248749415075958a03ac58f4fd395e22bd43af92b513ee21d41ce8af515a2573c6ab4e699bfa39a4982482390aa17dc41140d98c8603626f2c0751bc93e0e413859a9e034ddc4164e6f821255aa6fbc6491f05379618f8414946315b42248a309aa3202c62c93049a77199c7814ca796c2176a63fcb610bb6175c094954696c32d84bed4043892e126402141d198fe074400e4c7f81a607440c44c418bc212642eb4bff90fe02bc11086de814734ec3d080a2889f01ac28585030882416c2274a8788921fe46248db5043e088410c904d10f221fc28585050b4612dc075804c94bb2b9c08e8b09278a43c2311c807194e292a2e9c33525a1121e3d08c40884717e42de43558d82265464a896d19ae0d54415436987c240d20bdc6d32545053e4289002823b2ffc583814f02f61c9c569831d0c462bf43928afb0e322c0c22483691616214472683c9081e247c77f811d0db61b5c9e1875d2e8504760a7817b0e4e2b4c5ff8b07063a188c57e872515f61c64581844906d22c2c4288e4d0792103c48f8f05023a4eb21b4cbff160e053c0bd862315fa1c9457d87191606112408e8a8682f7108c08e814f18fe2c2c6a88de502f6124488f87f50e221e54bed951d0eba5fe20bdcc7f08462c2c5ff8d511bca49ec0a78abd160e188c57e811d14462a4452e8afb02f6381c42388450f2a3b3485497a506d208e47758ad3160219fc243417b8c462bf40a78a23152229742b487fd0ada53c45808ae7071e174c0bd4de5957a2ffc583862315fa04740a78b03277e37dc573848d15f611245434d518c462bf42118abd15fe566caa18bff18fe2c2c583811d14462a4452e8de52fde381c5814c7f88462af43118afd1d72214430096eb1c9a2c0c47e981d15cd108e2118d5115cd108e2118b0b0c4f181475c4423866a0d4c5ff8b070c462bf408e814f0de6288c5488a5d1fa62c0c9df95cf16ee49fc7808e6f13e227cc64a8ad301ca108c10c886d138a41d4aa18627215e4adc468825b18fd41d61c98335029e17cc64b90a49fa70cd41a9862315fa0474ae7882d1cde27c41098f050dda10dc7e985f31bf22bfa7e9d7331fa62b4a5ffd07517fe053a83ac6051d562c2c3118afd023a053c55e8e630bd6)) (q (ReplayFast.packedGroup 6 0x2bbc62e8bd50a664d8cb438d3707121e5442381170cee4bdc4718af0899f27645be8251099e408457644cf93b2315c64689e1178227645be84cf022e044c08889e510ea276c6258251151a287c52c968707061fec19f86ff0d2e11bc29a84df15d615f42ef44df9a6e190c81890b1026e5e7a267c2510711106e0658af715762b445468a1f14b2106c267850115f2202c4ed89d913ca312c64a892d18ae21d43f38aed20264bec4238a4119ca5a1c69b8677108204441c283890ffa0d04126888516da22ec440885d02d6191c26f861c90832a3450f8a5919d22ba46418c8715d51f9e4ec8c690fbf046c50c450188362aec28097e915d914060658af70a022bd456884cf08362aec5468a5918ba404c3ca879f0f3a20244f089d913ca32dc62b8875108e290433b808f119a1abc574804b1bb2533470d8227048e1b343a4870c8d5f124467491b30e291406267841b01962bdc62e87b70de62a3452c880913b2315c520850105ea369a280cf113035133e0658c8915ed106e0658af715a22bbc2678c891576046c57b8c5d0f2a2a3450f8a591766404c1c487fb0ffa0d0412382f51016276c4ec89e5132a315c63483a910ea3c942e48b6d111611bc42e870f083647ac57494b70e362bd4578831d0dae388c05744cf95da032c57b8ad115de317455d84cf1dd614042f48ae88a030ccc3ca8a8d143e2964025880f13c227644f28cb7128a2df443a83831f024b24a6682470e2a11bc24b84b509660d3c295850115ce2db48769662899f2bbc57680cb15ee3bac67783331d09032e1ca8ad101961f7c3f38aed02161abc3ca884115de60ac77589d7023a00cc1a785e5092e5f4c52b94e3099d275e77583330bd6207485288511a662be244bc033023921061ca80cb15a21f9c576884130562bd2420caed0fbe1edc42085e52296052a420c60b15da1f7c5748aeb2d4e17ac8a5881d15e2214457c882f8c862daa3f3cabb0fce2bac55d87df023643bc2fb8aef229629aa3f3c7df15d2046c02585910ad643bc5778033023a37a4483890910da32dc49489ff0b92211423787950e2a1c2c123871f1c362bd23efc7250c02207a065c39501961f7c8058ae88fbf032c5798abb15a22f0c57685eb184242ec35740cb95a22bcc1ca8abb01962ba45e18aed0bd61f7a065caf3072a2b440658aed0bde20ba065caf315a25af406581532d4e094402a8abb02364934237922d17a9032e5688af3072a032c3f385fb105f2bc440f87372bf22bd23f3cad1072a032c5798abb15d22f0c57685e50fbf207c40e874390aa1d0a065caf304a22aec5278ae900962f0c57685e501963294bb6872b02222bd43dace1b11ae1c0e5be83888d5f0e54357982b15ea211450089c50bd6452c40e8af121062144a4046af872a2b445798251014a387457883331f72042c40144018462015c096809f1a961c648a586eb072a0b7ca50825f19fd094e11b8298829715f400f85eb0296094c20086990cce19ac5f293371d52476c2dc4401829615f400f933b23761004214846700fa4e7cafe976d2f0252f4aae84010296094c99d842910a235cc2be85eb2b711a966af811c8803007c8dd857d0bd64f642ed868f287d094e2be801f0bd6094c9ec85db0d1e082ca1f8d3a852b25f49cf8e6c84a74114129857d0bd6477a129c5eb208a007c12993531fea4772129c5eb103a41140a5801f01961c9c1ca414b8afa007c2f5814b208a20747b7838f0cce1d0ca80820b8afa17ac9ec85db0d1e50fc9b284670b71052e2f5857d003e052c9ec85db0d1e1a64a1f91ba829721442f5801f029630dc10582530c7e199c14a8331a6965f8214ac57d023a0ad419e91052149094e99d977b2375082e2f5814b0b063a8c9d2414b8bd615f400f814b29c216e42d9956b0cce50a42f5857d2c9e50dc40980572882027c04e820b0e86127411a802104d60a543da884113ae1d5a105c57d2a01052e2be801f23ba10a403f86670a2a46ec04b814b0d1a1a3c24e8727066235dc202975a829717ac2be964f17ca225c943401f8bd6007c6b183912e1e052c2be935f29da041435786990cce458c8ee93368297007c2f58d6310a20e44011814b2e666034a21805902a6082c08e82b506ce1a941298401046608ec261808109d61c0c3ca87970eae2b7c1e882a12c451c0e15a8845140a21d41e88da3272a38ea200c023003e17ac6b1885102965cccc06944302a6082c08e82b506ce10041c886a506ee1bbc751957d16ca10a4af293d90d1a1ed2200c3c9080208ec83382d72afa1d5c3ca8da31c7640043ef46a59002161cbed823306ee556c8ae420bb01a17acb99834710065f6c11982b916b63f7c71087b48297007c0a5820b2e1e17ac23b87b30f621c0c3f3801688ef35dcbed82b91a4a3fa2105c14b0066007c1a3970f0bd6358c4288391004604d43a191cf2f9611dc1058b412b023d2c1e494892fb9082e019970f004639143af87df27d619dc1058d76865b190c9b7414b823a052c2f5801f1ac621441c8970f0e860cf48e78153004604d4be5847707a20cb47a58797168229d451d8aa9167249a43ef86c50d8627acb7f8c57185e3ffa23bc8510bd62d1c6d98b3e865b0f447a5879716821f7c9f0414b803e5c3c2f58d6307221c9c02c8727023a214401185eb0296580c5a38feb065a247a0a5c14b063a) (q (ReplayFast.packedGroup 6 0x218420e92ca93a706640ce814493232f44422448d80421512170c2e1036202021cbd1012c2d0836068820d147212341cb8b51112f06fc019811d02620cf46c44397841a034451c848d00aa1c9480189850c02225c3ca870d132200cc8c484051006035c1319497072e0ffc319862d09b61acc0ee4991912e1e743cf8795041a034451c848d0e4a128c4c88acf166a5fa459f499193221c341238a1513a627fc4fe8a0112d232544e288dd0ebe4de45398a33241528565968a2f153a29a456c8ac316561d7c18e93791abe36ca4e9cf2524ee107e5369791083e28cc5508b5c93232ca454c8a2b15ae2c7458f8b21241a49da44bc20d01a228e424684a30a4a225c4228991153228ac56b8b1d241a2c824c8c9ff13fa28044b48c95138a23743af8a7e91bb433c5638ed11659225e2928033023a21144fe8a05192a21d4b0d83d1139914965678b35108a046c4ff899110da2cfc17ed5c1112d083606884a302a6473c10688dd13a6210c4ff89fd140238d464a892d138a0bf45238a81156a2b945a38b3f169a518c18e8dfd0a9a1f243b087630a4e15544a9895511162204322816321910bf669e929d05fa2a9459b8b41146e580cc13864320661f24292861893a7473c82c87972a2e0ad45a048dda39e054c59d8b510c8658ec08e88dd2fc20f24b7f48dd82a6008c0df420d81a2473c0a9820d14f228fc5568ae11686336459d8b5116925a94360867f0cfa190c27d854d11160f6443f454dad3a1e8c75d44fb8ed24dacb4443d983c60f94780420d81a2473c0a984a307b21534a8b8adf167228ec5548a75168219fc33e875f05fa27c44f989eb1e0a27144928dfd133e1e7c4458b6d12a6155422584fb293660a4106454d81a21e5c7228add04a22114b2489ff0ff638d4acb43d981a2591a1b7c6f7219e516433c82ff9c8a2cfa17ece450ebe545c41442b58ebe4faa106d36f0b4202ec85741739a364de2068c0d105fa0e5480541319596570459840d18e620ad44c282fd00aa180406882332e520e5c04f81310e22405c10682ff0bba091c3ca81112f0504c639882330dd604c4248981681a31cc48ed80d1023a0bf402a86010c520ad48059285130a4624940848b0922123ca14836f0a9a0df41ec823b02c202040b980170f661a9c7668755048e1d74baa89ed167e0cf4898454d86e603ec92986ea87b3015431489850a990dbe7a283c906de5ee437686eb2a5a1d7492981ad102a19dc39f83d88a9b0df411d8ef901025ecc35686b3036d034639882fd00aa180431482b5006635dc2b4934b11ba4a04c05846f0916034406d854c8c53157c22f84da8a9b26149a5911b060e41f41e0808104ca274ca0781b70f2a1d3431f9749086e21144ff89691e0a1534a8586079f2a2c722a6d50b163a2b0408d85cc856b30b439886eb0dd208ec119854d08be020422a948f056a4d2c0bc8c0c856b0bf48ed8c2d0e621ba42a68055056a1d542a4853f0c0213622a6c1532606595215ac11d02a60a8415a83d10a9a5b145928b3b1c42240a2a6c3d12c462b7c71d87972c6d0bf672b873123be181c2ac82fd0c52123c3d8854c8c0f477c8ed914700461cc43038ecd206e285408e957b278a051c1e8956515a128560199521260628541324607a3be1cc48ed9147041a122c01186070f2a1ecc00b81eb1fea00cc75381b49feb0474abd83d11fe93a9e75080d12072049425f8156841b4a0438890172b220834bfc96b11d4d451e39891470922457cba551df8e6230b40a986eb0dd228d422f84550a89476e39891db16f64776851877b146a1ba4c008758a3b71cc416096d105821cc48d9d0a30ef63be4374930308be115405092f90a8946266a98802a2d7037c2de4ff39fe604723fac7250afa1fd24c2c9851d450dc62be83712fc119ce3398754a2c708c40404b8f8b0216dc2d9810316f22e3a8aec10511c544d699d8f03220b0524bb650fb8dde116c04b493588b606d23c6c8510f1a24d2868c1d300393ffe1a3891905722e4452945458eaa1d642a284f69feb21140a38a0515a221d46ab462f8c8619e43174307877e5e54bde83070e193f7e3ec92a29f733a7c0a94f6fa0fa005a34ac0a1013a1a527a5c6011841145e5798aed15de2b4428b92769dd7166c21b948c9d53280c4834e85a81e17eca74846101fe08143764b6b961e2cd458e8b6b165939b607b95889c6f5f6c385870d09324962710cc95206930767928c1d176d36ce18e891f00363b9c5b64d73826e53726afc9f71a7221b443a8e1b071204ec20a4d4b83c2537269dd0d1143134962fb8851103a19a4987976920d616f492894828233046491c4cff8bee39bc40f4cbd94ea2aa451d88fa990f17ac2c393d90bb61a3c9b2428b9dd63a8c8e284f5092e0a2cba94ba18f4e1d525adc4430db5295e07d9588949f028412e954c93af20042d948e386ae08ec65e85b906f2116c751435786f60d5c1bf4841af0a38dc68c47e79a0600ca3c7c79d0cfa3412339c6a727ce1fc21abc3571d4514ce78e83f70ce63c74658823b0a660df4751869788b61bba299cf1d047619cc65885b10ddd14065e3836489bf01fc3c793b0899f2b440658af708362bcc2678af918ba42ec64593352789133e56880cb15ee106c579825115762a3450f8a591012276c4f089d913ca27145e08c5716fa21d48c48ae7099e) (ReplayFast.packedGroup 6 0x2a9213aca8d075a2ad41b68c33048e09d41f08cb7124256b213ac21f0156029c13a49c384260eb455a8a8d015602a41f084171862247a4cbc77317411e464048c3b213d0eb64cb8aa506da1dec1d68791070e3c6c6a24387a1460e1c3c8877b0dd23be48d9850f2afa3c747fc4387a0ba0e1a1d6c26d06da265c552877b0dd2428c54691dd146a3e943aa87590f4e1ecc2878007002e2a4432c868b1cc20eb47c349979b762ac4c03899684f70db405580a7123e248469c89c504f5265e1b68997155a1b3413680ab015a2a3491488d9196e34e468389211386297cad687cb23922a441e4875d0f2a5efc41f870b0ea62e5cbb94dbb932e2ab41b680ab014e20244f089c5196e09ee8e4928d04f5265e7558ab106da02ac05387c59012278465b90c304f512d654a85f7132d0db677a8ab10e3e2ab402e805f01060214043805b1da65cac136836d151a48a446c8d391a0e270c3e28ab514be0dee3ec8a9086db3bd45588725152a1c7c556805d00be020c042808700b63b4cb9580ab014e02b41b6824704f6237c69c8c25138643642248a991b763cb455a436d9dea2ac43928a950e3e2ab405380ad06da237c69c8c25138612d423787150f2a47221b6cef51562017402f8083010a021c02d8ed32e5609b484f836d0e4a1c7c556837b1286270c3e28ab51ec7214472647c5815602b4796437b952a029c05690d9096a1b5423787150f2a3c8a1b6c725152a0f241bd880106da1f1486c843708922a64621c5f70b711f161e4894910ea56b21bdc72504261c7c55680ab01521f141bd8813188643044a44c43952a02ac05380ad21b212d4224846f15321c5452287951e922ad23e2ca950156029c05480ad01be3d8c86c84b508921b542378a990e2a04cc3ca8a850f8a310c0a24f6381be029c05489411292312c4598145150a041454c84491ec53bd640489e1196e3b4c402826d0156029c914827b213e091c1098ef5101a27844ec894518ae2df4839874921d60df41e4906ca1d70d1c7518a91091635d2839c0a7015a1e9c390871522322a52836c809116e56b27cac4530b713bd684f8ed304da48a402e805f01060214043805b2e563e5477a8ea29feb125c38a85d729a2176a77ac0df014e02a440689db13c6265462588b1028a2a140828a991dea1d7436a85a30b3e18fc2b682f715413e5606f909f014e3b4c136922900ba017c0418085010e016cb9580a9101a276c4f18995189622c40a28a85020a2a6477a86d51ec739cc2cf4ef5815602b47e58a950e4229fc5564ed38e321c6c54a8717155a2ac405580a7015a20344f089c5196e251484f84b7042610dc79a86ee804b200cbed84310936150452480249da34424b764ebb967e3dec59a4ea78d1618da125d1870496347429a847e9cf313d417b95bd2b5138fe71f86490c8e221a71fc82d10520f943b488869c770204a1b8ce69bc7214440d4d5f8dd21bac231822d046e2d7c0404d5d845a08dc7b14d1b82be3bd21d0c5e9074130f669f87892c55031e61e880c800b00ac44389b110fe085482680e512da00148394073992a4d141eb882d0a163574167802b1abe01cc48783371a02065444389b11a3625b430980c69a370b3c99f40c79aba32549a282cf07ae20b428580730056221c47488691176243c19b83a5018e05b40448d1a9b67341c6e04d89afee1d526afcc950f6e0f5c416890f1aba001c6af81951a01357e0158c95268a1d7c1eb882d0a164644039890f066e221c466822503ea0e8a68dd0eb2cd12fde592875f16412fd65908643166d2dbe3608b2c909329f45218b6e88730b3ca628438858b243c64a833716ea36b43ae96691a020a8416288490d9a2fd45d08d1b1646054c3608bf7163d346e64a8d1b066e15fc6d6863f1a0e0f5c2fb90d29a3732546d68b750eba243cb3482a1058a21245d08d011abe1b34683833706a60e747698d1b1d85357e1628c238e7260125facd07192a0f5c19b85911b5640d45fa8ba102a52fd66838c9507ae2094769832f1c7d212616287b7192a36b44878d01032a2dd42858337222a01cc6838c2322a10b1664a8dad121e34040ca8b750a1659a419b911500e6341c1eb835f005202ec443887f119a23a445a82c517ea2ddc4d281f5109208925facb251b563362424cdad032a0d4c1ce826d242e44fc875891b01121e7c62b816d0c222122162cc9516ea36b4285890f1a02065419b911500e60f5c683966906be00a444388cd10fe037c31f8f0317ea07d4003822508721d7c53c8de3166101ce6838c9507ae0cdc05480ab058a2a640398ab11b5a104c31f891b18ae39e47818a9d24ee564c55040739a0e0f5c19b8e7900e5346e3608bf78c2625b2039cc951a362a84683805f00b60214043805d010601ccb9582c515320cdc5fa8d5f12da15cc5fb8a9c9abf1b449a24d1b858a2a6464a83d70afe20b431f85b7258610dc40589e1128a17d486c4bf7a0da46ea039c2c5153201cc21b8461101227844a290d8858b32541628dac88731b4421c42c5992a190c9a280850106016c4878d0707ae0cdc1af96691a0203942ca816d12da22ec5fb82c4979b2f346d64c798c9232aa622d2cb0b412f46229897d0b712d7695680168b5b16c42d688e2955348f41be80df18f2168a53fc807188a1f2a539c0192c1928e636283431179285643488831176)))) (q (q (ReplayFast.packedGroup 6 0xa7c53c8a55140625ac8dc48a98ad600e401d80eb028222a463491b8906316d45348a65007200fc3dac449096624fc63488308b6b01dc53a803d007200fc2da8a710f6a422c530890b14aa26a45328449096625244708e1b180229e24d4c07714ea1ed484585b50bca34440a5490b9352294403b8a750f6a00f401c803b2b421c9c52c9045121629924d4c07714ea1ed42da8a71007a00e401d85f31c92296419a89df135229524efc7272c8926a610f8a108f6b16d4538885510a217ac53c8a810ebe26a43da8a54935301dc53a803b2686484452c45b580ee29d438c85b51fa22a022dac5b514da26a452c903d120632546838dad06d23adc31f90e714c926a64d4838f14aa01dc53a8f1314f21ed601e803900761ed22dac07714ea00f401d85b513be5e0a2dac07714ea1c647e88a8114b240f448182c5023a1f9c019834f069a16d476849df8e321e547d98dd0935301dc53a85eb2295242e19a92d680ef01dc53489df007a00fc4d486c114e2242c380879714f22a563958c7c9353575c485c9a912162a4601e8a8d80760e22544ca79150b386c52a4a8399120e224efca7d007a00ec40489e113b22f045be94532bad27262f19158915b215453c47ed97220ae4b3f45b5b05a2a0401d85e50afa40f419a8efd12060f847ee44b190aa0d9ca6a87ed0aba4c0c3a94077915a29b42b980770de600f401c803b007e16d453e86790b9a25ac4a28bc11a3a1c04538879506ce1ba421b879714f221543f6854f0aca12c453045b58b6a22b64568a7d007600fc4ef8a6113922e4c53249df807a00ec01f880713c227645e08c690dfe1fe474849c9915a29f401e803f2336313453848ad80ee1bcc01e8039007e054c2bf85f72ad6195421b88ad14f21e5c38089a7184a270c5408e4514e243842598a609387054c2fb88511f7122b6c02815280ef1bcc01e803f00ee29f44e18a710d8234744d089a7132a24a44188a65115a29b4b48956a915b00fc01e89c314e234744d38929007622b24e1c07714fa1cac53c803d007600fc3cb8701134e24a44188a652f4e29b4456c5730cf21732418c5bf0b2d1f160828aa7172e014c1c681eb1d465d340ad40778de6201403b85b594da15cc4068e132371134e38d84911a2a1c4426986ed040a14fcbed9704896b0cfca8f44af82ea51ba20fc2b9056205fc0ba84eb01010dee59d8eab167909ee7a2864316562b1460e841e84eb50a454140ada6662cd2055c70b2d1a5a5454140a99f762ddc5fa40a793be2f2c3aa40878dda10a45ef408587c220c2041c64b1fe1017e9f48fa72f95009e02d802722f6014202ec05b004e00e45c6405b80ba016c02f8083010a021c13a8a890b6a2ac413d904301562ad44568aa102a617dc0538a950e7a466c4e484b4814f22b455085b5156209ec0a9956b086e564c06f87c506f62a74041808500ba021c02d805f2086029c05480ad08f2270c25749c98b6a2ff455848ad8f8a0decbf48a9c8f8b02ac55a8083010a0174043805b00be09ec82185b5156209d45448a85072618141978aad1c8a3edc55240ab8b6a2ac40558aa10f8a214468d40ab8b6a2ac47558aad06f62a74041808500ba021c02d805f04f6410c05580ad1d791f162da8ab10f8a601c54647c595321f1407588ac8f8b16d45588eab155a1f14456c5b5156209ec0a98aa115320dec54e8083010a0174043805b00be410c13a88510de2364a3e2c5b5156209ec0a98aa106f62a74041808500ba021c02d805f2086029c05481451152315cbc2437b8b6a2ac413a8a89015222b41c78393151a2a143e28ab52ed62a640758dc506f51f1613a8a890b6a2ac4456838f151a0cd41c98a8507c21f1448f891d11f232541af8dab01be2a648ab8f02915b22b42da8ab10106021402e808700b6017c13d904304ea2a2442888550bd62ad45568fb71c8a5caa456c5b51ee62ac225ad72b1c8a2ab213dc5b5156209d4544827b151a398c5568727186e22b455a80ab010e0214041805f00b602b402e86050c02487cb95875f096a27243e5427b99de2a744568ab50b6a2ac413a8a890152537466f891d1236046c1628c57150a2a4493b8ef104f533be4568ab504ea2a242da8ab10e4e17ac61b8a8d066a33bc54c950d0f8933be2da8ab104ea2a242f58727186e2a344568ab50152378c3218aa119de044466f4de38b6a2ac413a8a890e4e17ac61b8a8d115a2ad4c0492db150922b613a8a890b6a2ac439388ad1bc5270e8278144915b09d454485b5156202ac05380a9071e0e4c5468a85066a105448f88ad10da2ecc54e976b13853b4ebed82050dd53a2e29985bb08c6116c91e91e09cc357bca744dbb822233a245bd5ef21c116d640488b70b6905e60bc80809877088c36d4b9797422e5a618c63f0a3e3a2c6d14ba1a6d208ac07f4b97820a4da411a94aa93875c6454c47c587c256b213ac5b5123e34e4041808500ba021c02d805f04ea5a64821479188a616ca1d6c497190d0db638d90051d0a1f3c8bf427b80662a8213ac36d04ea2ac413d8aa5075a2ab43b9906304261e421d6c0ab015a1e44404821313c21bac4e28f3484f709d455883ad156a02ac056880913c2271413d8f2d155909ee05582751562029c1b687c484eb09d47318aad04f616d213ac275155a2a341d68ab5015602a41f0827b082d09d64e1827520d2) (ReplayFast.packedGroup 6 0x340a84fc57f1269422e6a981850c75421645688bca0e7130c2ec415582aa240a838c861111d3dc6576857315dd3d367b88b2296df2dbc5974ca19e9a3282836cbef16fa5ba282ec2cb10da2f2a827c85b10fd12c63ca84b0a09b0564877504988922fac36b82cf1ba1411e08d8e0321de2bba81eca2b15821e14575500fa35e2e8c56286f1157d402675e8d18971b28cc5c68b36a00b03644fe4ff193422f0464a8a011a7a290478f4fdd8c963c7e445887e9097008c7f880938f2e212c56c82512c92024c422484b9fba1e5c1288f1f28e2212c4ff886d1c6a5ba27f8c059165e2ce4a2c8adf063a43bc423815d822228140ae887503be10527eecadb15aa1bc456b4d2b9a562bb457786f115d52fd65fa8a069a570cd47a286c1117a264c6958bec93bf277c5a04fbd969a2cd459f8b1b0de22ca2732caed15de4c1c57448238e720e3c41149a78d82094473284791bba26844d38995125234ac6e58ac50a9a2fca7d2ceab1f723e940568679146638345774fb9945e2cd47068aec9f4b3e94423977713fe2bbc57989690ae6173423c8d0d15d13e9608d8805111a3aac42389ff1c6a3e947068aef15e65af455d8bbb065e343485f4fa5969a2d1c59f8af90d8215cca6149a393fe1fec4d14f9595be2ce494592769c7f2b6456d8adf15c2213c56a4e3195be391456e436f8dee19e41b78b3a896b2d34056905926aa38c4a314039807212d202dc05b1c7d001601c805b0009212602d88488873016c21c4f8780b6454250ac03900b62852543c03900b62a1a227c03900b6113a7b9c05b2a4d036601c805b01b12ffe02d8bfe9ecb00e402d92a88f3300e402d87989ab700e402d8d5a8883016c01c84409ec3016c01c921a9e6b016c01c90da91f7016c01c88fa881300e402d84089e5b016c01c945a97e7016c5f94f158072016c92442c780b60b1a77bc03920e13bd602d80392fdd3b4602d90ec9d7b00e402d950e815f016c057401b80b6006a74fc03900b65d7a74bc05b00725fca748c03900b64bda641c03900b6320a70fc05b2f59384e01c805b24c9383601c805b2f99378e01c805b22c9376e01c805b2cc5010601c805b00811e1602d80390f092e2e02d8039171506ee01c805b0375374602d96069b4f016c7b24d938072016cb304d1b807256c2688c05b00725aca67dc0392c6133be02d91928703016c01c838099bf016cb564cdd8072403a5dfc05b177d32f602d90469913016c9094c758072016c77b4c39807248ea5f6c05b00723d825e5c03900b642f25e2c03900b62fb25c9c03900b659ca5c6c05b254d2e0602d94e696e300e402d8e96912b016c01c889496db016c01c966496b3016c01c8dda8f7f016c3df4ab580b600e46d34ab18072016c80442cb80b600e41654a5b8072296a556c05b288d2a9e02d80391f792a9602d8c389543016c01c9400953b016ca34491780b6245a54cc05b007231d2548c03920912a3e01c931c951b016c01c9194951300e49904a858072016c9734a818072016c5c049ef80b600e44f740e78072016c0734a7d80b648fa53cc05b241929d601c90aa94e300e48264a6d807242ba534c05b00723372327c05b0c9d299601c805b2161229601c805b1149003e01c800e90cb00e4432485d80722172430c03910c1216e01c885a94c300e402d8b6c911f00e402d888e9117016c01c888a90d700e402d886a910b00e402d8884811f00e402d808e90d3016c434488780b6221a036c05b00d9220e02d88829103016c440487f80b621fa42cc03910b1296602d8bc494ab016c5b842418caa0902528c05b007228bc5768ad91e2a2cd2508c05b00722ba458d8a271e2a2b52503c05b00722bc454d8a3715ba42145a349df95e62b7c65e8b4c916722cc5a249a9a69e144424648b396961b044598b4a861b1f841864949a86e4aaca1c490ba86e46ea470ccd9167615cc8a148b39612593457148ad867a2c22454cb0916962d143608e0e81bb1ca406e48319f56531a3dac1d10bb517c602d8039121e0cf442288471bd24a449688537114a023c06088e916b116d659d86431649165e59a8e0d1651064e1d183ab032643f215ac6430569162e75188010bfa04147ca40778d1a1a3c00b403d9d46162a01cc03914fa202401e89d916fa2a3201fc4910e522d845b9403b8e5212442f88c7e807300e45be8a908073235c03b8a75007e298439285b5007a00e43008eb9150200ec52c8e63054a2a2201dc05b14d2246c4f5803d0076281c98a97771b5a2dd466f89090cf2066c9c5850b1252165c327403f90621ed403b8a75007e29447788a55007a00e401d88a9301a296470d8cfb151d22a6456803f11522942456c03f14a21ed42ff85b514d200ec4288e9f21de29b2454ca7109461ed403b8a751de229544188a8124fe04cc52c403f8f6a16d45348039007600fc454867914da55acac9843701be12cc4a488b3028122a62da8a69007600fc2e5896b196e22a452c88310f6a01dc53a803d007217dc9a18a84915300fc2da8a69007a387a418c7b500ee29d46358a788f6b16d45348039007e299441887b514e120c64188a510b6a01dc53a9029115a01dc53a883114a222a452c8719007a181431397331502560c52a48a980ee29d4418980d14a120c6251813500ae16d45348a650ad601dc53a883114e21c644548a591e26)) (q (ReplayFast.packedGroup 6 0x3cf2537c139010a0d1c3ec8b3f15b62cdc4cc83c907de2d7c5378fc905723a845c885eb0f2a207442a960916752d7e09c808513320fbc1e487d901be0dd45af9351261a06d25afcb1f02722cdc59f8085128e215459d820d003e1d7c5888f451056112486389f093330d1c1bc83771a1e5fb468b958d034a00740c480f690df04e459b808515b628cc47d42ff8f3a298213dcec50369021613d8727010a0bfc58f8139166e214475c909d200617ac6f88ac516222cac577844919760cd4437427b900a02141bd882505fe2c7c09c8b3913323ae430085eb04f62c424cccb391332021475582ff163e04e459b885119a62074562838f11fa2bba4ccc73d16222014042837b104a0bfc58f81390bd609ee59587971719021659f8139166e266459d875f05fe021464f8b390e4e2c7c326864b1466337c5778b5f26862b142f5860116563d145888c1d14ee2f146ad89c50f861e543cf827a99bf327c59c87272da6266459d8139166e2cfc17f8b7713e223e41f08b1f1b422b124cccc9f1672398c577832f10aa1c9c4cc8b3e993f0bfc59f8b1f02722cdc5198e4516761ce442a832f1be22b14577882381d6383217fc139166e208c5628eed1de2497c59c87391676214417f4c91a67641fc7814823826a04e459b85f7104621544288b3b167e1d7c7228b3926862bbc1f08d5924222f8c08b8963a38e3d92411c5f702722cdc5198e7d103a2064588838f0e721c9c577814b16720cd45958bb308f2337a042c139166e258c58f882315de021473e8eed16222b146488b3b193e1c9c59c814b16561e5cae48eac993f258c58f80851ce932464b18b1f010a1ce473a408590aa02144288b3e810b2cec09c882315de258c58f8b3714661d7c6488b391de22b1404289f710ea38346b9921099232cec09c8e45166d208e4b18b1f1046327c1c78963163e04e459b8b3b0bee21446484c9f92c62c7c1c785f71039258e4b18ac50c0a465c4b18ac5065e2cec302839302722cdc648cb3f1c8a31c459c4b5f865e2cec3028139166e251c9a1885105fe2ce24b1c96315de0e3c5af8b3f10a25f425afc96315de2d7cb738b1096bf258c5778b5f167621547874c05a86a21125afcb5f02722cdc2f593ef16552d7e4b18aef02722cdcbbe934316764ca459c496381d604e459b8c0516223b844b188ff16be2cfc3ec8f63023a0f2474e4c05a5b62cfc602895916fa32444ee8b2a99231cf47e84c05a5b62cfc39e8db91fa22caa5afc96311fe3ba2042c139166e021459d48e7885e474214dc5d105364f4c02b45f3869e3e7a09cc1390be6215459d45f391ce17cc5af8b3f14661e543cb8b390e3260343868aef048e1022473c8e713462d7c4738adb0be62cfcc068d8315dd2d7e09c88e710aa2cec5af89a396721e5c56d8251193e268c4224b5f91ce2b6c09c885516760c7456285f3167e28cc38c8b5f163e0344588804b140622bc49089f3140242dc94e8ee71a6e33948e38f1e96bf1c6447385f722962d7c7eb839496bf17dc8a5871911ce0e544ae968f0efe19acb27810716be3c0c01b94952f22091c3ca978291cf239c60285d119da2bbc11c8d6100ae324414dc2390e660e3c14f829a9ac333b49e98aee99db283460285f3167e28cc83a8e0c980b239c9c780570be62cfc6028aef21c65c2a602cac514660d4c19a87851656042c2f28bc3a2aa3c52473c5f3167e28cc8be88e715de0cd47068f2d19da41d2473c38f201517ce4288139900a17cc09c8b3911ce0dec8148797305a605442297912eea2bba473c139167217cc5628b3f11ce2cec395881b13322bbc1c78adb180a2cac5e18d0d162130164738b3b0e5646d24cccac514661e147068b2b208a41d2473cb3f02722ce42f98ac50f2e21144ff886d1c6a5ba456d9815180a2bba09cc5f3158a1c6409c88e71ac22cac80185f716222c7c7a28e49167e411c731838f21522cec56d846f14062662724c7191ad535862f588e68be735842f98b389ac34224a918adb146609448148b3f08122bbc6b08e4902661cac0498b3aa0531bcc56d880506f63aac8ed8469023a0b045ea45f391ce17cc81451db867a327a8e8c4932ca94726ba9834e9f134cc4ba08f88a37307ac0928156a3673d8443f45d5a1663a0c60387210f5a17527d6c111256219dc7d6507fa0fe5db28d1c54728814656bea825f04c2474400b812b17c939067208acea3271184920942aa3130d1c15c8f9ea2ff0f4489251518bfe0e448a850eda1da13828bdc0ff0b7545be3cb8e68a2cb15f48b7515d871a53ba8abc0970b6d4546082915d295203fa8a3cd1b14c1450e050809d1c5544b6419962916f144663ae8890a2130ae41834fedab7e3fb287ec5bd0b723c74b6580fe974320045d050ed929a29821abc105071a08e41ab50eb97c203fa873d38b1f0d0b7e2fb8c2084a70b7c1294be184be5e8216dc07b2b660b6c5f04e858b7a53a42bf8b3f1d0a1e5440087f5166a34a45a88af924a606c40d29305078a28148d18b0aa1c708e49a1838f18aa16bc1ab4d4d8986055a67bcb1b166a4d546a68cf7225d43860dd8410a1b7041cb648080a1b316a407f50c18e5a438a85fc103036d42f62fe85bca163565456e50af8bc22cd2855d34b20f9340e0d0864e8c43340c2bf862109ea44b4a3082b12b7a0b9494a414d829a05242dc4d03869e) (q (ReplayFast.packedGroup 6 0x91c22d831d226228248a18b3f07963de43f38b0a8803090417b82df16a2035459a81f916362b3c38c840115ca280c50085f722960e54a3284b380323f5a200c0d5166a2b3c12082f70e32357c08d90ef00322cfa17bc4b3159e1004019811d05ee2d440fc8b1b01aa2cd412087191ab257047548ae48967100401982f70482603430297332af5100606a8b351652090438c80ad28ca27fc4368969229211bc3889017048e1e542929315301a2be217bc24126e62b3c7318af91652035459a8d2f04824dcc73180d518b5090606a81f90482054c7de424186ce035416f84010482564c2bf97a705ee29cc67f83731006357c1a7957a880307e416f80d50dc50c863d3941281ab2a5406a8b2916a207e458d8a47003e17ac56783210e32160c5ef821308022b94025831d1406376448389211402237c61288af243a4a0c05b90131dce339423791c714c212cc21d885c915f07e42f587190b062f7c1098401102b0e548a5440183f253e49578d7b2fb6369457c432183f2007c56780570bd603545948b4d02a606bc2b6832104da1744b85961f2fb62be419a90a517c627fc4758d0707ba21b45ce8dc902262162190c0d51652054c0d7856d03f22c6c5a69059003e2b3c3668ae500960c841a988ab2c3e2b945a8831d148e27fc5008d391c6a2714720918724661f24167850527fe220a190c0d5165207e400f8acf15f203ac5728b1b009620540888141115e17ac0a981af0ada042c1908400902b07e406a8b290bd6007c5678b1b02a606bc2b68ae50096042c57c80eb064241642ec867708022804421440183f2007c65b8c2d0dde084c720436d989e167a190c4371042044489985d881ab17940fc801f01aa1c643998c91137219acbd440d581aa07e400f8ca50bca0c845f29337022204b4237809f03960db49138815286e2ea49e084010b624d0c8e294568643411465280570d321a343478c91002e1a9c17d8263152e0e54a50832081ab41142f280d50d323c0c7528cdf819e3e7a06ad33708de2f9408885e506da160c09595fd01aa52f48dd890b0d4e19ac66f89ff10da372457c94571fad337e422879524a61d521b6cb4d20b23c84744884483f31cc41b685ef03f215f4a1541f986da17bc7a587311c5e1b345238b2901a209b42c7838f15f20cd41d081391ab615b4322864119be246c47a89bb2e4e220c465822503e207e4bed93f487430e840a94d5b8e620db47178f4b01a20e3c57c8b290b1e2b3c07581390ada337c4ac88f50b4240b4b934cdf98ae587c4228b4d0f2a34521b6cf4b06da337c068858f1ab32b3c5948b35053e2be462d8d2f974600cc676c3cb02390db666f87310bf60db42308e6128461bb4572895d286e28d47424cdf99be45f472b8d0d1371337e59a8acf0236180461090590a4a25748cd8af9015a5dda180c3012d050d2621586e882e30d240b848e5a74e1c64bfd44cd91ca298214fc2390e4e30dc14f86ed21c6133414d4cd381ca03b48274cbba56a53944f8861711d5003e0078fe2993f13b4a4b4c31b0425aa2249c4931e8d16ae87e80df0b561bbc41f82130792140232fc6711e3a197c157848c8347055c0d19588979b221c479498d891e156c26c4987843e1dc2462c3e106ca481406f86db086e2f32137c7972dd1050e46281af167a202c4f2887513b22df462b80750286211c42284150822209c0e2879507120e14123825104de1fec59c8ded28262cda0a1c1af167a202c4f288751a6e28cc4ed8c951a7a24ec16589d918ae211c0e28075130e21a444f887f1016279443a841513c622c44ec8b7d20260e241c28a7104e20d04716814301dd261e0d78b3d101627645be89db192a312c32588290a12166c3fe8384918b06bc59e880b13b6325469e89e510ea276462b89e1128a2cac5198b8d0d0a22544c6898706224d8c4628c13167234dc422841500da1e540f2864b216620a4588850522892e360d78cd51679268e7b0841490df0f8c05a8f9086f73fec0d7c1af023a021456d8139166e2014519886f06f62cfc4d18aef043e0cdc79649a3810a21bc59d8d0d10aa06bc08e8adb02722cdc4a38e6316721b045c68b1f13464dec648846f0cce082a5c6c86f1676398c42a8947010a34340d781390b2234ba437c86f035e04740428adb02722cdc7b18b3f14df0f4401843138f3e0c4a437c3c9035e04740428adb02722cdc402886f06f6355c48f88f9300e297c577486f810a2b6c0d7811d067a0f2409c8b37167e0ff40188b3b10aa398c4a38b3913461b045d7964d26f621b42b4846f13fe32349ec41af835e2bbc3ec886f167d269e38f9796835f04e459b87d9167e021456d8a3314de0e4456281af163e269cbf08b2b1e8a5e444d18b3b041a30740188ef516220f8c1f28ce5238e3f749f749a794de04e404283910fb22cfc59b8adb07920fb41f7934b00622cec42a8e6313463e2c2b18b390bd6480c0528c310a221e5419482b70ead00c63af831d006106be53783910272021459b87d9167e2b6c2fb837113462cec0d7875f063a46245af49a39656021456d8139166e398c6868b39134e2c420d7ca6f010a17dc1c88371068e2cec4d19189060e5ef41df88130e4a028434a81ae94df04e40428347166e1f6459f8adb14de17dc40e885516761d7c18e918916be0de4bf68d1726312d7e1e483ef303e) (ReplayFast.packedGroup 6 0x2d1c58d815d15ca04cc02f8b292f1a2b3c025890d15f217ac59a95a71ece046c925896f08e220845a680e91cc609dc0d78a1912ce25ac6258cb71bf219045428e4084ef017c5948acf02ba2b9409985eb2b4e035458d8b3524962d345a3890d06e22be20aec2770e4e057409980d500be17ac1818b3f006639dc08e8803067a2b3c59a811b2b4e2ca4bc68de925de240c4848677189624a46fa95f11b9611b4b5f8ea286071b8c567427782ba04cc02f81530bd612d459a415d8c0a04ce181813302ba5cfc572415d8266035402f8b292f1a2d1c523815d06a60cd410f87370fce00cc0d7827716a20c745c584a71b6e02b433f867d07ba0f7c14690a514c226548d4888084ef215438f8c33048e03545a3821f066a0e0c4818907132a32dc82d82770eba0c3c4d347e782ba04cc08e80d5168e087c02f8b292f1a0f2c52f932f11ea247c5be913f1e222d4412397868e6f03545a3821f00be2ca43fc856d0db62cfc4ce80331fe5057613681330606017c57c815d167e1cdc14595a68e6f017c019811d067a398c5a8839104da016409a80d516525e3458d828b166a29dc18e84a70e6e247c4ff8743882a388c79281f983f2079239bcf0510da167c5fc8de882bb182c1818af90266398c5a8839104da016400f8b35063a51940ae90ee82670c0c3a18ae502661cdc57c413380be2ca40a981af0ada03545a38b4d0d825e3458d8a47066a04cc4b6942d117a26843208993065e5c8c5a88221043234842398cd28e87017c59480d506065e34136953d01aa0e446b18743103d0c0e06a805f16525e3458d8b47159e0c0c5a681530d8206bc2b687f506821f9c0258251287a22bc4558a850c82166c6d4895f0a0a4242457ca0b08e624fc5f78ddc8fcf035402f8b292f1a2b3c18187e715f22b9439bd77d0e6d1fd606a805f16525e3458d87e702a606bc2b68b47169a1b04523813312da50b445e80e9120619044c98383175e095c82447e780be2ca4075833502651cde02f8b2902a606bc2b680d5168e2d343608a4716a24164b0f89ff13fa280477f8f051c6a23ac51289c520125ed225ac1af2fd22b3a181cacf1636017c59480d52f1a2d1c52386f306062be4731934316a22b9418e8371035e0db45858d77096a1b8ebf48b34896b5f84bed83c907de1fb420784018f2a478a1b6c56d009622ac19e8401094e12d41b6867f1482078408b9239140912d633e879d0aa2383c4c886d11e45129e3cf824d1c390db62b68a611116223c0578c1324021b0c536848501c60db2200c67925dd0dc65678b1b15ca012c06a805f1cc62d44594978d168e291c019828b023a2cd4ad385252bd629dc60e896f0f3e29b45304303959e2c6c02f8b2901aa2d1c48680eb15ca1c9c181860b006604745fe83cb16a22e8c5f191c71b8a07847b2430381aa017c5948acf066a03ac1a9978d035e316c2b6810b0b3e312c852413380be2ca406a8b47169a054c36081af0ada469a02fc13300be17ec181413380be2c6c25a85e517fa1ce458d84b50bca017c2538855103a2ff4572813308020cf41b88b0a8267129c5a6825102662c6c25a8c9101aa2d1c36083830cce241c1058bc108de377225ac0d5168e129c5a686c102662b3c59a84b51dbe2b9225acc2300bd129e635805e82ab296c36d405f81aa017c0aa87f5029509067418e3d0e4a1a720fcc885118505560aa8ae516a20c742fb8b3500be04cc56780d5023607e439290ef167e15fc5358d77048107e609985f7166a207c1ca8241068e07e48c480ad060e33341e4891b081d09060998acf023a570443689ff24ee211ca328a7b0cee15fcac993971f3905562fb8b3500be04cc567872726862be419a89dd120621b468389ff24ee519453d857f21a607e4676405f81aa017cb2341098aaa01b44ab405f821206bc06a8b47169a1b0482c8155094617ec02f961f066a2eec4ff89fd12da2cd44368e350ad237246338d1e82ab042406a814b0dc5042682c80d502125f2c0aa956b08a610dcac9857f1f3a54f20aad59302663e9c39e912922763204ada867710da3cfa084c0d5168e2d34360905902662b3c251814b2ad64d5421b8cf715ca350cab585f70eba042461b8a6a826703545a381331de22d34360925f0e7241648be8b1b003e2cd425a8ead2ad634c44d041338482055406a840102661cdcb23440195ca2d3412880d5168e2be44dc93150e6e129c58d424182aa2b9406a8b471d9e1c7c57c94a716a20904400857f01fe160418e957b1b6e0ae41e497951eaa0bdea47851284833b3c57c833515ca055438f8b5101aa2d1ca5385ff026a0c74abd8db7036a0f7c12088d9120624744fe9255082a091cb7b8ff5166a323c68842418e3e2d4406a8b47148e2654683892d1c960d843fc80df0b6e16e431f84371c16416c382875d015e3fd40848a5b035e02b405d861a82ab2b942ff80d5168e48841c88af9066a090459a857d02aa2d348528d0714be4c8c5854155866a0552120d221072217fc40c824110aa2d420aac155175d09062df8af9066a03545a394a715ca291c3db831d21aa26e46db83df03f206bc056946522622eecbbb89ff14020924361811f10da359c4e2885b0f2a02bc6fe41f9aad619542bf86212c3206d421487ea81ab07e406a8b3504821c6417b82df16a21004c06938f15f254fc81b8ae5066a))))) (q (q (q (ReplayFast.packedGroup 6 0x352184c71923ad09fe38c94eb202e09fc0434019904a16443008309149a3084068917d054a14540d7815300660e8408e8019108a27fc4fe886d058a2bb4ae08aba80331e54a75801904fe583228ac8250c020c246108591054a03448be87310c16190c24f8f530a2a20942c883090e62180461080d1054a182c321917d093e3d4c3e38c1513d6315c4f888f9108e211433b8797007e3ba456447c78a2a27ac62b8847108a19dc01f90ba8a2b577c41481b50eba145239ec9591e0a315c00d8ce5238e2904530449f8c16127c57690471575127e24f8e711585127e32192da86133434184811d0e7a051c184873d0b221f1c1d081af104a180415295cf206a27ac62b89f111f2127c646803e8e7b16443e383a1035e209430082a50612573c81a8c95023a3f4c9f4873d09224f145b090a48f8f20942c88601054a0c2408e87c727d22bc457a87250ebe586c9ef89f10feb1e5443690230e191f1e41285910c020a9418495cf023a1b8c86f87c7058a27f448e87e7158e1d7c8e394e519ca06eca6e47e7866e2e4c0169231145d1f1e51f802317262b2a371c14702390c2641285910c020c2468682a5006606bc32186e30f8e3eec4f889eb11f2315c3fa90df0fce06ba3fac1af0c861f1c2c88af10ebe5f9a3f3c3e124ee368456147c796622bd40118acb1b72348c6d646e3904a16441848d0d0c020a9401981af0c861f1c3c686e315e91f1e41285910612343430082a5006606bc011878d8c8620945288a07056b19e415a42a5854a0832371cdad07c227c478288f90dc636e46688b2d043e2b62371ccd915725d84563430999e220942c8862d006606bc32186e306124fa46d683e113e223e424f4737866a429224fd70d093d0c2639e86010922160c5b081b484cf099c1348c1b06123fa2371c8250b2218b43718725092238bc68a8711072a1ec48af918e8dc720942c8862d006606bc32193e91b5a27c447c86e300462b2c5a18ae1043e3342371c0791c6118b630082a519e20832313c0ef10ca227a2f7d80b05725bc43aa830904d114f601680290b411496ac68a528a2b5ffcbed44b5a1a20f12240c92521910a7e789829e88db0f4408e40d581aa054a1cfc75d1dd50c0e05d819102d50bae414875d1c5105b60b68cdb14c1083e4fe8c95105a27fc1ce839f2ca644f4a45415d81d603620a7c31b13d103560198019218902b62b68c4b192a423c414882d05a23e1a042c05f015a03540a7808502ba41ac1074285a35a145429e420f90a2083cbe78ae8841f03544289807143e2aec575820f15e20a14576856b183a29dc17581af0cf249dc13b89ff140a3c1443a8e4d06060f245e2840e85d7035455d811d10a23aac32c89c31bd6594478b8b79034e06b417591e51aa61a24345862d09810bae4398f2a850b0354428810b050a06bc32c86871e550a162f580d502163f442b682850e4e5af49e293f4850b0354065420f81aa601c5bd96a7041e46ba0aec08500be214475597cf15e902160a7805f015a021408e8eab02ba367cb75415d9d56367cbb24085829e017c05680d502ba41ac08e83cb066e0d4c06a8285158e2c84b6080eb11ea341c62b8b7d185e247488b913f15ba0bac04289c30e4e3f4433142eb8ada47bc3088846850b047414282eb023a0f2c1a980d511fa2b0c2b5846d1386403c564446d9d56051c4288e4d066e0d4c06a8057204e55745f0930128ba0a641238e39226219dc04286591cee3caa175c28507960cdc06a8ac1163a4ef4481890910da046c683890f1162247c8778dcf23d20baa142c0d510a23f442f5881d050a2b041e58353072a2f8c39383719eba2112142c5eb06a603540858fd107960cdc1428cc31b561c9c4e18ac9214a60943608ffc850b17ac1a980d502160cdc891415d80be02b406a8eab1686336483588fd1649053e3ec805e82830e146ea8140826717ac9ec85db0cee0444744884c81ab03544288605128e3aac32c82851bd6594478b8b7903da1ae435f86890acd0356755802301aa21447728605003e189c93589470fb206bc428811d204e2b44576831d1c9a49dc1e4935681ab2144302926b0f1902b602f8851029e180475c873d015a251c7558fde815b017c4288601103a3ae439e97cf0729017e0998d0d026602b42f7815d054a2be402f8b29074206bc2b680d5168e0cd41b891f316990dc63608ff72c3d057602f8b29015a04cc1d081af0ada03545a38ae5041a2be419a815d169a41643608c9a82bb47cc09940ad80be02b40198b3502660574106957a82bb017c01981330c02047459482a522fa2be41e58d26815b02b44238b5113fe28044b489c51d7605743ce852706e2256c57243718266017c8be852482bb03545a3805f16522cd40d789ff1e0a0c0cad380ad04ee25a475d846f1402271477f8b510266128c523815d11021d8c18d8371169a1c942368481126e254c7ad85550f8d11b677f805f165203542368b4682bb03545a3805f16522cd40d789ff1e0a0c0cad380ad04ee25a475d8a01138a3bfc5a88133094624e40ae876306e21204236c4430d861b5a1b8cb51148e566416388408607112c3208df884ef27f449689ff1e0a19142ce81910c35057659a81af13fe25a450c8a0510ea02b402f95a716a203545a38a4710fe047c0908a5b178a383c1788917081d04ce099860501aa) (ReplayFast.packedGroup 6 0x4de4a8e93eb26de27c43cf879d0cfe1fec36286c30e7a21b444788610b420a0e05c8384841f06bc3218605004a0e4440f805d0cf20e5c107827f93fa49da107c3470c86164464a892d206a43241e4816113320ddc83e8c0d051e25da0dfc0fd012600644128591037e06bc7a2864316d619e442390ef13fe046c7828ac71b2e542a0dfc5910066047419e815301fa024c02e8019104a06fc3ca8d33120624749ca80ab15722ecc56c40ab8e4e509464f80aa837f0cf442293df13fe1d7c4368ac717662cb207ec05d0b22008c44b409380ba009400c85910536024cc0680fd041e03540df420f804a006438c8591243a4714bee40fd804a006404987190b22487407e85eb2fb603540d7856d0c8612f408e833d214a312c64a839f26f103f600c80930e3200942c8805d0536487494080870426603407e8b0f145e2b0c56c8dd914060c7402588df12be241c4908a01184a404c7738d37108a211c8e391131906225207ec0190b2203f406a81ae81fb15ac0498719015b190c33c90928127009400c859100ba0a6c0a980930c0a0e4400f884a8127006402e80250b220a6c0a981af0126190c2b686cd01fa2b845658b17147e012c45580ad1206032cb6240fd8b22054c0d78643004a006402e829b0196047491283d12c6e27dc3cb88751821032e1b385ee812715b42c881bf0196024c59740cb8cf238145dc405d804a16447318153035e15b4321805d0e56381c258884480bb083c02e80251cc617ac2c88153035e190c42a89471e1e006441280fd0eba0bf413f80cb023a32e4b1d89f10cf221b4988427f80fe5dfa065c3470ada3c3c9a597bd1a1e0ac4a0d832901be1fbcbc7879518ee256202ec8550196158c107855d002e06e440c854f00ba0094731859102a606bc321856d0662047413f89fd192a572ca45427f99ca211408e827f05de0bcc8bf427f84fe009442a8f0f1cc61edc43589bd0f4a21b42c88153035e15b408e97130d825b3213fc0251cc616440a981af13e240d41e497e108d901760128e630b22054c0d78855128e3c3c00c80fd050601744ff8847108a1e8ca2c40cb841e09fc0128e6310aa16440a981af128e3c3c00c81cb01fa1d74065427f804a398c42a88190b22054c0d789471e1e00643ca87d70396211407e828313fd072e13f809f0d1e1af40e58c1f2c6509fe00b868d2f5d083e04e97f7013a02840128e6310aa251c00c827f0bd60bacbed820f0cee4f6493d85d8841f211c2c88153035e190c2b6802513fa24b430d8d77041e0472175c09d01420084096849d138e176a13fc27f0032009442a89470b22398c0a9869505d202740d78f0f01fa017417e854f2f5d01760128e63003221542c88153035e190c4a3828313e227fc81a884505a20d443b482eb0892542c4af8945095a12dc69e8a410a6a017217ec0251cc6006442a859102a606bc4a38817050627c44ff903507920bf41a8d0cf108d0bf62b682eb195249dc5b742eba4ee2c3a141c1af0c8615b400c85911dfe3c144b48ceb0b3a166c46e8d970d9e1dac07180e911d60cfc709427f8b2200947318153035e21544a38f0f003203f43ae95150fdd03f6321856d0b224de461389f11dfe3c144b4859b11ba365c221844b0892038c0748ad513de2c52065c75527ce1fca012c0190b22032c42a802525c217ac24f81af02a61c7c80687a71b0e0e547df82832b521a749cb94ac804b032c42a802504fe006441285910c0a4dcc6b2815313be2fd40d786c10ada190c1f0882d142227c422497c88197009413f8019104a164460a80cb0c0a007c07e8033035e02a43c689eb0726315c638836f108d03f600c827f004a032c00f8605104a164408e86e3058a0e4c4fe8c71108e054c1b740cb904a164460a80cb02a600cc08e93c5058a240c4fe8383108a0bac0a340cb803216440d780a9093e32542f5828d0e6d009613f8019104a16445788ae9004a30549f4875f01fa032c17e811d006606bcb53882e85fb4f7c4f682eb8f2a091ca1240fd84fe2bc44128591004a30543af801915d2287c09a801f15da5f9c2b593ef14ee00cc326864b023a573c95a93df279e53944fb879f0d0606ec43a8bc50825009600c8ae904fe2bc450f859110aa0bac3ca80250c0a4dcc6b2815315e65af456881af2d4e5a942a687a11a56190cb26828d09f604747f88ddd08de4f6433b93fd27d60adc799402585d61e5442a80190b22032c97087390bd6127c0d78153006639dc6c38be11f7e009447b80fd06a238aa175c85504fe164442289ff10da38d41758abb25c217ac24f8aed05fa06ba175c8550c0a4dcc6b28af32d7a58d213fc27f00320bac2f58c21003e0a341d081af0c860c24aef93c522a909fe17585eb0b2214547db80190ba21ccc14685832e1209fc384883102565e0228ac01905d617ac610801f102a006417585eb1842007c14692a3061317ac6108367036a239c64342eb874206bc321856d003216443e383090a2a308430287310cf22ee44b38969192a24b44ff82ea8e63145461086050b2200641d081af0f8e0c245768b0f15b22cbc561833504a2328228ac3a1035e1f1c28a87308f8f283424f4515874200642c883090a291cc60d78643104a294228ac1af003219e428a802325a9145600c81af0c86209428a8f95109e284228acae9109e2bca1d0c0190b22)) (q (ReplayFast.packedGroup 6 0x3ca46948bd705c2136c194805485c3074c51a8d9d05c20f14202469d88c203fc11986ec8d2b08b438e93da8ca7051c56846158aca1c843d385f52ece13a43aa82b90bdf03fc2d985b708ba46fc04045e381fe455a2e8c0530532544412f801701f246e22dacfa91d1616bc37745458c8e15121cac39514cd16662db85b30206118c9c0454592ea27c430a45358a6a191c3218a2b110114d65198b1f0a2b192c44044b193ca21d44ec8b7d2dee104221ccb1f0c9a192c64a8a3312da10e4415449f93ca21d44ec8c5710fe22044228f6111823e6a236c2511505104e1f2955087431d9497a40359012279443a89d918ae27844e289db192a0c7420794051c4610544138dfd133e140c29580351456482c44088c100ea0e8201ac80913c227144f28875063a103c4138dfd133e14ac28183e1082a388ca0289d916fa276c64a8c4b0c8628cc90588811106230444e83a103c25bdc3fe8341151e03bc01a43a19012278465b89db192a0c740f2839705ea41ba1cfc8812d690e5e3dc852b1056222c1f1887e87272b1458095c1067a08c69648f6482ab0e4c5e3826d072e05545a083531d8608c499a8b4c8463142c40489db1a0e265410f8a3b07c21dac1ae920506ca0ce419d86db033e384c4418b23113a2184078843d04622c521cbc1550c7e2d0410f8397241227c41d08d0713b620ac407839e8743087c9029297155e0e7e5a58eab16990e5e1e483e11cb22d321c9c32f1695055619783350c7e2d2451d8b4b1012276c4f089951a0e271467083931682087c93f89871caa2d341e481551bbe267a0aac19f0a0601b443f89810ca641042cc815487272d245a5880913ca21d431f8d5707920f8488e8b4c865f01e404242318bea08c45a0821f1012276c4ca8c951a0e2312118c393169a466c1cb86670cd650dc2fa832f08c204d41a990cb160a419c15882310a8a03fc5e8439787262d341978461026a0d4c2fa926d0b7a275c07f91290dde4e7c10381b121960e5a1c9c66907250e5e1e28b0487270cbc23085f50b5649b211bc72d08c217d42b282fd09b608dc02a432f8ef60cbc3ae8353169a0e4c06f939b160a1d741c991291cba202431f89db24da325407f882b0792294a1c9c5f508c24edc2de432f8bfa118419783519962040c87e432f969a0c242fe84610b7a0ca6081925286131d749db42fd8e5a11842fa8565286e22dca6442eba90644748e590a2853727645be8c5713b63c4412485f0851b4e2c4b0958a8517178ca9541bf85723d546de848c80f3024c2fb8353104a01e40df8b411476277c9598e0d1692037c3af91d924223614088867717ca51620dfc1bf1a1a024c2fb8855103a0d4c408828b0afa0a3431f9134851b36b464a87368517024c0df83530bee204414581af051a01e44128335053618fc503897b14a10a6e2fb835301ce00a47d2428b8bee215440c8e6f2cae3e2a0dfc28d00f2024c2fb829b037e1954145429b8bee15f419a81bf214a18fc76c428d80f20f8404985f7104a4acc146917d13aa0cd45f188452b021e5c3608a3f17da1e142b48bc30ded0a3604985f7256601e40a585f706a60a2c32a8a6b01ce008c7228a368517209437b8805035e0dbc2b99777111a417203cc09300f204be399812f1abd04e616290ac80f3024c16f8147023a0a2c09c8b4914762b7c70680791f2a037c31f91bb165d0a2e84f956a8273024c16f8147023a0f842fb8353104a04e40df863f0cce19aca1b96ff0cee19e45288d49285248aa0dfc3e1066a039c0158a3f190a286a073ce0d20ba037c2b485b68127006451581531646024c07381bf041f574420441bf8e6606fc2da8797003228ac1a9882520ba21147a295772e2d06fe399835300320cbc63e903d1639039e04980191646054c58f83e11456209459091cf0d82039c1978ac117da18349bf40e7803220948e78b2102a62c7c04986470c922c8c1f08a2b06a62b5c5d38d0d0a9a5a94586886910fe227c07e89ff11f2039c9d140fd948245a4445409380322c8c0a9882501261b348e78dad13ee21d44f8886d003228aca3f8bcb1dfa406c1978d733049024e6d689eb18ae00645918b2101262c343008c2119ea2c92049c019164236b44f58c5713e225a45918153163e0d4c251809318422c943cb97852c6e2c7408e828d003e0c22049c5eb260e2c7202ec6790d822fbc6348925151a5a744db8bb70c3211ec8764025863640ca00cc0250b2203f42f58019035e054c9a1828a8033009400c805d01fa007c2f58093104a15b40df89f113e627ac4fb8f051a72271462b8875041e2c4c5a18ac72f1e423c074829b26862d04ac091691482471c733972a85372d0c58986430ada14f456e804b1bb2386c0f994051905083e00c805d004a15b4321820f268614f414d8abf162e2b543af831d1bfa267c907879d26fa112c2aa8955280a220214dc6431e11083e4128bb12f9506fe321802500ba03f404990352c2e0f24bf040fd812600942c880fd037e04d43028391041e054c638859100660474147802506a6006414d8add2c064e548bf944912360a843ae95dc85371d7c19e856b07a2586c9e793df29ca27c44f589f70d021a0c3cf81bb1dfe30bc51c887511160e8c9ca841323ee231c15f822321190a3e5968a6f15b1083e00c8591035e3d14321820f165a2c3c517875f0892) (q (ReplayFast.packedGroup 6 0x25144ec8b7d18ae211c519893b05962bbc4228795068e07a42ac88290eba0f8c1e48ce50c2a2cdc3b4887f11061acc8dd837d1656084c7928a21111600e47c046b3a86e041c0408fdb0ac6025c2758b650a4118560d78a330d9a17bc083808109f23e1a2f7c37d06f205c411c80ff2c4115661f183c9163e50dc01a8b111466209c6818f7309f2141c040810723760df459582130dbe12b459b846f08f2170c59c83890e2e35a20f4ca3303d2276c4f285ef192a21d49c5882a821b06bc59e8a331602043419e83d11012276c2f78c95121e4452257c55907a212bc58045598ab20af40d78b3d1466202c2f7c9db2d0e3254723864e8ab304340f484af87920f84577834709d20ac4bca41e9835e32ac59e410d835e2cf47638b00806b2c7c4188a33006a2ce40538b3b021a2cfc1bd89db13b2279449d8c9518ae21d4165884515de1e540f4863f286e32e42748b0083d320c40868b3f0aca17d42f186b703be10441e88b0119f23f6a053c1af18be2cf204dc0ff0f2217ba01acb1f06562cdc379809b0e421ca459d8adb006a07a459f409b963e029c04d8b3b095e0cac59b86f3006a2cfc53d85f51062101441f92ad2906102c0e68f56895f06bc59e832b166e2cec40489d916fa1bcc01a8b3f10623a0c59585f5080a17145ca8b79095e593c8968aef13ba2b12257c801221203fa04dc0a7163e17d44188565021a5d9c59f809b035e20c458f810d167a0cac59b8e83101210144ec834f18ae12bc422875d0f2a185409dc4e9286d029e0d78b3d163e0cac59b88311d062cac37985f51466029c56d81e9167e1ce44048b3b13b627844ec89e51276159464a8cb718ae2df443a976705963c94422969f2d0e2bbc3ca8ea3095e1d743b487f110d22ad418788c32132463420a81e50276387a257c1af167a2cfc404893b14660b2c57789db192a5a7c4ca8b1f297620ac68183c90a0e2244a3b41e9835e2cf42fa8831021a2cec40489e113ca271443a831d0cd220c46ab84150792077c41f86b70eba5ae2053c1af167a0cac59b88311d061bcc0f48565167600d44048b3f13b22df405381112a3237a46e48b0119962bba053c32b166e07a42b28b3b0de600d459f88311d06029c0af8820814f06bc59e81e90aca2cec1958b3710121bcc01a8b3f13ca21d44f188b113c227144ed890f14f6157c2ac854f10623a0c2fa86b30f8a103c18784af15465d6c13087b30bc6029c97944af83ba05847978b01290612ba3e2c1af167a0f2441f875d0f96486420687950f8a363407f47c596565f0c89680df25ba2b120f4c1af167a17d4418809b167e29ec35b81df1012279443a8411079251bc0f480dc813720c47418b2b0bea28cc1bd89d91276315c5be82cb108a2bbc3ca87c5158a5e445d983890ffa091ca9c809a90cf06bc59e8b2b14665d3c69e841a90cb087c46245e381fe1e442f1485190d6462a427c3010e2921365c780f890970c943ae86a38fde1a8c3f848418f162bba418c677171920860d78b3d160206445778b2b0e72202459f89d916fa57045628f991f1100561f08409066a00522bbc57712d913c66f492c90226295220fc335252105e615b82b1083e005c27384f102f1205e3b48880902b2c045be8c5707260cf4948480581fe32cc2f1435b88921d7c1ad86de8faf471c3e8c88b19dd1f1e36080a31e691cf6ac28ac48e73391401ac1af167a1d7c40489e1138a1ce439e914110e2140c01a473d835e2cf440489d916fa276c4ca878c8e731e7439c4035946606bc59e8aad160220244ed8c950ebe2dd4577834710560f8c1e48871034227844e289d916fa1cf495b89951102234401a8be90f8e096c1c147c7835e2cf440489e1138a1d7c6fe899f0a561ce239ec1af167a20244ed8c95132a1d7c3fd887110561b640d0873c8e7306bc59e880913b22df462b89e1138a276c4ca8a330ebe1ce41f283e3238e1e343e387fb0e7a1b623e3c38325a23a443dccd35111d1e36545833f070500d66e8821304da51dc01a47719516096a39ec1af167a20244ed8995059a1d7c51987fb03ee0d0443886d71c265a6c68147399d1e276a398c735209506461e5837b13ca21d4208833713b6341c1af81971376370448783a310ce445a0b6c3cb066e247c48e88f9121e0d7c1d1911705e6070c05d819102d91cae476831e8e131b2443046ed835e2cf463981af167a192c3768e7f15dd1bb60d78b3d0c9632e458083471016276c62588290a1239cc2cd46e388861b4c01c88bc86b71d7c0d78b3d132a32541a58c4b0b2228cc847882b08923f2c6da82cd0b3658141ad86c5006a3742367c887154223344f490dc8d7b276463489e1138a27e45aa8f1924311a7613396f11231169e2cf960501dd106e40589d90752443c78f434d869a51d21cacc1909225f6c2ef4351965239fc5934329a6e2504a170c71b05c20ca44c2880286570b84a8143298e36118437690390412200c170c46128460b842fa906485c31c6c69495ef08c2508c376869d18a6503c2d382e108c234fc3e8810329910b862d395ef08c21c6c376869d146a20041098d2906520d441ca912905c20f1c9e2841b01be1dc4aaa432988c2508caf7871b0dda1a74629940f0656037c79480ff100234a43ae82e124a65d6c0818be7278a55ec7b4841a85c3169caf7846128461c6c376869d18a6) (ReplayFast.packedGroup 6 0x2b6c06480a7167103260d78b3d006a0454577880913c225144ed8c4b132a064458080c90b2220c4519803f162214d459b94d929f2125c1a797dc8a6b1124543960118f63a54072844f1701045608a8adb0a0706bc59e80051012279443a89d918ae0c7406485bf12c60e4e03a8414822b045459c81af167a317c002435b83c2045c09f4115819206bc59e8005006a16444188a33007e2c4440489db13c232544e28115167e1bb41ad8b3718aa1c74b6b851d08ca1d747d989e70f2a06e43e187c11a7a15445e2435b800a06bc59e80351012276c4ca835a822b06bc59e8035019220c401f8b1130222cdc22481150c7e19bc78d866d1d2a3e2411a85690d522aa40b7d4f50bad045600281af167a20244ed89d918ae243c06485bf266204546a2883f16020f24423884512c6070c3ca8d09074d045601a8005035e2cf440489db132a27645be8c5718961d745bc8835211a3f2c10980df238e46dc8818392819318545778535167e045459b80c909f248f40d78b3d006a1a1459541158c2a2bbc29a8b3f019213e491e81af167a00d459580050ec2112c4038dd313b627844ec863f0a0626544e28b7d133e1b5c36f8adb0ff6084ca3791b71f8a0e12064c6ff0eba06bc59e803516560014359880713ca21d44ec8b7d13c227144ed8c4b132a2cdcba78a33257e1af408a80c90db2258436740c9835e2cf401a8b2b000a1acc403974f0dfe1d7435e89e510ea276c62592bf13b2315c4f18b3714661fec36286c3238e3c94442888f14c22f1445d88c310c2346c0648414822b06bc59e80351656001435988072e9e1bfc3ae86bd13ca21d44ed8c4b257e276462b89e1138a26544f18b3714660c746fe899f082a1ce43fd86c50d861e7c7928885111e298445d88c310c2346c064c1e501c604540b780c88e731b646da896102111bfe0d78b3d006a2cac00286b3100e279443a89d918d2278465b89db18962cdc30a8535167e28cc95f87390c7e3c6c6e98def057a110c44088831182227437f8adb063a105470880e3027a2a1413e46ff93b6312c01a8b2b0c7e37bc06f8535167e18545778f1b0cda27645be86ff046a506c7e28de916011ce60d78b3d006a2cac002880713ca21d44ed8c4b257e276462b8535167e18545778a331a8a2c0464791c71e4a451a37fc63f1e3637bc1fb80df22b91ace30a8aef0a6a2cfc0d78b3d006a2cac0028a331016276c4ec89e51896315c43a8c8f257e3c945e2840f07921a1688e863f1e36374c21b86648c2b06bc59e8035000a2cac40589db1896279443a92bf13b22df462b89e1138a372488589dd0c2a4b0434282ed117e323c44583150f3e1f22342c1af167a00140c88b010a6a2cfc30a84f9290600d4595880b13b6341c4f28875066a26ec4ec8b7d1b92047c8858c4b257e315c4ca84152afe0c7456d8c8f14c21a1488e877b18623c6a342ca33166e1d842204615806a06bc59e80051656202c4ed8d0713ca21d419a89bb13b22df44ee910b18964afc62b8a33110223040f28415191e2f1229ac005035e2cf401a8b2b1016279443a940513b2315c4ed8c951e4a471c433449fac0a03b436a8e96828737bc921859f0a0e110c43f88610676375a002cb3b000a2bbc0a1878b167d050e0d78b3d006a202c4f2887513b22df462b89db192a16445198d3d108a211c29a83e3028616fc792910f10ce127c17a9020828706bc59e80350b222cec40589db192a276462b89e510ea34f429a83e319ca211c51981430dda21fc440898311de1a140448de48a6b1044415840f105a4e2c29a8a88800b2cec0c88b01000a4cd459f44399b763722002c3e1066a06bc59e80350b22202c73f8f9113b619343258d071d6e39542ca82cf000a10e22acd34b08c61bbc119837522f511467f48f9e86f71784a5a41e9827a11420c7c1e3033e362a086ce9f0dfd00d60d78b3d163e28cc08681e9166e202439c89db13b2279459f8a7b121e315c5be887506f62bbc01a8b7928de35147fc83c9160213e4208840f1e5e0cf467292d1031e2f1201ac37b15de06bc59e810d03d22cdc40489d916fa315c4f0894513b6243c39c8b3f006a2c4458f8a33031a041c8b38b2b0ab22c04423833d1bd2470c2e1811f12da500c3618bbe8ab304340f48b370e722cfc58f837b15de041c8b38b2b035e2cf440489d914f601f47fc875d16fa00d42579103158a084c9cc437b835e2cf408681e9166e20244ec8c57163e1ce459f8b7d13b6341c4ca8a7b0f6e00d44188a33032242046e48b0102220deca3784af2f22178467a91bb0bba2ce424c94b0895f01f42fc81030b7a2e3c233439f93b22df46e4833513ca21d44ed8d07132a10441af84b1026e02e40f2844111810dee4ec8b7d1b920cd44f2887513b6341c1e4948308220d7c25884f9026e065c1cf41e9835e2cf458f8a3303d22bbc0c8833510122c044ed893b1a0e0b2c59f8a7b0ef644741e4948306ba118c5de41e9835e2cf40868b1f14660dec55688091602317c0f489e113b20d1c59c83c9196e315c4228795095e494c3bf81070bdd12be1a38035162206bc58f96d70eaa2b6ca3b82b905620c7410980ff286e3f9439e437b835e2cf458f8b3f14f6458440789d90ef6351440a410d9676043459f933516020644420410d963e00d45888b3b095e50dc086837b13b63254b43899513c2)))) (q (q (ReplayFast.packedGroup 6 0x7263d388550e3e4ed438581c90e19072e0428019008e2b5c5908a2b00661f6400286f32ba258f442a80931a1a2bac052854d128e2fcc3ca8b1d2fc217ac19883ef0eee158c90187f303960be416041c9860250a43ad41c7856e4ab4a178d40837f0cd4423977705e238e44ff89fd111a07fc47c892d0c36186406081c1084a218445c83030d9e05aa0a6d2710941032608f8a6c80bf4b4c3854047839a011c07f8e7b0afe3d540d3801d03920a5406485f71a4a1adc02f934b0a3214349a7405f9cf63d540d381be808f06d40f381cd10ee0ef402387590856017c985912680bf079c43b83bd008e1d6421583470bee082c2dc404783ce21dc1de81d10f2a07343ae804726162de402f863f2a39011e43b834703ce011c2dd85b3034a385a023c75d10ee0d1c22d81db16f23e2c2fb85b701be25f41a3805f274e05340e887951f72011c31081c72c32005c33b87b305ed076e0f383bd039a17dc0ed41e7a74e07440e681b510ee0d1c0f3874d0e960f0c1729339172a0b2422b845b01021e4c12181b117b21eac3e787d30f9a16dc135881b098a3e82164c5bb0b6606c470b41e7836a21dc0f382c91886115c1d98080859306d40f38877068e082e06f897d10ee0d1c0a681d10f2a349473c8fb9008f001433c8caf000a349404285ff068e0ccc75b80470a2e4accb9993e8808f02146358ef1008e23947da879083cf07340e881b510ee0d1c199814d0f2a082c06f81b10366040c0d583c3107e035c15b875100be079c21485af052e005c0ee86771022595442189ff11f221b41c182470e221c9c75b84ce852f152c29f86b6841717dcaff414d8afa05340da857d0bca3f0403d807d08a6116c214962b041505362be81b5029a020422b943726750536164857d274e17940e682b1029a16cc781829707670d3c21595bc829b07342be85e505920b641d99223069e56f43b6842f0bb6175c643814d0d3220721d9c1cd0afa179416482d9076621dcadc42d985620efc1e1834f2b7a2e1c21787b4859315f49d385e503a207343a6874b1b323e7c6bb81b50786076c5bc8f8b24a6017c16c863f059247242dc849701be406c9f442d98bca15f42d982c988a6052a0edc07b26160b620e8c1cd1fd203fc0e882b1056e0b241a781db0bca0b841db80811f8210a403b85d6876f147c6ff42e18ea62d942758fc10101076e0e882c9069e07347f482b101fe076c3a98b6509d602040f3c5f71f81076e164834f03b610a40e68fe901fe558c0e882b1286d076e0e882b703b60a443a782c9077a0ec41a7834705624054ba9845308ae02046928a1d286e0b840f390be85c317dc40841db83b60b241a781d1056207347f480ff05c210a4ba242e183b607443a782c9069e0d1c0e68fe9056203fc80a975308a602144128a1d0bee2154a5592e083b734940e8874f0eba0b241a78347039a3fa40ed805f05c2382c8e4849506ce0dbc17bcd8527d10b867ec81b3020606ac17097530b5e2042170c5470a761fda164c1cd08a1076e15b82b10c425264a3080170a86496c84583bd1be507460e68fe903a2076c85a834e83b721dc0c283c683a307347f481db03a20a5e43b80cd078d07460e881db039a3fa407f8347069e1d6c21585b30bfe25f48948b9a83a3076c06f81cd0c7e4c2c16080810eaa0b945bc8f8b24a60efc1e1805f068e0744894875b04ea32743e241db852e076c160c51f0a221d5a0edc1cd052e4c2c0ed4297839a3fa407f85b70b7617ec49a8f7483b707347f480ff010206d4a2284e91c16310a0e6c1cd07723e7c0e683bb274e15fc1dc887703a625cc17b41cd8592076c15c8a53052a0a5c246934f17325054bf2850d299e005c0e687f6852f076c5298b950582100c0d88cf91b7a0b2414a82b9004217dca4785bd09ee144c2688973052e1fdc7bf972f0ace12e45ed82e0852b0ae499c89a883b70b0407f85f310ee0edc0ed85e5080e25cc3ad842b085e4cec7e085b9266e176c14a86992bd9076e69285f310ee0edc07f805f102a1d6c3ac879512e61d7414b809f039a076c2fb951d0c7e16cc22984570ace1fda40ac05f0be621dc07f82c1059210ac2fb89d70b7218fc06f87c589ba001480d8aed1ee219e4495927685830b241608d7701fe462452983c926960fbc7ff8795299e25cc0e6884513fa32543e289a9269e14343fbc5f70d6d1f16696805e859315fc3108973059215fca30929b036906fe20181be848b0d34b8187f704891f069a5973a8f234c144fe8a01192a27145ba90828f1701e4575473d8066548239cc02900560d9225ac4b5077d1bfe08e8b0881373c7404d46ed909a4bf2369cf6d2f791b3e1ef835e8d7b16ec74584630dce3fe22bbca7d067615da359c50919791a16abe8752850702f4141465f9142222c8b882f507110afe544840d19b6220415f910c8c2b339419e85f10012229229ac6c30909140e3fc86d318f514064418e13113a169a112c1052ad906be19d886083234bb40c941158ef6197c1198ff908c6414a064cf551cf607540d3801c814f20244f2887513b6341c03383df1bae03b428087fd06720cec63d8e2d089210ec0cd885b082e231c18e8224806b20244f0894513b6341c6258995210214d2002c1af167a001401a811515de20244f2887513b22df44ed8d07127628cc1658335262a26ec6eb82470a06) (ReplayFast.packedGroup 6 0x54c5918b21000a414405282512d4a21b43d089ed123e27fc3b48a411bb5007e00f8855128d01e6042801900462b5c0118085003200cc08e83d100f2251c42a8b2500624004590980d164501e619e8b1d07a228ac9de8ac1120621b464a890f123e27fc95a8cb9222a3394792814c804700cc08e80850bee008c63582df10aa308c40c881d258e01e41c880930152240c4368995192a247c4ff884719ca19dc0c38005219e516433c867f14261b0456c8a2f161e2b0c99283d11bb502a6019811d067a4c4c6f49079262101e62fb802310aa4b1c40c808518d601e46118033023a573c57980cb256a1cfc4f8867712d202a40c38e64819702140118c6b00f22bcc42a92c715d2308c2fb88190eba39bc054800515da017e23c8098804717dc019811d010a008c02f80cb01a21ccc9c793c5019e54347f5830f0e62015c06d83ad1abe46541298299286e357206dc023025e0346011805f019600cc08e80d11de21c9c9e28913019e052c2488d150f2a04ca067c0850066573c412811d145e2bb45618fb9058a31d409b8e80819717dc042882526863e9c957814b0ded017e01185f70066017c7d392af1fce00cc08e80850bee008c02f92af26863e9c002927713fa32544ff8969104a5f2c04c93072a76586c5a0405f80460214019811d00be034477893c501963bc42fb857f23b219548948a6b1d4e037202fc023010a00cc08e938f278a017c065c00524ee27fc4fe886d058a2ecc55d405f8caa357453940238bee00cc08e80230196017c90b865301b615fc8ec865514e63a944018209019d036e18e8033023a02141e8810a80bf032c011805f0272036c66c8b17009633642fb8033023a0cf4470811b23b2037c0a04139a2a216fc2fb8ab90272046c87780050afe5bd209cc7192f4e38fa085c00526ae49da06dd1510b7e00cc08e808507a20cf46ab891f123621b462b931324ee1c6425980048197032c2fb8033023a021490b80db15b22b442be82c50e6d036e019811d010a017c09c80a915d9032e02f80cb01522cc2065c05f019602a456c40cb8bee00cc08e89132c9e0cf4011808507a2355c800950d20322cba011c02300be052c019811d010a0f44065800501b62b640188b2c81b70f4433c9277279e28143af88751399032e019805f0bee3f9a011c05f0296008c0a3405f81b6032c2fb8033010a209402f8a67103e042c42288470f2a19dc0c3836f0afa4f645f28f4f2a821224777933b286e199c11782af268e1d52085c0850196017c5338033023a042c5a489ff10da5b0a085c3d11c6200c418e8b41081e56048f1405f80660474042805f07a2042a02fc033023a036c19e93410722032c2fb808519b228fc5708b4307a2051c2be82412a1a42945a484111a6e325402f81e1256a585c3d0814d8a16376a0a3c033023a02141e88a3f166204c4481886d192a243c48f89ff256a585c20784111e4a49dc285819b057d042e01980db0722032c08e8085028e042c14741478066047406d833d2682032c04282412a1a4e54718410b82162ae4b678adc821700c49ca8ac72cea247a06dc0cb010a00cc35240d1810a209403c93e8819717dc042895d065601e45ea40a9812615f42f58033023a052c00f80a92c9e52d403f8faf2d1e199438c976d067a32447d688130b5902a6019811d010a051cae78ad115d207bc57a804b063a103c48f891b1a72315c70d8845048e1e5476690ba812721546518cf118d615f4019811d010a17ac19e90a50126325431f803319720472049c5e50afa16dc99d91051921017e1d78084808f0cd466e4033808e017c04980a9010a006401987d9000a032c06d80d1054a163c575903d066a47cc58e40db808e00cc00280cb00be024c054871901b6007c2c184bd17be35c408540db80be024c0238033000a032c8a580850e32071c37986cd003228ac58e873d24ee27fc50288f910ea00545758d77071e036a065c085003217ac0a640a98f4e1dcc42a94d5258e1a12049c05f010a006402380331646024c56b95d10152032c303884713fe21b471a978b04de18146108b248153011c04280190f15024e02f8367010a006402394090f15017e04280190fb2011c02f80a9239e024c42a8f0f15d502a60428019008e017c51580330e4e05645758409048e50943ca8c33108a2c944fe8c95015105660428019008e00cc0028d77071e4d0c64b814d8c0a413458e405f810a00640238b2100661f6456b81cb16460724592805f24fe00c457583c91aee08344cc97e110261cf40e380db84ca00da02fc0850032011c5908ad70066072c59181c9164a1d7c02f87b10f660a4406d814d068e345c18e8b5e829b021400c804715ae00cc0e481cd1649036e02380850032072c5918b2115ae00cc0e48b2503a2011c01980850032072c59181c90572017c3ca8b2115ae2c943af80052fb639a458e405f808e00cc042801903962c8c0e48ad716421f6400280db05720ac415b830100be1c3413a8725280e2c340a687531b9a076cbed8431163a126c2a386bb0d6a077c3028ac102b2012c69d41db808e00cc0e4808500322b5c59281d19aee073693f8aea829b139c2758291029a04ac34785eb1201036e0428019008e2c8456b803303962c8c0e48b250fb21d543ad972f172249fc0428019008e00cc57583471aee5fb425a843301b5)) (q (ReplayFast.packedGroup 6 0xee22e5cc7f0086176223ac4750b951c7e090811f052915462a8879d1cd6323a38cc6c10f2e407207ac17d14a606dc26280f509ce001228cc5190acd1b3e75a84c48d7b13cc3a946a7810205f42c646a59c022f8452484c50ca6163a349c653098a1a46279868d8a76163a345d4b50206242a344c5ed0b051a1e268858e8d0b216c057467582fa0012330c4f5097649b2049c7350656014c049465d88f6216a240c64502ca12042cd462d8a2618b232dc63f210e144a32cc1850b19173e34785cf0d6d195e0cf8b808b2f01fc03d85968cab008424b97db0869194e2888517010118f626c854926b518eeabe96588783060c29f83c11002163231cc5131a890b4e16983232f7918de28f863582c216322c9c5bd0b66037c7d486ef107e164c0a9463387961bfa318c37906fa08e40f74605869e005c4e586a70c0918b6262858e8c571c743d78261064a1c3c3f882c90dd1188619395b28c37116c374460b8afa40ea304c3c907c220fc0e446078c7e166a302c185078d180625e8802890312044ac45ff81d6375c5ce92e310fe1b54538859e89db150c27680168bf7163c93380048bef27ec0a9448d8bfa339a23fca9111050e3e1d183ab1da2059c53042fd891a2b3a12ac47f127224f442e825510d508de11b838f1a7e3ac211bc23705fa1e2486045f38bea1cc22f7cc73206917ae321856d1755174637486ef0e6a28d2294c56d24ba40d2194cd130651131e40389db189614a496084c711290b8e3e185050f9108a64e8848f00a61594bb383270ba20b8c11487f101f246e49b845e583da145c35b42c789e6163a032c065058d018e03380628bb715f4c11411d8ffa04720bdc7fb02f516be2b6978e8233078408c40d197320342201cfa9080501268bc804887231a341c845ad80f648aa2cbc60b0ce90076305801c8313182c0c4418b8c16062a27bc60b09ed001631d80048b1f18d4002458d8c6e00122c4d5e7000906160c280048b0f163400244ef89de00122c2c65d0009160633080048aff18ac00245638c6200120bbc177000905f60be80048307060c00245478c6600122a1c693000914fe34580048a771a24002451f8d0e001228bc65b0009144e32c80048a23195c00244f58caa0012279c4f3000913b6348800489cf13d400244d189da0012262cd53000912f62c28004897715fc00240db8ff6036a227c02914290b1e283844e8117190c045406380c60b1a170c58105c1092e006824a897359b40e444b597de32b2259c3cb0fcd110698f844084ef190cbd54137826e1bfa053c56d04ed018603080a6823319ec08c44a18b2e072224ac57112dd123672181c888af4c5c0a94451a64e051a219d257039110c6b128140885f1efc20440cfafb6033a097c12f03a110ae2fa8e3a880f1cbcae244038a661af21e1c02919a50ef62c38ff4877700b470943b9805637421dbc6031ebd0ece03f911a875f20240c3428b8b7e0a2a1d6c57d21d50e6e390898c8733027452743918afa31021c7c5fd09750dbe38d858886cf1eb47ea43518bf25f12198c5812f6d0cbe2be89c885f333140e842f78ce2479a172c77f2db90b7e6b681d0859310a4a9642c58c720012160c63d0009033e26180ce803300642f742a580320d42151c01921090a7e00c95fa85330064456429580322122148c01911510a3e00c8b62850b0064b1c427580324bca137c0192ea109ae00c96e084cb0064aed4253803255e2121c01920ed090600c93fa844f0064a1042158032557a106c01929a5082e00c95e284130064a3b4203803255520f9c019272507be00c839a83cf006442b41db80322b8a0e8c0191485073600c8398839700645a741c980322d4a0e3c0191631061e00c8b3282f30064304415980322c9a0a9c01915ed053600c8acc829700643a3414780322d2a0a0c019168904e600c8748826f2c146268b02826708acafa412f805a28ac6e98a2e823b186430e81c327c9042e00c8b5316162d1c8088ae481d3006445940a9815253ca06dc6c30d8a364a06ac73b00a6180c9ad40d18eaa05e43a940cf81ea5622065c019233102ae2cd859d01d2384a054d4ed0a3608949b4949d2696513a049c5fd2325021600c8857050901e600c8e091665017e8c2875680674714401402f867a3cbc1d1820310c22ac4151888e80471da43b589ff13fa193c4b4890f032a4fe46d8401f923e27fc711841519ca29040fc4019810a00644128033023a008c1e8801f005e2bac02f8e63053e4d0c5928b210bd618043af93df0e7e1e54055860680bf021400c81531646001403c85eb0c022c7402f8b0c80f3021400c882525664abc8e7402f803e021400c802314560cbc0178ac10c0a5cfa017c08500660474162891d12060f442088de9026e383200fc033023a021400c802315ae007c575832f058a247489f8b25005e4dcc560402f810a00640118033023a2b5c00f8aeb058a247489f8b251a1a2c341e8840f062210444fe8967066e0cbc5158d4b18022c746728f2d1bc6223c10a80e1026e47ac430401f8046021400c8ad7006604741e88a2b104a0d4c03c862d161a007c560804b01262c94018831d005e3324590840f123e24744908d39192a271470d8cb9074207cc11380d5119a001432488868127008c042801915ae01e4412862d003e2b042f58033023a0f445158e631842) (q (ReplayFast.packedGroup 6 0x1d64bf284f70ace147c35b8f070b1911d68c1875888cf147c1cf42978cd2026c2fc829708ce11d427cc4bb1d26169223ac1150cd2447478b877b066217e488387c301f20abc8b6875488cf1dec09884bb01fe16945cc87951aa10a5e40489d916fa315c4ed809b0bf204d43348297108e211433b839f24ee19fc30a8afe873f12ec1c7d1850b1d0a5e2fc8669095e2e3c0af946f16f2520c0c59277044b19a42fc85a5274e1bb20c5c4d10f9a4d3c07c41318b66166423186e12909026e334818b0bea026c429856524061afc0d68e588137062c2fa81150cd204c40a681cb02a608940c3916701361bfc1e58be3108e33d433b8e83028d08960a98335029a17d43348bb3120621b468389ff24ee12ecbe180df013618cc1af4131831617d408a86690262459c06f809b1afe27fc9e28845108e19dc74190bb21e20f2c5828cf5160d04c60c585f5022a04c4be084610e621dec2d584ce8263045440589d9044a279443a8b7d18ae276c6838995031617d43348297278a04c433188452c1e0e3c93b8aed15fe42049c483cb1b8e0e7a14bc09b036349dc97e409ba2520a5c0d883f3273e026a14bd46f14a601ec04d422598ae062c2fa8669022a12ecbe19129191a16320c5d05f0cd2045427c82250afa459c2f0818b0b660a5c7528463223a1dec33887c2852f15f42d980df022a054c0e5814d03a2162c41f83c903622f8c2fb897d148233946838467123a1f6478b4225822a054c19a814d038e19a40c389dd0236240c483890910da43bc683890f128a24a448f89ff08ea0a5c88e877b0792089477d86fe852f04540a983350396071c0e88141052e0f24208835f06a204f42239206852f04540a9866928de5da414b88110dfe037c1e585f689f319a429984f90afa459c2f085b30bb644743bd8ea508c606c4040867185ae1d642f3d7e509ed176e2be85b3022a176c0d8897d08ce56e478b45db8afa16cc41f858ba61210a42ed44f98a6619a42c5911d07921dec08a880b13b2315c4ed890f09f24f1442292770f2a524457f44f99016278c458957513ca21d44ec8c5709f1162e08a85330b160f2440589e3116255d44f2887513b22df462b84f90cc604c493b85e715da01ac0348761073d13e61e4948309f2179e1c782bb19ca0d422c5c115101627645be8c5713b6341c4ca85330cd251bc41f875d031a198c1c79277057633544228aed0cfe0bfc8408dc902261102299c1150cd212ec40589d918ae14cc88e877b044a211c42286770f2a16343aa81a705ae0fea299c1151016276462b84bb0cd2211c33b858d0b1e44a43da4297897619d40be918329c21632112c4bb0cd2520c3e78bcf246a4604002418b897619a48b3851f2252163208ac18b247a19c4299822529e61fcc082811507ee0fc41e485f90bce205440285bd1bc2460c09c87530eb21e5485397a12caa0a5c42281df124507de0fb83b888070bbc44a4351881e0d44208438fa4ee2b0a1a8c1e10fa50aee93b8b30844b062c112905f247a19c427c83f907e214cc409880f13b627644f1890f18ae2df445881312aea211467292770f2a1e7c57f92f117220a841c74225a47a19c41f884bb09a217ec25d86710b761f3428e8fe0831719a40c582bb0b1604141be8213044a100c2fe853329e64ee441f946f0b7a178c97e84bb0eba1dd421b82050d1a07b45a18add036e45bc734951916821e541a884bf0e290aee334946f020e062c15d85bb08a62ed2346cc470dbd0aee400881901fd062e334911d107e291440a946f020e01ec03e8533103603fc2db85bb28721ac434f9183036e163c6bb880f13b2315c0c5809d05763b2c7ba44ef89de1a3240ac1050bf244dc40a85bc826304c458347f3820a1fca40ec8050101205621693088a6714cc0a0905f039619a440a81050bf244dc2f391650b7a200425d81db030e10dc93b831d13fe281477f8875081e0f2441f911915652056334814d102a17d42f1881b07e20fdc1fc82990dfe10ac48984bb25762eca40dc0211d4651bc083881986fa0de411581ee902b053452286690a662044083946f07e248f44098187023643bc25d84d10bf5204e2be85e11f922012408c66922ce061c08d90ef09765f0c2dd869f2306163a3fbc8771f3a0df22f3cba1226d16d62be85e68a6714cc88e81158ef6100c08a83f1247a3ddc2da88048fe7117485e44938926005a23ac68108e91f9e771895a8fb30f24a41840f082213e43e9c1e317891f3e25d87cd225200142c6850f29c11f3625d85b70b761a7c287858e8f8b027c8d147c381023c742db81b1107d1efe229941c8f6b460c2dd47ad908e383c4ff86c310da3c446f4824d0e3d1eae0108fdb17ba01f427b479989a21d623c8c17d0f163f6c0c2478b89ce1d4a12cc7a304b23012343c07327e5130625e868683ab1af42689431000a163c0ea84c08dfb3d6437e86fb04b23a7a0b2c16702ca05a444088830f323d6443086c708e61bea39ec5ed17324ab4bed873c8f1317b439e47338e661b3c922858e8eff08b412f834c801300240b546898bda01dcbed868920e51d5eaf2934f002e131429f858e8d2713cc2d6934f0d250bfe3cf82fe8d7b1ec435e47518e8e1d4a3a4c75309d21d1e26880808e7b01dc5d247338976186c78686588e4f315c37a8f2514c118d631a8f2e8e4b1b5c36f86c5059a) (ReplayFast.packedGroup 6 0x315c03a89e510ea278c4588b7d13c225144ed89950b7e1e743cb8003082a14d449c8937096d14d63de87bb282214d46da40038b7e000c87285f1144512de43c89d918ae279443a89e1128a276c6258995072611243de87bb063a12dc6da8fcb009a038c536460b8ada20244f2887513b6312c26b8ed11a36104432281971c591556057848c89af15b482b448d8aaa2f143e540f58f3a1e7c44788d305fe222c3cb8795091a16fc40480f513b6276457d8b1516fa0cf47b2856d0bb512363ce879f111e234c44582ff0b7e1e5c3ca880913b627644f2899516fa21d407a8a27162a5efc78d85c30ada176c3fd80390886563a07ac80913ca21d44ed8c4b132a11247b2856d18121114b028881015e25848464035808e10fc0af880713ca21d44ec8b7d18ae27844a289db1896011c3ce8035087a0bfc07a8a3716062c4c596833d108e12341c2443d8b264bc496840f5900e279443a89d916fa315c4ed8c4b132a1e7c3ce82ff111e234c21e8afb161e0cf4ae08f1128d64afc68897f0806b201c4ec8c6916fa315c3ca8035165a49dcbdf85130b16066433b83f51ed603d45634035900e276462b879509ae00d42c98b0e806b29040dc8f25104a28bcbdf858b033214ec0c683f502fa005c01a82b72fda2bb22c9c6830242385226bc80713ca21d44ec8b7d18ae276c62589950f3e1e743ca82ff087a2c3c93b97bf1c4a162a21ec88b087a11244458a2f1eca15b42229605178a22045ff80af081e135c392443d85be15ac95f95f3015e0a0c5368db483332de43a8415f8f2e2c8c5908b0d14561e7440489db13c227644f2894518ae2df443a85930b7e057c57e833d1aea4b4423782ff0c2a500c257415f8f2e2c8c2df899516422c34515879f0f3a1e54bdf85ab1e36223c44588d30b8610f42ed87f90af62a440af88a50f1a0d443dd80af0332105221eca2b0ff600e421e958e8bb70e0c4b68d672fe209b409c45c38a3e162a2c9cc6916fa315c3cb8b2314561e5458e92770b262bf419e8de923863c944b6811f14da0bfa2c9c5132f7e162c33b853f0a763dac00b8ac1056e4ab4a228b9501eb07b407a458b8a26176c26884e7290602040dd817d14a510fe02385c3160e10fc3bd880713b627646838c57108a1e543aa87532afa414c10982d5040e370478d8af5223a3fe41b584d12fba0aea21fc825008e170c5838b17164a201c4ec8c5719ca21144f2887516fa276c4ca8cd5168637a421f858b038a16fc2c945db97ba18b22e1c0471016276462b85c3108a1e542ed45fb8ef61a4c28983fb0eae1344a4145db8ef65efc3a98f1b2afa44746a29053079251f457a45c3964a202c4ec8c57104a10fc42285bf16862c5c40589e510ea27645be8c5713c225144ed8995104a162c2d589af0b2516ae52085998a3e144c25e82f70b1a13440be948328dd162e5a18b1705de3e0471187fb0ffa162c75745938892202c4f2887513b2315c4ed8995011e21444d893bb051a1dbc2228f64887f2c5c5928b430892202c4f2887513b231a45be8c5713b6312c4ca8b312a8a10fc95f8dd30b161fec36085331089162e5a18b17147e4e34a97969b12c232f2299d0dd1f02214227cc7fb066a0cfcb4d9048895f3b441a8448da57e170c7608d1a88a729b45b343fb8a2620fa198c64522a50bde28f8513048b12f42c7422d887606ba112c75d042642320f8cf1b0cb608ecafb41bb898a19620d7c339035d059e0b3911683171b0c007415f8ec2379a098c4e70f7d0456268800501f31e440c197f681370aec049d27709c9011e334809b0bf2011c04988530aca1afc0f68cfd1071024e023809b012619a48b2917308a603e408182f7010215f42fc815f16f20abc3ac87552fca13dc28f8e830b1a3dfcaa54093808e026c08a81310396054c0c5832b0126051c23481da831704540988153066a061c0e580470cd205040c58569097603fc33c91310e32091c0a3809908de1c4439482450405062e08a8153008e026c2fc8669220e057c06f81030dfe51bc21583cb05ae17dca22926311e904c6023809b0bf20454334813103164f1427c8669220e037c081946f079243c20c5c4f902bf057c246912d290904c604d8047026a04543348af515da20244ed89d913ca243c62b88752b8e323c25d9107091a037c081946f0792520c2088a5d278a471c0dd83a4808f417c04d81150cd208940a980470dfe04c40c3891322ca182c081946f16f20fec78b82d708ea0cc43aa97e50eb21e5427b863720a904c608a822502a6026c02386ff07960cd40e581310316200425d80ff24ee44c433c89fd048e46c448781db074608b434d418b822a19a488e8f170ef60cc41e583350bf2441c3e180df01f20abc3aa87952b0e2112098c1530dfe0f2c19a81cb03a2050400381310ad212ec07f9277226219e45dd81f113fe2804bbb87190d8623e443689c5023e003c98d92b6826317e433491070b66037c8c1835f24fa17ea023c5f90cd22e3c02381870afa45949d380f8808f17e408a8669008e44743bd8131290612ec23192771806164a023c15f0bf219a45c78153066a074409a8591028212bca378b790792520c0c592770cf22eec4ff8a052eee1b0c47c8875023e011c1af8297832e1042112c09b0bf219a408a82970b7e15f48b2860b020651bc5bc82251e2e0fec16b84750662)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e46fc863f270e447205cc1db063a10dc2528665133e1f2478d938881631bfc28983fb1ff20f243cc82a1224902562b5877b0bf649dc33c809913fe280405384711e0a27140f880951bf219040a99277140a21d44ff886d11f219e40e8833505e24c544dd81ff1b2502563bd8437094a414c74d8a350fce076a017c02f00060504023815904ca072c0e381d1012a051c3cb828102a602c428984bd0a3e16340b090550dfe02e417b40b18d821e5c2b6884513fe280477f8f051c6a23ac4e28beb01620cec1ac821f1d7a168217bc513097a0bdc1b5851f0b1a0b1c27383f30562060c00b8185069e0efc18595708503000c0a08095028e1b040e58797005e011c0ac8265050221144ff8eff27761d74257856d053223aa140c34707e202e4108cd451e3607ce15886d281731e5c3ae93bb18ee264a04ac02f00060504023815904ca072c0e386f3087e1bfc04a815301720f2c19b8513097a147c2c68161222e244448788f91b5605342f6873682df11dc41d883f1e3619b434c816f10065f6c0108fcf055e179a0b7c80102dd025621f802f00060504023815904ca072c0e3809508ee1bfc023815903a20a640f9883f07920fdc14081db063a103c2008210850315b413686f304221e5470e884513fe2814782886d11d621d42cf86c50d86474c141800e84231d5415090a707461c54488890f08de250c48e89fd095a103c3de884483e715b431f8f1b0b36302c4ac86c50d86315c492884519ca471c5208795052a29240b48d46812b00bc23b843f008e000c0ac878316f21e04b7e8f1b07f21d742b686ff0de6050413281cb038e074414c81f30272076c18e8095094e0db43fa801e83e7084475184970caa1d2c140871503e6091c1bf80df0b3e312c48183828423200cbed825f04563eac108837d268e14643a690950356173c0f944778a2612f417b851f095e3f242c684e70b0e2de221fc6f3005e000c0a0804702b209940e581c7087e089405cc1530ada074419a80b9239a0bc43ff892711d6302c3b187610cfe19f447f8c6f13fe19142ff8bc5074f471c00f40b9866a15b436286c3074e315c5be831319ca471c5208dc918ca02e414a43a78d861b142b68959123623d42cf84d713760f0a189cc5716fa33948e38a410f724c52112c34707e235dc23b97db05725e52030c995189625b43ee8bea805f011c0018159038e061c2b5814104ca072c0e88825005e051c3cb86f11d5a4f2c4d087630ec2312c6fc86570b3d00be023800302b2071c0c3856b028209940e581d1044a1bfc53b831324ee43bc33c809913fe12042388eff1e0a167c26b80b9005e054c8fe8060805f061c0ac90ef0ad649dc4ff8f050b3e02e46fc863f0282135c50288751dfe026423883a7107e0f2493b89fd121e1bfc0e882991776048401743a786a61d7436b908d0d8a2a144b083b88627000c02381c7039605641328141030e089437f831302a6001c25b87610ec6011c0e38159030e089437f815307960cdc2b581d1104a48bc1d380ed1702302a25bc047038e05640c382250dfe054c19b856b239a0e9e02381c702b2061c11286ff02a60f2c19b856b245e03b436186c50dfe054c1e5856b14ee07445d185f11e86264c4ac893f10b637e40328bfe8627144c02381c7039605641328141030e089437f933106260f2441a923d07f20fdc35e84d10f320664af282a10f2a005c422853f13fa0b144878161074d0c4e2898047038e072c0ac82650282061c112882507f651bc3ae818d0b861bfc0ed8313063a15ac53b8299012a473436286c30f5a1c7c3418de905fe240c48389711526271425b86508b8709b42b58a770532473436285f11326246c84689610b8517c636186c50dfe315c5be8f25238e223c38f88d32fe24fc22e1c26d031a0d4c10983b9044646dc2a988c9029a3c8c60e82fe844b15ac0e8822502a600d493b8679013227fc05384711dfe3c144b491fd0b3e135c874806190b62ffa01ac51300c200d429f853b2f7e066400b83f502fa0adc83e875b09ce0d3a112c56b068e0fc42e1927713fe3bfc7828df90b3e18fc06f883f044a0df22e1c3f1068e144c030946f0a7e14ec0be8f6e8a933df482945358bda55f422c87532bca59549a784c300ee15242ee44b78aa6142c3e544af8a260bdc2688ff8887f147c03041f183e235121d8cf1b076244721b5cf1b0a3e12f417b858d09a205f404040358f661ec40e2803485ab02bc67d41c58a7e005a001c43f008e000c62e877b0f2a1e5c3a987552afa414c374821305aa081c78d911d038a0ec411e8b050296202411c89db1b6642ea11ed7dd1d360dac11e43b187625f720e2c77b0f2a1d543a9957d20a60b5478d911d0792081c3cb880713b2279462b88751aae211c33b815f24ee2cbc74d8ad882bf1dec3c58199098a161c2c6400380063172084ccfb178a1d8c07ac1090f91018628980352f7e162a01ac7b30f62005c0c182c509a21d2ca424003887e011c0af8035000620244ec8c5716fa01842d58b03108e07146f44061887e011c0af803500062c4c17f880913ca21d44ec8b7d18ae276c51b85bf0f3e1e743ca806116063d9430a8445095d018640489e510ea276c6838a372f7e170c222847715e22a6c03089bb1101000e40389d918ae03d44ec8c570b562df442381c5000637a457d400393b2) (ReplayFast.packedGroup 6 0x32618a957f1c460bb2046c02f030e072c01a879d0f3e02344ff8187008e05642b58141016321b414c88eb070a1b14064408d8282072c3cf879d1e4a222c93b851305fe1e5402381590ad6074400184a3011a09b418e8203024202c40c6875d028625644df80112582267a0a1c2990dfe2df451c88bd070a0326361871e811b1bfc2b581d1011a264c4ac891b119215ac95f80af1a3601ac22586d70b3e1b7c3628a6d01ca088a046c2990be222f2017cc5d006a011c0178b21165a56044318b430f3e1e745818f25108e0bfc04788d5146e201c4ed89e5189621d404692bf1a35023640389d916fa27844e289db189615ac1ac84c7133e0cf4788896d03fe096a017c03500060234a49880713b2315c02390ff100e276c4ec82df09463c9442386790d02032417f88c90d021e7c445880713ca21d44f089c513b6312c4ca92bf015e00bc08440c98ad62c1c5a48a390f461b04530896d129a0d1453e885d0886224c7278bc8811b00d4023808d16622c744048c5915fe1e7c3ce8a2f101227645be843d014f0bfc3058f64811b218c93b804705be3c94046879d0f3e0bfc44580c91012276c4ec8d07014e15ac017849f015d029e0538afc8213222c4a980af021104865bc819900fe3fe2064c08d01923c9428980030946201c4f2887513c227144ed8c4b132a1e7c3ce888b12a60bfc464804705be211c95f93890213123422584c70d1a1b5c362814281933c9417f804715fa0b7c40489db13b2029e5be833d238637a4064896c811b3c943798b07100e2ad44ec82f516fa3c4201ac1f10282061c090823d035e27fc01a81d1030e38d40a393cd02a621b436089b7191100d60f88187024208f40d78153008e0504001803502b2061c2b589fd23f219e437989ff10da072c053808d0ad607446e4931517160bc408f818a814f27fc43681872216128c0e881cb030e19e40ac8a01138a27fc78284d7014e04220d7c153008e05640a081cb03a24c1401a81af028d03d617180f4835f1b0497593050ad6471c647888b111e0dac4d089c1279a06bc45e895911ea375c16a436b94c2253444786c10ad626548fc896d0aee06bc2219007112508f609081f1108a27fc500886d12d227140c3823d0cf217141f88347039602e43ae88331bfa076cae6837e8243011c0f881870282072c1ce80030f2e051c01a92770242061c4ff815310da442c50089c513fa24b44ff8f05030e19e40e581590ad6074425180a706d5048600181f1030e1e540e58797028e00d4bdf8f1b24ee28044e289fd125a27fc4b4886d1e0a3bfc02381590282128c1f880b928de1d74090437f9ed60532090c18d0cf215ac0e8839d06d646940a681012206048410983850ff61b621b5c79f0f3a0bfc4458cdb0022112c32084fd060616821acc5090a1637e2185c56d189626544b681af0886224c36d860f2f8d0996268852083e331740f8879704ca0d641b58b2d06162d021b6d27913b10dae40489d918ae1e7c3ce879706d62cbc51d90bb0ad6201c792802f13b6222c0578d07093d0dae3cf879d0f2e00d42b68a4105fe023c46a9277145e2bb440489db13b2265468391f916fa0dac56c821f208229b45ad885c86d709b412d931486b3011c58e8b2306173a4c01a430595ae2e9c92a4265847a099417bce93165909960f88265047a000c25180b90eba2de4431818d0f3e1e74520888b050315b440489db13c2265462589c52a62004422586410d1a584c2d04265847a011c108ce93163907c60238b2504222bd45a18b311016276462b81f116921b04b0e4211966208446a8823d87e2144c31c823d28de1d340be97ec8423011caa28b4304222c9211ec3f1068e144c31c946f0f0605f42c5907d1f1e14ec00b42119662201c4ec8c6913f2315c4ed89951e4a07c45a487a30d82223c11e875d042108f615d8638842328fc6f686e30dad07c615d803482df12f45b9414394fe267c18d822281a7110c8384095892217a401f8c190e521a3c03b8583194e1c4c1a780d3060a25cc1e3402f900e276c4ca8d072102276462b8c4b0ad61e7c3ce8fef1e4a0bfc447888b028603b407284408023254c2aa4003808e000c0e5802f0ef600440a3879702de1bfc42289ff13fa23e4487809502a60cdc1e583a305421d64abe8548812b004400181cb028e1e5c0b7884513fa243c4ff8f05005e011cb75814b012a061c3bd8159095e08e42b69053086e55f40f88607223907c63bd875905421bfc1e48299074505be0018047005e004404a81870396051c3cb877b0172054c0f8816f1d6507c641e877b1e3620dc3548699056216b436980911002175a0b7c8f91e0a05642fd856d0ef6447430494830a9210dc29a919d029902e61a383f1042102560e581470f2e071c0ac81d10ad611e453b88451e4227fc5c489691c6a1b1c2e48a590e01004601780470006072c04a80b92dd61c740ed831d04061dec00881f12afa08f488e86a902dd08f63a987950792478c20741f18ef6414c2d48665047a135205cc047044a07c4abe80b883e31dec3ac85ad269e0ec205cc5fb107a1dec82986e91d36262c51a97e50eaa1c1405c866d0d520ef427b40b98ef6414c74d815303b60c7410986091b6d02560178003008e05640e381870ef6072c04a96eb0e3a080c0ed831d016249dc04c89ff1402281478289c510ea)) (q (ReplayFast.packedGroup 6 0x2bb2112c56d1f19047e40589d918ae471c5be92d119aa21146f48f6505fe047c2e08452840f228c0918dc8840740fc384896c83e30f0c2818360837f08841ee8e54835f229c09141ad93b627644b686c1008d069e1dc8cbd2b15066612582172719062e3fe8f0b0071058e9688f64828715b4625814282bf091ca094143925a167418190c8805700b4014802b26ba287a096c2f9143d04866638a2e81af312c4ca84a31f9636d414187f90ff629b446885da81730cdc1e58c6d1b81029e2b686452a25000e00188531a9d018e29f8d88808f315c5be8a4125222ad200ec6bb001f5a142c64007830614fc2c64003803a072c0078003000e051c3cb804702a60cd423481db0e6a1dec42290a301ae27fc10983c91f2d011e00e81cb000e051c3cb800f00061dec42280b913fe1bfc1c3886d04a61cd40ed4007800e003c0018063014d007600e8007001e000c05381212a92048400e93c50006003c00380a70ef617a402387351e1a035c8518d6b0dd20f2478b88371eee11549c081ad025a050c62f8b2315e6303c5644143964a2bd46078aca825b014c6a641218006003c003801d014e1dec2df8047070e12bc39a880913b627644f28c4b18ae2df443a96c5108a1e3c4238c5f18221e7c87f867f160a28ec56f83cf079a410c80986151bd219040898a64814f1dec2f4911f0e36124426987b12146160c064845f09ee3be200ec007001e000c3bd8063017204847bf8973014e17ec3bd85e9003a44747aa8f1b0cde5f6c16c401da9060fd422f84df003a39ea06bc83f23961baa053c77b0e6a3ce41754007801e1b340018047014e05640c380d70dfe0a6409692770cf244c45dd89ff13fa281497788f910da243c43a814d1bd2047c0a181530796001c4dd89a50746216446741438dfe0e1c022871b04a6076a096c00f0ef6011c0ac80030a260fec1e4812d247a054c1018ba30e6a3c340a690a32702131430180531eee06b40d381572f761632096c55f08be099206bc04702b215ac0e8800f073a1dec2fd8063017249dc33c814702a627fc5029777037e0bc436486c7066a23e443a811f0c8a19044dd904e814f218c0538405001e1dec0018845108e1e5433b87530eaa035c04d871b21463e4c1a492f9014213da06bc77b0eaa1d4c28983fb09a213cc16b923d0102057c2e881ad034e55c410381dd2146035c26484cb0bc904863bd97bf0eaa3c6c2e885612239029e00785fb00c600bc74984e480c7003c3bd80b900061c6cba490a308be1154a4182eb069e28d4369402f90c60aea007c02f0282011c0ac81cb0006003c2f480630dfe0a6405381470d8233d44ff886d1c6a23ac6f48d210ada0444237851f0bb9029e14c86ff0242211470e89ff048e21b4b3d80a68243124414c86ff039617a43ca879f006a36fc12383010406076c71c8f1108ee0c7433b886d0bba175c00f97db2fc604d404f812c80c700bc0a0804702b2072c0e88003001e16fc25185990ada048442289ff13fa280477f8e35125a27140a181470d8257e412c8d211a323d644758a251d7a018c19a8109031619fc30c90c9129e10840b186850dad062e360888b04aa231c2218c3a828700bc00785990006072c0a08121108a281443a89ff10da23e402381590ada074404a822503b6054c10f8b8b066a375c98a90d70cfa19fc68841218f2a1e5c0a38095044a00d40ed8153048e0c7410f95532629042633e852d0c31032625e851f0bad029e67480350f6601da01ac4910e2900be01a8003001e011c017880913b22df462b8847108a317c33b80a716062d046dd8de8814f317c40489d918ae33948e38b7d13b626542df80c9160a236c87f833d25a2029a064c7950d5d00d60078599000600bc25180351012276462b85bf019233d45a040c9808e20244ec8c57108e211440489db132a236c3c789d918ae471c520888f182629844f2887516fa341c3cb90ff0906032457983351fde0c2c6eb8dc9262a0c4c53681131a2103263cb880913b6265446d89d918ae471c3c78a411116279443a834707e2032456f831d1c4602bc14040c98f2e1e3c40489d918ae471c520888f10fa09b402883530ada2984464880913c622c44f089c513b626540848645216e38b4b2d8ac8806b003c1128003101227645be8c57006a211c5788677087100d6001800f012a0894248802f008e20244ec8c570b32471c3c78a411116254c5308cdb073a278465b89c513b624b4625899509463b2c38a824706021d54a22875b0eba063426e9531091a0c142b6844b0c823112017cb430006003c404803513b2315c6728b07008e2c9440489db13b2315c5be80c916921b045838a3f17a60cf4968802e819312446ba4035801e1664404803513b219f46664035806a3172046c1e5016900d65a18047164a000c00785e9104a20244f089d91782315c5be85ab011a2d24064803515c102ce20a80b308210326236825102223474423846f0cee1772046c00f0de60894428841f15e900d640489e510ea27645be89db073a28fc136809516921e8c360828d14c2023c48a88f3063e103c71183eb262a0cd4017ca9d12d9003e01781cb006a02340c3804702b215ac0a08003094621145028875140227144ff886d1a72074414c8e1d11d60e145d981ff0d821b0c08f8a6d10f6230402780c9001e0c746fe86d104f9) (q (ReplayFast.packedGroup 6 0x26546258c952be622248fd83c280c3000c3db8a4716365e345a686c1009b201c9c689db13c2087c10c8221132a312c03089450ffa2a1c538806910f2254c5ac92610342303c02640eb80ca009c0758265040e019414d420780062d3400186c1148e16fc09a880913b627647f78c5716fa0cd44b6857114ea174c1034265804e019414d82648557201c4ed81819fde060214dc80913b624ec4ca88db059509960018065169a1b04ad38027042f201c4ed81f7866a25b2075c02700ca128c0fb8003148e2b3c5a680eb0d82201c19a89db13c62d9c4e789951896341c7f78a25116215bcbd88a71043e0884430887900a2274c4418a812d36168a0fbc80713b6265446d880713b632548fd8c4b0c463fbc0c087f90ff61b04041929f060a2b220c0c80713b632548fd89950c465a2443f8a7116ce0cec1dd82ab1891009e00180650f6e2be450f8af12d7a2bcc0c085bf004e2ba422488071792276c4ec875d0ed2265464a8c5716fa4d8c10b81350bda036428f826504da34f47b281f725a1099609a89e1178216fc56884572c6a0a6c237879515ce17745cc878b0985085e5798ae92d7a201c4f08bc1090e2bc49c6800315f22ba440389d918ae4d8c4f2887513b632542248bc90ed20b3c50f87b7042e09b469e88811e6a23bc03a80b2842f000c55d8af915d2201c4f188b113b2315c4f0894513b6312c2248a1f15a2099410b80c7229a320c4a9851f097a222c03a84a8804f000c578806515e6060457c8a1f101209644ed89d9192a4b3462b8b7d004e0c4c81a937905a234f407e887e862717a42b285bf0a3e17947c588451eca1e5496887492789009e00180652d7a2be440489e117822bcc4ec8c570146278c4588af113b64b3464a84a3143e2aec267826d108e5a7c69e80272cce3cd213dc3b1100d07de62493bb059e07da0c0c00315f2287c576823d100e11f44ed89d91896325462b968b1e4a3cd43b581812b150196032815902a60c4c1fc838704d60cd413d83f103b509ee0018387038e17b40a9814103920fd42b487f90ada38cc28f83d704f61bfa1fac3f5043e3194b6c86c50d860fda1fcc00300ca05640c3856b02a605040e481d1066a378c1658bed1e5a3c148fe86c30442020c1e143f787861da4631808287eb087c3b583e71db90fce00181c903a223ea032c00300ca2ca457583eb94560dfa10eca2b0595019610e831300ca0e1c1f8880d13b60fac03989d916fa17b409a87b7077a147c25e839504f60444b5043eb8006341c6258995168e2c6cbc68fef07d50fc63d387231cbe363434443eb80062b94a538a2d20b62fac84d8a21240a142c16883c280cb019410e83cf825a0dfa1e3c80b13b2315c126cf2508350196001821d062604d459a8b472b4e0cd41268b1b2f1a203c6e989db13c226546258d0723f225b44a2859f0d8603b407280650786088490282d10dbd093610e87a7062604d425187210c061594126805313a2136c24583ff1e8211aa126c003066a2d1c5238ae5294e20344ed89d91a0e25b48208a5b14da21e40278c17049a1c9a10ec00315f22bc450f8313026a1edc40589db13b203645be821d0bda147c25e839504f604446f48ae6843b000c5be8c570f6e287c09a8af901b23254625899515da08f4b458f25010608741368ccd0cee0f1c5748449079e1dac392882a843b2b440018af91896020c62b8aed1e4a3254b458b7d0f6e287c09a80d9132a333433b83c715d211241e7876b043a1b7a1e7cc4b1106036c44e8a250b4d0f1e3d386f30f6e180c2b285e51f161d244228ab5278a3e021dec80b025a0ec606c89da872b147c25e85d8870f457c39090a126e238da189c003062607440e48153062b0564411814c8627000c18a831314560dfc594431380060c541898b47158e2a6c72943598b1e0d2627381ba86270c4c18a834906b2285c1bfc80f06d724ec165436189ce19521acc0eb025a202c4ed8c4b192a341c81891fb14964b8c25e880306662e742818b670ae229c4540887f0c96168a1a4c00325421e9c567978d163603ac486880f15ca276c3918e5f1b1a312c6c38fb300ee5f6c2d785a3297a1624178431580060c4c3db8af915e22bac40589db13c227644ca8c4b128a2df43d392a115d2222418a87231b1a3ecc61997db048e06d47888ae6862b2ba42248abb143e16fc3798ad104ca031c8a6846f0a4e254c4aa8715126e091c24294af0ade0874b02888082df147c0b74305860a21fa189c003062607240a98159029a380c0c3431380060d241898a2b15822ca43c28b1c86270d2418a800306920c4c096880b13b6276464a8d0716fa292c8fd835901d60cd486b8fb90a0651aa1accac3221e036cb0e431380062cd41898ace86932aec576823d02364b14405846f13b22df42678ec913590c565638b2d0627046c74343059016276c6838c4b01d64b8c538859f02f60c12185c88314422182182cb6722b60ce419d83ba85db0bb439484910a86551a181c88f1522225217cc4bd09da0baa178c63f0b19064667a8f111bd20cf40c842ed897a30641ca80dd23da04ac27382c085d70b1c2c68183002d0b8e8f682c085b312f42c7858d012256da098c4bb02610b5653686d68503223c5308861110219045cf425584aa167a132cabb15a2338c574425597fe039452d424b94b621fa11ecaeb0ad6) (ReplayFast.packedGroup 6 0x13d425d858f230645d217bc723045217d42b2800f0cee14fc29d873f002e1d74a52400f89ea12ec007410b83fa00ac014802705ee20244ec8c5716fa0c1428f85e102150c1600186f3166a3c9420f8ab485ef08a42ea880b13b22df4155c0032b6909960018a4716160cdc1e58863108a211c672816d04025cf420882ef1ec223b418f806700d626ec87a82be8053000c01581fd004e00a45a38b4326ea000c5a3875d09ea0a5c8658b028053000c01581fd004e16440148b51147e2b84404821f07c22abc4ed8cab0ed61da46838068805300ac014410b89ea0e7a014c1fd02164dd401384f50b221d743b58769052e573c9e28cab21e20994014864e8217000c01384f5097607f457294a71012042c4ed82ab08662a7c34687fb079210dc4c3829701be3e2c2de817d05d306dc350858c8557000c0fe810b004e13d43ae82978f4e1af43c592ad173207140dd41bf9e2233943c687b8816f139c3ad40698556193a015c06900562d0c01381bf05ed00ae40580b7005607f20dfc57d035b178439185830f4e361c72f8d8d297a01dc09585d8830349e459840b780d207f401381811016000c5a889db13b2278c62b8b7d116249e459a85a50006290468389950e4617842c18cd50cee19f42e585d9159e04446e781ad083e298422093a123d202dc10983cb04be0d3458541ad9a0e26541ee8296830301a40fe802700062d44391880913b627844f18d07128a22c40df836d166a169485781811636335433b85d70b9617642378acf0222373c17485090a0a12b20c0c7230bea1594bb38c19078636fa034c1fd00d20602078c06704360c5c6708365082e0cec0f2889b01e101a60fe806926ea06b214bc2bd0442490ca1b920501be51ec36e41ad800601a421988090ff21fec0d6406983fa01a4404802b93b624ec4ca8d0700560b2a034c00303fa291c57294a71012042c4ed89e5073a2654683892d10ea01a49c5829680d301a4284850b09fe1b6c9ae87f90d8a1b0c965861d117202ec43042979012279443a89db1a0e0ba41ef82971c310ba60018a4719790aae0cf81a106c907f6001802715f2287c578830504da07f43af8871101218fc4ed89d9192a315c415825b0976211cae788450cee1e542c7858d05d61344273817d030a0344037808084b721c43af880913b6325441581a113b2315c8e389e1138a1e3c32382ab1012276462b91c716fa1d7c1668ded0ff64b4444788d32fe20e0a0fec1fd04b508a62fa856509761c8c029822909b61174b16425b8006009c25d8af515e2287c57c880913b62764b438c9518ae5a7c423884519ca19dc3ca82e91cba4ad431f834b15cd07f6182826d15e2009c0018a1f15f21bcc40489db13b2325462b8b7d2d3e571c423884500b615f42f0867711aa17640888389070a0bd40fe825a8787301c0959370860b000c5788a1f15f2009c2c88ad11012276c4f08c95138a0c143af887104aa0e4641581a12d3e3dcc4cf430580062bc440489d918ae276c64a8a1f15f2009c57a830509765a7c423884519ca5a1c33b879505d23974415863f2b9e0d2e2c6817d1f160342174c795004e12ec5be8c570de61d743b4887f136a1e941749291278a1d242c082ea860b20244ec8c570de6009cae384cf148215f41c8878905d22ad2155ca41110207c212ac8710ebe20244ed8c95105606844ec8c570f1e191c072817b90fe471c520888a81cb20244f08cb7138a276c4ca82cd06321b7c3e5827d095624c2041c7a70aca1c8433940278006020c0a081c9004e072c3af815902a607440bd891d138227f41138b7724ea27c410c82211dfe3c1407280eda38e5cf40f840e594ea039432680ed07d2168419d844310b9039628a88810882112c07285a083e3298417f8a0f228105ee00180830282072401381cb02b2054c0e88c95253a1d7c4148a4b132a0d2c6838c4b060a05ec12a40838006009c0418aeb16422ca4a838b248107020c0c08af08107009c041800327d220244ed893b132a236c16580d7800659e2041c0d70106000c06b86f3004e291c5a8880913b627644ca8d071fde315c5be9081238e0cd498a85d319ca375c445808f10fe23548d4825a81af000c57c802715ea1d7c50f88711012192c321864d13b6276464a8c5716fa5a7c8e388810e4e2114576879502de035c57440839016276c6258d07192a47ec041899500560aaa041c7fb0ff21b14361808303e101963bc8652804f009c0328159028e05041e1800302a607241f8800303921b041fb815307d2074411383f50ae215bc441886104320d7447c82ca87ef192c27d43f58d8223ac16543e987d2193407692d887e31dac1f3c3e7044249d21e1c33502a50ec61f4864d01da47ba182c995189632547f7896d23f6292c19d83bb2b4a167a178c18d1bee0fa47c5851f097a32ac07c82f0842f201c4f08bc113b2315c05189db192a47ec10b87fd0536099479a429b8d063352013c027164201945918f4d15d6000c5948a2b100e276c4f089d9192a2f0462b8b7d23f6028c10b87fd04ca174c79a426587d243cc655412f8c8604bc13d42078b1a01360be8f8b01f1009e013804d0303000c5a380eb946e0dfa030c4bd0a3e17a42b2800f801e1ada026c7b700ca009c0758061009a201c36089db132a236c0c0404d94762c542248807009a276c3fc86c50d86)))) (q (q (ReplayFast.packedGroup 6 0x161c17485b6835313d401382370bc246ec28f93c505b206ac22881a9079e0832228c72f1e1906ae69f81ab0fc50b6627a85e10a3e12ec7e182d880c71dcc0ed8237038e13d425d814d225e10dc2dd86ef225228d4031858c8883265c51a906887e7190c2b68daf01b10f9e12884088443160404040ed8e5e1dcc076861b069d03b6397877310063c3407f4027801e054c0a081c9044e009c0e5875f16ee0f9c4f889f313d627dc77f88f910da271462b887501da17dc14194dd032e1102013c00f02a6050401383f303b61c8c0e881c921861022013c00f02a605040e481d1028e1b040138187066a4174165857510da38d44db8b70817f1f6c35b4027801e051c0e4814102a6089c3db8027039207441f9833504b21024706905d1e5a095c05f822108a215e4548885b11e20c7c895891d192a20ac6fb876910fd11462f084f501cd06fe96881be88971e7c3b883828007000c2cb42fd80060bf2223c0030c4902160018084854b000c152443f80061fb221cc00326a910ce00184a08843000c50e428780060a1a20fc00309710a1600182848803000c2d743fd80065e321fdc0032b4d09be001826e87f3000c37b43f5800611421f8c00323550f7e00193d687b7000c91943d5800639421e9c00328990f0e00191ce871f000cb3f424180060902065c003019508560018214841b000c106435d800657c21aac0032af50d2e0018a4683cf000c0f341c98006072219cc00315f10c160018ace85ef000c59442f180062d4214ec00316990a5e0018b1a84fb000c59a424b80060ff210fc0030f2508660018b46842f000c57241f780062c2a0aac76b102d03ae25d84f50b1d003e001800f168e03ac578406994aa0e0a014c5850eee0452007c003001e009c2c8802904da01a40fb93e91012276c4ca88db02aa081c360880913b632548fd89950ebe21c41aa8cd710565a6c10c81a108fe340a0fbc0690052003c0fb880913b6265446d87b704da081e40489d918ae27845e0936313b64b343608995192a03e44f2887500e201d4b438bcd016501c63e383e500e232aa0fbc069001e2bcc0d6ca3b06fd03e63b5882b059a1b62072c80913b2315c4f08bc113b603941ed8c7881cb325450986c10146290479a40698006003c5a6802904da009cb3680031012276462b89e11782276c683899515f2291c3db80e500d22cd42d280f909ea147c103826481f3000c36080a326c62be45238a41111e2a440fb40698d8220244ec8c5713c22f04051806881cb000c3608a470672086497192a506ba2fa436d819d0d6501a640489d916fa276c36083351b4e25b2014c02901ca003c40489db192a47ec4ca88db13b2315c68380270b2203e40aa8e4526c64b34570821f1b5a05ec0344155aa0e2d2207cc00f1012276c64a91fb132a236c4f2887513b2315c4f08bc100e6009c07c81ad02aa2b4c17883e12e7a1f1a0aac5e102a906b636080a326c61edc64a91fb035a087c0aa85f91f0a1f1c10b8d4b1585085e3608216835b32548fd8ad91e4a36b479a888b0e56104a0aacd07192a265443240f995be05546d640e5800600a4007802727d2287cb5e8af315a220244ed89d9132a4b3462b911126c6039457685e101f205ec27a846682f720244ec8c5701fa21fc09ec3e518f103e640489e11782276462b80a326c62b444ed899522222df44e28a1f099e58d44239687062619fc74840e5901227845e089d918ae028c56889db132a444450f8f252d0e3cd2070c7fd068a3c9453e886b14c23dec4a8885d09c6109a014c003001e2d343608ae5004e202421989db13c227644f289951a0e32dc5e08c5710ea00a482c8cbe8053000c5a68ae5294e30fc28486c101464d8c3ae8af90b221edc0148b0b01c23c945208b350b4a13d428f80f90b19038643589b30ede0f7418b80b5248603c409e827c8053000c523802907a632f2015c337186900a61ea9060801f003c013802b09ea00a425d81fd1012276c64a807301c1003e0fe800f2a0e00a2070cb03000e03743ae8b748053003c015880913b2315c0fe802701c200a4251817b191e03920bdc00309ea12ec59a90af0a3e0e3a072c00304da13d45a3880913b626544ec8c5716fa243c68384bb0de6471c792808f11aa23a405c800701ba1d743b893148053000c0708027005613d4007880913b2315c4ed890f1a0e12ec0fe8b1b02de2cd464791c71e4a023c47480290173000c05c8b0a81c3000c013802b09ea003c5a3880913b626544ec87b7148e12ec0fe859115ca529cabd800701ba1d74219905b153e05ec3fc87fb215e17e42fa898707522b3c58d819d01c2111c072824a82f7000c5728b47004e10cc82d87fb086e45ac4c3402b801e07f4404878f13b6276464a8c57005637dc8c8810b035a28dc0bd41ad801e00aca8381fc82171d943238e5c8057000c40489d916fa315c0fe802724f22cd42d290af108e32646e4400f801e000c5a881fd07c2009c01584bb09ea20244ed8c9500e620ac583875d000e037635e8b5c8053001c06e400f805200ac0858723004e12ec27a82f7000e4dc40078297035a3e2c114ce010ce9003e01384bb09ea001c9b88723045217d42b2800f0a76005c13083250e26363c0e6829d097e538217bc723004e07f4ae782f70f4e4f1418286770a7e14ec39f884b002d0cee19286a2860b) (ReplayFast.packedGroup 6 0xa7440489db13b2341c4878c5726c645a405c8a410999018e5c2805100c6057c0d581a995e62ba40d48aec835706ac0ddc29d04fa06a414b41aba1962c1457f8afb0353342c983415f80a2009c36687b702be287c19c8ae702cf202476389db13ca5a1c3238c9510ea439c95a415f80a2057c1a5829d03ee0cdc40489db13b2243c62b83df02ce45a49b188470c2e05a4101888e82bf01443db81a92196057a0d4d5cf00a246ec06f93c506be4b6447a88ff18ae30bc42386110c1a34043ff8b05144610ba0afca2315fa20341f989da80c7018c013823700a21144050ce9304f9018e01382370aca01442f4806306722b9c57595cf0c8658ec0b68f0080c7009c2f4805100c61cb42b283cb19e60804208830f03be1adc3b997f70d45018e013823703ee2bf4ae785ee80a3009c02880a1039207440a98063035206ac081c1870f0a0532031c051014207240a986ff00e6018c0a6815f0206009c0dd809f13fa0cdc0e88717108a3cb43ca8213248e1c2a081c1c902a61bfc039890303a2040c2f08b9302b1040eb3d839480c70284013805102a6057c0dc81c90dfe01cc4fe891d066e1c5c09a80630206061c0ac856b076244ac4238229108906ee0e486ff00e6247438b8565037618fc329828522561e5418795b283770cac0ac816f039206ec259814c82bf02840af86fe845353747b0939082bf028402893710392054c0398903004e057c78841bb8aca072403989fd123a180c42394dd02db19dc6e140a1804e014438b816d0352028429f8183037609d400382c109ea0c920ddc0270aca06ec28b86531a7e020c38b8327120906ee00384c50ee61dfc04140a1835606a438b9371037609d411484f50a2e194c1328d3f01420c8c00b42758e2e131425d8d9b05a508a60dd805726e21c5c1148017039a1104130971a84531c5c2ae853b04ea163487b817d05b602020ddd3710e2e159411482dd037508a61b382e88377110419581bb002e1dcc31541bba8ce14ec277825f037506ae0d48717020606ac04e853f030608a4169800705820c9628b863a85a71b3c815422983d614fc38b85650c060dbc2f286b7069e34fc32982d3120906ae081871726e206ac13280a1002e0ba411485170ca634fc191c3230fde1ab43f842e993961312114d3710e2e005c0d4827504521c5c69f82fb0d4502860d48717014240aa16ec2db0ca50b4e16e82d284eb16342c7817d0c7509969b881a90e2e1b3c132801704c218ac91b8d3f23aa145c33a42658e2e157429d82650c42194a132c7170e6616340be8d3e8357040c22086030aca1c5c4e88053091e136c00b82610c560c94373827483531c5c25e8d7d03524bfc0d580070a2e1e9c3b9874883571c5c194860483531c5c0d48d7d097a147c0b791bd002e060c00382c10a2e194cabe8d3f2e0d06a625e84f50bc246842d9416d80a2009c36687b702da287c19c81a92b9e06ac2c8880b1f22276c4f29687192a21d4aef938b0463142c32741ab95da0ce450f8aeb221e202c7c889e52d0e0ba20d4c0270e2e16fc0318abb1016276462b8b7d278a4a44118416d80a21bcc3db81a9035609f40fb826510c6211c4228f2519ca05b410083111569040e87b84bb09ea17e461e85b720c63f0c0819162835301440138717097a018c1e7830503ee0f2c19b8c0f21e20bdc06f84f50bc216da031c4bd0bda5c24021839480a3018c02881c903a2054c0a381590352061c2b5905c80a3018c0288a1f15d60ce457981a915da08f440589db13b227946258c9518ae21d4b458f2526c6106c1f1938b1f2106a60d483e9004d0146028835d94760dfc14e4051804e1dcc0d48693251e005c0dc83e900c61edc229834b05ee09f41fd880b08fa276c4f089d913c6312c4a28c5716fa22c49b1888510d6222c4bf895710f2014414b84391d82155c256843b1911014601387730d26090425182f704da0354028830507aa0d7485b85070ca1114e1f5880b13b624ec6258121059503562b280d487d31dcc026851f097a1634160863f0a22145c32984e70e920ac41a787950da60f246d18407048106a603181a902a6051c0ac86ff03f3072403989fd123a0f5c19b81d107d22e4c422973d082233943d181f8835306a4031845106720bdc0fb880b0796218c4ed8847108a341c4878a6888a3573c0d58a1f15d62bcc576823d10165a1c7c889d913ca315c43a936327160f1a189ca2306fd06a603180270d9a1edc18995cf0352287c5758ae710165a1c76389e51f22192c174c87521cd06a63db806306260ba401381a921963afc582431386720994136824085d306ac5798ae710123b1c4ec863f18ae2df4030936306250afe4ec84b118ae4d8c7b241ab85d2202a0d4c72f0ee6425c89c4063804e06a415f81c9044e009c11b81c7028e054c0e884f509761bfc125833700e6378c48e894113fa037c895973d108a16dc1778f650bf211e40d580628353009c0d482bf89ea12ec00387732fee1e2c0da41a9804e08dc3db81a91016276c4ec89e5192a243c62b887508a2287c19c8ae715da573caef882b1e4a266c2859687057e103a228c9e510ea276462b89e1128a276c68382e9053a0a5c13e81f704ca10e49b18f25040228f46e0827316d90ba64ed8d0718520daa16ccc3d08a23f0a0d5c72f09ea12ec3b9913908a2186c2318407237e)) (q (ReplayFast.packedGroup 6 0x20b204ec09d053622044ec8c5705fe211205ccb310fbe2b2a059c767063220ac1668fe4813b1d942a98e5d0a0e031a045c52f011501a63c7810b1e3d014615886528083001c34880168027317c178400380d2010402880030392054c0ac8e71030d000e034804100060144050809d026a1bcc01386cd0f6e0ef41128aeb163a28ac10e83350cf210245f688f9108e07fc8128012813b02740e48153029a05644b28186813b202c1b68225030e09f45768ac3163a190c6d7408da4ee09f2034c027000611040138003065643dc020871700a20eb4203866b05b204b403481c90206054a034c12d1016276449d8c5716fa571c16582aa8083009c001804100d2023405984cf013a04b418a81c8813b009c001804100d20234059868f0e2e3654053809d1016276462b88450f2a1c348cf8bde8167009c001804100d2023438b868f014e02cc3b987a70e2e3ecc3868d8d069e05fc769812b2b12043c03e84651d1902ce013800300a20104034808d0e2e02cc0a980b90dfd02ce40589d918ae2df4765870d048e5aba053c5650bd2124401f94b8811b1a3c04e8717070e17b40f581290d121774a7c808700b208140ab9413155606cc05f86b880d3009c38b8d7d26e2005c3f589cb223e3ecc8de82fb004e1c5c034878708ca40e2034c02700af1c5c3f882c91d19010638b8d7d065615f42f085830082027434787890bb2015c0e6812b0d2a1102020c7171afa005c8de844080070144013800302a6051c02081d10392054c0c3857320b901060a381d1039201040ac856d20b901060e881c90bc20f9c073819703b500ae0b9884280070144001802b037606a40208e93165d010640589e3008222c4872836a80830f844ed89d913ca32546838c5710ea37dc6d68b750e7229049b180fd0c8e22fc046887e8057000c028802700563a4c576402b81424f5411b83ea80070144001802b0082287c19c8af315d22bac321880b088a32ac4ec83e318ae044a020c02b00a2059c0158003008206e4028802700d20d2c14b82f70ada111440589db13b227946258d0718ae21d4053916926c603f444788bf11da21fc1ee80f1060a02cc12040f1ac0208b46d540699012276c64a836907d500ae01580270afa178440489d918ae21143ca8773173213a40f440639012276c49d8d0707c21ce4165400380a2009c11b800302ce2bca001c027046e1cb42b2804100a2000c19c824105ee15b41a581b900d20c144058daf066a276c4ec8645181e25b481f8c4b18ae0f74364916926c60a02001c027046e1cb42b2804100a21edc03180f10006133a078caeb0ada190c50f86cd00d22aec405915b13b6312c64a859b105a20a405ac50907c63e1a031c027046e01441f080b50bde05a2001c5e9046e1cb42b2868f03d604a435b85dd0006018c25f9138816b17a411b872d0aca0f844048cab0c8602d2034c5e90d1e07ac09480530d6e000c031c62916d2055a020c02b00a205740208a1f06722bcc574880913b6276464a8c5726c6018c5759035088a0f8c0bd406380d2009a020c35d00c605740158051004e0104407834b052e085c4ed89e113b227946258cb718ae21d49b18a4101fa22fc03482f7088a029c43f83dd062e086c20b8fe503c901063db81ab1012276c4f089d913c63254683894518ae22c46fb916900d255d41f98ad701e22c3415283e126c62904020864723d229842398a9880d317842be87732fee01a45cc81e9921652d417091be835704d40d593d501e106ae2f6857d00d21a2a089d36302f501a6bfb84e880c70d740ae8051004e018c40489db13b227946838c5716fa21d49b18a4101fa22fc47680b3060a29048b4834b1b920cd4089903f00d102ce13687b7026a06ac17b80b3066a375c0f24063804e1b343db81f503f2202c4ed89e113b2278c4f28c951a0e251462b88b110ea45a4aba806315822c341528d4b07c22dd49b18647111605ec497895310de0b3c2ab81e906c907e601385e107c215f439785bf19563e4431f875d1d4a4bf42d98f0d237e118c20341f5804e1edc09a81ab077a0faa0d5c57d05b2065e333866b080d0576015839d00a2009c11b815d143e0ce45798aeb02bf190c2b68809195639744ed89d907c60f94625892d18ae4d8c8b48a4102f6298428484ff19b631120aec027046e01440b3815f0482009c11b815d02d328ac1074167853a4f54591415f8bd21cb42b2877321f25fdca5287530fe2005c2a0828909b102d651589db13b2279464a8c5710ea37dc6d68b7526c603f431f86470eba21fc05a94a503be01dc35b415d9012276c64a93790eba43e4bfb939c81e328ac56b83e1101232ac4ed89d913ca191c6838c5710ea4d8c52080f102f501ce020804b049e4634380406398960574818402b80a21edc01581c903a2054c0a386ff066e01cc1eb8903123a27f44228f2d0f46103c4b080fd11da094c18f402b80c606e4028815f02ce0d2c19c829d066e20244ed89d91a0e243c81f8c571b8200ac1f8936322d207d40b4907082cf057c02880270d9a1edc1e78a1f02cd057e0fb831315cd018e028802700c607240e88153028e1bfc19b807307ae24744fe824b03f2211c520884502b249dc6f18f2d29ba103c4b0818701be084c0cb830f1ec221fc3b9890b05ce191c150902e817305640e491f10299018e02880630672) (q (ReplayFast.packedGroup 6 0x44c013877319263ac44048ad315f62764645846d20da315c3fd87fd067e0d0425a87a314823a7a07cc80b07a2276c4f29687192a21d481a92b5197228ac07c415f8226288c0af8afc8227044c1fa8113032f009c3668c5f160e28fc0a2418fad0a1aea089c113004e45b400187730f161d4c7518803098a08cc2d486eb0e5a55f20bfcc930005044e00184bb09ea56140138661022616443db8c931016278c458957513ca21d44ed8c95004e1b340bf8b0515be594c95a96871a6e08c20bfc80b13c622c4aba89d918ae27844a2814515a62af457d8aff1e4a4d8c0258479147a2db20a5c00308c601fc3be814b21b210aa0a5c0032cee1bbc11c814a82430484515416989ce3a8a0b1c0f702b504b6ac6858c8227000c2be85bf0bc2147c27a964f1d4a4bf46a487c50939034e001846105160cbc089830921b5009e096802706960a740fb821904fa1b0440489db13c227644ca8c5718d2211c046867701d60bdc1fd80d328d503ae00184bb09ea03ac27384d11f3a50e20aec34510b504de001958502a615942fa842b270a480c9ad87d5071d009e0138b4118be202c51b8b0313b62794b438c9510ea04dca45414598be202476389db13ca5a1c64a8875026f4ad407cd38b0a163e1a013c02714762c141e8880b13363e444ec89e52d0e055462b88751512103a070c8091d8e059c4ed89d92d0e325462b8a13256a49dc3b4864e804f04b4360880913b627844ec89e5132a32545e08c5710ea236c07c9363004e0384072caff2a862bf469e824c804f20244ec8c570d8227845e0936313b6265464a80f911b6279443a802701c303940708f252d0e1f1a070c3d12e7a3d92013c0030b2220244ec8c570d8227845e080a326c6276c4ca8c9501f2236c4f2887513c622c4966812d15fe009c792817b111e1f1c25d893307ca32ac31f819f0826066cac28abd028a362c13982710db6113409b40d394721b045e089b7068a3c94298936301a603820a9c0030bea178a096c12d0b7e05740a98b4116062c841e8833d1016276c71082be82a70574096817f02a628ec0b4415382ba05fc2df880913b627644ca8c5716fa236c9b1815302c505fe5828a23004e2024b52846d13b627844ec96871782315c96787c682e70cf462b8b7d108e4a44672817282c70cf40b14173a5a222520b4cb2302cf0f444048ec713b627644f296870c96325462b88751426211c422973d2366103a096c12d02ce0a740fb9121042d059e096880913b6265446d89d916fa315c4878c950b7e211c0b4816702a6594c1e886111e5d05a600188450f2a211c33b857d0bc2593c27a85b301d613048c184e71292178c7a7843f045e08220b3c9db132a236c4ec8c57160a2b4c58192cd26c644440bd412d825a057614e82190d8207dc1a585bf1012276c4f089d91782315c5be936301460cf44238f1125a225b412b830282af000c11a822b286e20720a9ca4122d2211419e8f110c2a40fc278412d82a604b440489db132a236c4f2887513b2315c4ed8c9507a232e495a840f08221924323938b11022a220a9c26d004d04b61368027101227644f28c5710ea16fc1e888472e7a211420785370805044e2c291e681af161427684c0804f111c5828a2316061edc103401586a6000a007c4c50081000e001800f0396054c0e881c901ae1bcc01383351c1a0b2c36688f910da005448e891b192a315c5ba8dad2322471c67292d10eca067c78f40639a7a01268e383c6801f003c06b800303fa2bd419c8a1f101227644f28c5710ea471c0248ad1063a018c5768f25191e2214461811306562ba404e96871f35044e007806315da000c57a880913b2315c8e389db192a0ce450f8aeb047a34f46bc83c680c7003c0018af500922b4418e880913b2315c8e389e510ea0ce450f85bf2d0e50146728847082a01d403140498006003c57a880913b2315c8e3893b01ae07f419c8a1f00922bb47928c8f14c2571c422884700362a943ca867715d62b9ca05877f01d650dc1a4404981ae003c00181fd0e3a2bd440489d918ae471c4f288750672287c2df88452d0e501467288470f2a45e40248d8d297a06e4031c0691129003e031811305ee000c007827d1016279443a89d916fa315c4ed8d0705e20cd4b0e910b1bae323c5d993151a22442c06b86f3191e471c98a90cd111d003e031833501ae044c17b800305e20d2c007880913b627844ec89e51a0e251462b8b7d10ea375c4dd85d3108a4c543ca82ff048e447c440871523820a5a089c0630226003c06b832b1012276462b8b7d04fa000c42381e7055649dc33b80eb09ea17e479d41138afa035c0318003001e20244ec8b7d18ae4c5442282470f2a535ca7581b506a9043e8e38068807700ec17640f58c8e2ac41d240d78006035c0e481d102a6089c0e58147042a1e5c19a905d1c1a102434388451b463cb42ca82470dfe2f8c31f821302b205341a680e681af043c06b80f518be06b2087c0d701ea000c51f837e820712ec40140d78006035a07ac00315e6317c57a40f1813a483c07a40e781fe3f0a004c6430ada1bcc01588430eca1d9c4ff89fd110e21a4475892d0bd622ec864861929b610940dc80090d95031e288877d09a21a4c3ab40bfa0fa0102059c4bd0a3e194c26086a6813b202c4f188b113c232dc4ed8c950166012c04e89d3031e) (ReplayFast.packedGroup 6 0x6040808aa70092018c5694049825a038440489db192a00744ec96170c7e190c0b38085030209b40244167945607e2042c0030afa17842da91bb010a16ca0aec6490c8e21fc0ae80f4825b0074096880913b21edc00986f318ae2df493b813115fd04b600e80e11012276c64a812d02ce4ad44f2887513b2315c3db80130de632e45208827108a211c207853705de21420b3cafb15fa28c4581412d80261edc00e86f30afa20244ec8c5716fa1784422884719ca290433b88510bb20bd44fa410198a254c2031ca2304aa2c0a024c80913b2315c0248aa724ee28ba024ca2304b62c0a019c0130de604c4583401d81c2040440489db13b2265464a8c572c2e18fc00e875d2bb254c441581a1006604b4031816715fa2bfc58195432d3e0122031c1e70976018a096c0e1020220244ed8c95003a1d744ca95312bb209b4218812d023e05ca096c4bb0202038440489db192a0074b0b863f03ce276462b8063908e19dc1cf82c70b1a17e428c818e806718fc0f384bd0a3e1a442c6851902ed007608080e11012276c64a96170c7e276462b8c4b002604b4019801d0242059c5838afd15fe2c0caa1969f00c5059e40489db1896048464a92b507a2059c8588b4282cf1d7c0b38b248067000c09c84bd006504b608080e11012276c64a96170c7e276462b8c4b132a004c379826d036e0074090812d02e74efc0b9401d80061af40f384bb03aa159cac288470cee00720dbc63f03ce12f428f858d0b1e3b5c0bbc6bb0d6a17b4b424173802a20a441581a1160e2bec57e8b03253a1124392412d96fa315c0b98f250262323c3eb8b21023f0cf408f41018006038400981dd1012276c64a81eb039a07f43ae8f8b1056145c1e4812d100204040f7817919aa590c33b87e28203000c400851703da04040db837d0a8e343c5ec412d800603840ee880913b607ac0098c95039a07f43ae8f8b105610141e485170ef2243c0bb81ef19aa3f1c33b812c82ef000c7c585170d225bf40f68101036e05840bb802109ce56ec5ec84350b1e0df4150846f0cee0ccc1d5828e82ef3e2c0bb80170f4e126c2c382632eb61f8438741fd839a004c0ee80e10f4e1d4c3aa91d5109d0336001878b1d461d4c268875503fa02041c782af019a0df20e6c003002603840f587a7097a0734b7e8361176907360e6800283fb1e2c0bb95710b0d07ae40489d918ae323407541dd80261e9c0708723080a04ac40589d918ae211c33b86a483b31e9c39186a482571c8c3d384bd0e163ecc8de8d8d297a13b409585890bb20774355858c839b1e2c5da4131867a4a449688ab481c3004c070832b02620764112880b13b6276464a8c57039a20a43ae9749086e07f20ecc0030026038438d8491223e1c443d994db03b226148cf8e2722be07ba0ecc003223e536c248871b18aa2d8422a95aa8263000c00980e10e360b94195803b0262202c4c289db13b2312c64a8c5716fa04840f5875d24a6063495a81d883d7000c00980e10e365d24375845f08aa08cc04084c501f6161c0c695892cf6076600980e1065607ac1078b068263000c00980e100760cac0f596d7008a1d74929818d1016276c4ec8c4b192a315c5be81212bb2339410791c702e63c943e893bc8077000c38d860100764712070c13103b207ac40589db1896048410084310ebe0382100c13104220766098801303d612440ec820d101507660b780128263000c0f5813103b2080408285fd1012276c4ec8c9518ae585c31f81b0840307ac40589d918ae0aec7498a2f040107660098e83180e04440ec94db101200d44ec82470e0504c60018013097604c45da42119016276c4ca953101c2202c4ed8c951cba20ac0d089d918ae4ad4107cafd15fe550c6bc804881c307ac58381eb1686038459841f983f22bf2100c9d918d22a9c100420d93b22df462b89db192a004c6ba8afd277e4de2102c72909223064bed8fcc84032af43ef8afe83ab12ec03f858503a907e65538b2483d7004c0f5880b13b22df439092a121865e4a0f5c0030402004c39081f9130a07ac2b283870c061d7410281ab1cb908160018f8b020207b43b9875d080a004c2f285170a7e14ec35f87e52eb656ec101d24f1f21080600981f9010507feb77800283fb202c4ed8c4b192a166ca9b41f9800607e40f587b700261bcc9508f8b1f32218c405884513b22df4bc982f5156a3c9421e8b1c83d3000c2b287210c060e3402989d12a120e6c24581e901ee46e20fcc56500261c840fac905064e1e9c9d9875483d7004c0f581f501061e9c2b287210bea5d9c3bb8c3306ce13dca4b41f5800617d425d964f1f16020a0f5c097002507a69b894a3002d025e00185650e4217d4bb38ea30f4e36340a98097286e49cca2b8904839b190c0d6d277163906ae32182108353005481a864310520b442b68d3d1c5a21a4036889f12a209dc077419f8006178476d419b9982000a0cbcec7160d057e0018461020a17f48ac85bd01fe436499c8170828b28fc13d8b2482270cf47888385022e295207cd5050005009e13d8ac0802703e414e8013000603e40138c93041903e607c8113028a28ec5828b49154e202a0a2c19701f3044c07c8b05067a1edc0238c2a81f3044c013814502be1edc36680f882bf057c0a2c0270336000c3668c93101205144f08a1b196e35520cdc0031446))))) (q (q (q (ReplayFast.packedGroup 6 0x62403d80b282f30fec0bc8eae835700ec09782f70432039c10b880913b2315c4ed813519ca211c0d58a41014219e41c3829d26c61b042368885144a06ba0d5c015042e20244ec8c57108e19dc422879516fa404c2b2860305ee279443a89db18960d2c09a85e503120e1c13e92bf02f210cc6fc82830886189a0c4c003042e00041a3829d08da04547c5804d0f1604442628e6c825f000c01d880913b2315c0008105009e49dc422827d0f2a13a4485403b800600ec40489e510ea276462b89e11782276c64a87b7026a00040708189195639741e4875d05a206ac3d380d1181a523c93b873d025e2c720d5c135039a265446d81aa839b04bc59041ab826a04bc0b1cb231482058a0c4c1350c8619243238a2b16425a7c520886910fe211c461884503ca268a01dc0030076000408285f90312000c1a3943707da515c0f94189ab0a16f407f9183085a4c249a7404f800613d425d95848077039c0d4818909461edc01d83870356065c72e403b826a20240e2803b13b627844ec8e5d0b7e265465b8bc118ae2df446d804f15ba2d041288a4126c645a41c18389036322141a081ae809f32ac168813514820f940aa87c710f62b7c55a804f231a21120c4c0030352180c082800300020d1c40489d918ae06c4a1b866b0cce0fb415883bf2f7a345c1e2948f1706062427b403b826a00ea0e2c6430c8e28ac56b8b2116465a942a6817a8353000c00081a5809a0014288865326960ac4bf6417982f20002002c003068e00120cbc75d010505e600183470c7e001602681150009058e1f287c681cf000c09a8001068e09b40b980e7069608645cb82f70ada058c14b83fd1d5e581463d880713b627644ca8c5716fa2904749884519ca0a0c27c88a482c7000c0008347172e039c0b9838d00a61cec30185651f3227449f184db010210a405083ff0a3a4d3c093816281cf05cc0018001068e2e5c3db8135100e276462b817901ce064e321812e81cf000c3918001068e2e5c4239277108a19dc58e87950bda039a0bcc135100e276c4f089d913ca265464a8bc118ae21d446d80d916422c8c5208071ad3e01c2097c56d025d05ce0008003068e0e2c02681150ca6001626280050082134485541718a3e0912070c00101c20456001804d02e10386001880713b2315c000804d068e131408a97ed20fa303442f840b108a0b040eb879509ce1d3c070874882e30ae4529934b0eee1e6208ac00300020f249a58cab0eee18fc08a41699642081c591416794562b5c12a8b208203040451f4131a1f6000a097ce95005a09ea08fc72715b103ae2be837a81cf172c6c697da81cb000c7cc8f8b03d1038652b8002815304a402193710e15022633b85e480cf02a400140638a76071201dccd5025e19e458e40358e5a3d4200ec55b0f521fc2009c08905ea41bc0f24001803a07dc009806305e200d4033803b10c6202400a8ce5238e2904422879514c20a5c4f089d913ca24ec65b894516fa21d47888de91aea091c23794eb042e092418e801f1aae0f34000403b81c209f440789db13b2243c62b8b7d199e471c7928f111bd2221404788bb11d200ea070c863000612f4a80880f16fe35d2033c01d00c60bc401a81f70696004c10c880913b627644878c5716fa471c19e8847108a3c446f492d119ca1e54442808f111e22ec46a88e90076176c30b8a9103f60eaa01dc33d032607ec15382c300ce226201ac01d03ee004c01a871b00760cf4050849114c6447a01dc01d002600d403182f103ee218c001832b05ee1c6c8e3884519ca1e54172803b1f2609f4040880b0b2606344ed89d913ca0bfc047890f16fa21d466d88d51e2257046888190806b00740fb80131012276462b8b7d01c2211478892770f2a091c01a827c81c3007403182f1043207dc1a5811e80d319dc0754063803a1edc0fb80130de6202c4ec8c5716fa04c2019c0e7000500760018013003a01a4031880b13b6325401981670c8620a43ae96d7032e1d9481a82d1189615b429e892d03ba06a2019c0e1003a01a4031880b13b2315c4ed8c9503ce00cc414882b0c7e0f240018169108a211c3ca867701ca1d4c162858f24a606940b884c481cb000c2688ed72afa1aec35a86650e8a05e2019c01300d2018c40589d916fa315c4ed8c95189600cc0db88450ece04843cf8aad01c901a6001801d00d2202472e89db0c7e325441583c902e6039e082817101cd05ce070806900c6004c00e80cd1012276c64a8e5d0c7e021495a8172819b000c38e8c5504725a3c22d8107039901a603180cd101227644f28c5716fa21d40198cd5108a1d9c8e3867f0f76103c1e8880913ca21d45118e2300d1077640489e510ea276462b8aa715a6471c18e920f03ab290403440cd800612ec00e80cd0eba494c08385810b76116c37381cd9d46080a066c003002612ec00e80e12dae075435e812d1012116c4ec8ea318ae1804422884709361e5433b875506021c3c3728209019a0b5c1e9858c836f000c25e851f0c0254040bb8ea30bbe139c171418f8ad60f1a0bbc003097a54042f680c882d3000c25e851f0c0205a42c7417381c220244f188b12aea2c1c57d8ad3157a027457f412d800612ec33290db044216ea031c01d0026012638b81ff132e429c190401d81c204b400e880913b63254b0b863f0c86059c042899513b2) (ReplayFast.packedGroup 6 0x17e40ce8e5d0c7e00cc2de846303b906762fc8105008a05dc01d80010326397431f88090b7a276c4f08437192a32dc41583c90512084c3468b431682580c5f88adc808b01140008193048a001c01d819d07f20f0c16f8222808b00040c981770089088e0bb81d59f22201c4ed8c4b257a276462b856b1e4a471c1f1841a833b00040c98177000e00ec51f8b491662201c7c889db13c227641e483e307ca2f0462b82831e4a1f1c5a14177800e06740ea880b13b6312c09081ed0ece0a9c00389db189604844ec8c57192a00ec423821b09ca5a2c341856b02ed086e59190ff131107b6003803b1016276c625812113ca21d44ec8c57192a2c945708b491662551469e8f2526c634dc20d4145807604d40a2419d83aa0674086800083ab06743ae80178002064c02b824f002d06760ce803b000e3a4c1fc419d800e00ec02783f907860b7c403856b13b6276464a8c570dea34f479281670ece05de8e3841a82cf2d0c5a4876b1e69052606f824c800f00040b3819d02ee001c097803b1cba202432189db13b22c9464a8c5710560f8c0a4419d8002059c0ce81d384ce088410797da833b001c0008167032601165148282800f001c0b3875d000204bc01d822b0326202c4f28875026a05dc0a2804519560f24bef86d2829328ac16140458c86209c6ab8ad6800f04d4000803b02ce1d74003812f028a1d94022880913b2315c4ed892d1896052465582d106e215b429e819c82a320244ec8c5703a9043e520810e829300ec3218827164a565456b40458002059c3ae812f0326015c00bc07b008a092414f8200800f17b40c9851f03ce001c288865303ba092407c8fed03f25ef40a482ad0bba1bbc21480f6800f12f428f85ed032605c42c680070d721ad40be850d0a7207741248081002e054407c82a904460b9a0b3c03b03a607b410d82c71cba190c0b38b24858f086c72e813503da074c01d814504da190c515825b16410b0e52083e5021d086e0e981ed00762fdc321856d026a05143af87650ece28dc4048cab13b624b40ce41ed8002080c72e803b03ce12f428f80010bda064c31f8171000e1ae435a81ed0a1a14e40ee8081002e0aa41df951b06b202ee05d834c8407064c3ae80b30562062436941d38002064c082824522ca242c333821d03f2343c10d820303a625cc3aa42bf80ae099215dc57d04410abe2c2858103f203e404042ab8eba0372081c1930205067609a8e2d033a01b44418951113a03be13b80ee854f2b5c56f838115b10a965928c5f16450a7e377957d08b2069e9a780f6802b00540d3429b802a1c92001c7f700050a3e3188002851716d400141338266000a144cab300050a0eb20800285030054280427b8ab2000a13ac80500050116022800284e7178c00140198032000a138cb5700050996a2a8002849f0d5c001424da2ba000a125c29f00050926b6f8002807b00f40014245972e000a120c2e5000508f65d080028477238c0014239ad1e000a07dc0fb000508de54b800281ef03dc00142359d46000a119d64f000508c6986800281e70054079422facee000a116d7ed000508aeb6b8002824f049c00142298f82000a113c0150771088e9398002844335dc001421da8ae000a10dc3b3000508463a08002841f5bc4001420d9f32000a104c38b0005080e1da800284034d8400141fdaada000a0fdd585000507e6a0d800283ef082400141f3a756000a0f5d44b000507a600a891683bb4d2c00141d7a69a000a0e6d1ff000506ee7e480028363303400141af98aa000a083c10700050416082800283570ddc00141a5802a088a0d1c3790005064e1a3800281df0054077418987da000a0bcc3ef000505d61ba800282470dcc00140f98476000a05dc22f000502a6119800280f708e400140598456000a02bc38d000500ee0018001068e00ec07c807b035202a438b815f01420e1c02c921d00ad02a60d4807b015206ec001807b053a06a40008347007603e410b81350b7e20244ec8c5714824d8c8b48885114e11b46458341024502a6000803b00f606a42b280a10ee6033a03dc00300f600041a3803b01f201643db8135035202ec38b880913b2315c0af921d00ae064c0d6405780061c5c1a380f91afa17b497f86892fb602a4b8280f70f5e0bec0d18d3f00ad057e00187172dde0d1c08290f72696006205dc003035201ec0008347007603e436687b70176043600183470d3902ee40489d916fa315c4f08bc1017628ac56b8b0d164629049b1825120262ebc3fd8341021904be00185ed020a53b42be868b08c654ca08ac1a5000503e6001838d01f1033e001872d008a0d1c172826701ce59f401a96f12fee02040ba80ce81cf000c3b9928f05ca604a03dc07b0076057c36687b71012276462b80e7017606b2073c0030076011440489d916fa315c03d815f0d9a1edc09a85bf070e02ec56b8b2314824d8c5d79169036211b205dc0151012276c4968c95189624ec09a8001073a15b4321853d26f240d41688d3d1f0e151428484ff0b424b2c05d901e80f7000401d872d03fe001632980048077005409a80e70076086440489db13b2312c62b8b7d025e0bdc0d583fd19ca211403d8a410ada100474996050506197c1b1407b85ee0a5c0bc880913b2315c4238677108a1e5400084bd0bda01ec2eb85d9092e0454261407b8002)) (q (ReplayFast.packedGroup 6 0xb4479283a9031e471c0b3400d802e001c000839d007e0a1c1e1880913b627644ca8c4b192a24b462b88db00ce190c2b69031206a20a48bb915b01c60f8c284806d10d2113c4a888bb19ca003427092ca80cf20244ed8c950002064c25e8045105218fc17c82b70a3e04cc1ac40458406000201fc01704da1edc0b9880913b626546258c9511b605a4321856d206a20a416880d9206245dc69e80e30a123e1c055833f253d005e00f8017000e00fc14383f91cba20247c8863f13b20f2463487df0002064c25d8877274e061405f403f803e09b43db81731012276c4ec899518ae00ec46d803e80671f7c5964017802e1d7c00f8b2d100e276462b875f16820004bc28e5b097619dc27a804106b201641cc401f8576000200bc26d002e007c136880913b627644ca8c5711b600cc01d803f840e047a01dd279165d00ce000857d0412064c01d807d007e32ac1e48032807f01f42be875d0c7e178421582751e4e16ca01dc081020e242a019c5e11216055c0d580010326048c001401f84da05cc00bcb49168628fc1034007800e00cc00b827d06da00fa00bc033003e001c01d82f1026a00040c9880913b224ec62b8017057e048410b40178002007c0e9801f0002064c02b81cd002d00ce00f800700760bc400081930066085c02b826518be0a7201fc007019500ce003803b05e20c7409a80010326180413e80cb13b2279462b887519ca011200bc017003f001c01d82f1026a20244f089d913ca24ec4e28c5710ea007c10b831d00660f6c4cf852b007e09f4022d1c70e8500fe003803b05e20c7409a85bf074e471c423841500ea2252019c007003e085c01d880913ca21d410c82f10ec21d8c003803b05e20c741a58001073a355c71181e8803f001c40489d918ae00cc0468033000e00040c9806705ee15b4022826d007620244ec8b7d18ae276c4ca893b04320bc409a8a41238e211c3c78c5f108a007c0478677053a1e5418d88cd11aa00fc4f485da808b00cc40489d918ae24ec003803b05e204d48e388450f76007a019c26d0076001c40489e510ea27645be8c5713b6312c4ca821905e204d40008193238e317c4228ce5053a1e54019804504fa3c94122888f110a0bdc46588d311864afc3b881e50706053c20a4045800200ec003880913b60bc44ec8c57132a317c14e88450f2a00cc6258219032636fc033829705ee02cc7e58189029100ce0c9875d05561e2c5cc80d1024a131407b9588800f011400381350002064c01981a1044a05140a88ef305be202472e810b13b627644f28649192a31a443a882b07920f8c43488c302ee2c84141819d15ad05de02280330342054472e864905be0514085880913b6325441583e310d2230c44188d3119621fc4f2887513b231a40038225026a05dc0cec31d082a07940de867b0b8d05de40489db192a20ac1f189d916fa27844e2899513d22d9c95b8a5b2fe22ada0a8c033008a001c7798b1c81b7095456b401983260064a1b827a8067036c3b38045000e068401982df0cf2202c68289db02ee1e7c64a8d3d02a100ce06d875f0eba01140198007026a2cb4115880913b224ec62b819c8343036c0228007026a00040c982451012276449d8c5724ee067656c8121a38e0c7400f411fa4ee2cb206dc045000e00ec0174045808a067472e804f000e202c4ed8c951056036c4f089c5189604840ea929d0342279443a89d918ae471c1f18881023e37f418e839305fd07560d08ad707420f8c327419d800e013c40580db02ee1d9c4ed8c4b0242276462b8c95033a5a2c0ea419d8eba036c40589d918ae00cc00091c701ba06e47b241778ece1d944ed8c4b0242276462b8b1d238e323c79296871e3d036e06d86cd000e013c01d880b13b6312c09089e510ea32545928b3102ee443c9c58d3d1f0d036e06d819d000e013c01d880b13b6312c09089d918ae32545fb875f0ece2cb469e81d5a38e063a06dc007009e00ec022880b13b6312c09089e510ea27645be8c95026a2c945708b312a8a2d0c0bb910f271634f480980db144a0a020cec19d02ee011402781d5000e2cb451783af15b221c418e89db13c227644f2864b0c9a32544e28c5710ea37f44cf91c707260e5a0cec177008a013c5158ad71642202c72e89db13c232544e2839082ef01140278007007604d45928ae1147e2cc44038e5d221e3e444ec89e50c9a0f8c62b8875031e21a479283112171011601980010326015c132826d009e01140ce81ed02ee075616f81d482ef00cc3798007165a28bc4048e5d2d0e276c4ec893b0c96265464a8c5716fa006c415969f108a234414d888302ee112a0f6c19d008a00cc000819300ae0994136804f000e28ac58e8b21101239744ed89d9132a325462b8b7d0f1a20acb4f88451e4a340c17f85071192069436f419d808a00cc000819300ae0994136804f0de6001c01d8b25147e2cc45a1880719aa5a1c8878f9113b6276434083e3132a315c5be8883053621142998177888600e2022c0330002064c02b8265009e001c01d8bf7008a1d7c3b38a37165a201c4ec9687031e315c8e34045800200ec019819300ae099415581b9009e2fdc0038135147e2cc4aa28b43100e5a1c3b5815513b2279420d88c118ae21d46b7403380660114003803b101607b44ed8c4b02420a9c10d822309c900ce0bb8001020a) (q (ReplayFast.packedGroup 6 0xc0bf880913c622c44ec8b7d18ae001caba801116462b0456b93632ba2404c423838308da19dc4c787fb0682044408b84b508de3a7c2ee85e916190046001877302fe001c000800b83de099c107857d0bc208cc11d813101f203aa001c003002e0bdc00383051016276462b89e1138a276c62582190696002c17891c7002a29042b6878f09ae222c530802709460cc400840158002000c00383050432005c17b880b13b627844e289d918ae002c00a82f1238e279443a8c4b069600a410b831d006609f41fd86f51e4a222c4bc8045015e267c96086511d5e0042022c1e3257a105a019c19302de02cc09c818905620c1a014c001007e211442384c50f2a19dc1ac865303120ac4524857f0459005620f829c8017000c00b82f7000e0c1440589e1128a32dc4ed8c4b13b208641a580010f6e04542b684d7001649e414e827d0f4e4a8414b83fd2c0a005410b912f229a11bc4aa87152532220200ac003002e0bdc00081150ada002c14e880b13b21edc93c827d25420ff4b028219052e3abc62b8a4116fa276c4ca834b04da2ad427c92908017000c00b82f7000e0c1440589db18960864000811509ae15b44ec8c5714821edc4f2887513c622c44f08bc1125a26541a586c126c6028c07e886b111e2d9c4d5893d12a23a4c13e8015042e0664005886108860a343b793ba801715b400580bd01860314270859d080204fc30f863f0bd215940b64015800204543db826d1016276c62584d713ca21d41a5833f03160a343228014804f000c00b82f70ada001c182880713b6312c4ca821906960ff4200960501c602bc16a40178006004e0008193274a09f47498102801b064c05f4003804e000c009880713b62654080800d002e2c8406d8b24801b009c003800d0026201c4ed8c95000600040c981ef00523e4441483c90066131429281a2806718fc000819300b60004003858d05d6163cac692ad09a207ac10f4029804e001c0f7800d0002064c3ae82ab255a1af40c1802919560f24bde8f8f14a60ac4262835903460b040d9874680531d7431f80450eae131426881dd14a5009e00380030026201c4ed8033132a04044ec8c6918ae013401480b91f2204f4013404d8002003401f880713b632540c984c5009a3e4441483c90c7e0d6402dcf8f29b6010415b907d0ac61d6a026c001001a00fc26281930eba0aac956804519560f24bde8f8f0562011e3298358808b18fc020403f8326016412f9474806709b40018013100e276c4ca81010066005c590825b164900ce0068001100e276c64a8193008a3e4441483c90c7e0be43d98261056e04cc83e94d70309004e002800103264e9400180070026202c4ed89d91cba265464a8c5718d21924080882b0172009e1f1810e8027000c003880713b231a40c0875f00662b1a002c1030001000e3db800d0de6001c001880713b627844ec89e3192a32dc4a28c57116200fcaba8005002e009c5908ad724f25a7c5208b1d25422c34025813d008e20a441586471102220c460889d01e6103442280131569011e3b4804b02aa220c4aa889d229a03cc36a8a891fc9001600680010f4e13a4002403f800e0034001880713c622c44ec8c5713b632544ca87b70de609b4aba80e1002e2c840d6969f2d0e011c95087fb067e0d045869325044e0c2a001c001001a1e9c2748007000607bc03e800703de00040c987531732092c11f8cdf09d6075a001c0030002064c00693a50f6e1bcc003826d1012276c4ec89e3132a325462b88b1023e025c93c9575161e5a7c02d9687008e23343fd833f06824c940d2830a800700040b980028053005c5fb402580c2119a006c029004a003400b83c2801b0094014880913b2003462b809a801b00a400680010afa17841198267007e18fc0428153017610aa012c029001a0134003828707f2201c4ed899511b632544ec8c5713c227140128b4915be2d043af8c8f013a482a012c029001a001c143804d07f2201c4ec8c571e4a276c4ca88db00ba201c4ec8c57147a279443a89e1138a2b745a19581063a0094078405d93ca21d44ec8c5713c22f044ed8c9500e101360008193097a02cc28f820303120ac472e863f0da60be40b8806f06b100a60068007005201340d48225100e005c4ed89d914562b045908b2315ae2c7496681c500b90136014800d1012276c4f089d9132a2f0462b88db009a071472e8cab05a2005c0b18b20809b000402680b303120ac411640298002001c00680551012276c4ec8995192a315c63488db00ce000c01d81ef007e18fc3238075005201f63bb822880eb4d8c0bd969f165a4c1c58940298bea15941398b992fee073c31e4003832612ec014804d03ba08b4687800280cf000400681930afa17841198f8b04ce00fc31f91bb0b6600b41a682b9251e05d4bde403f801a00040c98e5d19561d741e48f6d2f7a343c0fb402d84ea09cc04082b108e9005e2b6864300020e744038cab1d2a276c1f283e3005a312c64a892d206220a4284806d10d2254445d92cb083a022a006c01704da001c006880713b627644f289951896325462b8b7d18d221d446d803f050e0fe41e1856b2d16019c325811b04de4b9403a8f9107c6220c4658385007227a423d8b4080eb001c14388271e4a0d440b340678786201c4ed8c9518965a2c2b5899511b6276462b88291956) (ReplayFast.packedGroup 6 0x16cc7c580810a1e4d3c01640158002001c0098147028200540ed96a50a9a00640ac801b014a1e543d08007001a190c2b686c107ee009433f888f14c2220469e8029987227c2012c0070047211c2f589fc8037045400940198002076c0c98141028e04142be828b2956199c10e81f9014a343c77140158002004c0c9814704da091408a80150cfe19f400c8001000e05640a086c1038e09ac12c888f14c2232c00d963f26f1006e00680070ed6055469e83e513e214a477f833f034a2faa00cc057032609142f685650e762744029820d09b6049c2448f8b07fe069c0ad4015801a001c0008159026a1edc802884680270004003800d028e050436086ff002a076cb52854d003205340118187002619e493b93cf2c7627fc50287690c9238d408c8881136e2982009c0010046005400c805503b61bfc0a081470036056425d84f500261a442b285f526b608cc7c592030fd204da011c001000e00540ed8019029a05040a3854d0dfe0f442df825301d2240c4368c95121e247c4ff8cb91e5e4e0c3098f648033000400a86ff028204d400c401b800e003400081870ad6051c36083f70a9a1bfc00d82852c7632e43d0868313e227cc4f5886b048628e44a8834514fa0a542718443084d006e0008007001a051c36083f7030e1534b52864d11020094341868114c100660038001028e076c2a683d104a60294481886d0f42243c48f90e11e5d005600086ff028e0504360801502b200640a6801b242a061a00dc001000e006437f8147028200540a6802307a216fc28f84bd003600a412c802f0c7e0a1478087a103c22252017c4bd0a3e05c42c680912c2100a6000856500c21cec31f8653050a1de41938dfa804b001c000800d030e051c3608847279e58ec4ff876b0ed219344b4824310fe45241a283430cb9008e003800102b21bfc1e886c10a52190c2b69035068a0d0c142963b13e21e843d1867f1e0a3c2c14a40198002001c006801502b21bfc1e8814702821b0400c81870ad60a641518291048627ac3418681122227fc95a8d3d074621140aa82f314c100660008007002a056437f83d1028e050436085bf0bda0a6429484bd0a3e006412c801b004618fc1428cb90f4227ac44a8c2f03863cba011c5ed02e20244064401b8002001c37f83d1108e58ec4fe863f121e18d200cc5650e76274402984db08520ffc6c8858e802b000400a8019030e15cc33c8290803300040068007002a1bfc008814d07a2051c0a086c10bc215f41198f8b053200640e38259003632ec33f867d14c2055432481e31e01006e000800d028e050437f86c1108e0a4476a89ff0af615e4436811280330004006800705321bfc1e885650e7610ac15e83270fe21e5414288451c3a27f412b890f207e057200ac0010dfe00440a384bb09ea004c0dd81528027000400981870b2205040e38069000e00341e88847279e008cb1d401389ea17840124011820a08f412285f903f652ac11a85b90eda0932006c00103a1001e00081c8800b041c69f822e800707740bc814a8003000c0038001032600141a58305001a004440689d913c6279462b8b7d116221d400982f1238e00ec4228ce50f2a223ca05801b04fa02845d98029018e00e40f781dd010210640f980fb0345004e0038005001a20344ec8c570006004438b8847108a19dc3ca81a90142029c7d9941317be091c109807b05f90046002829d083e001c0028305001a0bdc40689e510ea278c45889d916fa315c4ed8c4b053a0d2c001800103264d8c01d884519ca223c53087951b0205fc0688b99042e09448098c8b08da263c81087fb068200e408884b504fa3bdc20c97db229d003600980058006004400d8001000a003400a802f132e1c5c0bf87a7060244e407382c90e1d0056003880913c622c4aba89d918ae04f400c400d8006202400880050036001c4f188b12aea27646348c57000201140f7813d002a003405c80199af2043a006c0010e2e1dcc11c8107003100160038001000a016c0f781f3002a1314063865303ba02040be800c80b71dfc026c4c504410116066875d0455006e000800703265f749d2877f03de07ca008c011101227646348c570006001c00081930036200c00f80930171007e0c984c5041e0ae4133825d009a0774bde401b802220244f2887513b2315c4ed80030d9a006c423867f0cfa007c0228c95189628fc5928d3d0c8640d49bc80b522ed0116085813d238e317ca029042803716fc008880913ca21d44f188b113b2315c49d8003000e011402d957518be006c67291c7159200ec530405b800e2d24565936300763d92022c2a50006001c0008193008a0adc02681dd051e3db40839252809b1df43cc404580020be431f8e5d0eba000c00380d301ae0abc9a9812c804f07740c981b1077e05f4b4b40118022001c40489db192a312c00180010326009c08a403b800e00040c981e106b610441e480df051d009e81a83c9196a0a3a00bc57d0bc208cc075401580fe03e40eb4011802200540008b1d1d26045200ac01100061dcc0bf87b71012278c45889d918d2315c4f08bc1128a32dc00380011d6255d408a813d007645a45209363110a227c00a8e9315b22c3c025807301e6211440489d918ae4d8c4f2887513c232dc4ed8c950df241bc69b840d02f6191c4164015800e2b0c9838abe8023)))) (q (q (ReplayFast.packedGroup 6 0x41c11c814b24a60204149946d026100760008007028e4fdcb5b401b8002001c002801500360434105401b8eba005403d824f03361bbc003800500020034005801508c61d7434b8235038e05343b28767028e1e5c42289ff13fa38d49fb890f030e021427a85b1051e07e41e486ff02ca3cba00ac00500020852009c001000e002c0a0815904d60cb2005c0050002072a002c001000e006c0058717000a056400981870ad602b400580150035004e00080070016006c38b800502b2004c00e856d0c86381c4228795282649bc043807b0602265a00ec1b70015006e0008007001a006c00281590f6e00740c3927721de27f408d80d8803b001c000800502b2006c321800b004a20a4a8e89f10f2a42cc782801c804b001c000800d001600140ac801b0c86050437987b70eba1dac3b487a72542008c135867d0cfe45dc4ac8f0518ae2df449289f1108a32e469e885110fe22d43a984dd023a3e02011c001000e008c0ac401d84d645da00dc00102820014012814d003600a41358001038e061c08a802b003a076a014c0010036061c012814d005200b408a86fe805b5a8c00340298aca002c390875d032e04540fa401b804a00a400584bd0036125c00b402980160454202812a804b00040038141000a056400586f30f6e00940c3856b00521e9c08a802b0dfe076c01682a10eaa1d74a7293cf27be070c34082f310a100b600380010dfe0f4414c912507460c44488890f016227f4672402b8002001c0c3800b0de61edc08a86ff05320f44015875d29ca4ad49e793df038627ac3408851185e0bcc1d1402b80161e9c39181d90676018a014c00b01ca065c0008007001603943018565022a020c37f8f8b01124f3a012c00b097a17b406483950932125c094804309861e24383800b26e20454ab89095080a0c3200ec001001a001c0028159009612542b587b70dfe0a64ae08bfb1206241c52d8995189625144a988892299006e00587a7097a147c2ef871523da0c042c680650ea9005e11a880280274a8400540058002004c005871703fe005c0c3801b0ae60cac002867924ee27fc436896900f20534a55815f006e408c37f401b8016004c00ac1150091004e0008013029a005400d97e9030d005608a801480370aec00ac001000e0034009814d0282164437f83d1053200540c395c1120621b464a890f13fe4ad4b4f8cb91e5e49dc3b481950c9d005600383d1001615f42f085d5214a325448792b519720e8c3ae87a70c7e0a8402f40138026013c00587a7005d004e0008007001a17e402781410dfe0f4414c8013030e19e45dd92772c764f3c36186c513fa1dac48780f48027001c2be828b2db64292005c001028e004c00d80150016056400e81870002009437881c6804b001c006817f0cf2190c2b686cd0f6e1cb42b2967d0482039c0408795031a18bc982802b07c627f47c3892d09fe186200ec0070002003400d800b02b2190c2b680150026051c3b9817f251e076c134820f04a200740e380250ea61e54bfb8e1d108a06e43fd834113fe38d437e40258002001c0a381db038e09440ac80912afa1bbc1098025029a07bc025827911b2235c1088b7d1d310096bed80770bda177409484930985007600980150ee605fc39685652cfa00d412080cf03ba02040f7803c80170004009801b028e1dcc75881c70016061c23c80010132061a005c015002603b43b9812f0015006e08a8015800e000437f83d10026051c3b9817f03b60a6412982511c3a240c3ca890f2921004e0008007001a051c0a086c1002a061c00d85730cf200940ac86430026076cb52854d07ee00a400e89ff13fa25a464a892d26f234f4864861902aa01b453089510382138423d85cc803b000493b81868027001c0068001004a050400a8187003619e40ac8643028e2eb40e3856500260e74360873b003a18bc982802b07920f8c1f289ff13fa1d743b48869048624b4a5288bb2192058406281b102d606e4205401d8002001c00a8187003619e401281590c8615cc009839d028e1e543d087a3003a053460e88851176050c13f401d800e000400a8187003619e40a38141004a05643218bad038e1cec009819300ae03544e88053041a180c04f83b708523e2c7ed884720f6007407b8a0503be0c3c0fe88750565009600080150036004c0a38001028200b40ed80a5000205043ca8025005f04ec0fd80ff1fd2523c3d5402d8002061c0c98209048a50dc0a68025260a27fc4368e351d5a071c0a98059069a091c81040258002001c016969f030e15cc3d087a3003220a441683e500490066003800d0c92191c4408018805b00040c3867922010066000814d030e15cc00c40258002001c006814d030e055400ccc1d14c100560008007001a051c0a086c1002a053400d802503b65a942a6801902b215b432183f700520944016888110fe298407e81171e6100a68b487a113fe27f471a892d02121bea00cc0010282051c01281db002602943ca84e900310096000801b002a004c0a3802504120062012c001000e00340a681410d8205642b68643004a19fc33e802d00521e8ca8e88450ed61da44ff8c39110500a6003800d0c8600b42b6888f14c205540149378805b0f640034025800e190c2b6884727d627fc4fe876b1e0a23ac64a8a25067e34f41dd9176803317842be94370466) (ReplayFast.packedGroup 5 0x5649f7863f00620f2400e97bd00c60bac15c84c4802b00040058007028200440ed84bb09ea010401883c90039003e002800b0002001c0a0875f0022076c007801702b2190c9bc89f313ee271443a81e7063a267c2a780150bd24fac20a86770f350056000800b000e005c0ac800f002a050200bc00d0016001c000800f0946004c0c981410022076c2c893a5030e19e453c8846801f000400580070026064c0a0801103b6005c00780310792007403197bd0036343c15882b903de08c4023401d80061ecc00e401b83265ef4028801a803b000c0028193255a0adc83e80b70eb60614268806f043d006e00281e700c63e8c205400f8002000c00580070022076c18e8141004e1444007879529b63d241e483c0801f009c28881931e6e3fa415b800e802f040c0094015856a061a009c00b000e000437f8141002229bc0ed401180060004003801b00221c74115807b1f62494c009805b03f2037c0838c2702b1004e00380010006004403d871d00361bfc009801502b24f7c9498795030e1c2c1028086802b000c00881af0e3a0cac22d83ad002d004e000800700161bfc1e8801b04da20ac9ef94e5279e27c44f5879f0f3a070c4368c57185e221404788bb11aa0642008c00100160034003801b04da050400e801102b215b4321937913e227cc4f58eff1e0a271462b8925238e290400a81c704d6423400981f10b421b14464894d05aa06940358276802b001c0008003003a006c008815926f227ac62b801524ee02540c340118002007400a8193274a061c00897e9029900760018015007e013200ac0070016005400082990dfe050400d826d2c364f7c4f889eb0f3e3bfc4368c57037d006e0058007000600043ae875f0456050200ac6f30007002c0038001002a000c0ac814700361e5ca8e93df0042190c02686fe802b0094000800b001a001c00a875d00f61bbc21b87650ece051c00e81c7000605643cb884513fe27f47828e35192a24b47ac8d3d10fe220c4a58a71113a007c3218c8301de168200fc0050002002c0068007000605640a38797003a21144ff8e351eb21d9c3b289fd192a34f443f8a71140a21d478280150eba01ec377957d086e1d4cb2a8f7f0a46152c00f814d1f060d4200fc01d000655f400a807b00ae00a42c782c51002007caa582008053002c00081470f2e18fc28d81d70509007600e80258002002c0a38c6103b5007600a8735033609c43ae84550037002c0038001002a000c0ac81470f2e54749ef86430dfe007c0da4003800a001c00080030416043400a40038002001400d801500f6093c0a685f3038e067c0c3801d0dfe064c001828f0356)) (q (ReplayFast.packedGroup 3 0x60c063806303ba5ef452982b1098a011a009c00b00060004003801103b60c740078193000a1804bee93a5041e0ae40ac826327da5ef2007c00b000e003400086ff000a00440ed829907a20c749ca84a7224a247c48e891b054221b464a890f18ae404c6f483831e5e33949688111048e058406087d7046e0a540ac80ff083208d466f9588800b0004003800b0282003c0e38015002e00040058007000a005400781c70026064c0a0875f0022076c9d281870cf2154473493eb0e7e1e543cf863f07c6108400c81050845005e0ac856d105d005600280030002002c003800f038e004c0c981410022076c0198187002a) (q (ReplayFast.packedGroup 2 0x27f45028c95125a21d47118d37002e05640118643253a1e54a6d90c910d200240dc88bb27c9005e000800b0022076c18e8013030e005493b8a0510ea103c1e4800f032600140fb80a91f3d00560078193000a00543be925303ba009c0be907d14a608b442f84c50e9e0b0200ac003000a003c0c980dd255a) (ReplayFast.packedGroup 1 0x2001c001800d0016003c1ce80050d9a00440ed831d0026061c00a867924ee))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471306 : (runProg 6 (evenMask 217) (s2471306,get4 s2471306 0) p2471306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h44 h48 h52 h58 h59 h61 h63 h64 h91 h112 h113 h117 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471306 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2944 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z809 1),Z3884,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1531 u96 96),(R u112 Z2266 112)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3373,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z3975,Z981,Z981⟩,Z1769,(R u63 Z2399 63)⟩,⟨⟨Z459,Z3572,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z619,Z3749,Z619,Z619⟩,(R u27 Z1336 27),(R u121 Z2098 121),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3103 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3908,Z863,Z863⟩,(R u1 Z1653 1),Z2303⟩,⟨⟨(R u71 Z313 71),Z3422,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3997,Z1004,Z1004⟩,Z1798,(R u112 Z2468 112)⟩,⟨⟨(R u27 Z493 27),Z3617,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1190,Z4116,Z1190,Z1190⟩,Z1952,Z2679⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1436,(R Z2142 u58 58),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3932,Z895,Z895⟩,Z1699,Z2334⟩,⟨⟨(R u1 Z379 1),Z3470,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4021,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1830,(R u57 Z2490 57)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3653,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4147,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z1997 71),Z2695⟩,⟨⟨(R u7 Z697 7),Z3827,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),Z2183,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3321,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z931,Z3955,Z931,Z931⟩,Z1733,Z2362⟩,⟨⟨Z424,Z3515,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4044,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1875 u5 5) u53 53),Z2579⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,(R (R Z1293 u28 28) u58 58),Z2049,Z2765⟩,⟨⟨(R u32 Z745 32),Z3862,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1494 32),(R u112 Z2250 112),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3896,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1584 u96 96) u127 127),Z2273⟩,⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z989,Z3981,Z989,Z989⟩,Z1774,(R u112 Z2410 112)⟩,⟨⟨Z468,Z3578,Z468,Z468⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨(R Z628 u69 69),Z3754,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),(R u121 Z2106 121),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3916,Z872,Z872⟩,(R u65 Z1670 65),Z2309⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3432,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4003,Z1032,Z1032⟩,Z1806,(R u112 Z2473 112)⟩,⟨⟨Z507,Z3623,Z507,Z507⟩,⟨(R Z1210 u96 96),Z4121,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1967 7),Z2683⟩,⟨⟨(R u70 Z668 70),Z3792,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1453 u61 61),Z2148,(R u117 Z2835 117)⟩⟩,⟨⟨⟨Z141,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z141,Z141⟩,⟨(R u27 Z900 27),Z3936,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1707,Z2339⟩,⟨⟨Z391,Z3489,Z391,Z391⟩,⟨(R u6 Z1071 6),Z4026,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,(R u57 Z2503 57)⟩,⟨⟨Z556,Z3660,Z556,Z556⟩,⟨(R u121 Z1251 121),Z4154,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z2003 71),Z2699⟩,⟨⟨(R u71 Z714 71),Z3831,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R (R Z2194 u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3325,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u91 91),Z3959,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1743,(R u112 Z2367 112)⟩,⟨⟨Z434,Z3524,Z434,Z434⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1883,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z599,Z3719,Z599,Z599⟩,Z1297,Z2064,Z2770⟩,⟨⟨(R u112 Z769 112),Z3868,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1500,(R u112 Z2254 112),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3095,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z840 u113 113),Z3900,(R Z840 u113 113),(R Z840 u113 113)⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2280⟩,⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z994,Z3987,Z994,Z994⟩,Z1780,Z2419⟩,⟨⟨Z474,Z3593,Z474,Z474⟩,⟨(R u32 Z1168 32),Z4104,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3773,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,Z2117,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3920,Z878,Z878⟩,(R u65 Z1681 65),Z2317⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3437,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1039 117),Z4009,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1822 u52 52),(R u112 Z2480 112)⟩,⟨⟨(R Z525 u91 91),Z3633,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1215 u96 96),Z4128,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1974 7),Z2687⟩,⟨⟨(R u70 Z676 70),Z3816,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1459,Z2161,(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z164,(R u112 Z3302 112),Z164,Z164⟩,⟨(R u27 Z907 27),Z3943,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1718,(R Z2353 u48 48)⟩,⟨⟨(R u65 Z403 65),Z3500,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1077 6),Z4032,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1842,Z2548⟩,⟨⟨Z565,Z3670,Z565,Z565⟩,⟨(R Z1263 u91 91),Z4163,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2017,(R u117 Z2742 117)⟩,⟨⟨(R u71 Z723 71),Z3839,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1485 32),Z2207,Z2888⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3335,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z3965,Z957,Z957⟩,Z1748,Z2372⟩,⟨⟨Z443,Z3547,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4056,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u117 Z1890 117),(R Z2593 u122 122)⟩,⟨⟨(R Z605 u5 5),Z3733,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1307,(R u57 Z2074 57),(R Z2778 u53 53)⟩,⟨⟨Z792,Z3876,Z792,Z792⟩,Z1514,Z2258,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3099 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3904,Z854,Z854⟩,Z1640,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3993,Z1000,Z1000⟩,Z1789,(R u112 Z2464 112)⟩,⟨⟨Z481,Z3613,Z481,Z481⟩,⟨Z1176,Z4110,Z1176,Z1176⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨(R u6 Z647 6),Z3780,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1424 u91 91) u96 96),Z2135,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3926,Z886,Z886⟩,Z1694,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3445,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1048 117),Z4015,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1826,(R u112 Z2484 112)⟩,⟨⟨Z529,Z3644,Z529,Z529⟩,⟨(R u57 Z1225 57),Z4134,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1988 71),Z2691⟩,⟨⟨Z686,Z3823,Z686,Z686⟩,Z1466,(R Z2167 u122 122),Z2862⟩⟩,⟨⟨⟨Z190,Z3317,Z190,Z190⟩,⟨(R u27 Z916 27),Z3947,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1725,(R u112 Z2358 112)⟩,⟨⟨(R u65 Z411 65),Z3509,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4038,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1850,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z576,Z3707,Z576,Z576⟩,Z1277,(R u112 Z2042 112),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3858,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,(R Z2219 u123 123),Z2892⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3351,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3971,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1754,(R u63 Z2394 63)⟩,⟨⟨Z451,Z3566,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,Z2613⟩,⟨⟨Z612,Z3742,Z612,Z612⟩,(R Z1318 u122 122),(R u57 Z2081 57),(R u117 Z2783 117)⟩,⟨⟨(R u1 Z802 1),Z3880,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,(R u112 Z2262 112),(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3885,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1533 u96 96),(R u112 Z2267 112)⟩,⟨⟨(R u7 Z285 7),Z3375,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z3976,Z982,Z982⟩,Z1771,(R u63 Z2401 63)⟩,⟨⟨Z460,Z3574,Z460,Z460⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2626⟩,⟨⟨Z622,Z3750,Z622,Z622⟩,(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59),(R u121 Z2100 121),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3104 u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3911,Z866,Z866⟩,(R u1 Z1655 1),Z2304⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3424,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1006,Z3998,Z1006,Z1006⟩,Z1799,(R u112 Z2469 112)⟩,⟨⟨Z496,Z3619,Z496,Z496⟩,⟨Z1193,Z4117,Z1193,Z1193⟩,Z1958,Z2680⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1450 u31 31) u61 61),(R (R Z2143 u44 44) u58 58),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3933,Z896,Z896⟩,Z1701,Z2335⟩,⟨⟨(R u1 Z382 1),Z3472,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4022,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1831,(R u57 Z2496 57)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3654,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 Z1234 57),Z4149,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1999 71),Z2696⟩,⟨⟨(R u7 Z701 7),Z3828,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2188,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3322,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3956,Z937,Z937⟩,Z1736,Z2363⟩,⟨⟨Z425,Z3517,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4045,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1876 u5 5) u53 53),Z2580⟩,⟨⟨Z584,Z3715,Z584,Z584⟩,(R Z1294 u58 58),(R u112 Z2051 112),Z2766⟩,⟨⟨(R u32 Z751 32),Z3863,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1496 32),Z2251,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3897,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R (R Z1585 u91 91) u96 96) u127 127),Z2276⟩,⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3982,Z990,Z990⟩,Z1775,(R u112 Z2412 112)⟩,⟨⟨Z469,Z3579,Z469,Z469⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z632 u69 69),Z3756,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R (R u27 Z1348 27) u31 31) u59 59),(R u121 Z2107 121),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3917,Z873,Z873⟩,(R u65 Z1673 65),Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3433,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1034 117),Z4004,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1812,(R u112 Z2474 112)⟩,⟨⟨Z513,Z3627,Z513,Z513⟩,⟨Z1212,Z4123,Z1212,Z1212⟩,(R u7 Z1968 7),Z2684⟩,⟨⟨(R u70 Z670 70),Z3810,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1454 u31 31) u61 61),Z2150,(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z161,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z161,Z161⟩,⟨Z902,Z3940,Z902,Z902⟩,Z1710,Z2346⟩,⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4028,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1839,(R Z2511 u53 53)⟩,⟨⟨Z559,Z3661,Z559,Z559⟩,⟨(R u121 Z1252 121),Z4155,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2004 71),(R u117 Z2729 117)⟩,⟨⟨(R u71 Z717 71),Z3833,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1482 32),(R (R Z2195 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z950 u91 91),Z3960,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1744,(R u112 Z2368 112)⟩,⟨⟨Z437,Z3543,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4052,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u117 Z1884 117),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3721,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1300,(R u57 Z2067 57),Z2771⟩,⟨⟨(R u112 Z772 112),Z3873,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1506,(R u112 Z2255 112),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3096,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3901,Z845,Z845⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2283⟩,⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z3988,Z995,Z995⟩,Z1783,Z2421⟩,⟨⟨(R u27 Z477 27),Z3596,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1170,Z4106,Z1170,Z1170⟩,(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z641 6),Z3775,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,Z2122,Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3198,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3921,Z880,Z880⟩,(R u65 Z1684 65),Z2320⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3439,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4010,Z1041,Z1041⟩,(R (R Z1823 u44 44) u52 52),(R u112 Z2481 112)⟩,⟨⟨(R Z526 u91 91),Z3635,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1216,Z4129,Z1216,Z1216⟩,(R u7 Z1976 7),Z2688⟩,⟨⟨(R u70 Z677 70),Z3817,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,(R Z2164 u122 122),(R u117 Z2845 117)⟩⟩,⟨⟨⟨Z187,(R u112 Z3304 112),Z187,Z187⟩,⟨(R u27 Z909 27),Z3944,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1721,(R Z2355 u48 48)⟩,⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4034,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,Z2551⟩,⟨⟨Z570,Z3689,Z570,Z570⟩,⟨Z1269,Z4165,Z1269,Z1269⟩,Z2023,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3840,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2211,Z2889⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3337,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z3966,Z963,Z963⟩,Z1749,Z2374⟩,⟨⟨Z446,Z3550,Z446,Z446⟩,⟨(R u7 Z1126 7),Z4057,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u117 Z1892 117),Z2594⟩,⟨⟨Z607,Z3735,Z607,Z607⟩,Z1309,(R u57 Z2076 57),(R u117 Z2780 117)⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2259,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3100 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3905,Z856,Z856⟩,(R u1 Z1644 1),(R Z2299 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3413,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3994,Z1001,Z1001⟩,Z1794,(R u112 Z2465 112)⟩,⟨⟨(R u27 Z484 27),Z3614,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u32 Z1178 32),Z4111,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1949 70),Z2676⟩,⟨⟨(R u6 Z648 6),Z3782,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2138 u44 44) u58 58),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3927,Z889,Z889⟩,Z1695,(R Z2327 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3446,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4016,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1827,(R u112 Z2485 112)⟩,⟨⟨Z532,Z3645,Z532,Z532⟩,⟨(R u57 Z1226 57),Z4136,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1991 71),Z2692⟩,⟨⟨(R u7 Z688 7),Z3824,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,(R Z2168 u122 122),Z2863⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3948,Z921,Z921⟩,Z1727,(R u112 Z2359 112)⟩,⟨⟨(R u65 Z412 65),Z3510,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1095 70),Z4039,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1851,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z577,Z3708,Z577,Z577⟩,Z1286,Z2043,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3859,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,(R Z2220 u123 123),Z2893⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z3972,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1760,Z2395⟩,⟨⟨Z453,Z3568,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1909 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z613,Z3743,Z613,Z613⟩,(R Z1319 u122 122),(R u57 Z2083 57),(R u117 Z2784 117)⟩,⟨⟨(R u1 Z804 1),Z3881,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1528 u96 96),Z2263,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3052,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3886,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R (R Z1582 u91 91) u96 96) u127 127),(R u112 Z2268 112)⟩,⟨⟨(R u7 Z286 7),Z3376,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z3979,Z986,Z986⟩,Z1772,(R Z2404 u48 48)⟩,⟨⟨Z463,Z3575,Z463,Z463⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2627⟩,⟨⟨Z625,Z3752,Z625,Z625⟩,(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59),(R u121 Z2102 121),Z2790⟩⟩,⟨⟨⟨Z35,Z3158,Z35,Z35⟩,⟨Z868,Z3912,Z868,Z868⟩,(R u1 Z1659 1),Z2306⟩,⟨⟨Z315,Z3425,Z315,Z315⟩,⟨(R Z1025 u5 5),Z4001,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1800,(R u112 Z2471 112)⟩,⟨⟨Z501,Z3620,Z501,Z501⟩,⟨Z1196,Z4119,Z1196,Z1196⟩,(R u7 Z1962 7),Z2681⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1451 u31 31) u61 61),Z2145,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3934,Z897,Z897⟩,Z1704,Z2336⟩,⟨⟨(R u1 Z385 1),Z3475,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z4023,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1834,(R u57 Z2497 57)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3656,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1235 57),Z4150,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2000 71),Z2697⟩,⟨⟨(R u7 Z704 7),Z3829,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),(R (R Z2191 u44 44) u59 59),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3323,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z945 u91 91),Z3957,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1741,Z2365⟩,⟨⟨Z431,Z3519,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4046,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1879,Z2583⟩,⟨⟨Z590,Z3716,Z590,Z590⟩,(R (R Z1295 u28 28) u58 58),(R u112 Z2054 112),Z2767⟩,⟨⟨(R Z761 u48 48),Z3864,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1497 32),Z2252,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z832 65),Z3898,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1601 32),Z2277⟩,⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z3983,Z992,Z992⟩,Z1777,(R u112 Z2413 112)⟩,⟨⟨Z472,Z3589,Z472,Z472⟩,⟨Z1158,Z4102,Z1158,Z1158⟩,(R u70 Z1935 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z633,Z3757,Z633,Z633⟩,Z1415,(R u121 Z2109 121),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3918,Z875,Z875⟩,(R u65 Z1675 65),Z2313⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3434,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4007,Z1035,Z1035⟩,(R (R Z1820 u44 44) u52 52),(R u112 Z2475 112)⟩,⟨⟨(R Z521 u91 91),Z3629,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1213 u96 96),Z4125,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1971 7),Z2685⟩,⟨⟨(R u70 Z673 70),Z3811,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,Z2154,Z2838⟩⟩,⟨⟨⟨Z162,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z162,Z162⟩,⟨(R u27 Z903 27),Z3941,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1715,Z2348⟩,⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4029,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1840,Z2541⟩,⟨⟨Z563,Z3663,Z563,Z563⟩,⟨(R u121 Z1260 121),Z4156,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2005,(R u117 Z2730 117)⟩,⟨⟨(R u71 Z720 71),Z3835,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1483 32),(R Z2196 u59 59),Z2886⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3331,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3961,Z951,Z951⟩,Z1745,(R u112 Z2369 112)⟩,⟨⟨Z440,Z3545,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u117 Z1886 117),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3722,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1301,(R u57 Z2070 57),(R Z2776 u53 53)⟩,⟨⟨(R u112 Z778 112),Z3874,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1512,(R u112 Z2256 112),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3097,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3902,Z847,Z847⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2285⟩,⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3991,Z998,Z998⟩,Z1784,(R Z2434 u127 127)⟩,⟨⟨Z478,Z3599,Z478,Z478⟩,⟨(R u32 Z1172 32),Z4107,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3776,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1422 u91 91) u96 96),Z2124,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3199,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3922,Z882,Z882⟩,(R Z1687 u113 113),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1043 117),Z4011,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R (R Z1824 u44 44) u52 52),(R u112 Z2482 112)⟩,⟨⟨Z527,Z3641,Z527,Z527⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4130,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1977 7),Z2689⟩,⟨⟨(R u70 Z679 70),Z3818,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2165,(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z188,(R u112 Z3307 112),Z188,Z188⟩,⟨Z911,Z3945,Z911,Z911⟩,Z1722,(R u112 Z2356 112)⟩,⟨⟨(R u65 Z408 65),Z3505,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),Z4036,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,Z2560⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,Z1274,(R Z2033 u48 48),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3841,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2214,Z2890⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3339,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u28 28),Z3967,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1751,Z2380⟩,⟨⟨Z448,Z3563,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4059,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u117 Z1895 117),Z2607⟩,⟨⟨Z609,Z3737,Z609,Z609⟩,Z1312,(R u57 Z2078 57),(R u117 Z2781 117)⟩,⟨⟨(R u1 Z798 1),Z3878,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R u112 Z2260 112),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3101 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3906,Z858,Z858⟩,(R u1 Z1647 1),(R Z2301 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3415,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3995,Z1002,Z1002⟩,Z1795,(R u112 Z2466 112)⟩,⟨⟨Z487,Z3615,Z487,Z487⟩,⟨(R u32 Z1181 32),Z4113,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨(R u6 Z650 6),Z3783,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R (R Z2140 u44 44) u58 58),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3928,Z892,Z892⟩,Z1696,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3467,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4018,Z1057,Z1057⟩,Z1828,(R u112 Z2486 112)⟩,⟨⟨Z538,Z3651,Z538,Z538⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4137,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z1993 71),Z2693⟩,⟨⟨(R u7 Z691 7),Z3825,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,(R Z2169 u122 122),Z2869⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3951,Z925,Z925⟩,Z1730,Z2360⟩,⟨⟨Z417,Z3512,Z417,Z417⟩,⟨(R u70 Z1097 70),Z4041,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,(R Z2566 u58 58)⟩,⟨⟨Z578,Z3710,Z578,Z578⟩,(R (R Z1291 u28 28) u58 58),(R u112 Z2045 112),Z2753⟩,⟨⟨Z735,Z3860,Z735,Z735⟩,(R u32 Z1492 32),(R Z2221 u123 123),Z2896⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z3973,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1763,(R u63 Z2396 63)⟩,⟨⟨Z454,Z3569,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4079,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1914 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z616,Z3745,Z616,Z616⟩,(R Z1320 u122 122),(R u121 Z2093 121),(R u117 Z2785 117)⟩,⟨⟨(R u1 Z806 1),Z3882,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1529 u96 96),Z2264,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3895,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R (R Z1583 u91 91) u96 96) u127 127),Z2269⟩,⟨⟨(R u7 Z287 7),Z3378,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z3980,Z988,Z988⟩,Z1773,(R u112 Z2409 112)⟩,⟨⟨Z466,Z3577,Z466,Z466⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2630⟩,⟨⟨(R Z627 u69 69),Z3753,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 Z2104 121),Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3178,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3915,Z870,Z870⟩,Z1661,Z2307⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3427,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4002,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1803,(R u112 Z2472 112)⟩,⟨⟨Z504,Z3621,Z504,Z504⟩,⟨Z1202,Z4120,Z1202,Z1202⟩,(R u7 Z1965 7),Z2682⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1452 u31 31) u61 61),Z2147,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3935,Z898,Z898⟩,Z1705,Z2337⟩,⟨⟨(R u1 Z386 1),Z3488,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4025,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,(R u57 Z2502 57)⟩,⟨⟨Z554,Z3658,Z554,Z554⟩,⟨(R u121 Z1249 121),Z4151,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z2002 71),Z2698⟩,⟨⟨(R Z709 u31 31),Z3830,(R Z709 u31 31),(R Z709 u31 31)⟩,(R Z1480 u125 125),(R (R Z2193 u44 44) u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3324,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u91 91),Z3958,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1742,(R u112 Z2366 112)⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,⟨Z1105,Z4049,Z1105,Z1105⟩,(R u117 Z1881 117),Z2586⟩,⟨⟨Z596,Z3718,Z596,Z596⟩,Z1296,Z2060,Z2768⟩,⟨⟨Z766,Z3866,Z766,Z766⟩,Z1499,Z2253,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z835 65),Z3899,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z2278⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,Z3984,Z993,Z993⟩,Z1778,(R u112 Z2415 112)⟩,⟨⟨Z473,Z3591,Z473,Z473⟩,⟨Z1163,Z4103,Z1163,Z1163⟩,(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z635 6),Z3763,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,Z2112,Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3919,Z876,Z876⟩,(R u65 Z1679 65),Z2315⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3436,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1037 117),Z4008,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1821 u44 44),(R u112 Z2477 112)⟩,⟨⟨(R Z524 u91 91),Z3632,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1214 u96 96),Z4126,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u7 Z1973 7),Z2686⟩,⟨⟨(R u70 Z674 70),Z3813,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,Z2158,Z2839⟩⟩,⟨⟨⟨Z163,Z3301,Z163,Z163⟩,⟨Z905,Z3942,Z905,Z905⟩,Z1716,(R Z2351 u48 48)⟩,⟨⟨(R u65 Z402 65),Z3498,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1076 6),Z4030,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1841,Z2547⟩,⟨⟨Z564,Z3665,Z564,Z564⟩,⟨(R u121 Z1261 121),Z4162,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2011,(R u117 Z2736 117)⟩,⟨⟨(R u71 Z721 71),Z3837,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1484 32),Z2198,Z2887⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3333,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3962,Z952,Z952⟩,Z1746,(R u112 Z2371 112)⟩,⟨⟨Z442,Z3546,Z442,Z442⟩,⟨(R u7 Z1120 7),Z4054,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z604 u5 5),Z3724,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1306,(R u57 Z2072 57),(R Z2777 u53 53)⟩,⟨⟨(R Z786 u96 96),Z3875,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1513,Z2257,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3903,Z849,Z849⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2289⟩,⟨⟨(R u71 Z308 71),Z3408,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3992,Z999,Z999⟩,Z1786,(R u112 Z2462 112)⟩,⟨⟨(R u27 Z480 27),Z3602,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u32 Z1174 32),Z4109,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1946 70),Z2674⟩,⟨⟨(R u6 Z644 6),Z3778,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1423 u91 91) u96 96),Z2126,(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z88,Z3200,Z88,Z88⟩,⟨Z884,Z3925,Z884,Z884⟩,Z1693,(R Z2325 u125 125)⟩,⟨⟨Z368,Z3443,Z368,Z368⟩,⟨(R u117 Z1045 117),Z4012,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R (R Z1825 u44 44) u52 52),(R u112 Z2483 112)⟩,⟨⟨Z528,Z3642,Z528,Z528⟩,⟨(R u57 Z1223 57),Z4133,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),Z2690⟩,⟨⟨Z682,Z3820,Z682,Z682⟩,Z1465,(R Z2166 u122 122),Z2859⟩⟩,⟨⟨⟨Z189,(R (R Z3312 u96 96) u127 127),Z189,Z189⟩,⟨(R u27 Z913 27),Z3946,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1724,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z409 65),Z3508,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z4037,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1849,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,Z1275,(R Z2035 u48 48),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,(R Z2217 u123 123),Z2891⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3341,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3968,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1752,Z2382⟩,⟨⟨Z450,Z3564,Z450,Z450⟩,⟨(R Z1132 u31 31),Z4060,(R Z1132 u31 31),(R Z1132 u31 31)⟩,(R Z1900 u69 69),Z2610⟩,⟨⟨Z610,Z3739,Z610,Z610⟩,(R Z1317 u122 122),(R u57 Z2080 57),(R u117 Z2782 117)⟩,⟨⟨(R u1 Z800 1),Z3879,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,(R u112 Z2261 112),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3102 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3907,Z860,Z860⟩,(R u1 Z1650 1),(R Z2302 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3417,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3996,Z1003,Z1003⟩,Z1797,(R u112 Z2467 112)⟩,⟨⟨(R u27 Z490 27),Z3616,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1186,Z4114,Z1186,Z1186⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨(R u6 Z651 6),Z3784,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1434,(R (R Z2141 u44 44) u58 58),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3931,Z894,Z894⟩,Z1698,Z2329⟩,⟨⟨(R u1 Z377 1),Z3469,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4020,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1829,(R u112 Z2487 112)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3652,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4138,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z1994 71),Z2694⟩,⟨⟨(R u7 Z695 7),Z3826,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),Z2170,Z2875⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z3952,Z928,Z928⟩,Z1731,Z2361⟩,⟨⟨Z421,Z3514,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4042,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1857,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z579,Z3712,Z579,Z579⟩,(R (R Z1292 u28 28) u58 58),(R u112 Z2048 112),Z2764⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,(R u32 Z1493 32),(R Z2222 u123 123),Z2897⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z3974,Z979,Z979⟩,Z1768,(R u63 Z2398 63)⟩,⟨⟨Z457,Z3570,Z457,Z457⟩,⟨(R u71 Z1146 71),Z4080,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,(R Z1321 u122 122),(R u121 Z2096 121),(R u117 Z2786 117)⟩,⟨⟨(R u1 Z808 1),Z3883,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1530 u96 96),Z2265,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471306 ok2471306)
