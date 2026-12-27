import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2173218 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424553) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (lf 125907571876035) (lf 195720318328868)) (node (node (lf 1433759) (lf 3408225) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 139653278580836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 1261021641035644936) (lf 14362386518) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228177943) (lf 14698569923) (lf 9372026984762097385646)) (node (node (lf 35736342732825) (lf 14228267092) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 1843413) (lf 17249067201))) (node (node (node (lf 172037) (lf 3408183) (lf 172037) (lf 172037)) (node (lf 101716168335497) (lf 128655746220096) (lf 101716168335497) (lf 101716168335497)) (lf 56630687899719) (lf 196819964190790)) (node (node (lf 1234000593027235859) (lf 3506535) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12819226795) (lf 1679563) (lf 16175177963)) (node (node (lf 7969822190145161560200) (lf 17046741118) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120764056) (lf 188022797295638) (lf 141303419347177)) (node (node (lf 2886000675) (lf 2031761) (lf 2886000675) (lf 2886000675)) (lf 1144019871287591070) (lf 140202833862875) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218878664867) (lf 123159530176596) (lf 96218878664867) (lf 96218878664867)) (lf 7896134315035445444742) (lf 132506789404901)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 14027448519) (lf 69826572574827)) (node (node (lf 4093911069) (lf 14228185172) (lf 4093911069) (lf 4093911069)) (lf 855786745484361882) (lf 123709622509769) (lf 141303956054201)) (node (node (lf 29140078370853) (lf 16644243480) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171377) (lf 9371954918371161194654) (lf 3178765))) (node (node (node (lf 1417349) (lf 3211601) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 15302606948) (lf 3288703013) (lf 3288703013)) (lf 128107668906183) (lf 136905372803241)) (node (node (lf 2080579607) (lf 1187973) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 62128917192777) (lf 140203907735783)) (node (node (lf 4228112407) (lf 2031751) (lf 4228112407) (lf 4228112407)) (lf 12685107373) (lf 14967070923) (lf 17181802684)) (node (node (lf 8412490009117514285188) (lf 102266661453876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 17248821409) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 126456320278586) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125907840344261) (lf 128108474425541)) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 139653412798566) (lf 7449485359) (lf 7449485359)) (lf 129207314800843) (lf 1062978719843958954)) (node (node (lf 119307280507029) (lf 15033475168) (lf 119307280507029) (lf 119307280507029)) (lf 170428463366166) (lf 22817710148) (lf 62129856946225)) (node (node (lf 87045020344130017658339344) (lf 1786001) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8523341871) (lf 1745053) (lf 141304358772929))) (node (node (node (lf 1220741) (lf 3522871) (lf 1220741) (lf 1220741)) (node (lf 128104447385737) (lf 116561655005256) (lf 128104447385737) (lf 128104447385737)) (lf 98531217785703672605851654) (lf 1612349146650951718)) (node (node (lf 14161191059) (lf 3506539) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 15906513101) (lf 130307900350669)) (node (node (lf 120407194837147) (lf 10201653272) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455803985946) (lf 119311441748167) (lf 9445818464107210014928)) (node (node (lf 12013838499) (lf 98966247473176) (lf 12013838499) (lf 12013838499)) (lf 35738356260897) (lf 123710025162911) (lf 3293443))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204227498147) (lf 131955623329876) (lf 129204227498147) (lf 129204227498147)) (lf 1646665) (lf 136905372803303)) (node (node (lf 117110136283283) (lf 3359103) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607913) (lf 14966972619) (lf 62129856897103)) (node (node (lf 12684861595) (lf 1785991) (lf 12684861595) (lf 12684861595)) (lf 35738222026781) (lf 136903762043033) (lf 140754200232120)) (node (node (lf 88253503491431971867082756) (lf 105564391079976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9445602264933595545760) (lf 53332689952801) (lf 3293453))) (node (node (node (lf 1679533) (lf 3424597) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 2031834) (lf 7315234853) (lf 7315234853)) (lf 128107132035269) (lf 9150666052579048063144)) (node (node (lf 5838659603) (lf 11275378728) (lf 5838659603) (lf 5838659603)) (lf 1387141674136010772) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 12819112095) (lf 10201735192) (lf 12819112095) (lf 12819112095)) (lf 12953559197) (lf 14698504347) (lf 1720444884026638398)) (node (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (lf 15235375299) (lf 15772459235) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 139650460008506) (lf 26940786663461) (lf 26940786663461)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 663569) (lf 3424613) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 16644964464) (lf 7449468967) (lf 7449468967)) (lf 1053962173398221003) (lf 62129722712141)) (node (node (lf 101715094446217) (lf 15436128358) (lf 101715094446217) (lf 101715094446217)) (lf 101716973658265) (lf 14295916693) (lf 13577312605488510795824)) (node (node (lf 123708011454617) (lf 15302008932) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117051) (lf 69825498701911) (lf 17248952545))) (node (node (node (lf 188423) (lf 3309885) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 125357748158536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007083520195) (lf 128108608413863)) (node (node (lf 14161240211) (lf 3408241) (lf 14161240211) (lf 14161240211)) (lf 62126769446959) (lf 1695823) (lf 16175177957)) (node (node (lf 120407194820755) (lf 12080701492) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276715) (lf 999917878962176198) (lf 9445818464106941382832)) (node (node (lf 15235080355) (lf 116558433779736) (lf 15235080355) (lf 15235080355)) (lf 1441187619047702560) (lf 140202699612375) (lf 3449251))) (node (node (node (lf 237585) (lf 3408201) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 123159664394326) (lf 129205167055019) (lf 129205167055019)) (lf 12101424440460528091144) (lf 128108608430249)) (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497287824) (lf 16040845519) (lf 69826438324327)) (node (node (lf 12684861589) (lf 15301927012) (lf 12684861589) (lf 12684861589)) (lf 11658617006051033448476) (lf 136904298930377) (lf 1040491)) (node (node (lf 99517413499043) (lf 14631108648) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 1585320401457250336) (lf 3244303))) (node (node (node (lf 647185) (lf 3359063) (lf 647185) (lf 647185)) (node (lf 12684992683) (lf 128657893703776) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 7449976939)) (node (node (lf 118208171548823) (lf 12483338298) (lf 118208171548823) (lf 118208171548823)) (lf 103915996995733) (lf 8855446076609772716176) (lf 140203773485263)) (node (node (lf 14966579355) (lf 12080783412) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 15101288661) (lf 140754603065566)) (node (node (lf 56628003282983) (lf 126455917625396) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 15504007363) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508168) (lf 14631305280) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 47833655337027) (lf 1062975421309026468)) (node (node (lf 1712273) (lf 3359079) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 7315529805) (lf 62129722662989)) (node (node (lf 6789122479188201341064) (lf 16107217008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 972894631594852500) (lf 132507192107185)) (node (node (lf 8265006124671624741008) (lf 15704662122) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866527) (lf 69825364418639) (lf 141303956250817))) (node (node (node (lf 1237127) (lf 3440961) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 16644636744) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118211393151171) (lf 1071984270166999206)) (node (node (lf 46730922074131) (lf 3506545) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 6375989319) (lf 15906676909)) (node (node (lf 981871590655615122) (lf 12886007872) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221098) (lf 999917328870719638) (lf 1728691)) (node (node (lf 1351717) (lf 125354526933016) (lf 1351717) (lf 1351717)) (lf 106115691421873) (lf 140202699579599) (lf 3383707))) (node (node (node (lf 1286289) (lf 3539273) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 131955757547606) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119310502125765) (lf 136904835899593)) (node (node (lf 7822230220957885309060) (lf 1089543) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170899) (lf 62128917192783) (lf 132507192090855)) (node (node (lf 2214846487) (lf 15704580202) (lf 2214846487) (lf 2214846487)) (lf 12953559227) (lf 8265118743802991411352) (lf 2105581)) (node (node (lf 125905692598437) (lf 128654135607336) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 17248821471) (lf 3391763))) (node (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 126459138850916) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443753096) (lf 130307900334283)) (node (node (lf 963857191810515078) (lf 13422862408) (lf 963857191810515078) (lf 963857191810515078)) (lf 846777897163571348) (lf 14295916691) (lf 9372026984762366017742)) (node (node (lf 1318945) (lf 12886089792) (lf 1318945) (lf 1318945)) (lf 4362592303) (lf 14698586269) (lf 140203706269886)) (node (node (lf 6912532515) (lf 139650057355316) (lf 6912532515) (lf 6912532515)) (lf 55531042054213) (lf 8634112179769926238370) (lf 3227943))))) (node (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 14631256122) (lf 127005338443943) (lf 127005338443943)) (lf 125907840311491) (lf 195719848296484)) (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 128658296356966) (lf 1433647) (lf 1433647)) (lf 129206375243971) (lf 1071986469458690250)) (node (node (lf 1261025489527685128) (lf 1785861) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 20804255782) (lf 14698569875) (lf 9372022478413690945710)) (node (node (lf 53328528777241) (lf 14362001425) (lf 53328528777241) (lf 53328528777241)) (lf 4228341807) (lf 1843405) (lf 141304358969585))) (node (node (node (lf 303109) (lf 3424567) (lf 303109) (lf 303109)) (node (lf 101716705222821) (lf 131954281152576) (lf 101716705222821) (lf 101716705222821)) (lf 47834057990211) (lf 196819964190758)) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 15906480331) (lf 132507057873101)) (node (node (lf 1269787) (lf 1187847) (lf 1269787) (lf 1269787)) (lf 1116998273120665752) (lf 188022327394326) (lf 132507057856689)) (node (node (lf 1306066984232058915) (lf 17046683665) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1144019321196232862) (lf 123710025195679) (lf 3195139))) (node (node (node (lf 79790579942186610048679940) (lf 3424579) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (lf 8486430125394151096454) (lf 136904835916005)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 14966989007) (lf 62129856929871)) (node (node (lf 4093878293) (lf 14362001415) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 136904298930391) (lf 136904835801273)) (node (node (lf 55528357437477) (lf 139648178307096) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728441) (lf 9371954918371161129118) (lf 3195149))) (node (node (node (lf 1679493) (lf 3342673) (lf 1679493) (lf 1679493)) (node (lf 4094042157) (lf 15436824678) (lf 4094042157) (lf 4094042157)) (lf 119310502125705) (lf 132506789159081)) (node (node (lf 47830836387863) (lf 10200743941) (lf 47830836387863) (lf 47830836387863)) (lf 169328817643556) (lf 101553901283135817486237712) (lf 132507192058063)) (node (node (lf 6375596055) (lf 17046683655) (lf 6375596055) (lf 6375596055)) (lf 12685107357) (lf 14967070875) (lf 2089087)) (node (node (lf 8412526037914533249156) (lf 105565196386356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14161600707) (lf 141302345441441) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 128655343566906) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125908377215173) (lf 128108474425509)) (node (node (lf 139273) (lf 3539297) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 131957099724906) (lf 3154468903) (lf 3154468903)) (lf 129207314768067) (lf 1071985919098699946)) (node (node (lf 101715094462601) (lf 15301640197) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703145) (lf 22817710100) (lf 62129722499121)) (node (node (lf 87046200935750735069642768) (lf 15033171985) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8523341855) (lf 1008926177527169180) (lf 17249018097))) (node (node (node (lf 1351813) (lf 3359035) (lf 1351813) (lf 1351813)) (node (lf 101716705222793) (lf 117661166649416) (lf 101716705222793) (lf 101716705222793)) (lf 98531217821735768159698950) (lf 131407277777123)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 1679557) (lf 130307900350637)) (node (node (lf 102814874558611) (lf 11274616839) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559987) (lf 122610110881991) (lf 9445818464107210014896)) (node (node (lf 15235063971) (lf 102264782405656) (lf 15235063971) (lf 15235063971)) (lf 35738356162593) (lf 140202833862863) (lf 3326211))) (node (node (node (lf 6198790635083801870468) (lf 3227975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 16644735060) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 132506789404873)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 16040714443) (lf 62129856897071)) (node (node (lf 1286299) (lf 15033171975) (lf 1286299) (lf 1286299)) (lf 35738221977645) (lf 136904298930389) (lf 136904768684216)) (node (node (lf 95119098552483) (lf 109962437656616) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595480224) (lf 193520556818512) (lf 3326221))) (node (node (node (lf 918828892453732484) (lf 3473749) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 17047437438) (lf 7315365933) (lf 7315365933)) (lf 128107668906181) (lf 8855486620552901755048)) (node (node (lf 5838725143) (lf 12080021509) (lf 5838725143) (lf 5838725143)) (lf 1387141674136010772) (lf 8265082710607389065360) (lf 140203773485287)) (node (node (lf 14966595743) (lf 11274616849) (lf 14966595743) (lf 14966595743)) (lf 12685058221) (lf 122610245066907) (lf 141304358887615)) (node (node (lf 2751782947) (lf 14631206964) (lf 2751782947) (lf 2751782947)) (lf 8338874188302428700867) (lf 15369789635) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 109964048269376) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 1187977) (lf 3457381) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 139654083887216) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 62129722712109)) (node (node (lf 119307280490633) (lf 15704342533) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280873) (lf 14564368581) (lf 1657386792661942320)) (node (node (lf 7084274890716363292816) (lf 15435874321) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117039) (lf 53332690001951) (lf 17248952513))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 126457259802696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393167559) (lf 131407143526599)) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605737) (lf 5436465223) (lf 16175177933)) (node (node (lf 120409073901723) (lf 12482723847) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276699) (lf 999917878962176150) (lf 9445818463007429755056)) (node (node (lf 12013887651) (lf 117657945423896) (lf 12013887651) (lf 12013887651)) (lf 1441187619047604256) (lf 122610245099679) (lf 3482023))) (node (node (node (lf 368657) (lf 3424585) (lf 368657) (lf 368657)) (node (lf 129205167022243) (lf 125358687682646) (lf 129205167022243) (lf 129205167022243)) (lf 1477220814650114056) (lf 136905372803301)) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827363070096) (lf 8781650092566125297862) (lf 61030076833839)) (node (node (lf 1286293) (lf 15435874311) (lf 1286293) (lf 1286293)) (lf 106115557187765) (lf 136904298930329) (lf 1040443)) (node (node (lf 125905692565667) (lf 123156577386536) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 1585320401457250336) (lf 3260687))) (node (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 131956428636256) (lf 15906218155) (lf 15906218155)) (lf 8560226109437932765320) (lf 13355938164705535279146)) (node (node (lf 118208171532435) (lf 12885426181) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447573) (lf 14430150867) (lf 140203773485231)) (node (node (lf 12819095703) (lf 12482723857) (lf 12819095703) (lf 12819095703)) (lf 4362592315) (lf 1843419) (lf 140754603065534)) (node (node (lf 6912548903) (lf 128654940913716) (lf 6912548903) (lf 6912548903)) (lf 46734412128323) (lf 15504007331) (lf 3522851)))) (node (node (node (node (lf 873787397950718084) (lf 3506485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1333091880732491784) (lf 123158187999296) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 56629748359235) (lf 1062977070777794724)) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 7315497029) (lf 62129722662957)) (node (node (lf 7969714099905612644488) (lf 2031621) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 1761367) (lf 141303419363561)) (node (node (lf 1335331) (lf 16107044881) (lf 1335331) (lf 1335331)) (lf 864796144299262110) (lf 69825364418591) (lf 141303956119745))) (node (node (node (lf 1368199) (lf 3473729) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 139651399532616) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 1044962122311188646)) (node (node (lf 46732801122323) (lf 3539313) (lf 46732801122323) (lf 46732801122323)) (lf 91880723694654925561987088) (lf 7449731143) (lf 8855504637150434525356)) (node (node (lf 1286173) (lf 13422362631) (lf 1286173) (lf 1286173)) (lf 855787295844221082) (lf 119311441764553) (lf 15168323762)) (node (node (lf 29139809902627) (lf 126454038577176) (lf 29139809902627) (lf 29139809902627)) (lf 106115691389105) (lf 140202699579551) (lf 3178761))) (node (node (node (lf 1417361) (lf 3162443) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 16644751446) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 1237015) (lf 1106053) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 53331750395977) (lf 140203907735787)) (node (node (lf 6375612447) (lf 16107044871) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 9150593986187843240088) (lf 17248919741)) (node (node (lf 125906229469349) (lf 131952670539816) (lf 125906229469349) (lf 125906229469349)) (lf 13624713411) (lf 141302345490641) (lf 3522835))) (node (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 128658162139236) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 131407411962059)) (node (node (lf 1253401) (lf 14227767301) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 14698602707) (lf 9372026984762366017710)) (node (node (lf 35736342749209) (lf 13422362641) (lf 35736342749209) (lf 35736342749209)) (lf 4362592287) (lf 1794253) (lf 17249067257)) (node (node (lf 6912598055) (lf 105565599039546) (lf 6912598055) (lf 6912598055)) (lf 55531042086981) (lf 1876069) (lf 3309863))))) (node (node (node (node (node (lf 548899) (lf 3506473) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 123157785346106) (lf 127005338427555) (lf 127005338427555)) (lf 125908377182403) (lf 1603340847750348836)) (node (node (lf 1695919) (lf 3473761) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 129207314784459) (lf 1071986469458690218)) (node (node (lf 1261025489527668744) (lf 1785989) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 20804255766) (lf 8043744303020015894674) (lf 1974385)) (node (node (lf 53330676293661) (lf 14362484822) (lf 53330676293661) (lf 53330676293661)) (lf 4228341791) (lf 1843357) (lf 141304358969569))) (node (node (node (lf 565253) (lf 3473719) (lf 565253) (lf 565253)) (node (lf 101716168319113) (lf 16644571200) (lf 101716168319113) (lf 101716168319113)) (lf 56630687883331) (lf 1612349146650951718)) (node (node (lf 10403094675) (lf 3391851) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 14027432133) (lf 132507057873069)) (node (node (lf 1270031589472165906) (lf 1187975) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1531963) (lf 1540282755446259734) (lf 141303419314385)) (node (node (lf 11208532131) (lf 17046839422) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 123710025162959) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 3490115) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 126458065109076) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489772093574) (lf 128108608659657)) (node (node (lf 117108257235091) (lf 3309947) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 16040730831) (lf 62129856929839)) (node (node (lf 10805813403) (lf 14362402902) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 136903762043081) (lf 140754200363224)) (node (node (lf 55528894308389) (lf 98967321215016) (lf 55528894308389) (lf 55528894308389)) (lf 141300197695665) (lf 9371954918370892693662) (lf 3244301))) (node (node (node (lf 1417373) (lf 3375445) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 15705260138) (lf 7315267629) (lf 7315267629)) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 5838675991) (lf 10201636888) (lf 5838675991) (lf 5838675991)) (lf 169328817643540) (lf 114912858317001) (lf 132507192058031)) (node (node (lf 10805829787) (lf 17046757502) (lf 10805829787) (lf 10805829787)) (lf 12953559221) (lf 14698569931) (lf 8523604031)) (node (node (lf 8412526040113556504708) (lf 109963242962996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15235342531) (lf 9445746397715736690848) (lf 3473689)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 131953878499386) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377247941) (lf 125909316706469)) (node (node (lf 270353) (lf 3375461) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 16644915306) (lf 4228243499) (lf 4228243499)) (lf 981897982156300482) (lf 1941613)) (node (node (lf 119307280507017) (lf 15301910628) (lf 119307280507017) (lf 119307280507017)) (lf 106115288703129) (lf 186922681532436) (lf 1657386792662171728)) (node (node (lf 106113677910169) (lf 15033573472) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 1826911) (lf 17249018081))) (node (node (node (lf 1613957) (lf 3178813) (lf 1613957) (lf 1613957)) (node (lf 128105521160329) (lf 14631370824) (lf 128105521160329) (lf 128105521160329)) (lf 113812943986883) (lf 128108608643271)) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 15906480325) (lf 15906726093)) (node (node (lf 120409073885339) (lf 11275395112) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 122609976631495) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 105563317338136) (lf 11476983971) (lf 11476983971)) (lf 11806208975238779502624) (lf 140202833862815) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3342663) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649251) (lf 139652204838996) (lf 102816082649251) (lf 102816082649251)) (lf 40136939708425) (lf 136904835915977)) (node (node (lf 117108525703317) (lf 3408255) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 14966972615) (lf 69826572574799)) (node (node (lf 10805813397) (lf 15033491552) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 136903762026697) (lf 1153058409375531192)) (node (node (lf 99517145063587) (lf 116559507521576) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933327044768) (lf 1585320401457250336) (lf 3162383))) (node (node (node (lf 253969) (lf 3490133) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 125359358771296) (lf 11879686315) (lf 11879686315)) (lf 128106595131529) (lf 9150634525732254580904)) (node (node (lf 84023517438318590189256710) (lf 12080685108) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916265447603) (lf 8855378520966094717072) (lf 131407411994831)) (node (node (lf 10671579287) (lf 11275477032) (lf 10671579287) (lf 10671579287)) (lf 12685058205) (lf 120410684874907) (lf 141304358756543)) (node (node (lf 56627600613411) (lf 123157382692916) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 15369789603) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 1333091880732508196) (lf 116561118134336) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8412670172896167501956) (lf 1062977070778040484)) (node (node (lf 1319057) (lf 3506533) (lf 1319057) (lf 1319057)) (node (lf 91277957943850287122169894) (lf 17047683198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5167996997) (lf 59930565189709)) (node (node (lf 119309428007061) (lf 15704563818) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 14564368533) (lf 1657386792527724592)) (node (node (lf 8264866511433774596240) (lf 15436226662) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 69825498701903) (lf 17248821441))) (node (node (node (lf 581639) (lf 3375425) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 128656283091016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 5302214727) (lf 16175177901)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 972895731106496662) (lf 1859795)) (node (node (lf 15235113123) (lf 14630977560) (lf 15235113123) (lf 15235113123)) (lf 1441187618913386528) (lf 140202699612367) (lf 3514795))) (node (node (node (lf 630801) (lf 3457353) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 126458199326806) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154248) (lf 132506789388489)) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840499) (lf 1712209) (lf 69826438291535)) (node (node (lf 1548445) (lf 15436144742) (lf 1548445) (lf 1548445)) (lf 106115557187757) (lf 136903761928345) (lf 876603)) (node (node (lf 125906229436579) (lf 125355600674856) (lf 125906229436579) (lf 125906229436579)) (lf 5033730115) (lf 193520556703776) (lf 3293455))) (node (node (node (lf 1302673) (lf 3424599) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 16644833376) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 131407546245347)) (node (node (lf 711652314142883974) (lf 12885991488) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996881045) (lf 14698586323) (lf 140203773452495)) (node (node (lf 14966579351) (lf 12483436602) (lf 14966579351) (lf 14966579351)) (lf 35738356244511) (lf 14698586317) (lf 140754602934462)) (node (node (lf 3154436131) (lf 131953475846196) (lf 3154436131) (lf 3154436131)) (lf 55531042021443) (lf 15772442819) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 125357211287616) (lf 101716168335525) (lf 101716168335525)) (lf 47834058006599) (lf 1892455)) (node (node (lf 1543675923) (lf 3424615) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 14027432139) (lf 13429734148749316948012)) (node (node (lf 7969822186296669536392) (lf 2031749) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845361676440) (lf 52232641372183) (lf 132507192074449)) (node (node (lf 2617548835) (lf 16107315312) (lf 2617548835) (lf 2617548835)) (lf 1144019871287689390) (lf 123710025195735) (lf 9482770504547611443392))) (node (node (node (lf 1630343) (lf 3506497) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 117661971955796) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 7449862223) (lf 1957999)) (node (node (lf 2214830107) (lf 13422878792) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 136903762043093) (lf 141303956185305)) (node (node (lf 55528088969251) (lf 128653061865496) (lf 55528088969251) (lf 55528088969251)) (lf 106115691389089) (lf 9371954918371161194702) (lf 3211529))) (node (node (node (lf 1679505) (lf 3195211) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 119311039013063) (lf 128108474212521)) (node (node (lf 1677910035) (lf 1187845) (lf 1677910035) (lf 1677910035)) (lf 12550824083) (lf 62127843418185) (lf 132507192090831)) (node (node (lf 2080595991) (lf 16107233392) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 9150593986187708924056) (lf 2105533)) (node (node (lf 125906229502117) (lf 16644374568) (lf 125906229502117) (lf 125906229502117)) (lf 14161584323) (lf 15101272273) (lf 3227927))) (node (node (node (lf 1433735) (lf 3318163) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 131956697071716) (lf 15906218149) (lf 15906218149)) (lf 1486230763086635074) (lf 131407411962027)) (node (node (lf 18143619768341) (lf 14228168788) (lf 18143619768341) (lf 18143619768341)) (lf 846776247694688404) (lf 14430134467) (lf 8855513644349823500462)) (node (node (lf 53328528793625) (lf 13422960712) (lf 53328528793625) (lf 53328528793625)) (lf 8523358271) (lf 1794205) (lf 17249067249)) (node (node (lf 88859811084653856798556166) (lf 109963645616186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3375401))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 783718705347707014) (lf 125356808634426) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747322053) (lf 130307766132963)) (node (node (lf 927837191354318982) (lf 3490145) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 16644882534) (lf 4228259887) (lf 4228259887)) (lf 120410416439491) (lf 1071986469458493610)) (node (node (lf 101715094462613) (lf 15033171973) (lf 101715094462613) (lf 101715094462613)) (lf 20804059158) (lf 1744981) (lf 62129856946257)) (node (node (lf 53330676293657) (lf 1785873) (lf 53330676293657) (lf 53330676293657)) (lf 8523341883) (lf 1745101) (lf 141304358969537))) (node (node (node (lf 1122437) (lf 3506487) (lf 1122437) (lf 1122437)) (node (lf 128105521160357) (lf 139650862661696) (lf 128105521160357) (lf 128105521160357)) (lf 56630687948871) (lf 196819494158374)) (node (node (lf 12013707411) (lf 3441003) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 1712333) (lf 15906726117)) (node (node (lf 1270046982769180699) (lf 10200743943) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 4094124075) (lf 122610110882003) (lf 141303419314353)) (node (node (lf 11476967587) (lf 92369177608216) (lf 11476967587) (lf 11476967587)) (lf 35738356260913) (lf 140202833862871) (lf 3227907))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489704943750) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 13893198023) (lf 69826572574823)) (node (node (lf 10537361557) (lf 1785863) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 119311441666201) (lf 140754200363192)) (node (node (lf 55528894341157) (lf 102265856147496) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595545776) (lf 1843297) (lf 3260685))) (node (node (node (lf 1679517) (lf 3391829) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 16107913328) (lf 4094009381) (lf 4094009381)) (lf 119311039013061) (lf 9150666052579048063176)) (node (node (lf 47830836371475) (lf 11274616837) (lf 47830836371475) (lf 47830836371475)) (lf 169328347742228) (lf 123709085573321) (lf 140203907735759)) (node (node (lf 10805829783) (lf 10200743953) (lf 10805829783) (lf 10805829783)) (lf 12953559213) (lf 14698569883) (lf 69826438225983)) (node (node (lf 8412526040113757855876) (lf 116560312827956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14161633475) (lf 15504023779) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 16644522042) (lf 1384489) (lf 1384489)) (lf 7822338331541218279556) (lf 130307766132933)) (node (node (lf 401425) (lf 3391845) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 139653681234026) (lf 4228243495) (lf 4228243495)) (lf 1053955576194228418) (lf 62129722712165)) (node (node (lf 119309428007063) (lf 15435874309) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184565) (lf 186922681532436) (lf 1657386792662171696)) (node (node (lf 123708011454623) (lf 15301640209) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 53332690001999) (lf 17249018049))) (node (node (node (lf 73735) (lf 3277117) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 123158724870216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118210990497987) (lf 131407277777095)) (node (node (lf 12013756563) (lf 3375473) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 1941709) (lf 15906726061)) (node (node (lf 102815008776339) (lf 12080021511) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648939) (lf 122609976533143) (lf 9445818464107209818288)) (node (node (lf 12013854883) (lf 109961363914776) (lf 12013854883) (lf 12013854883)) (lf 1441187619047702576) (lf 122610245099727) (lf 3416479))) (node (node (node (lf 7379454313395251101828) (lf 3375433) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361715875) (lf 14631485526) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142154308) (lf 136904835915945)) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497320592) (lf 16040714439) (lf 69826572574767)) (node (node (lf 1319069) (lf 15301640199) (lf 1319069) (lf 1319069)) (lf 11658630518499585654812) (lf 136903762026649) (lf 1153058409375531192)) (node (node (lf 125905424130211) (lf 117659019165736) (lf 125905424130211) (lf 125905424130211)) (lf 9445602263833815416992) (lf 193520556818464) (lf 3211535))) (node (node (node (lf 385041) (lf 3539285) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 126458870415456) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 118207768879251) (lf 12482723845) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740197) (lf 8855446076609906966672) (lf 131407411994799)) (node (node (lf 12819095707) (lf 12080021521) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 999919527894007962) (lf 140203773386943)) (node (node (lf 3154452519) (lf 125356405981236) (lf 3154452519) (lf 3154452519)) (lf 46734143692867) (lf 15772475619) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 1333088032240467976) (lf 117660629778496) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1630279) (lf 1044961022799544484)) (node (node (lf 1450129) (lf 3539301) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 5436448837) (lf 59930565189677)) (node (node (lf 119307817394313) (lf 16107044869) (lf 119307817394313) (lf 119307817394313)) (lf 136902151184553) (lf 14295802005) (lf 132507192107241)) (node (node (lf 8265006124671624773776) (lf 15704342545) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866543) (lf 69825498701855) (lf 141303956250849))) (node (node (node (lf 1122439) (lf 3408193) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 131954818023496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023060679) (lf 1071984270166999238)) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 6375989323) (lf 15906676941)) (node (node (lf 837756402579759250) (lf 12885426183) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 999917878962077846) (lf 1859763)) (node (node (lf 8338730055520019054755) (lf 123155503644696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691421881) (lf 140202699612319) (lf 3547567))) (node (node (node (lf 9887797121271134814212) (lf 3490121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 128657222615126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142137864) (lf 132506789388457)) (node (node (lf 7822230220957683957892) (lf 1105925) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170915) (lf 53331750412361) (lf 69826438291503)) (node (node (lf 1302559) (lf 15704342535) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 9150593986187843240136) (lf 207816154234938)) (node (node (lf 99517413531813) (lf 126455112319016) (lf 99517413531813) (lf 99517413531813)) (lf 1450199766641705027) (lf 15101321433) (lf 3326223))) (node (node (node (lf 1433745) (lf 3473751) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 139653010145376) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 131407546245323)) (node (node (lf 963857191877664902) (lf 13422362629) (lf 963857191877664902) (lf 963857191877664902)) (lf 846777897163571364) (lf 14295916739) (lf 140203773452463)) (node (node (lf 14966841503) (lf 12885426193) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 1794261) (lf 1153061708313116862)) (node (node (lf 56628003266595) (lf 16644472884) (lf 56628003266595) (lf 56628003266595)) (lf 46734412161093) (lf 15772442787) (lf 3211559)))) (node (node (node (node (lf 73733) (lf 3359031) (lf 73733) (lf 73733)) (node (lf 128104447402149) (lf 126456722931776) (lf 128104447402149) (lf 128104447402149)) (lf 56630151028807) (lf 61029808136231)) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 13758980293) (lf 132507057873125)) (node (node (lf 7969822190145161576584) (lf 17046683653) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116998273120764072) (lf 188022797295686) (lf 132507192074417)) (node (node (lf 2885984291) (lf 2031633) (lf 2885984291) (lf 2885984291)) (lf 1144019871287689374) (lf 123710025195727) (lf 3162371))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616866) (lf 14631469140) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023109831) (lf 1071983720075411622)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 14027448523) (lf 62129856929895)) (node (node (lf 2214830101) (lf 14227767303) (lf 2214830101) (lf 2214830101)) (lf 846779546229620890) (lf 119311441764505) (lf 141303956185273)) (node (node (lf 55528894275619) (lf 131951596797976) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744825) (lf 8265145767599913156766) (lf 3227913))) (node (node (node (lf 1286277) (lf 3342667) (lf 1286277) (lf 1286277)) (node (lf 3020251173) (lf 15034171488) (lf 3020251173) (lf 3020251173)) (lf 128107132035271) (lf 136905372803273)) (node (node (lf 47830433718291) (lf 1089553) (lf 47830433718291) (lf 47830433718291)) (lf 837768498751226002) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 4228112411) (lf 2031623) (lf 4228112411) (lf 4228112411)) (lf 12685107381) (lf 14967070931) (lf 1941693)) (node (node (lf 6641602578041397330052) (lf 139649252048936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15235326147) (lf 15101272225) (lf 3375385))) (node (node (node (lf 1695879) (lf 3375457) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 16644866148) (lf 15906349229) (lf 15906349229)) (lf 1486246156383649867) (lf 131407411765419)) (node (node (lf 1261025489527685140) (lf 14362001413) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163456660) (lf 14430134419) (lf 9372026984762365821102)) (node (node (lf 53330676293663) (lf 14227767313) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 15101239501) (lf 17249067233)) (node (node (lf 96218610196643) (lf 116560715481146) (lf 96218610196643) (lf 96218610196643)) (lf 117111478853827) (lf 195720318328900) (lf 3408169))))))
set_option maxRecDepth 524288 in
private def p2173218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8400f8187020a1f843f187af0f62219c441850d11f62c2c2c685ce97bb2f444854bb99772143a5cbc867172b231c4404b37970a219c43687af0f6a206c59b8b8990a21ffc0128023003e2e5c10b845711ce13845c448038e8a13cc29a8417004a007c401885508a623dc5ca8b7897b70f642214bc5978a2f425ecc1350681201e3db880697af1a7c3964801917e20025eacb51161d2f4e2ca876897a300940118602979f102c3094ba38d662e8a5e6c6c70c412f2e210862697932e1447d4bc78d8e188a5e2cba50ffd2f0e2dc8bc18dea1dc25dfc4370c6d2ef659e887e96b71dcc5ad877497770a940434bb990d22ede2ea8bb58f62220a5d9c6490e892ec65d68836905b20b41a74b798046007c3328b78975f0c3c3a44bad918e205259bc02300422cda5cbc025003e2e5c22b8bab89c2245a5d4c59d0a652cc6011802116621d225cac54517292e9e4288ba5918e223a5d1c6b500d51f9e44487e697432c4c43f4b9f8b4e1dd25cec65f0e892e6e40f8b99919620d25cac74503d22c645ca47eb91821faa5cbc6490cc22e4e5c9890e972b243c3328b9383e6239a5c8c66516852e3e0bb83a0971b0b5419d4b8b8046007c0f9821b121e0ae432489169713198448b4b8786be0cea5c2c025004214325c1c50d11f52e0640c821716ff1ecc4014b7d8b5e12242b74b7b8d7201aa5bcc21711cd2dde3278b75862e1d1a5b9c6e10ee52dc62a18b6f8f361d125b6c53d0e91117e2a187850b4e1794299853709fa13043a2845f08852dae40f8b5f8f722d7a5b4c30f0e8d2d9e29e8b6589e614d25b1caaf10252d862c6853296bf1ff410b4b5d8d7a18e240ec7b710392d6e2dd86e9010d2d661b3806a96af1ed44364b558f1e1d225a9c78d0e912d462868b4f91262d3645b886a96970b9c4368b499112206a5a3c851168b231c4334b4386261d2a5a0c603167f2b7c40c4b3d9196232259dc8bf11652ce62d885388ff322f43fc4b3796621d1a415c7b910552cd6011802105cd2cce21b8b2096630c3c17388ea965f190c3a24b2d8f6a215a595c6a70ec12ca62a68744964f109c28f84bd0c412c9643a88bf119d2c8e21b863a909722f44254b2189e614ec29a4b1f8dc21cc258ec365079d2c6e3cb8744963310dc32685450c761cd429a4b1783e60b9c3138b1590262c4e4658898962312ac0354b0f87f2180a586c7850aa61d22585c4f30a7a14ca584c6170c2a12b42074b01899e2c02583c6f7099e021a582c2530d152c0e100864f0c752c06154808695ff1e0c3b84af98be6006a574c2b903e60714570c623042a2b4e44c88cb0ff92af655e8a710ea229dc52f898d129a24242bd857d00d60d845748aeb15a62b843ba4ad395a6158c57ac24306792bae1cc8397010d2b8655e8a710ea22b8453b4ae995d20b744a6890905b6006c39c8abd14e2297c3a88a770b6a121c2b7833315c21dd2574cabd14e2297c2bd898d121215f403583610ea229dc574833904e62b843b04ae995d22af45388a5f0af62634484857d00d60d843a88a77129a0e641cb808715a62bac19f8567026a0dc44a6890915f2006c57a8a6f15fb17cc39d4af595fa2bd45364afd8bda1cea57ac75114ee2bec539868f15e92bee373877d0ee12bd63a88a7715c212c452f857b131a24242be806b0aee29043a88a770ee21af42678af507ea17fc44687b9103e2264182862101b6109429c8a5095f312c41b88a5f0af62634484857d00d615dc520875114ee0f4457087710d7a1bd42678a6f15eb1d8434686b914da29d44c5894b120e2bcc0f989d315ea1ee440f830501b614e45288af781d603a45764af590ca22342ff83f9145e19943a287470aaa0c4c28589b7017e27b2579c3030c462bc64128aef916e227a576c1f903f62a7e54f800695d7091c19a8ac10add2ba655e8a7114be15ec4c689090afa01ac1b0875114ee25342b08569067e0cec1218399010e132c570877095cf02d42854ae583721862571c3990b761de2570c77b14e92b7e3d9889295bb03941824adb87f2142256cc1f306052b5e290850b15972b2c4384abd957a092c52f898d12122b562bd857d00d52b4e2db85b5010d2b463d7881505c92b3e2f7873a959b1424565c7b910c92b1e30c86130cb6077a558c007038e2ac2560c5030a02006a55ec98d12122af45608737067e297c1b183610af601aa560cabd131a25344848a5f158e122c560833f15930b6c16e801a95830d8c5604ac78d122afe2be8aa4957b26344848abd02922b045528abe958b1a14345827f094601aa55ecabd1212253456282db0036297c4c68909025a2a9455b4ac59212253455a898d067205bc56286850d16128c563801b14be04b4244806b010e09f415281b6958f122c52f4ac582de26344a689090552021c2658abf14be04b45524ac38ef61dd2560c98d1212297c1b0848500d52afe4a689090d1217d42fb801b157b04d452f4abb8de61bc404347cf8f9e1f0e02b87a58f4a1f0a55cc6bf0c451e7e3cf8006956f17d42458688956b17d42fb801a9567001c558c0570f3e23043e04aaf9196207a556c77b0ee12aae3bd877295531ee42108aa791321882552c6af0d5a01aa551c4370a6110b62168aa1890e0faa54fc0730f46230c3e74a9d8f9e01ca54dc3df07b61a0a54cc4fd09fe006a54bc029014a051c09b807500d5) (ReplayFast.packedGroup 6 0x2632641c0890f5e20844d08c7b12f231f44b882d5062a25a4189896d0fc206e42a18545131a25f40c38041020a320605a8c7f86be0bf263ec7430e8206e404b8093038a25b418d823312d207a4183830301ca0dc41be8985134a30ec3ba4c7b934231ec18b830f12da07144b84c7b933206e404487af1136268463b896d038a25c43eb8c5e98f307cc3114c77812e024c117823903d21984327899d1572265263ac4e10e1931ce270871498e30dc41c383cb06b225d2044c089134131be0728c6d86e60c12635c1f30c4d30b616b82d900351a5634a83fb0bfd248e1fc850e8c4b016447082f705fe0b6406a40898c4a25b40e28971111e219c0dc8089124626646168c4898d319243c5874698cf0c140818c5d903e232c3ef4c2d98c6143405a82fa924726643a087430bfe237604c80970d1a1a3c61640898c4a25b40de81c310ce31744be854d0aaa26044b483fb07ea142c49188dd011202e405e8ab298bb31844c2862512da07144b881b907f226042a5854f131a25a40208c5d133a319c3a1830f12f203940c381030fbe1ee440f8307060a07cc1be8995163e2692633c99918cb318c6324c5d8c4a25b41fc89810a9e25a4020854b131a31844c285fd038a25c40dc899909c2318c62e8c6585ee0d7c62f4c5d861e31740c3897898c70b5462fc75512e93176187897901ca0ae4081871516772cec3f146258372266404b80930c4a26544d0864f046608e40f4831b18a226743478c5d07da318462f898498c3151429e897d07f2260262fc9690132024c28d80e5060e209c3da898910f2148c2b98577082e11cc2ac4c5d911e17fa62dc68f0bfd1e8e46187a298b3163462bc4e10b951f3e3e7807298ab03942914c5193322c7c6264625933218944ce868f0d7e3142629cba9089d314644781b90bfe2684620c3ed0c3a31044be83f9130214f42a58985131a313e21084e1188f1c344578aa791962a9a620c099012e024c03c8077124a15143328233188211ca1bdc37b01d60c12312c999188e1892626c7511349311e3a88c46989705fc1bd83b2988f1df44d246258c4a17f46234c4998922602623c867188e31262bb8988988f14244c04c43817e1432312c88f0bfe06e41f68c4312fa0fe44c08625134131161a283b08c4b026404b80930a7a153c330898512d21cc411984210d7a07a4312889f01ca1ecc41283069887187404c8097012601e403b89250cc608cc23989a10a8a31061068019088d30fe2b98988987b0d141714b1f8132025c3be8b1e98671a3c6194c3b8b6226223e0c7c100ad30e60e28b0e986f15544b48c35817e142a619c3f90bfd1e865a885fe8f3f1e843cf4c318b3a2622617c4210a3d30b6399899c98572d5c2854c29817e0b92613c47312f930961fc85ff18472d3c2844b7d89f62df21f3c73b07ce159460a4c21967e180242dc8c110b5307e1ed849f082530763c98c1b0b0e2d6260dc7610b122e8a60cc0ad01e92d661b48b58982f160c5bd87610b0a2d6260ac4a10919304e3b88775072a2c02371c43f0dc530462578c0f8b0a01aa606c4ab081d302e6058a2f0a8628aa605c5450aa22942604c4ab0825301e3728730980b00e401e85391289300e5fd8c018d722b525ffc5e70c2d2ff65fd86b515a92fee3b0836715a92fe6020810497eb13ec2b78539015615f409b4bf386ca0be25f3c4350c6d2d9629f8b6497c3053c5d14b4d90aa2d342864bab916e2152371c6e30c6d2e2e0f4830297130a241d94b7984f601aa46bc7b51129205648d880311c6235c011802116f22eac5c188eb05ce20543d787490ffe0c6418d88f31716239a5c1c3150e912de601280230042241c47582e710361ed43a2886d1705241e18a874691af246c3c788f3004a008c0108bf311ae23ac173881517c2206246bc91b0f1e23cc5f98be70e7e1cf43c689071006238c06d88dd11ae0094010801d16f2143447d80cf023a2e240274be7804a008c433886b17c31ebc3d987ff11262f8430189171216196c5f388e697e72fcc5fa4b838a9e2e0a5fac91b0f1e23cc40188e3004a00843a5854f0aaa154c2a488fb11ee241c47f850d10ca1ee443888c917ea247c1be87510b22244c28f8769082e108435e890f17ef17bc31b4bf58ef6246a5f9c91b0f1e23cc40188e30046008400f8315063623ac47382e7102a1ebc3ff878b17c6245a5d5c025003e153c2aa855311f623dc4838bab17092fc63dc88710a3d2f7632c8bdc9757219c43587af0f6621444498bab08ad2fbe36d8afe9717008c00f8b8a97572f845d54bed91962232592cb250a3d2fae45f887497d32b2c28f4bb5919621c25c9c4e110d22ed42e54b898cb62e4448588f717a22e945c44b79972219345c98b7897172e2c10b4be78046007c5f14be584f60bea5f1c2b904352f16589888c96f319645e28b7897c3194c5ee4bc5978a242a5efc4210c412f262f4873a9007200c48d47d785aa0d4c17b47ad80e61eb43eb480381ca200a5d4c8991196213a401c0db100623fa59bc1350add200e40189070a86240c598c4fb1751200e5ef80250042007c401853d0a8a23ec47b850d10ce1ebc3f08105030e2cdc479480397be008400f8be1020a061c4798b311032206c3d987b5100621b45e44be1804a00843f087e50f5e1ecc433880317052f7e3c788f317be1e344834bdf804a)) (q (ReplayFast.packedGroup 6 0x26825f4c1f90c452be64c08985131a02540498075124a0164470877b0f6a2fa400a82d701ae25c407c811912d22be42ac4be98ef61d1c39b8985124a2384657899117aa32ec3758995159625f4230855508d60fac4b48be9003532ee39b807700b61dcc345833104a932be4c286430cb2194c4ca897d133a328e2108c9989c2147c43887b910fe172a3dac737130226144c68077124a1d0c64c83190aaa241c18d897912fa25b46518caf040e32ec4c886170c2a1ac41f6868d133a142415c886d18e61ed445c4cbb95960fe44ca85090c762194659c41717e132be4be8737130a260403c892511c200640d78441161218ec4c88acb1329328e02d88e10352077a64cc981130a25a42ac8af912e20b54187897512f231966458acf18dd2fa616c897115f3323461b4acf90f214564448826822b328439d807500f2175c2df85630bb2163404b8095124a238428a8781159e2be42f585ed0bd2006c4cc8c650ab62fa408a810f0165319603a892500b223846328319061e03dc06c80b298cb1e0404b809517d32fa41e64af9932a1e044c089850bb2163404b809513222b2c4be8af913422f543a183cd079e1dbc1c8875f19312c7e00a80170bf12b3e3c0873b159e179c4cc8b1f0c561dcc5f4c39118bd2c7e4cc878100ba016c58f86bb0ec20d6462f45158e76261403a892512f226843bd8be9159e179c56b89910a2a02cc5ea8747021e03da5f4c981130a263403c892511c226545f485eb0bda111c00d8ca312fa1564210851f10e221dc3dc87b310ca227c28580b50166043c3a3865b18ca189a651c0990126155432c896908e6061c1f685091857219c3d788810b9d2fa64ca8981130a2644565897d0aaa2be44b487430cca197c0c3896d133a0ae42e78881110e1ebc3da8867107a142c1da834319452b2e21083f90a3e2b2c2844af98132024c57c83e507be11ca57cc099012601e4492805d11c2111c209847295af249447085f115f1175e2eb85d9934201e403a8ad70bb21dec2e24ad78e922b5c4c289810b1a02540498caf0bb232cc4b88cbb12d2046c18d80b512da1d144c0898517d226440e282e71856206a5f4c6590c8625f44ca842117d2142a65dccb3195a25c265cc4170132024c210897d0cb211c44c883ed196f07143014cb3862a0c4c187896912da25e4072852110e221dc3dc87b30ffa219444f8745196625f40208cb715b6264265bc6430ca626544ce81f3196b0ae410c4cb38132024c326899503e6142431383ed082e11c2657cad7194226142c6807900ea26342e2877b195e25c418a830f12d225e4658c0e5030e148443887b910fe173a657c74513020254049805911c20b84656896902360c6c05a80d7014e25b4285873b10da1ed440d82e705ca07141a189910c0e1d82656c0bf191a142a655c979194b061c2e74ad78b1a01e403a892515ae17144d0877b195603da56bc9a1130216342ec8ca512e2036c4c28cab12d202fc56b4cab81b6261404a809300ea249407c8015014602ac056812106360c644b68979194e32a641387b510f21482653c07700b60c1c18281f306e20df41b98995134a25d43b983410dd6095a652c095012601d44928ca5134203dc18a8120994b036c4c280b515ad328e05a80bf05f225c2650c55f1311327e3098990991b32344324c9b99220b9264cc07900ee016c64d8c98993b01e403b805b0ee61dc43b08c99065a326e12a81b3036a0f9c3414c9980f2017434386850ac20fa42464c978e920edc03b807506be0e6a64ac099012e1b6c350872e98c714241fc897d186e324c4b8483f933202245ea883f0c0222343dc889918fa23742fd8099012e024c02e88e10f062c7c39889950d7a188420b842112fa15342aa8473130225a420983dd017e0f7c4b88c630e7520fe347883f1339324e189830f12da25e4624c2b90e1d2f564cc8c4d011226645ea86010d1e267432f897d161e31225eac88d0f722f5432f864912fa32244ca4bd591261ecc4358bd5131a15442a5897d15b626025eac5c71892224c3d9886b0e861cf428a89990bf601e403b805d00b6016447085070a12162c1fc897d0c9a199461b86fd12e21dc463182fb0abe07840d5873a91bb02244cc8bd50a9a260446e865f133a1a3c64948dd98fa1dec5ea854d130202244cc88dd1927180444987b310d6142a648cbb51025323e20b847297ab25f40448bd5189132363dc8871191703942904c8988421e0c43888990a3e18842c686bd0ee120fe3c588dc8a2b022405a883f12d214544c089a10aaa25f45eac3f917a9321e3d788670a1532161898746990716444d24c8197be265241fc0fb107e266403b805b00b2238428a80d901aa005416c80a504ae0cfc62f4c7d989a266263dc48f0add31de3be8760907f03ec63b47b78f6e20fa63bc99900b223843aa897506be145406c4c6583e625b23d8c6d10c4108463d888910c0102264cc81b901121ebc44d89a1042231dc4b681c518ca25c2108cc7b12f2268404487af10a220dc41087e103721d0c63e897106260c544b68969190225d41b98305060603940f48211042607cc4c289950a861514630898d12fa114c0c38417075a041431d8343016a1cdc17e4c81934202243d7882118f625e463e8971062a25a4189896d0fc206e416a8c83130a0394640810101fe01040c3897d0aa2) (ReplayFast.packedGroup 6 0x1e402e83e1091e110c564872d12ea2674270885507ce1d7c3ac86a71a6a26441d18c610796113c4bc8bb710a521562a2892500f20f84221805d091e1bac33ac753134914564d08989130a13ec08a807700ea2384492807900ba14cc29885150ef61dd43b887490cea0e6c42a873b0666215c564485580ee268428a877b1312261408a877509f614cc3a4807500ba01e449287710cea0e6c29887450c5e1cdc1f284430cbe339437e867b0add1f8e45f87e28a2b269408a8989130a26842b9898d09f614c420b85330aee260404a809300ee01d402d805911c2249402e8b1712f20e841be85150eb21e2c42a8a971a821cea54bc0ad1832048406b82d505ae2a5c00d885787c215ba42ac99d134a036c27d807700b6238449280790e7e0c146a088550e020f9c3a8899890ab13ec20b898111c20174662843d12fa103c2708825116e21542278d4107f2327a28ac1151312261427d89a10aee26042998531082e2c5c4bc837d01b615cc4c687490e8a33243968cc50c8626744be899109c20fe422783050a2a215a664c41701b601d449289951aa203d418d896d03e60c1441288b7113e18a46648d169aa3265420b80db124a01e400b84430cbe26741828af117992c5e03a892500f201743c78b1d0e9225c418c831712d203d460c896d017e31ec39d85e90bde26444ca81c5162d19d618c83b701ea30643b08c7b0cea1cea6a7c7870e9135361d88b9b0609352e340856e9a9322fc4294cf38a7633ca6a3c82306093516465881e9053210441443e78e761a0c342848b03660f9a396c98909f6045403b805b11c2249403c805d087a1cb439d8ac91a7615bc24786a10db21a140d982548e5b18b4319872c9a8703d463dc017015631ea6a0c73711c224943a9875112ea266455a81350ade1a041a04d3f8e6e262403b805b11c224941b88d3d134a0e1c1be897512f20d6419d8339026a06d455a82569a7b0dc4676c11519da1dd269dc07500b202bc09b4d39868a2be269bc017087a03d429c4d358dd61dc2699cc190e7534c6055833a9a5f1384696c1870ba934ae55a873a9a5307141734d278efa1b843b84d258a3e1884691caef10ed3486221801700320f94649c2df0e752fb64ca899d0e8a1d244c88d210cca25b469188bf11661c3c64982b912e22fb44bc4d23913a32f2690c99d12fa19ac270831706361c344bc8969116a061c45b88850ba9176604c809700ee01e439685d90e65332604c80970d7a1cbc66486a1132a1b444cc4d1f87620ebc0c382b912d20c6c4b64d1d85721a3c6394d1b81b6046c4b44d198c8618e268bc6c7133934563898d13916e22d2688c4e1089d0f9e5648254865b016c02c80790ef61d843a48775076e325c1b7832d06560f9c3444d0f80ee01e43ac86a7165e1bf2686c07700f217a42f386fc99c7338c28f4d0b85b21cea684c6b10132025c3c586530e65341e2798530969321b45a482e499031dc435e8c810dc21bac4ce8999011233aa682c0e519160df45678304963b025c04a830f1639141600a80190a09340e07280bf0a160c14680caaf10c933fe1a1876099fb0c1457b83028fa31f440394cfb81ca10842914cf98d7a1cba67bcbbd0b9d32ee65d8304976f061c5db4cf58baa221e444888699e713cc5514cf1802e04d463d4cef88e225f2676c77b134133ae347860099d31d643414ce58ace04d4672873a99cf1ce42458ab7066e15ba672c07900ee24944708ad7156a1bf23d9c8770f66227c3134ce3976a21fa61dc89f0f662094181481f903e0c1208acc3b022a01e403a85770b0216fa670c8c919bb232c4574c3b9876337266fc0cf0241337608a807900ea15dc2c085c299b71afc3104bed8ef60edc3b081f30d1a33645f687b899a302d46684cd786e2335c3874c9d8ef61c54389868d0d7a1afc64e899899b3207c44c83030c460dc466bc6bd0ee5334e06482fc99a30fb428c4c31963e1cea3dcc1c50c011ebe5f6881e822b017402c81150f5e169c2d8858a8f5f04544c0858d134a30c44c687af133a31f466986a10132025c668872f0d7a335c4bc8c7111921ee444689a10cbe1984329876112fa25b44c8836507f232dc4b84c71812e0254638876899af025c04c86a10e5e1af46698cd70f7223246674cd790fe22344d0865f0cc2194c4be896d13220fe42e78603030e07144b4897119ab15245c14cd38d42026404b873319a31e2c4d04ccf86fa1da2396c099012e1cc43ac872c9993026404b878b0c921cc23d7c05d00b230c42c585630ac2045427d898d134a1c144c0858d00f201dc3a88999134233244be8c5711021ebc433850907da0fe44c886a70bd2184c34186430e0133264d2875312ea1d444cc8981198a26543638cc8999b0264049805d11c211c423b83ed197a196444c899108261ee454d888d19971a342ff4cc9998a26542a2809901263324238847707da32f4663ccc70a11332649288e1082e14bc2178ac90e762ad405980b50a161884663cb1310c9331604c8093198710dc326854508ed33062a2874a99570c541878cab12d132fe05f82e6997b199463c896c986330c408a4cbb919e208e45f8822995f233c650c8bf11392be60e282e3167e2c3a381c3f9184618122ecc6a10e05175e2f78682822b01e403a81150bae171208ac07500f2175c2df85610bb232842c6811515f2))) (q (q (ReplayFast.packedGroup 6 0x164470805d0c4a26943bd877507ce21b433a86211136227c46388b710ce21dc2858523016a02fc68d486d8826307c00b83df0a0215bc39d8333026d189604c80930b221b1c565897d1a4a105c33a847707da1994284896d10da235c65c432d9a46147a044c0fd0bb214544c48573131a016c4ca851b0132024c4928079011225f4210832d134a22442c88ce2865b03f42ec805b022a01dc03c8aad0dfa3434687832c81fb17644ce8515131215dc4c08573131a016c4ca811501fa1dec3ba83e706e218944bc8b1d12e2340c4b48555063225f43a384e1084221a44c8865b12da223e0f98875987618a2434c3f9089e20fe5a385088c4b03f43bd8989022a1dd41b8805b132a17644ce83e70ae626342bb8981107e21a444d8899113a231c46588bf111e219c457883510ea264428483f912fa155461b896912e21ed41a187610d1a318c30081b90c4921a62ec899d131215cc4c680fd0ef604543ba837100b626541f38515107e2374433886910d6231c45f88b7106e22c443a8893132232044be855512d21ed41a187610d1a18042ff870f03720ae4620896c91bb17644ce898901fa1dec08a805b132a0f9c28a85771302026404986210a12105c21083ed12fa32f42394875916620e43bd86a70ec20d0c68f87470cb2196c4be896d09c20ae464e47b5830e0ec207ec1150a2a016c4c48573131a15dc4c085d9107e267403b88e100f201744d287010b2223743ac878f0e7a25e456088cf11921ed445f88cb07da2a6c207886910ea21fc28785550a42173c07e89689583016c4ca85d9133a1b1c4c48573131a14544c2c591199d237602d89950bb226744d286c7131215cc4c685150b2215dc4c088dd12f22c746388ac112e1237628a89890aee26042b9898d0bb223744b889851583233c46488bf119621a443f8c37112225f24c2c51500b626544c48573131a17644d28591133a25d63638cce91bb145402d8995131215dc4c089a50bb215cc4c68591133a1b1c66780950126233c46488bf119621a443a887f0a1614842e78cab016a03f406d811912d120fe03b807913321bf45568c4c903f03f428545d98a2a34243c589910bb2325441f881e8bb326242bb89811a1226443c585150ae6263402d8995134a17642c8865f159625f240fc999131215dc4c08d091322145402d8995103e197c4be83f9159a322242bc7830e89214e15c87148ceb02640498417084233ba1f3c6bd0d8e1dc44d240898cb211e423b8401088d016e044811511ba02244c485ef00b61ce44708925158215942b383e70cea25d23dac0990126233c46488bf119621d443f851f18ae105c61343e784a61a243af833e80b726242bb805b187e26344c280890bde145428d81150e760f9c245856f1a76339c199875919da1d143a38c830f690f9e4c889810bde146c470892500f2017420983e712e2214c4be844107f218dc28486d90dd6219c5ca889090a70264049847908e6155461b841712d2219407288cb10e2148a1f3c8e1124a30b202dc089130a2b5c61f898d0bde262428a807700b6238449285770d4e2604309861507da142443288671196231c438888107ce1bac4d288910b2225f428f8401082e1d4c31d8975034a2b2442b43e78bde18e442983e695af026404b86d917ad2a5e45f8868930b19344be8643132219240448515131204542b98577131a26041fc850910ce231c440889111bb1dec69a4891933a26942c88c56811326244cc80890c8619243268991133a25f43478577184a2602044c089103e2662429c1a51581207e40f87448113266402e8079022a2624044873515ae33c462f472d917e2242044c5150e5a31444cc8089103f1dec6264089822a14544c4857713021cb404489910e8e23844928853062a207c30b82ef03aa215e560873a903f25a428a80e50a3626242b985770ab2260403b807907da1164284863710ca1bfc4658d3d103d214e08a8515131215cc4c6857713021cb404489910e8e267428d807700f225c442987610d1a215c4b48559017e30dc43688891036237430b84590c6e1bfc3ba83711a0523760dc82e690af016c470892500f2155418c831b12fa25e44b682b918e622cc45f88690a120fb430b81df00320694220863a90a726242bb898106861d7c381c6130c2a0fb40dc850910da222440d82e2811326744cc805b00ba17ec04488dd0d1e1aec3b0885312e202fc4b485550e0625f2429c07700ea0d7c58e839b0eea31f2396c64317aa264228ac989022a01d4492898509f6268428a85490e5a14e46998985022a26844c4872d0a2a214c08a8989130a13ec4d0872d0a721cdc06d85150a8a25f42a489690aee26044708925156a17a42fb80ab014626446308d3f18462c3c0dc885712e202fc1828d010a1d215e4c281151342262427d872d0a72036c28a854912d215cc4c682fd05f60d0c3ae8365062625e44b6818707622e6c653485389f614e42a48075124a01e402e8d428e5b26144d085150a8a25f44c48573131a249403c841710a60f94221872d0bde179c4ce899913221384630868f089e21565d385fe90a726244c284fb022a01dc470892500f21cec429856f1a760ccc19b8ac919da10f463e868b156e1a843804853822a26244c284fb13421cec20b85150a8a25f42a489690ae6263404b809500ee01d402d88e1124a) (ReplayFast.packedGroup 6 0x1f2245ac8b5116e2212618c8fd13020c5c3c78c30986f03941838acf0a4930c61ac8761078e0f2413c84af029e01aa408c5490e911e9651f898111fa2ff23d1c7a3000d0aee15d80570f4a2042616c0b505c9309e3468c2386b21d82607c6650e8d1d3633285550e993016052814701ad2fb60d381e497af06bc0d6833897ab01242aa811e977703944d84bb78f1e292a5d3c5550e952e76375877897331d445234b9584a60ce25b3c42f0a692d7e16a833896b70b746984b47885e14c258ec5b10ef12c5e27d873a828b05940a28194961319843a34af38cb61d1a575c70d1133337444c4ac98cca3302560c6650e952aee2c8852082930d0419c814915892a6603983e70f7526860588c3093231af41b88941130223f44c88a4d0ed228fc55f8941130223f456a85730496290455b8591159228f419f84fb026a34aa4c8c399157525f603380650d750e7e0b9817716150e761cf8081073921c60c38c8b07622e6443849258b12161c035489f8b06303a112c227044a11e2449c06700d20dba33ac2fb05ee054406a45159612117e0168616877312a4275420b91262524105436986e60c0a12cc6611909082e56085150f062d6c5608783076e145410586e905361dc42d389910cc2224c4928a630f0614541db8ac11126082c374829b0ee2169c4c8825913a207cc105829b0dd21e0c28a87710b4e2b041db899107721cbc346858d01020dc444983690606336441288cb116e223443f889f0c4e117c3af897d11fa19d24bec53d134119d63468ba302aa105c1db8c1b02a6279c5148a41089618140dc82ff05fa1d0c18a8739183214d2225c44b0b95117e4b685fe84b3194c530420b8a2a2b04575837106d224943c183b7010e16ec1ca816902e61dc422f86bd077219d427e84430a6e15244be8af30416194c53c8acd13a9082e492878306d22bcc10587390e6a2b0428a80870b762fbc1db8747063a2c5c35886b5121a29e451889b913aa096454c81f3008206dc66c81b916bd2bce39a86610e8e0c4c47689ef15321ac40e7861492fb1e0c449836912fa19843a3831313d525f65608515010e16ec49281730f060edc33a84fd088614dc2a487710d7a2c2c0b4845f072a2bac1b8897d148a2734566c1f315e525f628a8783076e24944498ac1010e16ec3b88bef04161ce439a83b9159a1c5c63b81550b16018c0348a9904b225f40db4acd8f061d1c18e8acd162f31dc399836b05952b363af86b30b16054c17e897d8372016c1fc8a3512f31d544fe46758f0616ec3b886bd02e62c2c28a8ac115d60dc44498925076e19d429985390a92105c22183e50e7625e463b82ed0e8e1984531888f13a125e635e868d0d621c5c3a3831312f227444478a45146626ec1fc80410bfe2e9c229497994f2223c4ea4893958214543c1851b0b6213ec3ba877117de3014374808702de05cc2b785390af625e21b4c92515821e0c1db85150a360b841b485b109f61dd43b88c0515d61ba404381730ce90da61708783076e224c4be80110026236c4a886530d621d1c3a28c770a7a150c0aa8c0d06d20d842c58995094e077c111873292fb2b0428a878316b6224c5608783076e1454575836918ee1ac45304925958214543c186e11a4e2ecc32487730b7614ac31e88d780762eea449cac10f060edc28a88930a7a1d144d089250cc20d0c56b897d11ad224e5608783076e1454449868d18ee2b341b4489395821e0c28a8893159b2b3456bc6e9072e1dca566c94911ad224e3c183b7124a15244494ac18b722bea449ca3f112625b61fc8a2c912717fc44988b710d6143c05f89b4924b1e0c1db836918ee1ac434685150e8a198438b87710ee616c42dc85bb13320e4c492896c934313cc60d899d805200b428c4925924a280c1a28a1892db281c50e834512d90ede2a28b9c86d30da437486e70db614543c1851b076e16c427d857b0eea3014043816f02e615bc29c897987c2123a1dbc75f02aa25e43c1851506d21b9c37486e106860edc034806104f62674009897d12a2194c4ca87450a2630324cec0870b761dd40b4817308be2c2c2c5497d807200f449e897d12590ede0aa897906d21ba437382e10a2a0dbc1db85bb1333252404349958ca6186a1dbc7830a2a1b9c37483430eea0edc1ca87490e8e021c29e8653127a24b44a08af912a125e63c1851506d21b9c17086610e8e1d1418b85450a860ee43af873302aa09dc1b743698a2a1e0c3b887730b4e16e42dd836912f21d142a2839b0536264639587310d6613aa4bcc7830a2a1dcc3b885b90b760da42d385b10ca6197c33083b912f125f657c8b67128125e61a1839b05361cbc346896d94c2249643389d091bb2be451943b9894e13aa1b4c39306ce0da41dc808711b62e8c03584a70e5d145628d851491af021c57588918b761dd2436c75514ad219e0e281150f711f364b080868ceb348429c4625802e006464945d994ca1d5450143e791821f3208acb3f05c503f6210807681130f6c247407994d2153451640778c422f142ff407583820d2c171405d80b2268202dc509169e180a02cc5d9133a016c4ca8089132203f428a89890aee26042b9898d022a01dc03c805912e201744d287010b221b1c5658d2512fa105c3a88ccd133101764ce89950ef61dd41f38c970ec21a345f640599322260404a809300ea)) (q (ReplayFast.packedGroup 6 0x35560aa858a9aa710846924d518ca618526a1c2b9075d35061c383049a7f133c2204d3d8bce190c31b4d3b8d62184a69bc6930f8534ce2f386129a1b153c6864d3189c21152695c64d0e893486048808d0ba5347e2c485871a372a945ac8760933326244cc4d17868a343e15c892c800f0ff400388489a1b0c643a44d0992da1422680c75314d51f763ee87d099e3128425583ea99df1eac3f84ced87f61422672cce314d525261a2894899c71d4c5014cdd94d6297c2c88a4e99b3091434344c38986133423b4ccd993a0f9429a414984a60522664c4df09b21f3a662c52101ca26f2660c171027132f60b5819499730a8c15381b69957081431f46a384a61a8c3424ca78d461a0a64fc08509921a2c49c8254993b00f401c8534992f17fc419445f8056117a641c4e10082115263dc9df18d62a222dec5bd09a2170c04081750e0218bc29a4c61810217122e0c5f705ae1cea2dec5c1010616f261fc07f00f61712618c71b0e421a0a613c4f70bea1cea611c521159e0c1a60fc17501f1305e2f8863698270b5c39d81ab05ed024e17c82ff05ae0782027c093009d2f6e004800b05bd2c1607289b492cb17d42fb801a92c3054c28c4955802a0b644aa495d805600a417f4959807a00ec31f4931834e24c24aac0c912a30bec17c827b03c12536326874a92930714171494586e60eba4a0c48b07d524f632c874a92731a0c139868a926b061c1da493184de077a496c37303e624a618188db97360eba463c1f30432322c02248c58f2a305a461c4fd1825006e48c801a917f240445f48bd91fa22f245bc8f5116d22b648488ac91132474444487d924221f243cc91510f1217647c885c908b23b4422484391ca210a420c911108120ce4868832901f23a4407480b91e2202a404c9051011021e4708086806f009c01b48c180562f6a04bc297012d013e013804e8097009c025404d804e0132022c08b0089010e0458042808f022c0234045805e0112021c02f0085011e0178046810f236c04340138026021a008c011010d003e00780868037257400d48bf928a006a45ec941003522de49c801a915b253400d488992c2006a43ec965003521e64ac801a90bb24f400d48459262006a421c929003521064aa801a9067254400d480f925a006a405c935003520264a4801a80fb01f400d407b80f6006a01ec03d003500ee01d801a806f00dc00d407f80fe006a01cc0390035015e4198056800f20cc003407390fa01ca3d4c87d0f511f1e45687c68f5722b43d547a7917a1e9a3fac8bd0fe91f7645e87dc8f7f22f43df47f3918621723f4c8c310151f6e460880887af22fc1eb40a1918e02820d1c84103451f2e42087ca8fb321043f447d391121f4a3eac88910f10a5645b82948eaf23143ab43d790860f5a3e9c84507ad0a56407829483471fcc0d140a18fb202823e5c7db014101ce3ea80728f8f1f4c03940578f96015a3e2c7c500ad1eae3e38056800f1eac00347a98f52001a3d3c7a7000d2bde2fb8b0495db00c457b46a580662bb204ac0950d49268605789a09833140c63d4c13802634da606c50319e12ff601e8c128f271e4c5fe4c098bd23182602c6bf17bd1d3618d874c96eb196c5ba4bd586362f525c3c2d5170d2c1e01e8b0681db00c40764189811a06220c5c08d0315072601181c883fb00cc0fe442b806a10aa214c03508510ff601283fc960717cc5814045803e0112021c01f0085138e04884e2808f007c0234bed8cb233025edc26f17d91e963c78c2287730c3c3eb4097812e1e9204cc09907712ede01e8bda960300b46064abf805a302255ac0391831111e01e8446888300f42204445807a1112221c03d0885013e01b804e89e3026427844eb813213aa277c09909dd13b604c84ec81a700a406940d58052035206bc02901ad0b3604b82cc8597025c16542d1812e0b42169c09705a5064e04a8192833302540cc404b806e012a026c0370099065604a8194932300f458040f5807203d207bc03901ed081e01d820681f300e407c440f805a103a06cc02901b10b3e04b82ce83cf00ac0f34197812a065a104c03b0411083601d820c882700b42094411805a104220ac02d0829079601581e483c300ac0f041e38056078a0efc02b03bd051604a8144930300a46024089893e0222465c02d183d232632d874a915f07340eb82568f4b09b4167441b883630c41c88a4d128226041c6838f010e260447e8751148e28fc2f786ed09122afc341441b88362edc3d2489d89a2130c39845df8e561314399441b948a29245258bb7062e106c6078a2888372edc18b8c31130223f420d8a4106b2308c3a4889f0bbe09e41e7441b984e0e4452686c7128226041c6838f010e12c41b8897f11f624fc47e84e1187e22fc44e8bc7179a108420d8a3d0e1a22bc46588c90ed21d444c88597148e2ad404d8aec93230e44526894113020e341c780870ea2291c51f835909122df44c88c82987f22cc61f4c95891217bc3768682991317bc31f4c83866a1a2a640c4fb0a6131f60f48c71882e18ea40bc8bf102d318e0ec8614914b231c4524c618d521a0c24f861297c305c419d46a597c21d82351c6a30d4a01aa62fcaa50ec131461258338989b13842ea43e787ce01ca620c27304ad30fe613870c987712ac30c429385260a441814c319862292a3e4c05710fa) (q (ReplayFast.packedGroup 6 0x244868d8f0c8631566a9884085db394402f800d001600245ed82ed1c9231544214e51801600241b2835905bd393e39c853d133931565ed88f1001a002c004895d06ca23d41b98c550b1a32a472688be9953039465483049c9b003400580091a9b16c44044c5597b625741b288f511e20dcc1a1877b0e8e1d2439c800d001600245568775055231541cd8909010605cc6a688bf0a8a14e431784429a9b061c0728d4c98ab150c2a8890111f2039418288270faa315421089110dd61d5448a4e4b82d21dd2724c77b0e9200a40138009161a392c2a48c1f02320db60b5819680b30c54724836d06ca0d7c2bd80590ae601ac0048027005223c43a485490ea624847258c1f0b6e065c08c4e4b955a1dd4154839b02e605a408c4e4992ba016456a46ab838e1802354c6ab0d5201aa723c0cf05f11ece3d9852297532ea422a4e4583e60394210804118aa21dc43d8b7f0fb220a410c810307560c22721c425084e2a7a720c36b06da01aa588c76106d60db45884b798ec218540aa8b789c7f2d142844e3d817e38ee5a4850c9c730f642234e37860a2b4656888209c6b289c1b98a109c670cec138834085172c4c31141a18516068411e4e31971a0cfc1508c409c5f076c30a4e2d989238ae5d288b09c532af4502498d931a004400788ac956306fc55846d98bde1b62713c8990e1d389618687d69c4716e437a87789c4305b407a4e1f8be217cc43c4e1d860a0a3c1834e1b8cba012423a4dc18022004c01c4dbf8a6a13345db4b41899e2eda4c4cb4105cd097e2b9898904bd2416048808b1b81097e482889e833f067c12f823e8043008400f8815166a36fc47147eb8fb221ea04fc7eb013d386628c857f1c2f116c1ec84109c2b15cc4824e138d060f84263844099d707146754e098b0a3822708c5a90b4a35ca707c02f0066253c6f5c1c5042d2dee0488dea8d6f1adc5bd4e0d9b3607144c74e0b87ee113a704cc5f06ce227a703c0350062148a431c05710c535ae1fd86991ad537262f38dc89547252453045418a822a8a40fcbeb152e207c2904945928a36e2702c1870765375634d870e83db07b43114da18bde1a9c3228dd50d0926961ed849f082125163a989df134a37fc3c7878b144e2a4c1a282b91c0a277c3c78a270f162a4c15c8345128a277c3c78a27068a0b8c0dc8755151e1a9c2f48da10c2938165408e03928a2522700c7bf0f8925165d68837128937a66f4844e9bff1d4c54a4dfd8b96056c2ea4c3b8bd230ec6fe449b89be126c3864d99837236626fec5e90c32185438d86551536103a6fdc755151d37e620c851e9bef06142e74df58ea637ce2bb8a6a9be3205c1724def8aaa24f26f6c6150c3219642074deb811e1c4a664c091199137a65da884e9bcf15243a5442b808210aa4a6c555129937962708712885735bc22a83ef0855378e2a28aa29bc30ddc6efc3451a85377626084ee9bb70d0c1724dd98c32375e49886889bab24c430a4dd38182142a677c6410bce1ac430a41898b9e172c0ac818909be33ba6e8c3450f69137626e86910e19373e2fb873a9b9b010422947f182e202ca3e3c1890f8e1fc26e5c147014a034a698c035005e34c449d4dc98c8a2efa6e3c41708a925c6353861882bb25c4007801300222112092c4f30a31027e0ae809f02493716008880e9b87004444448038042007c40181009b83115c4bd4dbf90361f9c08041bb83762aca6dec0bb05d136ee05d850a934b26946dcc75313f136de4fa86c713e136d64f986c113e936ce05e8104980330043b04db18ea629da6d7ca730d8229c26d6c81b16ae2b6a6d5c5e90c290fce1f387d10f4e0fcc3e04da7835a09525b0c0db16c13696074879e9aeb1ffc10a49a59aea34043a9875513be2a3c4d289c3017e369440d8b571869369617282e7068607145958a80934b1d4c3aa8a8f13be2a5449089a51a36289c1a280fb1346258c48f83251b4a11242aa8d2b1512369c54081c51292206440d8adf16fe2d5c3018ad507f60fd412e850b018202ec3e087c50f3e36a63df81ed008a085a6d3cb2b0d4e17a432c861504f62b526d2c921134a346c2838a3b15f22a0459586a70bd2224c56a827104f62adc20786189b470d146c04da18ca6190c5498d0f151136262aa8d889b3f2d242854d9d8a8e10dc29a4d9b8116023c10d428985120a4410a47dd87ce1f041fd850e87e70fcc28440ed860a0a4c3ee80ec9b330fb430c4d979102315a6cac3f90c09364e2a28d2a9b231b1c50f4d8f921a1a9c35889150d8224626c6ca7d0d8229ea6c5c0bf1245362632c87449b0f24044728811863220426c2c5551a55360e2a284789b0302fc3da8d7f97620b926bec5f704921a126bdc3451af305fc1d84d7781820b926bacd010ea615dc5264d738026003c01d4d718bd21aac30c4d6f8082115a6b6c69909be1c326b5c1c50c09346e2bd857d1a351b6636c86368fcb2eac3f24b6396c6252259fcb3f05cd2d2e05f8b4b186922ae14283e68d3b1a7402b88aa9ad314f43a24d679326254c3e74cd1838a33426b2c187020533465d28bad0c06334417344db89b6172a6b1c6170c2609f40ef4935857224d26afcd5f1249358654584e11469357e35c85e90ec209ec13886190d0a1a2420284cb182935765cb85089ab7221c2e54d5987da06e45ff4d578bd21a9c3b086130956) (ReplayFast.packedGroup 6 0x23942a48b510e7e377407688f896a3017c01480270242047459fc0f1032d03b602c8e4f11fa0024005800d05161e34484878b00361384224898911ca15243bd89210f1e23d428d873711be236422f874b121a0c6c40782b906fa2cfc05d8c39111a225c5d28aaf0f6e22c418283b30e26056436680ec967f071459f8e6893130a2c02c8e4f11fa1cdc4c48b510a8a1cf447c845f07f224325a8c00900160034145878d0f162d4442e8ddd00b2393c47e80bf0012002c006828b0f1e23d43c5801b0cb21994326890d101e21040e282b905ce20645bf8e6c96a32624004800b001a0a2c3c6890900b2393c47e878f11ea061c05f877b12421e2c00d873700c600ac1fc84e1121a2d446f688b90d1a363c3864c97838a36b41734b6180c2009c015823504720a64167498980b2393c47e800900160034145878d121202fc3c788f5030e1e2c00d8989190e23e25a8c7390fce221c07f8b610ba52626006800b001215146ee86590cca243440781c513110a2e02c828b0e8a150c484800d0012002c2a488430e8e393c47e873708be24342a280bf11f20fe45a88e6911d20c5c47a8187192e321c00d4c9785161d1c02c8e4f11fa1cdc22f890d0e8a151400680090016152442180bf11f20fe45a88e6911d20c5c47a85431212082c490837d1b020d0c3b0868d192d321e2708bb88517003400580090516243432d880f0ca6006c64388f500b2190c42087370056018c7278ded0d4e245435f868d1c4f0ae40f98e270c45321e02c851b001a002c004828b121a196c40786530036190c42087370056018c7278ded0d4e245435f88fd1b0e02fc0f98623190e226a145ce7111f2016472788fd0a360a2c6c380bf07f22d442ff868d1ca21d82145ce7111f2016472788fd07f20024005800d1c7624641058e5b0c92198449083431082203c3b081c50d42180c48a888d0da207cc1454e3b9ce223e402c8e4f11fa0fe4004800b001a39d473c8843017e2d442ff868d0ec20d0c71d4e798a9239de18d87489ceb23d473888f900b2393c47e80090016003440781c5057230e444b8ba5103a22c417183430ec21a3463986bb121139c6004800b001a1964332864d0cbe243440788410036071473888970f721a343b0834305c6394440c81f311ea2dfc739c2b9042939c602c8e4f11fa146c403881d05ce02fc6c388f51cdf0ae4736c1f3042939ae54b850a9cd330e447c4e5b8ca6396c4864e67884231aa732c7531241326e05f8c9b191539760e282b9042220e41d740599c2a016235dc57310110166480873900be00b40148027001a002c00489091cba016435d87490a321e3c3ae88fd11ea25744228c2b11ca048408e8167032d1aee02c89010d76248448480090016003472e87371cc623f4734801b1cce244473588f918ae220c54b8e6d1cca365c4864e6d8e6e117c56d890c9cd73974006800b0012253432688430e8e1e3c3ae88f512ba30ac4224e67921200340058009003623f472e8ca310ba15544218e671ca939a647e8e5d0e6e1e2c3a38e650cbe24346cb88f880b3240435d89210012002c0068e571212397439b802d001a002c004802b11fa01643c587590e821cfc00d8619121a377447c83f91aba315a6eec02d004e018c23a8ddd08f130ae0c38c2b1869016648488fd00c6017c2c58e5d001a002c00480591086399c16f830f1a0a23d2733c00d0016002416a8cad1089365e006800b00122b2c1fc89110a1219245a28d97003539960068063005617ec6f686591ca623e202cc8fd0e6e0184006800b00c60024015831900b20c6c47a8845101e1d4443c8e650e8a399c48686a71bd9399e006800b0012071402d83f910ba197c326801b10821b1c5744e65801a002c004831b101e1cdc3a1855508be23e44868e6187f22f6e0e2805a8d77240448480090016003472e873700be00a401380630ef61aec5ed82d5108a307c7308e6311fa162c65685b50b6e23940438319072e0db43b9811b0dee1d0c2aa884108be23e4565890c9cc70024005800d1cad39864808bdb0012002c00686bb183e1dec4848e5d1cae002c004800d05aa211402f8029004e018c47e858b195a16d42db856311ca021c08c8397032e1dcc1ac82a30679395e2bb880897b70024005800d12021aec5ed8ca98b6e20225edc9010d761dec654877309a2242472e85bf11e21dec030800d001600245ed82ed00b2395c4218c6511e932a648080090016003435d877b12123974030837102ee39842df8bdb00b232a44214e61801a002c0048e5f8b6a2022447c64d08811aee3bd873700c200b4031802b155a223c72f86eb0dc20bb43b086bb0c86185a72fc88f001a002c0048e5f1011223e3bd8775155a0aa41b886bd0e6e0184016800d0016018c004802b07320cac04387610dea1b9c37888410d76185c32c865b11f2203c210888e9cbb1ce4006800b001216342c8892110121dec55687751cba0aa472f83990666021c265856e9cbf1dec3ba8e61155a0aa472f873907360bb4041816f0ec21bf433b856e9cc30e445ed82ed1cad397e3c18e5e9cbb1ce400680630b1a164449087710eea1bac37a86f71cb9397e39c800d00c62bfc5f787750dd21b9c72ec48f010e05bc2b74e5b801a002c00486610cbe203c57c88f89cb30fec1fa8ab29caf0c3c4ae4e558ea623c2729c00d0016))))) (q (q (q (ReplayFast.packedGroup 6 0x2394006800b00123a2c14548e1801a002c004877b111114fe0c688f500b200340058009076231141a18bf88517063406e88e51c2a23840788009001a002c02f80270052046c1b6828a824b14fc09248e181ba2394006800b001223844ce88bc91c3063447a88e112420df470a805f032e037447280590052009c006800b00121d44404887909f632a42a4873b17922d4408d85ef121a0c6c06d8841101e0c140e28821159a2e943638b0f123221743c583b691c3003400580091a9a0374472899d1c2a017c4708063123a15243bd8aad0eea2644640858a9d1b3804021499d8a7e2672745c5491111393e37a8e4e8ff31fe40fe4e8785520e826c7c251072e0d020ddc8df11b200740e081ba9aef0d346bb45998b32107428f4c4586e63112643c57302712fe619d880a97a700a40138009023a04845b0c16701f121fe327874a81bb0024005800d1112385448480fb031a23d4470805f001a002c03180091b1e22fc6cb88fd1d160374490877b1b46202c2c584fb0b621dc43ba8399132203d429c40dd801200340058d8f117e2f4c2a288f91d1638544848d9711fa02fc0c688f5030e3a1c6c080e101ba0d0c1a5834d16c21d8443f89190d4230e243fc4e110fe17525b0c8f5001a002c004878b0e7a1d0400d8b61101e0ae45fc83b30fce20f25e9c18d11ea38544848009001a002c6c788bf1b2e23f47458c871b020d341a5877b12421e2c00d80bf030e3a1c06d80e101ba21fc2e7858d05170a2c299487f831a23d446f88d9003a220c43f888b152e205c4118b3d0f6e0b9c1818bd30766067415883f2990f0024006800b1b1e22fc70a89091b2e23f405f818d11ea061c07d82e10c0e1d243a2890d063a1984332801b11f20fe46434e8b831a23d402c805f001a002c004837106e60df440589210ef61dcc3ba85b10b7216ec660808705460d02743ce1512120024006800b1b1e22fc6cb88fd017e063447a818700b2017c03180ff0fc21f7c5d68aaf05ca0c141a1834506e20df4405892106761dec3ba85630b15365e29e899c9b1f3854484800d0016002467c80e5031a23d40c380bf01fe361e3f08b49968a30d2478c66106391aee05f8b491869181e3a487450cb60c72145c4fb10110636006800b00121aec14580090016003448e878f0f4a00ac1dc884511e2248401680291212361c0c688430c0e14642798e8b1201181e484868d00b2017c006800b00c6002447e858b017e3a1c45f84fb0e921d1439d83170c0e203c48681c518420b9a6c3c9090f1e1e94346800b0012003401583b9108a016402f80631b2e22fc6c3853d0a8a23f42c588f9017e13ec39d8e8d0e8e0c5c4078c97121a363c2f386b11082006c0f9862309c22baa64bc0bf192d3a363468607121a0fe43d04d9786b21e3c0058009001a00ac1dc88451d16239418c854f0aaa23f46cb88f89d17003400580091d0e33e2744c10118ba0c1a61bc421186d3a1e2c88cac9d071e6432f874e9ca7081c31f482f8f5620ba20cc419153d2676279899c9b2f1d843a385911b2e394a0c6c029004e002418c8811024204740c680f89cbf24345978910851723c414543d587aa11f2478ce8311e2002c004800d0f021dcc1c983951cbe021a742c63d12213a0e47887810ee13a0661788409cff109c3104e7d81d6148248acaaf060d23c648a88f09af71e043ba4915922a32a6006800b001222223c4c3950f1216b43ba4915872a003400580090f0e32a2478c91505461bcc478491580c2002c04386f104ae23c648a805911e20e441ac833891e31d54478437586ea35ea73dc78117f92f4e3668bd29ceb0ecc0a083ae9ce31dfc3b84497892e1422736ce6d076204fc2854e6d8286142a734c5470a65399619782549ca30ac4149870e9c9f1bdc0434e4d96622022725c7c302c62a7271dc2510d0937760f48dad86fa0c0a654cca90ee933e672b88bc98731d4448a498999fe0b8a02cc00d0016002402c888892bb16ac57d46e386da392c0cb445f8dd21b9c04342ed8a8603b63cd8bae80b303b4476805912ba0b54176828b9caa248202cc0ed11da0b5447880591c9e23f439b800d0016002418a8313061e210c40788f506e60a2c2a285430e8623e4484845f121a0fe4371801b057213847028d6f165a20f2371c0590516151447c8e4f11fa1cdc3a1845f121a0fe4006800b001203b44768313101e0c5442180410a861d0416a88f1061e23d41b9806100c630e448886e309d62624398863905320b2a4c4c6e11cc91b9631d86e5040d0a2e07688ed05aa23c418788f506e6003400580090626203c18a884300b2393c47e828b0e7e262448c83b70ca6192447c890d108201041fc8c3983e60c0c4108825174a2dfc5d58aef0bfe086422b86230d1a0ab426a8cf893130034004800b01da23b418a884300b2393c47e8e1512120c3c47a818705161cfc16a88f106e60c4c40782b913120ecc4888839165e19346a4890d11f213841fc8d6e931303b4476830f11ea003400580090626203c145873f05aa23c41b9805903e60c0c4128aef178e188c49086bd1c9a1dc2145c7450f1a016472788fd0e6e117c486874501da23b416a88f1061e23d41b9800d00160024189880f062a210c3c58909001a002c004801b1bba0ae447c8e0509c201041fc88391a92115a076c05905161e2c3c7878d1312) (ReplayFast.packedGroup 6 0xc4c40781f3062a210c072830910460372016c00d0012002c02f88ed00b200a401582fb062a210c00e87430e8200b45ff86e1121a082c48080e5010e05ec484854b0aa223f447c83f903760c240f4863d088216ac3b841bb9c7e20820bdc01d00b200a4015805f11da0bec1058901001a00240058315108603943a080871a8e037641c82fd068606343da88f4810f0dc45b9401d801a002c004801d031a23d41b9880b00be23b4013c059005200ac63f401d80be23b40c688f500b200a4006800b001200ac0138821104a208c5a28aef1072247417d82fd06260c541a1880f10860ec41d782af05720acc0bd81870302246448480870f2e2ecc42081bb121a189c00e80dd1179007646f88d9003a189c31184bb153a33b43e141bb8ca61d1206ec00d0012002c5d988411b2e240421087450cbe2172013c00d001600244448027060607a418280db00be23b40c688f500b200a4006800b001200ac17d8313062a203c42181f301ca244445f8b1911f2393441e8887001a002c0048909030e0374626801a81bb1e2c5d94027860a036c02f88ed031a23d402c8029004e0034005800900560bf41a183b102f2046c42181871c2a2422043c05f11da063447a805900520034005800900560bec17e83130686203c1d781f30572244448c80638f2e2eca02fc1bb01ba23940138029051624040c688f5010e24841be805f060a036c08d81791c2a24242c88b51107a221c2e7405f8376018c14589011c2a242404389210b22063447a837d01ba239402f8029004e209c41187d51072148406d83ef023506ee14589011c2a242404389210b22063447a837d01ba239446f88d90052009c00e81bb123a153c2aa88fd11f20a4c410882710462d145d687d5110e20e44678e6d0a42166426d8bd30ed2036c07587c302322a740bc8b888527385406e88e5031a23d40dd80871242018c1be805f0052009c18280db023205e40cb8165052623543db853e8527063470a805f037600a406e88e5004e0a2c48088f5010e24841be830501b604640cb816502f203a4181837b121224742aa88f900c6164402c88df11b20034005801d00121d4c3b4880b05260cec29f83431072205c5f582e30b32147c0ce841887df05e44ce8196837700340058009111206ec14589011c2a242404389210b22063447a837d01ba2394016800d00160024015854f0aaa0c6c3a188fd11f2203c1f7830303e624445ff890d07f2071437186bd0ed2233c43ac72d0c051b8e31c85ef18710fbe41388230faa233c617851f0ed2244420b86bd0c7906ee14589011c2a242404389210b22063447a837d01ba2394006800b001207a4181882710461f5446787690ea21af448e851f10f20c6c3a1841717ee0822031c0dd11ca00a4013800d00160024371808102e605a408c80630376081a031c6e302d203744728027005205cc08c8081031a0184006800b0012018c16581bb86362222031c6e302d203744728027005205cc08d811902ae020c0c688f51c2a0a2c480808712420df4484859111be2364006800b003a00240dd88f907de153c18d874111fa203c03186bd0ed2233c469881710462fac44380751aee0c0c2cc84db03de1f3a371c18d1c2a0a2c04380dd11ca017c01480270012065c07c83a11d0e046c08c808505360a940dd83ef0e82018e0dd806311f10fbe1458e1507dd06ee06e88e5001a002c00485551111018e1458e1501ba239400680630892110427581bb11d20c6c1f7ce630aad06ee0c688f5010e24841be828b12020b84006800b0012083c18f87430c7a1cc4420801b084207cc3638874810f0a2c4808e1512120374472818d11ea00a4013800d001600240dd880b19521b8c5fc8825104e344c3ea83ef11c20e5c1cc808701f2046c08c855506361d043a188f9101e081c62a87710b1a13346178e8498ab003400580090d7a117c00d8c1f857237921f7cca901ba23942a783ee91c331540c68e1519521b8c06e88e50052009c470811b1a9a0462470c0090516307c47087749a9b1d046a6877498ab2fe441387d5031a3854004800d001632a4371828b120203744728029004e03e408d81190aaa1d0447c87730eea393c2c68e8097f3063470a8009001a002c0dd880b19521b8c145890101ba2394014802717f2046c08c854f0aaa1d0418d88f9101e017c0318c5506e20e5c1cc858b0606021c2da81f30ee21bd44884c55801a002c00487730eea1af42c68d4d1c9e31526a6c05f00c616dc2c54bf99952002414580f9183e05cc56146e380be1dec3714b519c2a0374472818d00be00a4013830501b62d4408d4bd386960b8c130c261075d1f2e05d87ca96a305e40cb8169133b059429f41bb81ba2394006800b001206ec45e899d0a9e22224cec009001a002c44483ef8516385406e88e5031a017c014802700121dec371811b01f2307c0b9877483770034005800901ba239414581bb17a6247418d880f031a0b84030805f064a0dbc47a834506e61dec3b087450d1a396c00d82b9125a397472f41bb831a017c19288f5068a0374472800d0016002448e855511f226744108b45175a35dc17182e50176392418d880f0a120fdc1f781ba933b0374472818d11ea24742aa88f9068a0dcc192805f005a0034005800900560c0c72487430636203c0f9891117fe2be4486428b81ba)) (q (ReplayFast.packedGroup 6 0x150c2984f1387f201da788c6d11d853c3e1ec8abe81fb0fe407e4f0d8942123a785ca07038a271a784c17307353c1e2b7814b026d347e05581369a230fe46884c5580ba003c62a44bf93ea347c4f8449d897e12742774309817e0c220ccc19703320534024811c9e0b20a467e4f038b723c0637887709dff1bcc3b94efd88420fe42708de9185d3bee15486fc9df3039405f818715ba317407f4ad195a22b7277bc47508ee12942094ef5853608da779c1c51695307615388df80ba307234bc6970d551bee02e814700d51be637c80850df5062669081888047008c46f48e180462382721c0351c8530ee34f8c3a8f8f02343e34d67921e359a64fc4d1193d2fde39a8bf6995717cc6554e5f8bee397a644c6eb1911369e14f8da69d83131c760491983662462480c1a7120138860558e209c3f17bc70f4ef180ba0044007801310813bbe02e8011001e004c45b4be797ce3bb602e800f002600444ac48d780ba235a60ec01118393bae07f87d910dd3ba63c78b769dcf02d417c4aa7802a075433a444f8842113c553884e9dcb0b6c39d4bbd977a2392771c5290e893b86020821a9dbf1dec5794aeb89c21afc5758c049dbb00540694b8180822e0465f41af840e06bc39d4edb834a081a5aec1e916b93b66321874a905f069c0f04351905e0d4276bca9900853b561298684967313ec59c47578f921d5a769c19d0c013b46347870e9d9f16446454b6b96d60c1a766c041030e0ae427085d3110622144008d491a26086c6b785fd18e53b2e132826b07693b2624c85d49d8f1ef40224ec58d361f02761c1f30c46228c4148dac9d830f842214ebf89fe1cea75ec2d50e750a461488a9c9d771c043424ca78562329a75cc6430e8d3ade2108bf197e2213a75ac3a1035a0d02759c5010e752f8e0208be29d63035417e4cd799ae0eba757c2b907693ab61ee873a9d570df456e4ea9955e2b720bec17d0b9d3a9e1f284429d4b09941d74ea386e21ed2750c1ed0f3d3a7e09a833e827f04fc431c86309c53a762e185329d370f7c2094e99857213843898e979166328463c4e9589c20fe43868e2b0bfd3a4e1ef84109d232e944394e8f87420ce2745cbd7040d3a161f686129d03047c09080a301f139965da8c2e9cc7111c1f283e10d0530860e28c2112912d7e1af8b5e9cbf094c3444e4f85f60bdc0a88e4e9cb70b5417b835d86b60d740354e5585ae17b417d82f70c2a185c0a884ad1c9f09fc0354e4d86260c540254e49895e05540354e4185aa391a70ac585113e2dcc708c3610ec138261ca87749b831e046cbc6f707261dca6b9ccf31666357e0ba80f4972f03046fb8b970a1525a64b480110026003c4214d4d89be239268fc6bf13e534166828303060a07cc07289ba9a3727144f889f513c6343c4f04d0595b22952666c46b160132a61198743045d329e15b87ce96230f4c28f400980122c4264ec0091c81317e0048e1098ab00246e046b780121ada354c0090d5131360048c5e987f002468f4b7980122de2600c009180130e60048d1a97f700245fd4c1d801235ca60dc0091abd1a8e00486a2829300240a4407d801201f2608c009187d300e0048ca680f7002403d4039801200e203fc00900fd00ee004803a97f3002464e403d801200f24acc00912b12fde0048ccc812b002404a49258012249244fc009113d19d600486749747002460d4b89801230425b9c00917452d660048c1c96a3002460148c58012231258cc00916b11e4e004879295ab002456a4ac780122b1a035c00900d52b160048ac4954b00245524ab180e61d5a4cec15502960cf24b8c6bf1aa52486251848e921b002439c890c923b127c246491984e23992488c277059d243629e8c9c9213096c140490184de095247ac00911e923f60a7819491f3052c09c48f58d7a1b1c4ac884091db0be417e831303c123a62c88d048f2b00243ca459b8ea221e21c0c59b07021da2472c5910b9523861fd83f5156112e629184b90a410a260f882890c45038e071852102b603fa3cac7951c11237e0e181bd1565236e07280fe8b33197c2cc48d98aa234aa41ec5ef0dde38ea385c6eb0ee51b8e3be87728b3315443a2453f8696071c175445f8b6614ca20cc4430a710ace15981c304290fc61b8877487df0fc43014309830e03fa149c3430f690a2e3be8774831b1e3c3a3417b89a21a0a06ec29b059d01863bc871b0ee9017e1d780598f6e21ba016c8990e2500ae1478285075d00762f48970801b2b3c291400b968a2b6a004c00d0016002400e888880531754013c70b0769007602f88ed031a23d4006800b001200741b9802710150076006800b001200b400d805f11da0164014802b05f60c5442182fd068600740c688f500c222fc2a18545121223e4043c18709c20ec467a883c80c3063447a800d0016002402f88ed00b200a401582fb0626203c016801b05720c5442182fd0686039446d8304805b00b4490805f11da0164014802b05fa0d7c72a402d803a0164014802b00be23b417d8741031a23d4030800d00160024016837106e6202c3b98ad70eea117c36d825702e20d02016c00d0012002c016820b117d00b60068009001600b4420805f11da0164014802b05f60c544218313101e00740c688f5010e24242a88e4511f1021e0068009001600b4420805f11da0164014802b05f6) (q (ReplayFast.packedGroup 6 0x31fe16a8c7e9f230a5c17e4f8f8e760b5c16c803c9f1b179c31b863f0c8e081a7c5c4ff01e614e27c4c5e70c8e3e1e0e785149f0b3dfc06784ab124a32747c1c1d705fd3e060c281871d193dfe06781249e2f3c5c1d94f69886e3da27bec8cb08e53dee2dd85b911bd3d162f38f449e4b33ac3478e2c8dc71ba4371453b8a763c92069c51912c2034a738c5ab1ce13de621e803c9097212c3e24db3801e004c43e4181830236ca7bbc6ef0dda31523fac7f50f893dd624582549ee710f421f800f00793dc6009800f002222fa7b7c3e70f76011a7b6c237046a09d41674f6b8be617c401c4f698ca218f27b3c4c10881321e37a86f718a9178e027811d0232178c2ab429785b20b5c43e4145895e1e3c14b83cb078e053c18c806b04e60cf419c814502ca0b746434297895e09e4035814b133a0cec14b82db059a1a8412b4f65862e0f1c1e482c3029e01aa705c4971c151c9e1ca87728e431c9c39082809ec70d8439c876104e623e4058833e9ec3241c5c185550cd53d7e1d78f5d97620b8a7adc53d1a0d31461b08c509eb31dfc5cf4f4d97463d347abc7610b0e32727aac64d03193d4e6258cc89ea31e3c61f4f4f857238120e6c1cd05ed3d363598c9c9a7f18e469f863a849f093c0084f4b8ca211027a4c6f70ee53d1e19f816f02710d5e1ab835500d53d163228be686c70d8c1b0806a9d4b0d8c35b4e1586c22492135c7911c29099e1358ea484c3099c1304e4983d636b202ec05d1c91393602e8e4c9cb7017472d4e1580ba385272ac05d1ca939ee02e8e7a8f2b01743ca400980ba002264ec05d1939317e02e8c5e8d6f017435b46a980ba1aa2626c05d189930fe02e8c3e96f301745bc4c0180ba300261cc05d18712fee02e8bfa9837017460d46a380ba1a8a0a4c05d0291004602e8010801f0174007401380ba004a5d1c05d17452e2602e8b8896e701745b94b5980ba2d625a8c05d16a1231602e88c497fb01745fe4b1980ba2c623c9c05d0f252c1e02e8b0680970174025404d80ba01324c8c05d132101ae02e806a958b01745624aa580ba2a9247cc33f067205bc47c4f4380ba237c0078013002200f431e4f418d421a1a2bcc05d0af215d40354f3f8be617c44444f3d80ba32743b0827d05f9370e02e80131b851f3602e85b50b6e1f3279dc0750f85249602e89249c9f01740ed8e2f0c2e12b47274f3995260df451144ed8bca129c2764f3799b62bc41824de980ba169c5cf87710732264429885371bab13fc07a435d80ba0d726e2c27f04fa0bfa431c5cb1bee218a6d3c05d0c9a11cc2378555009532be02e8aa50d09323629885390a8e03d256ac05d15a9300e02e836115a92f8602e80131b8925b6265891989f615bc59c889f8296347a416c0a301e9135e0bb8be0874f107c26b8454851307cc0e28603111a225c5898aaf100e2074311862706060c1c144821505c60b9c25d816104c60e9c0a183e710591fc639b863b182e19d61538206892737a429140598ed232bc311402380ba3cd402c86a70ebe2a94357814b02a6008c16a833f04a623b4534402380463cd4501405980ba008c79a876106d632741af89250942338c4ff8a1100b2124c12a85f50eea1dcc405858d09a21bcc00787f10b7602d40618a010a1632344d542558d121a0c15182548927017402c80230ec20d7c79a8ce314223274250836b124a17dc344868305461bc417a87750b8216ec282405980ba008c3b0835f1e6a338c508836b113e281449289ff193a1284249836513f605541a1800906e2037460186bd05521bc4375876f14ce282417a817302de016400a819b0bee0b5c2e086890a0a240430c8a070cea24cc47789730a12142c1fa80b505f624644d58315141d24660c380bd01720ec43d3883b0f8a344c438c2b71ba919d64328b130c4618840f98417141e271c29b83130a9219d202cc37112da1a2439a87370bea202c05980b5018626ac0c3850b00b20ec217ac05d0022003c009880a80473cd40118a6881bb1a0c79b86868047017479a83251a02008c1b581550ebe0d9450c8c9d0942227c52f89250686300c53380dd0eea1c2c3b9858d09a2298c37989990b76293c65183731a1e28b443889d10e9a26d206eca1906860c9406e82f50d121a0c15189191b4e25b43758901002a298c68789d1062608bc17d8749022619d217ac05d06860c9439a87370bee17d42f7880914c625b434382a90de2003c0b9816f041a02cc68782f505e6030c4e88747045e19940264c0380ba1b6c60186870ee63cde2fb896d85420952011c05d1e6a31342c28a5f0b1228fc3b086a114ce054c09d8b2b14c21abc3468a6900460bfc0498747037219944b6805a80470c3c18a8313143226d44e883730572381441c88370e5a2a5c4118e3f0c02142c1fa83fb128e261c6808023013a02e41828307136a0dc41b981f3061a1c2c50f4f3580ba15ec2be8c9d18993cce02e878f18713cc645087d50b2230ba691c421180a348c29247f18e6e1cd40ba87f09e5f184c30d84790bda01240ef4f2d898e0f842464f2b8c9e18e2591c65116453ca637b87789a3f05b468f4f27825a0cfa792c4330a6133f65938cfc9e4701242ad4f218dce1dc2160c2c10e5d3c7e1ca839302b90b1e16383ce9e3b2a5c284422b80ba08ac0254f1b81ca26a278cc94513c13c5e0bf8cc89e2b) (ReplayFast.packedGroup 6 0xe282dc373142941663aa89bca0af1a0c1518688a0ab1d4c5035053a09e1b1c828c7531419413e3a98a0899b31bcc66c504d81021c02122c6f3048a1a12825c13100f541260eb82f6a087132c044504186fa27ea81cc53501462fe2127c5f7049e1a1280bc5f704921a22094c129026201ac6be807a96c327f45008c2f141125563a98a0e89eb04844aa8b6102390e8e7ee8602866b0e8c27a90170a020f6c1ef8335201a4104308903915aa410c823c7a507411b4636886c70d822a0a822ca85146e2f7c52c46d1950a1b44545504386c24002820c5770746405c19a8501201a0f7c1ed84f509561054332850120722b543d283610742400454d873aa07314048219040966f2cdc03f5017895613d47fb86090c2240e27fbc4ab0aee104a54dc2d51fed13d61d184ab09ea14041ed83d9066a403454d861108022b542b9836118024004009901709e23e94821876b09a5405e27a83a30a020cd48068a9b0c222b541b090010f2631dc1d0500185420a6c1404a9b874613d419a8577202d0cd61ef83db0a021a247e18a9b066a15bc0bb9000a02f405c1f68c5ba00629fc5468c5b1521410e1cb85b5002541062b783330e75405e2bb84f507be0f6c1d18ad5202e40fe1258688a02f0e8c25584150cc6192c7e584f507b20f6c3c99017152a2a344ee8a87207b3c44512503b89a6004a80bc3970732004c2da86e709a513d62bb84f4a02b0e84806c17720193fee39d82dd05b62fe27fbc2db03c5327e39b85f7202d32062d88c808edb0b547fd44f587462afc580860908b611a4322865509ea15cc3b64c379f86092c342868909121c023b6cabf0eda1ce428185670aca157c61b8fc31cbe1a0c03f8700986f1be42698ad506c2300419f879d05420e3c6e1476d9f4a3f0c666876d09121a2419a856e8edb3f0c380868506622f222b8c17318a9144e56a8361180113d655f8b010caa1974308860909ea0e8a195c33106560a0227ac39707220b4427a850315aa0d841408247111113d61cb839105a22b541b0828106621cea1d1c4ab1fee1824308876d1f86405464f85132076190c32d86591bda013c27a85710a2e0e8c0b98169073e40cc08d8945140a271c50889fd141228044d581f30b2230da64fc019201e327c0bb8012999b158434184d10e01144e2898ccca0773fbc80ac76d1fee182430884ab206a403c80a90398aee37b2682ca05141a271c4fd89ab1a0a40de5cd8f4ea06b15843b78682a02b15cc80a502385ee0bfc16c80d4a02b1db480785772029403e280900ea02b1db47fb86090c2212ac5808ccd08da191432e8655206a3f0c8038371063e0e6c7848169023e405441c902313fe27345248a151bbe279a811d01510723ef4507902313b940d681a87390aca40a4341868900d61dac1388b2aa06b1cec2e082d9111140ce39d85c105b201ea807c0170916403a80ec78f16a11db63b68dfaa02305dc2d788d700260aa431f476d9fee407400c80172022157c304876d0e76002416f50318b5e0042817c2d705b22fe2808d01d002e1404808502d8ea22932815ca4b138238f44fb502982a6055417e500b8106402a813ca0101ca26aa812c2a90ee140762bb8ff70c22182480e5023944a377c4fb5021877a0efc2f2501f8ea6293280ec4ab1bda406e50790198eaa2a32803c78116a1400626880129fef401c80085611fee05dc2bb84ab157e3a6c00c8c9f002540062bb9000a02f02cc03d50159046277456c8a86a00f15dc803501382360c72808c3db201f3ff42b7500d810605bc044856ea00f12ac4658abf1d36005c2808ffd200e15ba805c085074540263c78810a00f37ec2808019002e1db43b09005993a324a801c89516ae1424525500191962afc00b8ffd1fff14042b74ffd829605bc09b4ffb86ba0bf27fcc65f0c9a1c027fbc2a919b203727fac59b10f9334e16c8cd29b9b28d44ec8a8314ae37344de4ff38a7214c42a48e209fe31bfc7764db59b6a27e224fc49f07b6103a7f7cdff141d3fb65398a6f14e23f4c4e94feb8ea628026e6c4211b993fa640188e29fcf285c5098a1f180a288a7f2c94514213f8e3a88a209fc302141cd4fdf81120f6c03f4fdd9e1627827edca071fb31d4c5404fd787b211027eac469094a13aa729c64f1ca53f4e0f98ab89fa31404281807e9bf737ec7e7c7530ea2282a6fdcdfb14213f36280850300f93f2e23484a508293f2615c8a1c9f8f0e5c1cc80109f8b291c50a8a49148a27343608ec29f870aa41508684979729745448bcb14753f064eb8a09143e377c4f84fbf9b4627da7deca0d144627d45398da3137d3eee235845b0a611ec653d8a5314f228c421087b09f7327cc0e289d89f6f1d4454641cd862607327dac31305ed01660f980589f473e8c5294fb3952629642c88a7292e325c452e4fb195121d445414faf9e6230127d6ca5915262a145458fab0da234927d5ca85084228da4b8ca3b15262a3c4b88a889f531d4453d4fa794b6164453a4fa5951a1d4454a4fa38b2229b27d0c2f705fa0c4406a4b99973229327cfc467094a103a47ac8f50d8e1b0470f88409f3b1a941814f2786ba3c9a7cdc2a5074105b60b680ab01f13e6627a8a6a870b0484464804e87070e0c1c28a9c918b16144624f978e6a179c29a8533099a3a9a7cac1f10da6188a6d9c0111b653e4e1b586b50ec1)))) (q (q (ReplayFast.packedGroup 6 0x182433f8577057e4224308801907b62b5400b857d0a0206ec2b781370102096c61d8ab704e21d8212dc6110c12096c2558c93200a1c84004467fa14637ea32ac3871c690afe0dd8335057e2b0c15f86550c22182419a8ad5200e0d84392865d1a2a19fc81f4d15866a2b5486d81bb21aa15a468a50db8e72159c7194d15857e1c94200865503760cd42b781351ff20b6c3bc807f00fa1bf2392cad506c20afc2b986550c2218242bb81bb09560cd41f6849f081e14042b7873b0ef20cdc35e8281055a2a4455e8a4b147214242708d1510d511a652084e114510afe32a86110c1215dc0dd84ab057e196c32c8ded009e127c28083d90ade052c099806b207e15cc5fd8361032e300439e873f1fe63a0485a8e4488b70d7416a908a857f195430886090aee06ec255833515aa15f42b9836118021e7415f90dd08b611a4200832f0df2436c2008c0d0e49437624f840f09e240fc28083d90df215bc26981330025436e26985650ad24352392cdc30266432c03d46558c2215dc0dd84ab0caa127c207850107b215bc0a5813300d60d8460087250e3640ec39050d983e6273285dc76d05aa09bc85d432fa07e092c2b48489219638cc197833ca077090c81d50d7807a00e429b50d58ade432c71982dd1fbd434e321864d082940f6329865f0829157e1388688837705ec2b185610abe12ac19a903d037616c42d785b30aee4354235845b0cb2193429a8e9b21a6315286ac577037616cc2d785b102f640f42b1856109560cd420a840f0c12190c00990d3a146434c56a50cd9512277c5478a2714223f4c5789084a1270d5c19e41bb82f6157c25581bb15aa1dec3b083612126005c00c83df200942f64e68a471486285479289e6a143276c5248a7d17b627d20ddd03d02f6158c255833507da2b542b985772142318400c83df217a1054332864d199a433412d8bfb05a2435464e828103723ec486b8a4d144e277c0dd8a10a1af3ea402d8fc4a1ab41ec7f24bfb8f1e2fea866c325170e1e947dccfb1214a3ea47e287511f72016a85ed03d02f6190c2c686590ae62b5485083df18c233344b890b58ea242d2850c563066a42848658e3305ba304281ec17b0956194c32f857708290b064fe89cb14664214509417b82f60b042d883350ac62b5486a90cc9f5f0a8c14f863e858315dc160817b07da316c160857315aa43341ef83d90b1a0cd430884011f5e16d42db8013207a1bdc7a4863f0eba0a7c85e503d94ea296c5438a91194628e27d7d0cd08020b040bd83d900320cd46fd857315aa158c2c68af5218e3e344b88a75151a296c5438a911f5e28e26e6d03d13b90b060bd82c1066a158c56a90cd1b9a435686490d395ea37ea7eac17f15392bd61b08af49b9b0b042b9857d15aa15dc0bd90cd0ac612ac19a8dcc858315cc56a90cd0b6a16dc3be8fd500261ba41604dcd87da373420a864b0cc637ec1928361171a2a547d4895f133e2a1c4ee828913ed373600b858d07da100432b86410f26155c1b68dfb009e0d845c680d7063e048454a87511b99434665689c082f743341ef8561156e05ec82b80130b6e433c7f74ea99d522192618cc310ec1433e1258ad4a19b158c2af833521423fdc56a8ff921960b7444450cb85b6091c1a050c98b5e16cc00950c789a21bfa7f3cfe7144143165248a59193626fa861ca3513b227cc5238c971379100e3088403057f0d5c15f806aa1831a3c3608e94a17f27cc5238a2114e20c244de50b9a1721c8285ec299050142ee1ae8338a1732a6c19c42bf84860afa85bc37d1449087e121821f050133866708cce8f63294c5188a810f623cc453650b595062a3c51a8a5714e21b44859cf3117bd42c663c89d49ff3182439d4ad78f062b5a75dca57193626f26e6cdcd14ad26963808ff90c8626925cac2db17290cbe16e832f00fa3aea758c2db1d6142be1be8a20a15b04cc1a050ab85ba1cea854c4cd09a218fa853c2db1dd542964d189631502277c14489f89c8b2a244ef8a3b14ba289c72289c2843f087c1554eeb80fa01fc03d8ff09d6f03947754eb184a60d026e6ca3515063adc6e6435385aa0d4c7128eb0a1471a0c82b8700a14342247fb509f926625cc50389c70512282283dc94520f6414450389c713c227ec3608f24a13b1b045054c61810a318284dc6c71d8542262bb90890cb22c0284cca1115122a4c4ef8d0f144d425e63c89c4a12b28845418d0f13b1424e844877b0aee1d842558abf15aa09ec3048deca12329e44eb8a1f129227c2847ca351fa6272a33fc5610ef2410c379867f05a20a02846c813155e4212845c2fd05ee0c5406a50899fde3fdc2bb8b010cba19141f69007141e2a1c4ee8a4b144a06ee0dd9084a10f110c29b508583e60da2841c91510c942063a98a04a0ff27f41bb8a12a0fb1334221507b8ea6282a83ccb2d117141de4a28a04a0eb28241bb8a1e9f4f3e9c54a50738ea627fa15fc2bf050105ee244817a9b23364451150718ea636ca837ca0d20db1d54545506b86ea2a72834ca55191626ea662ccc514ad419e3aa8a7084cb1c4c132870c9d5f287c75789d698a728e453a8a8714b62a44270842118a618a259acb3511d541965778c6aa0c7291451e8c2f14511fd6690898a83931fd40e44fc99f922752830c75514f525667768cab12b1417e0748e429e373c6c4f4505d8146) (ReplayFast.packedGroup 6 0x2c4ff50e789f616c486f8c3100c21ba420c90e38b6205cc0b790e30add332e66589d4a1cb061c46d50e388c211aa0a4c397029201f26a5c735026a352c39250e180ca15e286fc5b10ee12506280894099fb2bbc5578bb507ea33f27dbc00f1179156e2ad84709bfb16c42a390d701de1182142caef1a261b2c31182850e1d2ade36587071bfa2a724aac24b21a22adc43e441388262a520c5c0bb11c105660ac818a8caf422485c44139f6e4224209464b8c0223842ff44138376104c32b86690c9615cc209879d2172255286ec49d09de131434150d184961c9285cc57b06c61d8261dcad50eb20b0c1e3471b95da2f1a325c753141e0d6456a82c30e3630ec2fa864aa16f109457650898afa2a9283cc27b04ee08ba7d3c6af012e0af4657868909961c02185c30b06ca2b540eb82c31f4e0bdc16b820d054a0a7c1e387590501410e18583650aee2b542be902383ae408a81ec37116bd40be6bb87ce968f2d1c817503b8ea626aa236c1e10356069c236441388262a52815c2db067d045608a86029ff30a8419d4fcb969e1ee27dcc24306712636009898c9f4f0c2c0eb822e8827104c7db4fa5963e42aa336c7511469104e2098fa512a9104e209866c9f4b1a847bacad50ac2158c793c361049640fc39b833e88272b544aa82c50d42104c1b08c3a9e43024404589830842115274fc1fb0c4530ee125872503962222431c35b03ae0b5417b47c780fe123a390c0190bea3dd2124c3f91429072e0e58249050111b639084850d11104e2fa848b082611b419b472185aa3c9c035471b8e6a159481f46d583ae0a02336c66d0d42277436a879314491b567908a868cdb1e4c54387c70aee1e4c4aa86570cda15ec38d89f7064a3e9422487050ae629d44ee8a7f144a292c543899f123630ec39081f31d860c0c1fd86d51042209c5d6888700ea218a38dcc9d0ec22b5438d824b1afa2adc74f4fa58f2615cc7d384fb0376178c4aa8ad506c2092c3928889172a0b6c6be833f02663a1a790cf1115193aa62d98251001d05262fb82db029139fe36a8e7e8ba305fc2e84e9f8e4a22222f1c5f50916178a74dc045043538f6046808f076538ee4a28a0697c3003c5f0413f95aa142c2e785cb04ba04fa714c7531c5125062fa89409b9b07c436b86229b8700d401986269997421450e416587da332c0b24d798f860d446bc8a9c905f09bc4174d47830a175225bc4b707a90bae060834d05d5195e32b8a949a3f15ec64e46578cae255268aca8b14e235843864cb78ea6278232bc657190315f435b44618a7211842994ae58d1a2b920adc16302b6040a629c60f02c90d561aa8273067130ee85b8a94986316d47904b818666121c2b7465783763e942f486190cfe144c32b8663065f2b542f48c37065d195e2f486570e36242649886849187030c19147c79b9a2a32392c2dd1d3d19fe0ee8ad48cc71404325c48b07d61a0c26790a28c230a9c38045e3885e0faa216c42d00fd124e0078dc288db1b7c71d446b9d8214e220cc01318aa1062209c4890dba1a0a201c48700250f165c6833f0542095a1c5c1f317010d4e1878950837712ac0b281bb0aee434a19ad0791add09b637f8e52837705940dd833507da09b45ce80610aee316c13681bb066a05943ba87810eba15dc56a8b9d0ef2410c37a80611e521844322864716020b4400c8909066f140400981330add09b67f7857715aa059425583ed04da232c74d8415207e192c62d426d866a2b5486d83610aee15cc2be8165037612ac1f686110c8219143238c0109e2127c207879d0ade005c1ec83a508060d4c099801301ae12c426986bd1ff20cdc14082ad078a09b40b685e31496296c7d390d113ed09b629c88c301b603ec4af8a4b14722a4453a8a9513ee138438988b311722a5c4118d47110e143c70e838b0baa03043e3425b947629dc6f28a9282cb06ec19a8165158605940dd85770956096c2098501207a232c2b7857d002e3a6c1368492857f3ea4540426d8aee12ac12d8415082614040b2903d17f619944658ad51d360fb4192903f0e760b547dc41658aee096c46584ab082614040dd856f15aa15f400c8017082a11b42358e9b1c2e0fb415f8c810e4a347c09b808102ca198c3348c5b156e09c4136826f0ec21e0433f820d045e0c445258a2514b6270450783731d52142233fc0d70236292c51289f71382283c1a28e3c8cc710541f6877d0cc6002433f472586c240fc63b8c5a857f15dc12d88cb0956104c28081bb0ade15f400b8e9b07da0afc09b80830e4a428c62d47258aee096c46584ab08260afc56a8e9b1bf62adc1388c30857f15dc12d88cb0956104c28081bb0ade2b547e58e9b1c2e0cd41b0903f02660afc33486f909a6004c15e821e857f15dc12d88cb0956104c28081bb0ade04cc56a8361082a3f2c70b83350cc60afc3b0472192be267c54389dd051229fa33fd00313ba29fc65b89f6857f1c6c81d90b884b706ec19a82bf1586096a304c08302ce13b2249c137010619fa15fc2bf211210041ec83db0a020f4400b857703760cd41f6857d0ae615bc68f813702ca096c48c86090ef21af4548891b133e2a1c51c8a5b14ea314c21084e11946124c2c78aec8c1310042ab801707da195c3be8c77009e00241a180d7023640aa12dc2bf2112005c2be83db0a0206ec2b781370106)) (q (ReplayFast.packedGroup 6 0x21a28a6c6c70ea628044fe90b31409452e89f914b1419408e02f83130cca33f42bd857d15aa152464e9022a29744fc8a051499476293474a8a76a28f1b1c5098a172166286a104c05f227e19ac10490e3228a15cc1c384fb08c215142b2853107c2131c2bd848ea28b44fc5fd878f061e15f41b28ad51ec2449613e8dc5224a0bda104c05f227e082479a8f330f1a438c1c3c3871422271c84d89fa870f0e1c8a1ca7713a6426c50d43878cd6016455b83871ea7426c15c891f12c642648428347069220944118d13050a20e45eecf5310a52ade3a989de870f3f6434d869903e64214687837310422094413882306922e94577888710722f745e38dc318f631e471e87c309762ada02cca27142e27246c883870b2201628a0c753152544fe3c5913d9f262b52894c2b91ebd449605380d4a24722cc389510191363f4a578caf115b90d4e27d835300bd438e8288a92a09b292453e8c25146d24e653e86c7150104de2b78939015e04dc041904c9f77293435d89c298270c3c73141b185ae304c39d81b120f1398e3ba87711fc23bea5d4c6d10d7e2a3a016ca01140a271c4fe89fb084207cc27082b9005a18a25a3cba90c412a9e16b8aa68cc717a430c866303ba075412a8489168e3f34685807c968f1c04880435399fa1cf43ba88350ee2438c78182a908310b4e1fc8a3a841319ac27d805f0a8a14c42178433168e11847dd85c10e761594731820920ba19ec3408353073a0aac169827504ee0bf2663c3f9198e2f7a87ac00f21e944868278a88a2332e6c84244f5819e0c542a784f4a22f1d4c4fe5113939e2be44f44cfd89f633f429950038b222b2a782ca0b13b2442c5104e37802e03d26fec38713fd33f62988ec10ac925b650a8a29221a273241ac771106a1dd244fcafb0925017e02f901a906b25b477d4565913e15ba209c1d905010f462708a870d7e267c48d8a5b17be10844508ca1165a221c459845509ba09947c085d4845b2bc47e9405f80be314c50790fb15222a1c20985e90d4e401c30c8a250cfe27dc1a291191a1e277202fd01b00be19e4209405fa036017c2808503111204a656a85650d5e405a02fc12921f6199c507805f1e6a1d641e8405f80be04a420986f30de2124c5128a8713ee37f452d8a0f144a27dc1a28a7f133e257c48d857714960dcc116405f825243ec3338a0f0d1a017c1e8c4131e6a1dfc0dd86f10de617047318a5b14ea124c51286bd150e267c4af891b15aa44941e8894106e6105c3108d251146163c782405f8252104c37986f10926289454390fb152227dc6fe805e813f0ac40fd83af0c462c4c41a405f94b6283c51289f7068a29fc34c869b0cde267c4af891b0aee292c1b987db19fa027c2fe82b100be14226fec12921f6199c5078413222611840788f590aee270453a8a4b19d30dcc6d14129941e04a480c4c9f8eaa283a616c0c1031504a620986790ab604a23edc0e9017638da116cd9f0176327a0cfd0030c95027e1b98d9f19fa030447087c1013e1f6c0cf412995aa1abc6be825d0afa2894209857714962a1c53f8a0f21f62a444cf895f123604a48908ce9222e32bc122848b0476124c4449129013608b452d837313ee0d146cf80c1185a027e1a28373200614242ff88650d322abc41587c118da027c194412995aa1abc6be857b144a104c2bb8a4b0ae629d45438a7f21f6199c507899f12be246c2fa87710ef222243ae8371013608b44fb83451b4627046fe8a5b0252327e6cf80c10c96400c616c8e119f908b620985770ae6199c116866882530dc42fa8d7d144a292c53a8a0f133e257c48d89f7068a368c4e08dfd14b633f40dc85fd2002448c2848f09025221bc64f881d185933f6171805b103233f4409513b8d72074c30c513995aa1d640ee8618a26f28544f18cbf135944d6265848ea2672a14898ca23210a276a897ca71030e26f2649c0190bd6324a896ca550d7e2962895c75513e544a68718b1ca24f020c00b8487026e15ba768c9ef097e3b444fa5119a2322b52892d0330cf6412a731c4611cc603cc62a4e638bc600e423046798f0230e22adc73515aa159449c422d8cf23cd42098ad50af61d643ae81d7037635f4892808309de398c4a0807b05b20bf417b80c3045a156a892c1d70ef2448e800839a8cf33cd47dd85e308c22c742e08f0900720b640558b170ade19e456a875d03ae4002890cad50afa31341388caea23f133c26583eb00fd447604180810df93f860418fe0a09715bc80b904a92db133c4b6511b885e323260cc0ab220a306288cc1d91ae1182e39b860b05ed44062f49100a22f122449c51158eea444e15484fb21c611844c8896d18a944468858a86a21f4214543510d8842442e8428af118d5442657790eea20f05a41cd5105894215ba86cd0d90605440e2f48fc322031a144808618a1f7104c87390faa1ff2b5435a8e10a1f7104c50790fb21fe1b8c3e650ffa1f2406287dc413141e43ec3e6876f203243f615085611e8143ee209901b21f31df436d8770a1ef164c3524f2193263c844bd50f58022004c41950e795aa1ad41b08c768ae316c42b890e6a1e343c451850f39f4a32322b8c4fb21be118461880610dd215c2878ca79185e294a877c6bd0dd23bc4008800f00263dc45ef885ca1db291451e8bdf145143ae00b801907d2324a874ca0713fa) (q (ReplayFast.packedGroup 6 0xe6c0b7848f0e6a45a45dd831b0aaa0d4c85f8973141224cc50389e1138e0a241fc89fca2d315ec3588b78a17f0d4c649912b068a1d5478dca7b146a2be44ec435386a629125ddcbbb13fe281450089fb13c23be44d54bbb9776324e3aa8a2097772eec18288270fce1d5485f4bbb906a3c6c82c83451b462b445284835977628f2247cc3121f215bc649857b0afa26842478b7300320fa48028c7688331dc441a87751e061bcc20c51678ee21dd461886e9083145968408a769cab075472a4ad1817e2b428b1c31b0e9d323e0c380e518de20844138b450fce1f5428481030a460fb401f8c8e8d770d1435d5161964e457e1bd8a9ca2bb1d4c52e515b8c26185424f81d9039e09528acc6cb1539455e24f9153a0ae2404344514b86361d1a898c3151bdd446666485d4a22f3f843bc51158bd6184a876c3731359402e18d8dee992715bc250848f2016324a874cb9b18dd40be3c28744a02703940f987b2a00f44647a74e01808e0d1c700446b850a209220cc4fb0a8a10640b7817308d615ba6b8c27b00d5331e052814701a9248618d874a90d3289c71a89c31b4627e2223ca7713a6286c7888a7086a727fc4b68a3c842f29dc3a88a70841312bc2538732813f15dc02fc05f013e194c104877b1802401c6298ad504f635c47314117940228f45288a171b4626ca04fc5731242017c1048aad0ef61dd415483710d7a085c332866106a6045c731839b1e12055c0b4857d15aa31341a18447013e2a145228a7914de29545198a1f1df2367c1fc84e1137602d4284831b023221ac01f8bab08ad027e663834304ba21a418d809f140e290c50e8a6d1b4626e204fc09f13fe290450a90ed1362228c3db8dd090d30d0c4348a31148629b4529842109c2367c05a8119007e2d1a434c34304ba404c04fd15320f2412c47f8983128628ac1fc8e9509c2142434c8869013e21bc20f881d205d412e8a888f7127625ec8254b15813e2c5283cca1322a2285a809ca29147a11a48768421168e228c01f8829171641e2663ca59146e29246638a7c888f27c44fa89e713de27a44f2915113d9045e02f82170cc2082433283530ef62ab435e8bfb062e30e434687490ab22b543af82c304fa0f3c08b822f03d2111c7e0ca091a0b1d5454144478c46226c874875514f6291c6128a34842f248402f8209155a1dec3ba8371202619ac88a91171cc62d8c2be8c4d0686085c68d85551a0a3f0422351298d7626da7e0cfc10572343c7af81c514f13f064e689d31b46269a223ca1d142a272477989ac842f017c104877b1242404c88b8aad0cd644545b1877505520e6c0ab8fe11cc60dc435e857b0afa2b5480784ef189a09742238ff7068611c468d803f042e271c7ee912913f5085e68d8b63042e2ec67e08bb12121085e10b8d0f11ce24ac4b589cd13aa274c4e7904b8fb6027c6cf8b158182412c0df8be9162a0b8a825ce430c42349444d858f168a0fca569d04b0e6a1a2210bca1d139207cc0e2821715a631e25b1c9db141a2a1453e89f514462d8c8985139940e271c4f089fb1e4a282a89aca5313d2285c4e78f2514ad449e4f7868f13e526864d0900a9f7b3ef45245117a02619ac104805f0ef61dd45568bfb17fa15f461c83951df6131456a875f04f240ec3a18319009611c455f8501224d40ee3a483cf0aaa0652809c92100be0824556877b0eea0aa432f820b21f21e4c027857b0afa0e6c784816902de402c06b81190e86404a08cc74902321562805c0170a0644d42b749218412017c3bd913f1e6a24840898e629243017c104877b227e3cd48a28e628cc715ec56a8c9d0c1709f43b042098ae6017c104901d0cb619643298c53005a33f439e8c0108c20d0c56a827b1ae2452c84c8945138e27ec7888a0a805b4074329865b0cb2182c871914b1fca1b1c4a2802c8c17194c6298dfb0d4e198a287c46122721d7430544619a3e30021c3c0cb0d6d08262b9820900be0e1c23086650cc233f456a87430e7a152402689211e32453481d9117207641cc28790809e33292479c8fbc92432b542bd8bfb16320b0c13e8c3b045e0f3c805816911ad11861c384fb00be082478c865f08c215142b2853107c2131c4908fe5208725144e389fb2296426c871492197f61e3c61c89209e33017c1c3820919fa152478c4fdb93f228ec4ef8c9713850e1e02f83870cca198489087b19fb6438a1c3c20900be1ec432f9043229637ec7998386a087410c54247b18f6244828a6ca1d140e27bc5408a4314da26e41bb8da2a22f282452289f114de26ec50f90751b4540ee4fc8a3b149a289c53b89c31fd70fe465bc4e1017e061c5dc450f809a143c4fe89e520fe26bc6d18a128a1f1b1c1fc8e950d1a1d8483c81e9178e226c5a2850f196e02fc81d444f8d8e45348a9911707f213842278feaa2ab1e3c61c8dfaa2a728bc6638a50a29b28a451e8a411e6243b28a5c94514113c6671d89451e3227fc4e389fd192e26aa821c05f0f62197c87147b18ae608243d88e3aa04727e451d8e6113bd400e1fc805a8f633f944a28a0113fe27f48018a048413017c2b987b10412199481191210617454c1854209841244826e2c75315111ec68a5805e861745343d8411386262fec3c7904306162b545c181131b89454e8a58f350f1a3f6e7ed914da29a297451d8a4d14ee4546210914f89c2) (ReplayFast.packedGroup 6 0x1e2c330914a9e4f197c2aa885697770b8482d8bba9e1f36ec32544a9895213ba0d4c57303513b9e23b8f0f08f106a609b8a0f0da606a274fcced0d56374c3e146ab8d361aaa73ec6cb1d3d06a609b8a0f05c206a2718c76320f5269616e89a4803f023400f4145828a1e926f7c6af1e4d21a621e88689b570c447c246d78e0a1b5a60dc5771835128e37590df0bde1c2c5e187710b76128a3c8c7911f26097a6cfc6eb0f0a1dc42d085ef0b561dcc0bb84a391ae18fc77682a10d163f0c2518f2c9b070c1407580e91f3935e671e8d78918f30bc4634d5786c6401261dc7632169177e2b985de9753017461d49a58e6e429a3afc4cb13490f1616a83c4803f007c7c043859bde0e120a2c75f02892c560348f3c923b0b54718442d9fa210b248cc069217521a62f8901090b700647c447f180321fc23e9c5b112311c0e60d8d5682931bcc0a446d78c3a2ea22f1c5010bc5073616b81cc8a7713cc29d46a38bee1a8a32ac3250ca912de2f6913a892b125425b43d5892a0f5213fc3db1239017613f805c8da71d5454687530cf22a520fbc7c30f822a740fb879e8937164c73e43fd89360ff2227c08d011e0ed214bc6a71b5506a614b8137013e292c53a89f7144a0d140d4844f0182367a23fc59302fe173a0fbc6cb03ee188a227c66f068a292c0c585e90d4e1c0a0c5ca91068a292c52d8a87133e257c48d8a7f031602ec17288191026206c5d68adf15de2ed45ab8837164e14341ba844f0c021a6c0cf87dc889f071c2fe82850fb9062e1a2818b1032204c40d8bad15be2bbc5da8b57106e192c5938ced06ea1a6c3e083e7033f1b2c015862283170d1417282e3038e06fc0c583d70d32067a1ebc3450f821f0c42d879f084a0f5c41c8375089e2284313862100561b2454e444f8faa1f4c28f858f08fd0f5e2128beb19420f5c593847e88332a444cf895f14fe1a3c3254297826e0a5c507435386fe1b5c3b44297826e0a5c87c8dfe852f04dc0d48a0e84571b4c74f41a9826e40620abc755148d04de04f8157162a1064799857306a613ec0d48f3522de17041158cfd0a921d0456a875d0eb204dc2278d83052e27fc4fd89ab13fa281c405818707f2138416c8868852f1d4c14b4d8394de450c45681d705b20bda434cee71771113e58a9051052f10640d48f35013e2c542b9835322de08ac67e87410a92055c7998a4d144e29dc5498a8114760fe427089c3030e3cd43ae8759177204dc05a829705f108ae27d85450a661d2c2b28e4d093a232c23c41a9813e2c5420c857306a6055c79981a919fa455c2a4914d04563ef422789ff140a27ec4d589e11fd627f23d8c187017e0fe45dc413789f617d42458721162e15f409b4681a0fe28bc50989e51b4626ba227c7530457055c04f8b15083215cc1a981a91e6633f42a48225949a28444348a76835313ec2b98f330a8a14cc298874b0e8a1594217849d090a06a44658d8302160c74115822515aa1d743ac81cb0502435c34080ad162d06a62f486a71bda2c5c05681a905bd0d4e58a841902ae1ec41a9809f22ae438c827844f20a9455e2f486a70c26455c30a4353813e456c8b88352a0d32fac834515b8f62055c20c8f33162a027c1a9916d20850d4e3d8815708323ccc1a94fbd9f7a28323d8c15708322c5404f87b122de3e7c04f84190f6245bc224915b22e30c545d3516f8bd21a9c33f8614a2b7055c4e18419162a2a4c53b8a4d14ba3ccc7ffca811c03289c0c389a3123e284471a8c6f01ca20844138823168a1f9c41c8ced020639b41d88f4f1c011ec60ab84191e66027c7f28fff22da1ec42f486a722b51ec60ab8b15013e10647998fe51ffe45b43d88a88a2db0c6c5d3516b94f23b5e5228a6f150a2a0c5fe8a3292e32974544896313462a3c5138a77152628ec35f8421180a13844b88b471942163c2c988b304b60ae41588ed69d9f27b476789a8a2d329644df8fb3191542fe51e8a1518de26c21a9c75306a541e64dd904ba16e188a7ffca4d1f8a28427cfca4d1f3e2a4a7edca1b14422ff45094fbd94460ddc7de4fc5938627e435d8a269f77270c4fc8da3144d3e7e5408a5d151229dc8a88a3a9cc73f145264d1b94fa27d44df8a37192e276a609cfdb15012ff63478e94962b055c04f841915a71e2c2b985df15a615543a24ad38f161a843b0913f0ae6177c1db83430f260d4c6dc87531f7526863c58c010d6245a42f58ad504f609dc4ca8f9f0e65177e2bd857d15aa2dcc3b08277091f1ccc2ef84ea8833055c6fd4353940a28044fd8a1111d226aa0abc09f0ef61d1c24781571e6a304a0abc09f0ef61d1424784190e8e2ab43ba82a906e21af44d08f330de20e6c0ab857b0afa2b542b9900f09de3134552825d068609c4569867b16f22c5418d855516c6346c1a98bfd1412281c5028a01209627ea5fecbb11cc62ff47fecd0f139d398e50e907914352ff668789d52096274a58ac5591f7a2ff408b89ff162a27825fecfbd022e2eec58a89ed1352323c4f14b1580422b443ed8d9f137626dc4d68967124e2c544dc4117822e27a25ddca41147a28544f389b11ba22d465cd8adc9343027c3bd8745091e10643a38775155a15cc7318efb16a22fec18b831917fa131426584af0096156423989a11ffa3ffc7fb448f8ae61e4c89f90f90416027c3bd87450e8e2ab43ba82a906e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x312c54c41a9835244fc6dc41f99d0a2a020d4c1370b6a16dc89f815d00561ba487e912a82f700844f3901f148244fc3bd8a491e6a11845238a430d7e1a3c0d48a1502f6389c33289cc835328f451484690842215a0bdd05b142a241c3a389b1217e0c4c41189cd10723d3a010c1a90042283c0bd85a11bfd05ee0108a0f0da605ea0c5c7810eaa30e4546417b8042296c5078a87133e246c0d4858d144a37fc1a285b50b6e1f34141818b0eaa2a3437985e90d4e093c12287211112026c1b981f910260b8c0dc829702f618620fccaaf176a0dec181851f03f2390a0c5c021149629d45078a25035237fc46e858d172e1d540c548dd8f9a1ba43aa8a8d21fa1b8a436cc9b13851f6e0c885531d011cc654086a7151d00862b98020832b1a9c14b89010d09026639880990e5500860d48021141237142da85b71de206543c383930ee61bcc7e041959412371452a85b70b6a3bc45048a1f068a2914537858d032a1dec54287db0eaa2a0c37986a70bd240d43b947db932628244878953143e1aec4dd8b970ef63bc41a282e114f21d5454186f30ee60dcc3ed88d705362ec418d874d146613841fc8115037206fc0e3822f007e115c428884f168a2ed46768df915650656522802b06e23be44dd89a11e7a3c9c53c88dd13ad00860d4802122aa16dc2da87930b1a2eec4368a01141a281417a8195063240746a78a070aaa3bf44fe4195988e15f40ca486d8f2616d42db8bbb0f0e163463b8cbd1ee20e4c3b986f310d932f618c901d1a9e155408b8d17197a263268bc3191a9e1554799878707261dcc35e8d2508422b4a65ec00f002600441eb8efd106532461c98efe98ef16dc2da858d0afa32f46238c211ee1311e5fd878707261dcc14e805d07953086656896897771e1c4ff819f07261dcc379815696c30c642aa8e8293a730d44e1496d872600aa0cfc00f00263082015c7830dd21dca010c1a90b1a00ac0108a01141a28144fd819f12da2844363897311de0df466788cf10462fac1bd8303060a147c0fd81f920bd25b6506858d0ec616d42db877b05ea0a0c50089ff12da281c6c4844516c227f44e3897190ee1084832496d92e624cc77e89fd0e9a271c0f98ae918461afc36480eb1561067e4ff858d135632b4500413fa11a2522010c1a9005604fc2c682e1004225140cf870922ba067c07d875314ee2a4c51d89711dfa2a0401691568e1315540248665098617140ba816b17a9067e17087531f8900860d4802b027e16342da85b70042067c52c8a170ef60d1438484451ff91c2652983450ef63dc45288d0f139e0c6c3a68a2b09c20fe408a81b90c0e295c379877311ae0a6c117803f08ae2eac4428c568c0f1afc5fe419f833e286c5118eef0ef6181c6c48ca31425181e50e8efd14261d344e48755038a07cc51086f30ee60dc41818821104a2e945bf8aef0f7208543848622833f067c1a2877b1b121114303896d0842349435e86bf0ee64254353839b0bd23f0a4b6cd0f1395181e4ed8fab22150f5e00780130022217208bc11714f9067e1a2877b0c0e067c68789d3172e0d141b98d0f0fb625ac473892b17c22754141875512da0f5c648851e833f1d340cf8a6d159628ba0cfcbbb0cde067c6518a30833f0dcc1a287db172e3bf447b897b12760f5c40c881310362eb456f8aef155e2ed45ab88371d3e067c8b043d7988e0d1417282e3185a06fc0e383d6988f1a646768b4f0c952eee8308efd15a71d5451a460785c229f45b1874d022f2b2c51b4021835216dc2da802b027e16343bd8021180215ec1a180210ef60b8430385590cb21d5475d86a70bd22de2010c2e10042285c1b981168043008465689ac80430d14862802117762b4c4dc4bbb868a326a569c9b712ce249c4b490ed050625b4692851f0d9221cc43d8ba5168a20a474f915e92db109c2128d831042208c5d28b4510723a7c835413f9492407c51e877b177604fc6c4896d088b0c6c579413f97761dec2da8a3d148604fc2348a29088a108442b8ad3148d308600888bc95a716dc2da857b0afa158456a8415154a336480b89411f6d215e35f83a78d1e311a09fca150e9a345c4e6402b835216340158a0113fe28144fd89a1140e0e9c09f8acb13f90e9e50385b50b6e0bd437183711df226ac7938f3d13fa0fe484f413f8cbe04fa015c2e100562514330813f95a637ea015c9a103523084170813f1e4e3cf40158a1714a60b165158345222500ae2c68c210b6a16dc0158eef14261ba4371842121fa1d54782402b868a0b144a78a6d21e228c4485898f13aa2e5c439887710f610845a28bad17562bbc3db82e300ea382c31383750f8200ac10983a707cd0b163c1857b0afa2b5456584eb16e6272c63b894904ee2064884872e827f16dc2da858d027e3bbc37486e321fa324a09fc3451f020b142ac88570cc2008409f90f1137221cc5d68c28827f3d0409f8e6510253e065288f7113661b8c1b88d80858b197c0108449058a04fc5368c2b137104fe1a287051e82204c40d8bb516ae221c28f87f5084e44a4676813e9e830d146148949134d0b163c183451e821a8436d8ad5058a1caa7a0c7551d753086610901e93431e2c32989a10e89308661086531342215a610c5b70b6a28545218bbb1e4e3cf44e68949184220643468aef18ee43bc2b08ad504e21d547a08a469e7b) (ReplayFast.packedGroup 6 0x22cc65090b081731dec3a6828513710096010877b217242243468311004a12fc4f889e913ce27b44f189f50172389c4e240b993e212fc07e89e513ea23ac497896f13e61d344d481870172220c4598ed10e1a0adc15881a9830e11fc66480bd1d6e142a05cc0e50e5a1f8c5f58ca10bfe236c64584b90c460fd405c90f6804b00843bd90b921121a34188847d004a287c50b8a23144211ac4e48ceb111a2c4c0d4446b943e288c51086bf01fa284c3bd86650e9a26b407280bf195a1e842c683ed155a1dd488e899106e23bec18284c5104e11cc3f3803f0201009655e847d0ef600944c1894314aa296452b8607225a28ac89a8f250e9a26cc1f8888311661c3c38682b109b2113e0c380bf1692173c3f08309020a058c7b743f1952e30d2012c47d0ef60c9439088391106229c45984e3004a2a0c1f889d705723c944298cd70d8a1b0c26f834b069a11fc6b343f18ef60fc45198bfd0b9a315a1f8c74d13760a161f88cb0804b1dec14287090122192c23f844f06960d340128cc908d63942012c0250512239a384c8530e1a1afc4ec444f889e335c15b82b10572239c3f989d8850b1dec14245cd8b1a1732325c035006200cc3d94285a2a211fc142874d11ee24ec4bd870914690a1623f87e910ca21ac5898adf050a370c5e886ab10c2061c32585d490c3259c4de87f38d7e125438647e9970a30d44b389bd124e1c2635f870f0e1a0adc158849489c71dec54284e31515173635e8aac87e33be42c683f089c7309438489db0f72223444a889716262ed45ab881d1ba6276c4cd895b122e42841fd8b271f2a3cec54e886102fe164c27185cc8e134134384874d10de26fc3ec80e506111c863968a971a922fac6e9877b0f7217fc7038601186a36ec4708f2112d61d344b34709986a41343a689be88fb1dec51e8a4511f624fc5208a151492291c35f847d217a20e444188b30e1e1c3415b82b108d21d344d8864b830e11fc2e78cc90b1a0d34751877488fb328441187e3147a2854520897f11f6291c60286bf19b62ae451490bd084e10943a689b106f61a940c380b711b50686387870d056e0ac426c84950b262e5c69287c900ae1094406885f08fa19cc11e81a10002188c5e2864a892b136435f8a9d19921fa43f980c1172e374c3d0849510ca19cc58981a1157105260a482dd026a363a345c5550cca24821e8c48b066d05263798251029217d4245868a86a7349421388831166233c6a6835307020f9c43887c086230084185c78b21fd09162fa8eb28317197c5d3402d985a0b8a010c02d141e37fc010802d0316283a010c02d141e00846ff415d83b639540fb405f8d4e19fc8b78c530c3100860168a25004227dc0ae805f14ea2a4452d8a0f150e257c4cf830b013e314c2c687cd18ca0a0c4e0824513ba0c44287430b941e45bc80c429587a228e20fbc239046a0a64106405f805a00844fb8a4b141e057453a8a5b14fe1d545468023052a16342c7859300be28945488a0f150e257c4cf891b03ee27748878d0f104220941a48347168a2bbc6768c790f8645620fbca25141e0dcc5488a8712be267c48d830b062227040c38c6f01ca0c9c4108825104e208c05c80bd168a2bbc3ea883919da148c1d98425056e07da185ca91144a283c543830b016a0c9c4e08709009228e421083f9169a3442384cad50eba075c17b8239046a0b5c15e820c864f061c6378c5d11b50a560168a7f14b600844fb8a0f02ba2a4453a8755151a008c512829513ba0c9c3e685618ac22b543ac8cd8864f283c5258a2518ca27041888a8700be1c2214ac373150e257c4cf82b9221e343c12281f3104a0c9c36582948e13283c5128c6513822a4477e8a3912be267c48d830b009202d42858865168a2c4c5da88810a42147c5938df708fe172c0748417084a135426f81f708e61a6c1f687a086173cd456a875d1f0505763be913c805b0084016815d02274074089914482bb27846dc813713c216d42db87871e3e05743b986f32255045e63289bc805b00840168a091b8a28244f8877b1e6a3412016c021005a27845008a0513f625cc47781370b1a44fc506811714221b1c1be8769119e2fac6508abb0a3e109c8254117a27e28344fd81370b1a045c4e3830b140e1dec230430b8ef63cd450586bf02f71a3c7134117940a0c4c76f8a0d140227fc5038efd13fa01663bd85a0805b00840bd811722ba00840bd81171b6200840bd81171b720164016916f1bf506a67e989c880b30c2c010813702f606a408b8db918c216347ec91411dfa016455b87090e420c547a9868d199a1cdc2fb85f512a2030c60847218ea638044e14709a19a1b5c761430b804205ec0d481171b721c241858db08e130c4c09b8c61005a076c72a820d0462244416782f704f21cdc717430b804204dc0bd81a9022e36e48a0830b08921c243a98fff1385045e0d481370b1a16d42db877b022e27a45288a1714b23cd42308a5714a61afc303868f1456389c2d089ce822f045c4f68f3520cd16861898c0e822f168479a8461022e3d843908c9290af31944dc4721a0da31944b38927134e25a41418244822f0c4c3a38665022e328c56946d390e6226c2908aed157116864b7892f13c627d40ae8283048a271463289a90e9a11144f28efd13dd091615c9085104a209c4118b7f15de1f5441c8b27118e)) (q (ReplayFast.packedGroup 6 0x57e013816117d6208c54b8025170a057a0b0c021005200920afc9a113362a4c7d984d8828316dc1cc8774804f00940108a45004e05044678161142a29044c2815e828300940138141004229140b0c6c702bf00a45264141804a00840148a15149a32844118a4512fe23ec73f846b0c4100a63bd8512804f2684524402586220094013896f125e23ac4f889e913da278c4f789f513f236dc2c88d250052220c6fb83528053109421388eb12de00a2013c311004a009c5408a79143a3e8c49c8141119e333a0a0ca53131e242c2718a7881cf329c3db83b2804f11f4188802500420c940138a1f142e289c50d88f3126e25dc5118d910b22099c4e481c501ce220c45988cf1a9a1da4143869b02be03046e985cf10de0504148415f838a16446928425084e1f0c3e487c110620d3c0af8a9d1b9a07c4146889b1146068c5d68dbd0f3d057e0b0815f157621dc43d8aef0f963a82143c7b90e1a1c3c4468895050e0ad45da8b571576374c0b08cc881cf16446928425084e1cb454b8beb19421aac6b58e9f1ba62aec6e681ed0f8a2a7407387a684cf009c50b8a1f0622288c23e8a1b004a289c6c885911a4a1094213914712ee23cc0108325041e099c44188b3119e35343b4868b135a02fc17582bb0e1e1a6c3e48831069e326a15dc28705d20aea175c1830b9d0ba60e386ab04c6225c148c81d05d1099e4bb88f300532fac650871b1575009e23e8311004a00a447f8983128629545288a5d14b21b1c013823589c23a5434c81a1110622cc38981bf0b2e16546a38ca6837f233c4598883037e174a0d0c3f91e39009e188802914b229540128a5d0d8e11f40138ec3139d009e5288a5d1456068446782350b2a083c45988831072296452a86c71286260c1338185069a175426a82911366009c22742918cca01242aa8ee684cf294452e85950b2e296452a86c71ada250c4c188ff194e1c4c38785c90d3633241bf83b2846b296452a897514b9068652c898311fe1cb440088170d5606844e781c5057235ac10d82eb0f861ef465f80448343295452e8a5919422f1c0f48a2b0cca0684024831b046a08dc13a8ad483430fc44d9402988fa00941338029121e254c5378a890b222e5c0d089d705720a4423f888311660e046a68c730d9e1b341d5447f87f2071443a429193ae0ae40e28a890b222e5c4c98953121e0a4441c88831a9a0e0436786cd075618044468895112e2ed45ab87e7100e207410d847f008a02fc071853f0fb911fe4c98953121e1eec3de83e70f8605fc1a58eae87571a6c38385d11acd0e0646788b3057216441c087690e2631241bf869b19910a4615c81c50e5a200440b8d6b1a52086c05f80451e761ef20d0ca6f151216445cb8953121e083c0d084e10086220c45988cf1a9a174c0bf81bf0d9e1b346b382b70d3631ca0dfc76907561c4a021c3f90e5a2a5c6a48beb1886143422b8df90176010c3dd879f037e2c3a0d0ca6f15121644519868b0b9a26ea014c021157a099c23e80250042192c01484bf034216443638b9708fe220c3fa835283430a4422481a0897f2e145a78bd088ff1cb44008bd108fe1266706896a88ff208c2c886c7097e34920d0c64b064a247c4d189df0572126441c88b3034219bc361858f0b2611fc3658ab088ff0ae423f87130d1a17241da83b306860dc45ca895515a91b0e15c8499110607143258b970d861b2c36487210f7235ac35587070f863f542e94721911a225c5da88070a3e187c10a46c3972e0ae424c88b308fe35b434d8756893307143968a971002205c6948e9f043602fc763402988fa099c325802500521b0c44182910b221b1c5cb8efd0fea23dc1a942918c96247c4d18a3b1dfa12642c7859310a2213c5d28b4516263a7c5e5829117bd1b0e3968d4917d632845e88f21164e126451d8abb179a42dc5e3449988423442014c47d04ce192c0128449093220e444188b30d1600a42c886c7172e1fd41a988150a42238a014c20f0c96247c4d189c3017e061c361858f0b2600a43658a9d07ce1eec02381050fc21c265d28b451d3d00a62c781870c9635b4227869b0e120d340144709830e02fc3e187bd008e361c082444f8e1e0ac422746c393861736072852186121fac29041a19166192c36b8b7b034216443a88b9712260d4a0d0c8b30dae2dec6b688a70c96247c547868f034112663968beb17a21a2c24c859115761b1c5f58ca1164e18842e68d21116a2dea2e6cca107e241e224cc3f11385099e23e802506222a147d985cd13b607141338c2f1d222c3a133ca731f662e5c4cd891715262a1436188391106233c3a88f390ed21c24133869d09322392384c1c50f72219c4468895112e0d2c5da8b57100e207428f8ced197e187c3e18ec71bd51b0e0e2899b122e1cb44118ca10c0639fc1fa80b88b9b0c44012847d14e63ecc5cb8a851336245c549820f0b9a220c3618fab146e147c1fc84db10e621dc5d28b45175617fc5878c4308a609a474646c3862200947d98a730d1632944df45cd9336245c271c82317d6136628f84bf884e11aa23ec311004a28f45228a4108fa293223fce2d0f7111f652486c70b2228544bf88fb199e233c4118ca1179a39fc235c42501730df46c14025862200843bd90b90d1a42240128a7b14f2290c5298a1d14da27bc53e86bf15d628c405c89d51892) (q (ReplayFast.packedGroup 6 0x21f20d4c3530cae13ec39d8d1b182606a416e82db101e0dfe45b884111ea3b0a1a9c6570a9213ec10b8b17048a17dc5fc80ef026a1d742998b7d1d521c92158c00705620792174c54503ef19943a241e58cae001c0d184fb03ca1cdc2fa85f703ee15145fc81350eba1c946a5833b04a216cc1d041f7800e068c0f285f70bea13ec02681f70e822fe409a8b7d1d4e1d7429a85310e4a05d41288c5483ef17dc2fa873709f607dc09a875d0e4a352c19d88c1012e16cc7cd822e83ef2fe401d807d0e7a3db20f2c4fb0e760b6c10b873d0e82151402681f71182079403286af207e3e9c65784890c2208da158c31b0a9213ec73b874b0cca085c58b82450bee2fe407781350a6a2df4221421789f60b6c16e8bf903531d647ba8ce68227009c81f40078042001c0f0811314ba001c79981a883830f3c1c788fc8227001c3c981c10226001a0e0c007004207040f0c3910f0e0d642bd81cd9eca05120e0c1cd042e07345cc800700422fec56a8279039a07040f089f915023e7c15883170632277c77989c285631e3c5fd8ad504f20d642be83c7071e40ea0f0c59105d20c5c18c814506e211840f09069119d078618c83170b2211840f088cf17d6328440f82b122d10ba63c78359078e0f3c1b8817903c3164467b8460839b3ccc00341c1a03a001e010800703c207340e082e906fe0ed20e6c1e114ba07340d4431183b63ed20e6c007004244fc01281cd062217d419741cd804a44fc2fb81cc83c3001c89f82e906a6008400381e1076b0b541af877b0ec225f456a866304e61c9484541e183c2008400382d506be0eae00a857d15aa074484541e186a60ba4010800705aa0d7c1d58b1f0bf20f9422783b5026604b4845882f03c22d7c034827d06e21d845cc83a107e20214277845b12a202d42858865167a2c4c2308a8915262a3c7e989de88c316441e9445b9c9a1d0439f847718763e7a227c0210712001a1d5c021000e0b541d585030e750eae010800706be0d4c17483ab076a159c75e43f194de450c53943d38da21da21dac2d5078a0cfc0348065105e116a1d5c02107130d7c16a82eb1f690d4e003913f06a50e0676189cc86a7001c1a9837f8ef63cd21a9c021000e0d4c2fa85f7065d0d7641781e104f61c92197c2d506be2b548688c5100fa0cba1a9c2e90042001c1a981cd84a6005416a835f16be073419f812d154a422c61b846c86a70084003831185aa0d7c1888c7f05ee0c54663873b048a2e1c2818fcd065f01ec1d0431185aa0bac0f0827d186e3142175c1d715a90ba60108029000d0aee62489ca856b24543fe42b1998a3f4c4d3429196a23d3a0fac65b0626393a0f6c2d506ba396c17c81dd019601aa014c2d508c20d7c01480250eb215ec2be8ad50cfe422c72d8503026a1c9439f8b870486405430d40258bd21a9c33f861903761852003c021004a00a400341c195ae1e0c61881411ee1001e0038a5d004a00844d081a303531d4452b41a38bd21a9c289875d15aa092c81f8c37004f15a419e4007804a0084013800713e200a450f80211512068c35e89a10da217a435390cf0d09068e5378a8913422a142c88b971326254c487898506fa233c46988d5152e205c4118beb110e1edc1bd8303060a147c6a68bd301d21f140d181f50f4e0f4c28441a3921e254c66485ca800f0084012800702c31af44d0802903462a4c36885e90d4e05820d1c02913421af42fd86bf0d8e1b5c39885e902c305843418685093e092c1298ac6800f00940108007143626840148a270ea2164451081611aa6284a0b0c6a70bd200a432c861308020cba003c0070381037e7198256800f00840128029000e233c0f6802501be001c46788b30346058427090b30e260ae44ef41a381be001c4678027004a00840b088cf130a277c15c8963123e28ec45988831072312438981a31386061c12d8ecb0351068e45982b90e261354624868d1072312c32c80fb0aaa0a1c1f68ad5034609742e4825b076a0a361a68cc8834722cc15c871309be2dec0f98b970a1221944358b13155e2dfc0f88be9060e36940d142879e5e184c30d847904f609bc25b85eb0e4a00da06fc025004200a406f425b86f20ac41d940df81be001c46781ed930a27e20b0c9a115263ecc79c876881bf009401380071166037c010802902c1066627080ea82c30584554886482c3374c859842108922f7c45088a3165a1f544148e0b185e0dec2c789a102bf268c4b1891f1526329c12d41278fda049a06fc021004a009c00388cf01be00a44c2900b147503ae653871281bf083c01480eb017e061c0af886510de2c4c5da87d9103a07c470388030612041406f80470f761e7c311819d197d057e61a80eb930a270a003c0250042208c5f58ca1000e286c4bb88f30052289c2c88abb185e147c20b815f139207b407581f301d20c0c1c48e4282bf284c32c80db01ca26b44d08198800f00940af8161000e27e43828ca1212e2fac4f68591185e279432c851f082e2aec06d8ecf03330c6c024855517aa386c23b81990812020c2774007800e070655e802083471eec3e080450382086a003cca117be0094013815f19422fa45f58e07152e2e142fd85091b7607c4003808d0345099e2108c82800f1e7c423800707fa137c67a88b883e3109431041a399422fac411837b0c42188c59384250d49) (ReplayFast.packedGroup 6 0x19ac2f4805e82c3038401481370b1a001c1a4866b02c20b0618a8de682c308d4467882305821cb40b08e3b07f225141d14349800e15241a483150e96314c28743498052038409b858d046a233c41182c111a6221c8718c5720ed05865228dfd21b1038601481370b1a001c27d80e10a8a2e440df8f19044a08d446788d5102e208c65087b706ea0d240b08bcd082e14d406d83d3860a35048204375940a290450d89b713da0d1461443499bfa28544d889e71ba227fa11ad0530ea641043b441bf8cca068618d8de682bb196c189815c81c300a40708dfa82bf1a044fe40e18052459401481bf02be04dc107858d0342284471a8a89149a289c48f896313462a4c4e18a3b1502061c1fc84e10ba6220c445872d104635243db85ff060a34441d883b30d32038420f8349194d071e5088e351f7629320b0c161143d06fe32d915682bf00a409b858d000e152418d8de7119237ec10784fb02be17040df8a4d14ee2a4c51d8a8118ae220c3968d4902ca344420b8535128203bc43e41bfa10206861ef904f20e641443a986c713fa281c1fc84e1199e06fc74a88d31a921a6434d888707a6115a0afc235142238d45448a4d144e29dc48f896313462a4c51d89f91502057c36481a110463524181861f1a2106861a2883911060dd41d784db1bee329a0afc34514760fe408a81c7152629dc2708e950d32068441c8883116631141ba8df702be007c20f8b46846b38a411a83df8ea627ea11ad073209e41443a9823487a7007c2e942358d8e23bc499897313fa08d450341b593fa307c4e341a391be3db20b0d075137627c46d18a08812f3c342b740298346001c27d80291f4a05842a4854507021b448b580971cc60afc1f8832b1d860cd44ed86071395025e00385450a92025c2c6835311a6221c0da4335951628d44de89d91ac20fe419a8c1e85771a3c30382ba836b1b447d483d30ea229c48978d610ba5025e00385450a9213ec7d2857b0afa2b540da836301aa105c04b4381870229320dac6d11f520f4c76b8621174206d21e9ca151fb6288a0dac75114e244bc6b085d4812f15242a2804d1fe614e407a808102e60cf486589191182025c1068ca882f7134c2bd84f082c3068c014800709f605840f2858d0b6603d429a841707a60afc0bd86d106a6233c4688ca11a26188450f81b515050f4e1e98a89149a2a4c4e183810dae2e4431089f91692226a1e9c6d106a6233c54b8ca107a62d0c1ef8a45179a29221efc3df179a27d461a89be87bf26ec61a89f087a71994310916a83cb13ec29981e51c4203d42b780831e190e2685e8a48843f11d41ef8ef6835729c45458a35137a3b344ec416183462e640d1802902c20afc0d5817b9512289c54989df151e1b5c0bd41ab83563f8a0daca8513ae1a3c62441ab8da21d445418ec313b105861c481a30052001c18d8de70cca0e0473b86f909f6058439b81ab07ca14c48648ad50ac61d74121833e83571cdc2fc81ab036a087c2d785b300222b542b1875d0eb24004719432b94463f6c50e4229a24e27d210fc4fb0a6214cc22180f10eba02147474161800e0c6c6f386651cee13ec39d82db17f205842c685b3219208a4346821e84530c6c2be8ad50ac6035c0cb8af5057a0cac114812087032a245408a77152628ec3038a8e843f1b441a988d11a261d4468a416189f60b6c5fc85310a660f8421c80f118aa15ec56a8d570eb215bc15e8333043d00a60d1816100522e620b0c1610bda17ac0d180070a8a3fd42bd857d15aa2c041b186b718021c9439e826f0c350cbe0ec861a805305842f685eb0052068c00384fb17f204d4197858d07a60e0418e893d1f2e036c23089f91512277c51d89c303e60104235c0bf1d1111861a988cf10463f8c22dc37d06090e062f584fb0bda2fe409a832f0b5e16cc00780ef1f2e0e046c4444f82a203621e9c007034605842f584fb0bda2fe409a832f0b5e16cc007865b0e8a0e0656a875d04861c921a9c3d30ea242ba197c4fb0a6214cc60c84c70add05860d18b99000e13ec39d82dd05b600a40d1832f02c215242a28353089e4324640858d0a261cf456a85630c2a2bd40dc83710701113e16e82db10f2203c43e88b71e2221021a9c54509f615ec6ab8c010e7a358c7ef840f0ade0f647f94161865e001c27d873b05ba0b6c01481a317f20d4c2c690c90afa2b542b186b715ea05841b8829b06560c740dc893d07030e044fc8a8913be28ec1c589c287030f4c46788d31942221c7f68fe307020a1e62b908f14650586003832f005213ec39d82db05ba0d4c2d7857d0d6e15ec2778bf902c219642008286870b22647e94381950a276c1b6cf1115150586197804f000e13ec39d82dd05b62fe40148353219216340d1857b0afa2b546ab856301ae0db4121833d02360dc406d8abd005232ec1e98a89144e2a4c4ef8a3b02c20c1460f8d1310490d4e27d8bf90a6214cc0f283d907c203c46b1856f0af615f46ab8981032e300439f8384865f196c122c57d15aa1adc63141e589f614c429983e11c4215ba0d1c00709f6068c16a85c1048a0cba0d1c0070346291450a8a49149a1b1c1a981e507010dfe13d81e685630a7411b41a9895a10520d1c1a3000e0ac427d865706fe1cec0d48545042d0dfe32b873706fe04d43ae8b7d067e3aa46a5437f8bee17d44b2880f06fe)))) (q (q (ReplayFast.packedGroup 6 0xd8c0b6843f0a6214e42a28b5b055605ea0b6c57b09f605b42f78c0d055505b656a857b09f6044c58b8c0d05b626940b68f7921aa19b412142ab8be217cc0f2416d8e760b6c7bc8ff28087001c021816d0e6e17c42f9807f026a38cc56a416d800e010c0428083055619345f386ed09b607a430b84350afa2b54308819721b62c0c39d856f02da0b7416a8bd5085a0fb42348a4d14ba270c28480e5210511a63a88a4714e2295c51090af13e63be44de44038ea2288454590af13b20cde15c89288557010c012817b800e044c04280830af62b5420a90db0e760b6c16e89a5223e10ec201817a848718ec31b82a70dfd08c632782030c75010e0128007008608c42f885f30bde15ec7fb84ef181a017c01e8da68463010c0038ad50226436c39d89a50462193421887f08463044c0038ad521b61cec4d282db0afa15ec606802500860d8c26c80d7009e1054118866d0c6218bc1f083370ade0204121816d032e0aac13c87610e7a046c234466d95aa436c08983eb0ad22bd413642318226001c56a90db0e7626940128043153615ec1b184d904621fc419b841704861a9431c86bd053a0e24140868d0cda0caa352c24305320a0434686a50e0e1b245248a4d0d82291a383cdaf14ed1b266da86c913b629f47308a368d931b2436086f9a0462a02364ca35229e29ea361c83f1a211a963368fe3144d19b655e866d14b20af4549466da26a0af48a482be8bbf18e410281ad215a3d0a26fc63f12b206b4856446988d2137c2ef8a490d8229322efcc130d82346a234c38909be1d446094043804a001c327804308d217c42f985ef0af63fdc2778c0d007a00dc23944698086001c3278ad521b61cec08989a5086208c431d8203066d044e2bd836315aa15f4552824b02250af62c8866c808700940038043045317bc02f857b1819017e2f985f11c3e21f400d88ad117a20cc860885c8087001c327820f004a15f42bd8ad5082a436c39d82db05ba0b542ef864b04620cdc1f5822904060af420b831b0c72013435e805f008628544f18b4b135908c656a83e10ad218dc57a86fe8453001c327820f066e0fac10182bd082e18e411886bd0372010c1958a1480871a9411482bf008628f45208a4d08d22ef44c240438086400c51740438d86010c4f946c38ea24522021ca571226010a114c2290d4b29645398fb3152619b65928984845308a43368b35057e1a3c5238a7114ae010e4ab8a8f146a35842c889850086233a336c81910262eac5da866d0d1e291c53886819a2228d2336ca5315023e8c28f464b954a339a1a4c63b183a18da012c0070bce190c01284fb08da1cec16e81e51ef218ec31b83490fe2080c265848b0dfd009600386430bce009426d80850bc6184230bc4cb098e18da308c57b06c63a2a26dc639099e18ea013c4db1d4a184a012c0070c86179c30885e30c2e009401346178c86179c56a816121b610044d2873a804f195c35382970eba24c401386888c23184400386430bce15ec56a90db0e7605842078fd70fe1184600386430bc7179c12245df888200ec31d45d1862a2c322e7c56f026a0ccc286873a8b9b132c236856f026a143488f459b82d21792227c44f08c915c62f585ed00f9143e278807c8a1b17ac2f6807e89e30b745ec44db8c2e358c49884da89d73db410681cf17ae244411c44e394a628c453c8e6713a9137e8618a7a89b70b6c19c44d985aa2e3419c812d026a20bc84544bf8032358a25bca4d14ba21b44fc40078ae6001a252c3190fb505360a683ce88ff17a412586a90d1111862a98e770cd61d121e8c751148e3c6c4f9427d8f1a195a0b0c61704fa184a09bc08101060f42003c00702c216c409b87830ae2459c3a243c387221dd209bc00702c216c409b85b10ef62ab432b877502823bec4c884cb06910ede7e78fe482c305846fd8f3300510e061e1846486eb242c4a7898f0f9d079601e80390a7105860b08029000e13ec3c78f33203a05144088fa5071e0e341c0854506ea40c40f24381800e00a43c7881102c205141c784fb203a3ccc7d280f5071a0e0420b85390b5e4324008859b1b650e060148f33173200a43c98bfb0d1a407479983810da23ea48b58f130cd905860148161000d070618b87991611058618b878f17f60d644088ad517520b0c0e04029805244fc0038461026e16bc014878b076e15ec2be8ad50bbe13ac5b986610ec209dc39786bd1fca25140b08a0888fb19840d0446d8bda3b92232cff9067d1186185802887e31ccc394829d05950e8e2be8b7286eb2fe407a8b66869313ec7f9856e823f0b6c6e740e1817e041202fc1b9046500a601480e100be0fc408f8a111c6a2a245138a9313be401c4e1411f81c2017c01481370b1a08d446788d510461edc1ba8349023d059623b8475094a13ba08fca6f143e41d44eb8f4f1375017e0708029000e13ec2a4805f023e28447f28a89144e2a4c4ef9099219a0c548989085057207cc1a185c10e962a044108825174a2dfc57781650c4e08542f18417037240e47c8411f80be001c2a480e1005204dc2c68235119e208c82183150e96047c1bad1331419047e11a88d50f6e233c41184fb023e0d26363875302c1047e50f907513ae282415c8d410766036c0bc853508ca047a0b0c9fb1d86271a02fc0070a92038401481611fca2a4c86683150e96) (ReplayFast.packedGroup 6 0x12b431e459d81920d6a0b6c5f102da004a2b5c2db1cad010e2f880428ac70ae428788b318e628e2287c72d0c0207144fb4185830a0ec21adc2d50eda0d6c137833e89bf0dcc8748f4e895b17c422044a59c720592227c5b50b6e004a01bc00f002600da16fc14f032d0ac600b801905be309a0d1c1a3183a0ac21cdcfe10736235c77a40c5818a1462207c54d17210f462a78e7687730c4c43143b587361dbc0b7856f21d6025a1c4ca1f135a285c509830b13910e068488a08866f15340fb43338cb22ca2185c42120250bce3c385b71c11078628a8d6303be01a420740b3800e12b40dd403b804a00ec3bd814080770094003803b0c921e0c56b8c310dc23d0a01dc03b03c2009201dc025000e00ec2d885b501661934199830b05e50cce00c801108821bdc65542f3804a00ec00380b30c9a193c32185b50ae60bcc009898d11be067c77790f507ae2f8400d803d09c2322443c80d98d1e30cc71588528167009401d85b5000e0364059830b801e0bce1cb829f8ef63d22136c315129903662f982db00223f1c37b85de8167009401d85b5000e02cc2f382ab04da0d2475e8013160e0f6431c82031ac502ce012803b0b6a15cc00380b30ef603640bdc3971e910366009898d033e3d0c87a83d700360aac35e8bfd1c3d02ce012803b0b6a16c42c6800701663dc4009819f1e860aac01e80370dd6087c2aa83b518422112059c6f700fa10c460b403b804a001c085817b00760364059801081b3001c3268643004a03643158aac81b315cc0bd8007004a042c06c8013131a3bb40cf90f507ae006c35e86eb17fa21e20bdc007004a042c059800e82170e5c794403b8076004406cc007004a02ce37a8aac807715cc0128007016617c42f38e1f003622b401e803b006e22f403e807f21ea18f435e8bfd10ba2afc23984a709dd02ce155804304523ca400940438dea10ec31b4025800e00940bd85f10be617bc021813302ee1052021c30b0085017e2f38735086e151410f85350e96042c025404381660364003817b004a0a7c32682f30b5e017c007838d0085017e2f3805e85e7001c05980d902f617bc2f985f1004a31846088bfb06b23104392429f81b2001c0bd85ef0be617c439b802505e616bc14f803d0a563dcc09a874507021d2a179c0b301b2001c0bd85f3004a171463084cd09a218f410380f7862e0632059c0d9000e05ec2f385f30e6e1cd4012858d0b3a167c3cd8b770666193402784a501ee0bcc09a835d001e02cc1dc844e85e7179c2f985f11c3e006c45f88bd10ba20cc4218c8b1d2230ca06cc00701b219340bd85e70ae6017c09a85ef0be61cdc06f8c0308c90366003817b0bce17bc2f985f10e6e1cd4012833309be18cc266803d1e86171409a84370a5e14ac23280b30e960d0c05a82f302a2036418d83891b6a1c1c19b8df111660f445498a27151e28ec68e89de87130e241e88a7715262a3c51d8bfd1501137e003817b0bde17cc2f88737004a0a7c042807f026a037e1d080de8667001c0bd85ef0be617c4012859d0b3e1364220829f853e235c199863c853f137c7a1863d00fa0a7c27844dfa18e0a8c28744d98aa211a63c6874482f70c2c0bd4415810201ec16e80de848712ac20a417b804a090c0038177008605ea1a0c82f067d090e0bd8f3302f600940038043071a158c7f890c709b2133472981ae842f081c854417b861605ea0d7c4cd09a218da0bdc025000e06bc234817b00320b6c57e8b170ad60d0404081771d621bfc2ef888f09bd05ee0038469004a05ec28084fb1dd609f4608417b800e06bc012858d1d7a085c04085a30b6605dc08986ff0486394c32786430c9a105c0bd85678df22932121c025035e085c2d985a3000e11a403d80810b1a1bfc1218639082e10c4103824502f6297453b8a93193228ea0bdc75114ae2fc40bd8a46842f001c39d8469004a159c318827d0cae171439e82168c63001c01284691dd63fc42b985c510d218462b18af515a912b625690d28acf15cc2b34341802209341a08229055219342208caa8acf17147bc834881bf037c1a04299853a0a6431c41af804a001c04290a9099a134431b864f035e021404187391fa215ac75a40258ae60092201c9d314990cde6c68a80804b0c2c0124129826a0cda012c12908061cd400385f30be201fc09a856f094217bc0428083004a0d8c3928c41208d100e20182db0e76159c26cc2db0af62b541b1842d848e0cfa201c02502523f44234873b170201fa19bd10518190cc65138d4313bd09b62808503055508a61a488d7132218e2094c00704da193409485e7045109b600381290bce17bc2f985f10af62afc2778c0d006e00f4239805e82530094003846904da006416d8afd162e04a419983310c9a11044ac863f026606b4601833e86630094003826d05b62bf409483330c72235c1c7813306610cce15486fe8663001c012826d05b62bf4094837103d208040d6833f0686100c5498a27066e277a136c46904da14047e68eeb00f63ccc1d0426d88d210b439d83330ade15f41988eeb07c209b415482a50c7d0cc61988f330c9632bc03d8e8688d3140c855442d8556140439d83330afa15bc32583e1048500961858024855700ec01e863a804b001c021802482f729c4545868114f505b621d8aa080873ba40a24025800e010c27d80250af6)) (q (ReplayFast.packedGroup 6 0x10e000802b0aee19447a18be7008610d4091873505ea2cda024c73905b6012403f41238be6080426d410b94b628944fb8ef9138100fe2bb802b1a4e00fa084c04915fa01fa024c577048605b2013c02721b62b52013c02b0ef21bd40948049021211b432285e71d7a09141558401004d0426024802b0ef21bd409486bd1a4e15dc00080770266168c2b78b87012e183c39d810b02122a42085c2f50fe10426328859e80ef1bd4249404980561de437a87751a4e0004024846d0bce124c09984150ade2b541ed87590eba1864137833c809315dc01fcc5b149600e651c83f914fd006e0cf898d002600441eb90f510f22ff400d4001805615dc00080070dee2ab2000c02b047a000452d810b0de62c7401c85e90d4e3f0a01cc00114b6042c3798b1d05420a6c015877100ee283c512837304062a4427d8577149629d40408123007200fc5fa8531093a12144658547138211cc3ac8da305d627da01fc0390056080c53a800114b62a4403b8a25141e0dcc0858123013e13ec2bb8417021214cc06d8565093a232c23c803f2222277402489c1030e319a084c03900ee00ac53a800114b6080c5488a25141e0dcc0858123013e1bcc58e829b054a151c4e0823313ba40dc887403994fe00ac53a800114b6080c5488077144a042c091809f0aee1bcc58e900f0ee202040428cfd0886157459c810d01de042408780390736093c4ee868d0d5e1d6c0498562824729fc2bb86f3163a0a9452585ef19123f0c20b84370d1a28e41fc88551a21042e80d80778aee292c01583d513ee00041cb8779053a0a8c1168a2502162a1c0a48a8d14b613ec042812904062a4453a895f12360a0c04081a310d620644428d7700ee11b44448ad522360d8435c82811472076427089dd052a05fc2ea4077821615dc5258a91150e052454686bf09f60214094899f12be020453f868f0c0e28e461a911b191a270404b807d082e151c091824d19b601dc29983431146036c17187cb11c1068e015810b00020e5c3bc829d05462a1c0a48a8d045a296c1018a910aee292c53a8d1315de068c7e989dd15aa0d8435c841285d7327436a8ad48467151c231823704660bac19042f5919612742278f2308dd0aee4ff8a05140e34444fe42039a4e080a0d1c397163a1af4042802b029213ec094810b0102188420b8b390a62323407a832b0cce04340878c790346276485882bb13b500062bb851b05ea0004010423d872635ea000c02b05ea080c0008a25045b0e5c6bd42038dd243ec1d1400185ea146c2bb802104060bd4141802b029229d45488a8d07aa27dc000841d05460e5c278857107aa2a1c0a48a8d0a360a0c1168593047a277488089f713ba257c48d8b45175a374c14ac2b90d7e3f4c03a8ca11992448a11eca8d041e091414a422d872e13c42b883d513ee052454686bf12be246c1418d53047a2e5c51c8bad048a27741168fd300ea22846648d5a845b08b41bd4001950e2a4435f899f12be246c1928a7f0d1e00042c9858f153a1c244588d6d0e1a1c3c15b8ca7092a374c5ab88a880032a1c54886bf064a3494000823c87ab0b541af842480032d146e98000833313740cc43a38efa0f5414d83a30e55113e24e8f7c884b12d456a441d872e1de2122c65d04890f56374877d0eed0d1e71e8ca70f860d1c1d742f580563ca40858a0f0dee0a843b88755151a17bc3ac8684840715dc525403d85723a6a015c5770b6a16dc015844f11be003c008803d0406001c01d8c8905e90b1632185e70691080e3e6802b805605242d88577004200ac2f786f304060a842be8cae840700ac2b0870a81b3271c7ee8e72805700ac2d8857701b200841c9861081b33704015c5b50aee03643748203000e00ac3c18649054a0a6c5d9863d01321174603420381b2080c80d429f858a27a2101c3970dc5045e63289a681b318cc2128577007641bc32b85770c6600ec00385b10b1a03645388a57144229ec5058203053e09b408b429f941628844f9829f13b21aec34589bc840729ec2d88a570aee00ec505899712ae244c00382830b6a163451a820313b20ae414f89f306e61074639868d0ef6347c3b0429f85720d140e28f5f06e20a7a06cc6330aee001c2d885b50076195c1ea858d01b209b43aa8a0513f6280465889aa8cd338ac639441d916622ec4118beb0f6e0c141818df90a3e312c07481eb083a2a7a1eac0d90eaa0f52325c34512510f5632686f70b1a27ec50089e1140e1a3c1ea8f0b138e180415c888d112e2ed4403821503d2192a1eaca010b1a32b434589aa81b3080c4bc83d50eaa281450389c709c2036232bc5770c66109e01d8156884b15dc00385b70b6a190c2f38229053d080e327820287ab1d544fd423d8d7e34942128427133e246c3694001952229fc3478a870d7e267c48d8ba5114a106434b86950002015c3e4885f101a08f41ea415782ae27fa319c6332035192e28f84170c790f5633983d50bfd18ce1cb86108c6329bc5178c2f14a118ae307856e893312644b741618c8a179c0b0460f898e0f8404b44b5872e3ee21eac4b507a9177e00882f585ea1d5443c44738cd2012c2394131826215ba2d9c781187d074e2f681d30c29093616d8011049a3f1c19c45af872a3bb22d1c5f10be601ea2cfca8d14fe12b64ee8a251e4a27da0ddc60f0375080e37b82030c72) (q (ReplayFast.packedGroup 6 0x1164002816115a900162bb80030076105c0158e7b0ef61dd40038aad0dd62c1c091862f0e8a05bc3158bc10a0211046c2800508ba0dc435e8d27001a0084833402785222752010d0590eaa295c6478a20801b28145008a0b141a27ec50389ab0d1e039477c852313c221dc2d08d131892271a002ca3d13fe20d400690be800700140158021026e00840028a75000600040158493141e15dc525802716721f4c07881730916270458e86790262289467489f6804f283c013809f092615dc52584fb1cf628941b9803922de455c4fb81491b46270201cca0f1cf628941b98417004e2a1c24990f9152215dc52584fb14fe00e435e862111422cb46888a39029210bc4e081311f7d00e65078e7b144a43e40138417222227742bb8373013e124c52584fb163a1dc40b9900f0a662b543ac875d0886151c6be8463138222241068f6d030e08cc19082ad04ea0b641d982fd107202d47354027892643e4548857714962e7437585ef02e6044c59c85fb082e10dc01c86c3147100865468c9f000b15dc5258a75000613ec000802b004e042c5468a25000a2a44024846d004205fc0b68b39150e036c35f80890902121c26583630f8e417458e8725026a03bc1b88257033e2702044c4fb08da05b4543817f0a622ce40418a91144a15bc2e780a1026a388458e8737191a0434087911f147206ec2758e9913b9008600184fb08da00ac0008005004e15dc2498129032e04cc7bc856f167214c456a808901e20082002c77d000901260138a8d14fe15dc52584fb15221a3c0cc8b3902820124543860721e628e2024c49301b6042c5128577149613ec711804906e22704710882d0ade120456a819f86b627dc1848d450fbd050606d810b144a15dc52584fb07322b8c099814101e21af42b78b87138211ec3ae89f7067a0c2411d87e1114a19ca0ccca91004e2a342bb8a4b03322a1c0cb8607086628e20ccc4fb087e10f42498133012d06562f386410c6d05fe27d84cf098e173c58e416d887e1bd47c64109868a0ca2024c4fb087e14c459c808301de151c0248108824f416c093413189f640cc2e0867b026207920a4c0f11cd1048e27d817302de18ac59c403f940a282c5068a0717fa27f2010c1610ab9000e0158003007e04dc001803f005615dc01080010bde05245ce8493201e0dc43758a0f0aee292c87c8a910226048c4fb8a250bde05fc0b64113822629fa0bfc345175a0b944cf895f005905b6410883706d2377c0f489dd0c723d2c31f402d968a2eb4016850882932e7437585ae826f1bc433c9116824f290450a89e71ba226c2091c55b2065044e35391030376065201fc003000200ac013c027092604dc1cc8113007d009e37880270ee1044e0998eb1022601ec33e84f0804f122456a875904961a1a001c577004e00ac001802102171e041e140eb9cea3c5a050c73b01d615ba04dc26f04ad000e01385770042000c8738a90800b050444f400380560004013857700421c140cb84b114b62a1c5128a8d14ea267c4af891b000a2084439889b1162126c7e989dd000627dc1af82d50d7e336c1158be903e20284721813b01363e846c188af2079000e5468a8714ea15dc525849b005600043828197096228944cf895f1236000c437881d1aee0282075c1350a19028635f817f0456332454e870d0d221f0a001c4b11ba6126c35f8123000500162bb8021174a2d1405089f70aee292c0758a7f0a1602d456a81dd18fd000e35f8d830606000c00281f103f60fcc65088b302fd03ae347860103722b9c63f40a1968a2a1c35f8a2514b615dc525899f1236028443b887b15de20a466d822b17d20dec6dd8e428143296c2bb8a4b168a29d46e984b1150e1afc0108325144a267c4af891b0056126c05085fb02da0dc409388251a262bbc0bf810b0456332434880ea824f2eb45a286bf1b0607c44518ca10f6e22cc0a440a1974a1c144cf891b14fe1064355869501d202ec3d581270141065e37e803f092505fe15b86930e1d05b63bc8ad50a12436c1f685cc829339b45bd8b85093606640858bd30d22329c02b8713076621242e4850916220ff2091cb7b170a126c1bc8a9d02161a4469b410b96f62e14387870d092e329a01fc3990ef1009e000802b004e1e043ba8bc107220e5401f4077806a00c42918942804f2a340138c9e807f003c00985de804f00042bb802706e20e6401f85130bce1dac7768f45008601dc18f812314ea042c5254123809e155c740857d032d01de2bb82d506be3af42808fd103aa145463f82f703760c8c1c386188087191c2f1403f804e0e6400080770056349c54881230056349c0138399007e010c2bb8001149605b453f82e107320dc4192891b12be267c53a8493151a28944ee84b10d1e312445988bb0e5a2a5c3db86950c0239b4130814882db29fc091802b1a4e009c1cc803f008612b454641238056349c0918a90829335e41a882af075d048e0158d27004e0e6401f80430aee00041b88a4b1236257c53a8493151a289453f89dd0d8a1a3c15c814905aa0d7c0918f3f0be60d7463f88c305ed048e1af82d505c210d425883250c7e1cec10381ad034a048c19f8c7f09a602d426a84e50f421c5437d83fb116622ec12e8a970f6e39b46bc414993ba0ae44af891b13ee143c72e883911660d2c1a68bdc824715b42408363067d) (ReplayFast.packedGroup 6 0x7f407985870aee1d7406987370bde17c42f98e930a32417481c8b0b087e170c26b8dfa81a714f4279873b02e206bc2e181750a6a10f42088519014e034a0b8c53d09e63d6c585843d015a104406940f3836208cc06f85e7124a1d6463140df8a7a06c40d082330f1e1dec0b881bb081610141168e2109e624943ae875903b2074c30a829717f21cdc0798dfb08ca037a0ddc1b1046624943ac832e82e314f40d88b43034208cc3c6878f0ef6089427981710a3215dc0698587124a02d46e58015002e028c053903916161cec20b8f2d0b1a17e46f7820d144e29dc4e189f91422061c0d6c3451afe31120b8c1b1034214f45a18233044a06b40eb8b2108661dec585878d0aee170c0b8839f080e0ffc3c781bb06c6068c19d41bb961616340eb8b21082e06ec106c235119e32843a98a0d179a28220d6c5770362068429e8b43046608942c481d7080e083429d8e2107fe1e3c3bd806b035a03cc056800f04561d74232839c835b388406d81d70ef61e343c7853d09e62fe43ae822f035908ae06d877b0f1a1e3c0568e33035b090c0d6420d81b61dec3c6878f0b1a05d407a85c3010a1d741d08b5b035a08d4467882307a506b65498a2714ee27e45088e3518da2e6c0d641d78a7a08ac10141b18466089432d86650c9e06c46d589250ef61e343c7853d09e6083429a853101b603bc078858d03ae09143688353119e23444118d13049e0954130824d08b62872130c45b1435095679c8304849b093463a424f88b6284a126c68f215e0c12122ca9314ee2a0451d82451511075e2bb8065154a33042e184c91bde075a122c4e1151e1b5c347870d116622e43968ca1110e17fc2258620841b01a43bd878d0a7a13cc20b8ec11c2e03142bb8759041a091411e8a9314ee2a0451d8a89151e138436b83a6848b405c81f83e517f108f63a88a6484770df450c422f85b610b2106c5770ef6090c53541d789e60ac480b8bf88363193c119873f0cca1e343bd82250a7a13cc11d82030aee24943ae87590772412439b81b1161614d42de8ec10d0637ea0d8c23b124a193c29e8665040608cc39f875d20921cdc0eb84f3009a06c41dc89610f1e1dec11280db156a02040ba820d1eb608bc20b8fa7047a090e3a98036847b2a4c5448a8f1c6a3cda11dc64f0cca196c115c22b045b14f4279822c846714f427983371ad21d241e8865b0c9e0c4c101822b045b36fc585422b8456020c0ba8bb71eb508ae07a80170b0e1042112c6610f1635a2101c4f30a32034c0518017161641f429a41fd9ae62ccc67980f30aee170c26184d104423da2062c54f09f203120fdc6991d8907c6357825e83cb001c53541c797d633ea0ddcdf5142106b651383451ba20cc434589c283470b742b5419f902e30a4526419b8f1a06663b0836104bd065e56e8c5d21c905fe02e8f5682e7193c3a3416d8e6e1ce41f541618b7e00042e24157895e162a0a4c4c509a217920a1c4f709f221f20a0d0e114d5034606883150a9e053c090413783e62b82098c5c714ba3374651401f90d62d145d5888108ae007c2ea412986ca1e3c3b0411994d62a4c1d289df149a2a040138a3b0b8e00a408c812390d614245264119992a17bc6898bab183e344435e84170d0a1a0c31f855b1f5e122c81988de82271e343b0810f8b063272086c10b10fe001a085c31714d6009471a8a27062627e4526831b138628441a28ad114ba27e451389c3149a009450883451852204c5578c6d01b62cc411240d7838e1e3c80e8577000e29347aa8b771825011e51389c3030e03944d18963123e44fc54980d701422844637832718ca20844138823016a163c2c98ba50fce1f5444388390206148c12d8f4f07621f4454e89df0686050c3df8313068e011c17f8ec9089a06e40ed86051501035e71a80a18aee009204fc03b14d501ce0fe87f70ff61e8c039858f0846147a044c5e90d4e455c04484cf0c5e1c047609056811317a4341868507c23b0424f86470c32069c4988f7909fe3e3a024c007140500fe0008a02807317a4354861903ba075412a84a100d500de2bb8a02805700046fd4027949a0b4c54040218c8e38ba00dd025173d003637b8770800315cc00040058c9e3212001d029211500062bb8003000e00ac3bd8aad0eea1bac006800502460002002c6430bce30042bd805d16f1000600680050aee000c003802b0ef62f0469380010e721404281807b160615ec0108ff709de369c00d402195aa0dac1d5401b8aee000c003802b155a1bac3bd8775001a349c35e82f30002140c280807b000a2c0c213803b007e0cac027819b0e6a05a40b9837115aa15f412e80d702320c7408d87430c7607a400d8a7d1f92192c4f7401b86d22084412882710462d145bf87d510722e146768509093201dc73687c107ea0fe43cf8dbb13c9000601580030ef61dd4006816f05e600141b88577000e2ab437586bd1782349c01d8001201a0ed42b78ad50cc612741b587610d1a006c2d08da68037055c01f832b20ce006c2ac87450c9e008453e8a53004e26e2010c7550669006e18a82ff016a142c4358d130eaa3452006c0050aee000c003802b155a1bac35e877b1782349c01d8001001e237c0088037058a006c326844f0c761cd478340058aee000c003802b155a1bac3bd8bc10eea2c1c317812302de1d1431585010882))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc2c583710722053c1e782ad0592298c53589eb14be299c363835719ba2b245168af31d2a29821abca670d8e04e44688d131bca28b4564874d149e0d5665689b486a7279461789e8839b0d5c3c781cc86a30cec1aa814b00d50d1e5448a2713be4214508434184a640aa155c535055614c210bc21705e50cd61c782f28657140c280807a80ff193c03ec78f16d101ee03d807f00fa0bca188cb7d02962a9464a42f78ea629740008a4e857f26cc4e78a2b147a325c52942878002299a11ac753046909d60188033060d09ce3c487851922091e17985ab1e0105161c88144803707747ac85a7003623147f081f7a20e13b20eec1990357161435b412f96fe2eac65a8c7d08a5032e2f486a70c2612ac5bc40c7818e1e543c680ab068607c4614881b16ae204c55780bf05c2171c49189fd1426032c6378c0b08d104ae2a1846881972abc07d8507124631bc6058749063a193c0038a2c818f1e342a8879503ee03ec17080b1863a1d22055c585189902a650c8aa313a1028e3438ac50e5e0fa4274848c810b1a1434385830bea123200bca53143a215c50340159fc21dcc268877480070d7c16a82730f1a1e3c3bd878b0006005400b80c70c3a02ac13a80a309f2032417b82f911da393439f874100d214642ce8411025e129404283a0814702ac13a82730656031c30e82bf00061dec3c7878d01960b541af8335198e02a405184650e76091c1d0808309ae3e2c29985451d4d02ae063861d057e000c00a82730f161dec3c7878d01960b541af831103ba012c05580b108ca2e340d586a70bd22f2400b80a905f21cfc3a083a10c26020c2528b0081630afc0ee80ab04e61e34065877b018e187466e835f05aa0c4402580030f161e3c09580a501620be439f87410b16129c2558479179239141a98fad119e234c5f58ca1110e0a1c31840ab81960d7c16a83110096077415f8003002a09cc3c684ff0e762f240d5812b0156029417c8c7f0e7e1d04306858b094e11e47cb41ab86be0cc41e240c7857e000c16a81ab09fe1cec06385e714c5031e0d582d5000613fc39d82bf002a09cc3c680cb06be0bdc19a8cc7018e0d041e285ef14c50d06034858a866b0afc001801504e61e3416a835f11da0cc603480650b150bde13a800309fe0afc139877b0f1e1e3416a835f19a614f4069839f105e0e8419f808501563a720d5c2bf149e09cc15f878f035628620eec00306be334c0ee89248357032c139878d0ef606ac15fc2730ef6028213ac003002a0b541af8b87014a24644764247949e06ae52f8a6b11d226d209cc7690d8e299a06ac23d14d5000e139878b0ef61e3c3c680cb05aa0d7c3ac80a111f2000c49285890772161c125826f048e012c17b82fd04ea0d1c39f87410a2204e430d873b0106135c19583e50be213bc7ad8471057e33747d881ab088e08f45498a5d14761a3c57540038006069c137834701aa054c19882f90bd61cfc756861281ab0d1c06a806b05f223b4255873f222909ce19a82730002028219ac35f0ec212bc0ea82d5002a0cc4626806b123a029458a433180ca054c476427386be1d8425781d505aa23e4139892500d6000c0a981a711d9032e16a835f062a390417b82f90076032c061832f04de01ac19884af0ec10cc616a835f062a0be406182f71c8200ec065832f034e0d1c137806b0f1a1e3c3bd83350682337409c808104ae2a9424185f50d061af4198823b0ed10cc64678a9705aa0d7c18a82f91c8200ec05a833082730b5409c846507422e321a3c07f00fa01ec007434185aa0c5417c80c30196390401d8549068201fc03d85c321ad0d0616a84fd0e762fdc2fa80f102720f12197c2d506be0cba19ac77b062a0d7c720809e8663142c51f432b8f1e0cac50c432f9e8e2d7a195c78f0aee0caa196c4c302c90cae01d8a1883ab0b541af876116561adc35c814b205207541e2432993fa28ac63289ae864f000453142e58f0e324478182e5072a2242191cee11b3235ba190c5a700350c7e1b5876086071a9c2f48dd885eb191c2f3863a83e307c40cc42f3801e124a175c4211e6d004e1968628802315dc003400f8022004c0078cf90022003c009850710120004012907110150b96000899885c701941258cae854f10847988bcc843f10dc77b821f00320f7460b863b0a820a9c62f42d382ca131423b42af86e23d3a155c52f02ea0d220afca3b0a0e171c0af802514590a860008a2c853b14f418a80d1019e0474090878f167d0a565fe86c10ef629aa148c5e71a7a0a0e33a863a84eb12ac17e90290a2e162a130ca5d1386289c6328a1084ab1794127c14f0325093602e81550bea186425583db0abe01aa122c9870002268a121c2b909c201040c385d5110622144008d491a2632d422a861f1bc908d6513822f80022862115c883044b2fac645420d9e5a1a0a0fec3df144d07d60008a5e83a70b543c5835f0ec22dcc814814b068106ee19f833902de3a1a0d8ce350caa41020b8cb05149d03ce07981d519dd03ce3c580f30bce1924642874702e20f641f18bff05de1cea0cac655060503ce2f3864905560b640fa80f30f161d140b8819508b234ea0cacf670882065410384da832b0a6460341718bce1b940ca40f38c92179c15584ff1a15037e1168bb7010620b2069c53d09e608cc3bd878d03621d2c0d08b4301be) (ReplayFast.packedGroup 6 0x51c19743b5829e13b21b3cd971786058c1ca82f286a312bc02e8350858f097c1b382c685070a0c31b415782ae1d821b0c78f06ca04a462686af06c10ec605583af80ba044a1d5c00114c1006e3bd812b0a86196400d432386460932196c319031900862f3802082cb0cb40b285310a6e020c6ea43a78a8a196466184371b9213140b243a3a10a298a13fd1530c2e09fa1d0c30f1ea905361b28b730d6a1c8c0a68092873f35543b041df8bda077a0d5c2d705b201ea087c10f0efe06aa004c1d50d4e2cac0048155007106ae0d58760861316ac18441f791b23d642a185a706420c145e181f6873b179c6b18747063a361414881e108763f5a1cdc50508d90be666382f8870f1dec3ba8773223a13440b043798f1e2dd21b5c79b16d10da62f4869f1aa10b361e483cf05360b321b0c153061e1684049424d8bd21a9c595815500d609ec1268dec86bb0d6c2f4803b091a132c073890886b717a4344915301ce24c21abc5ef0c86455c14b86a70006184c24f80e71bad0d5632781a0864712842558302861316b417942d385ba01ea0ecc5fb0cde1cc40ec82e1039f15dc0e741d98bd20b4c3098615081a07642c4806a85a717ec3378730839f17a4309861522a624c40a1c27f09961a120a0ca8102820b847cc82d282832a042f48143023e2f2416e807b080a184c0a086a88287050c0e7829685a717a408f8bc91ac60b74202807a859f136c31d8d3f1fae12fa164c6dd0dbe0bca14cc7c51b52396214ac7b90f5e2b62146c2d5067d098e56c89d084c31cd411cc68509961a220cbc4ff09fa01ea08ec54f062a033c08e412386322d5208ccc1f144d042e06b855880bf27e428387050b8e042c51d80d70c9a09b42a284370096017c1698636821727e42838705144e1124270810b0582193c32189df1502009c0918adf1a2630cc4298a8f0d1a0462085c4e10892141c513804d138634bc4418881110a20046a48d130216009c71f410b93f2289c38286430bce042c4ef802180420c4c0ed86b904720a64167410b8572214c346832281cb37cc0f240d781ae37cc52640d78cca09844fc84d914ee141c06b831b062e042c4e18a270a8a02fc52e819701ca06c4290803b19b9035e283866504c2136453b8a6b000e00944a680d684c319941898003142209840b9874f0a9a001c680426184c2103c52642618f1a29dc3c7831315922974283826119ba00a44a6804684c30c4c283878f03ca2534564800304c107e6189854b0aa61cf412f858506d6449418f41bf85ba3afa073c03b000627ac01d80e714bd04c6564804c81cf098c01d80e70ef61e2c1648003026229ac1848a67136a02fc50c8187128e240c2cb823b1b020d341a5850b10de2d143db888104b64462098c263017200ec073877b0f160b24107831b037e1524464887f14c229ac50c8a67145a298c00fc6c709c20fe474a869b0d32007c28440b98076039c3bd82c9000602e451f8cdd061102e601d800313d60c6c073877b017204c44a6902d0c9e00ec073877b19ba1d643c58a5f14ce07e42f38a2d052a29820fcca2d18ae220c3968a97186614243a881f8826302e401d80e70ef61e2c52f868b0cde04c4516416f867e0ce40b783a0817300ec05c8a3e8273128479640b980760b24073878b0ef6297c18d8cdd0eb2240c4c38a1914ce293c5358a65172e0df41aa8b45175a14241f68139119e234c46a882317d6221c3db851f1622315c6a685cb17a612cc05c884b085104e618d837d06aa2d1409c8a630c9e25342f7861305190d565338881119a315c09c8a2d129a298a073c2630076000c16480e706b60d5c01d8a4f0076000c4f5803b06a90d5e79e835686b728fc73c830886af098c073803b06ae0d6c3a68e7914be0c6c1ae8a2c805b2d141b0802d0a150d76579835d07f214244328b45176a22041b48c2f14c50da662b8a5886bb294c53e8ca314f104c6531823d02622a4a1adc35704c60b2401d800306b60ba452f89b513d602fc50c8a2d14c6299c0c38d2f09c2220c5dc87e3102e32841fc81051852298422683431656336c532435b84c6039c164803b00060d6c1ae89b4805b1a3467f802c86c32e945a28f0e86bb0d744f48c2b142d0d766568cb113c50d6e4f68a51195a26da1abc03b02e60c6c13180e70592000c184c9eb1432297c61589b4860b2f0c0b18399072e0bca0b1cbc302c5098e01d8a3e82c71dd47a480ff8b760bca073c03b147e1634164803b0006039c3b887750d7a0aa41b8839905e612c437a8afb0de2098c52f89eb01fe058c4da874d088a0a366848a6082c72194435886f16262abc5da8adf1a262eac40e8a67136a1d342228fe714c201dc7908d6d22d60c143558bd11cfa35dc72540ff81f602fc61a8a1910ca21bc5a28187155e1f643db888114ce03fc13a8fe902c5098e1748e7906ae21bc5a287d90f6e22041ad8a67136a297c50c8309030e3fa4018816382c60ecc3da85d504b6098c146435b93ea26a44f689e31a5e27921abc9eb186a26d2073c03b14d600ec164800319ba27ac52f85970b2a286411d80e714ce3cf44da8d8106861d84350823c81cf08ec1748a2d1432251c4c3890309c20d5c18d89b5017e061c6c08d2d17720d3444583f701cd0d5e5168a190e922bcc2a48a610f6226d2164c03b0006106c18b83590f4a1e3c34684af1eca)) (q (ReplayFast.packedGroup 6 0x34c00880950c7634f41188b0303d2065c0a3804d22ae008401680610a72189403d85151f1602b40dc8c87162e01da04ac65b0256025450281f51b610256069865b0256068421b85e7087a14540dc81db012e346404c9157015244dc0578cbf13c20dcc04a8001014502be4d48c3d135502a601684371036221c00880a9141a27f469789aa815302640548b070ef616ec3ba8371000227ac5d688371ba226d2054c1b101471d4c7dd4099942a279c4ff83451eba049a04bc43701a6179c32d843d0a2a076c0dc885b032e01ec21f81a1025607a410e8173031a232429583570ef61cec0df80af012e07f403bc077175a28fc4da8095997e27aa03bc8211b5a29aa016ca21045e00b2030cf7b218d00b63a88a2680530b647bc8282802f1c2c69a8177002a0582008c0110052197c5168061013200a433082230cbe013c04a80a909ea005c2c6864904b202c4008878b014600b45ef86bd155a01da016c09900521984111865f009e025403080a909ea0964008802c80c301840088b59147d02a604a84f3015102c601486490022298a04ac09501321e2c7a6409980c2004451f409580c2004404a8259147d025600880290c92298c0308011147e00a4008866113a200a432f8011145a00a4324865f0446075c00889b506160bdc5004061802200a432f86610446141c05882ab012a01843c5819106320b1a04ac0b1013200a4030850700221984111878b0176402418c8cdd012a1e943b08343041102ee11180290cc2197c058850700220aaa058c02900c21984111878b061e0d940a68760812b1acc3918b19012a0f3a04cc0290cc201840a280110f1625b405882f30dce1dcc283895d06622bec26480990bb102c6014866100c2141c008865f04461e2c12b83950e2e1c7c145812902d60f3418c82aa80c300443c580bb0416018400a81170f220372030c0610176082c28380290cbe1984111878b04d6074c2ac80b080c302ec10580290cc2088c083826b03a6005c2c6806115f60e641e041078176041c08bc011002e16345f785d8820f02ec10580110f16174400a80dd8782095c36d85d881770044014865f145a004405d800319c902ee00880290c921984111807794c227445318a6b143227ac0f980771b5902a62a7802904461e2c66a8749002e16345858d07020e14642c38e168147285c5298a2b139e2954500908500ee3d344f440998d42037200bc0110446005c530407584e209dc0514017805219240088a630f16088c01486610c92197c00b820b00ea026405480bb126e25dc4e481f3032a27ec1448259049102ee04c80290cc2192400b820b0cbe088c05d89df068e421412c8027214902ee00880290cc20df413140a9802227aa04cc01113d61e2c11180290cc2192432f8017041601d400880290cc2274403bc82515de2dfc4108ba503e631ac0e28deb089a180a03aca3113ca272c5098a33147607140f9837d1b5a0a54410868d175a262200bc0110052197c51680110446298400b8259005219243308075140227a450b89cf027e295203ac0290c920044531822300521984008801704b200b42108c6b13a100b644d8bad13d602a450140178052192432f8661002e28f451489cd148a25c483140178f160264014865f064a004400b80fb0c921984111870500ee24ec47b8a3113ca272c4bd8a13146607cc14483fb005a206440d8adf16fe2bbc5ab87b90566188c3388dd30d3900b61fd81c500ea35dc173802d01761ffc14c40778052197c3248661044601dc878887715de138a03bc0990052197c19286490cc20fe4284886510d62ed45d580771e42045c61783530512273a08bc02907f2192433089f117b6275a04cc0110052192432f86610446026408b89ff140227f45658a08822f28fc516809914c62b2c14f8a168133281c5298a3114f2332c5678c2e802300a43248010802f00a4330831d0f161d24014865f0c921984111827b0ab209ac00b83291425005e00b8099022e26a44d889ab134e34e44d64117991621cc5d6838106160e2408b89c684f700a4324866100f2293c4e889b50616298a12cc78b1c2a2e8a04cc2bf13d100a601486b50f162e2449280990e32096410587730ee2095c3a383bb0536058416580e70029096601486a10d6a2b5406a409980521a8435a8ad5124a2e2404c80e70bb1095e3b981770ee1026612c878b0e8e00a435a8b8904f6082c1dc80991e4e095c1e0c2f302c21ba457f425796e6053c02e831d072a0f2a04cc78b04f60ee401486b50d422e2402e8b7301321ba41798ad50f16095c3ba83990bb1095e0bb82568773227457d42578bb2052c4ce833b0366095a13dc0290d42088c12c86b5124a2b5413d86a104461e2c3a286b5124a2b543468555047a27e44ef8a811f96100a1afca2d184a28fa155ca3f13d629844da8a2d192e274213dc23d0acd096601486b515aa1a8400185d88413338c5408a4d096e2d8481140298f161d840aa8745041201ac58c836304ee1ccc2ee848f0a9a11741cf800100521b6401542098f161d1c0aa80690412160c2c384a707820fc4073825906dd088e3c586530d6209ec3a3876102aa09dc1e0806b0956129c4ca822307e109ee35886530f161ccc3a287610bba08240aa848f00d6119c13d8994828f151432684371bc6134415540a585aa0d7c63f833f014a) (q (ReplayFast.packedGroup 6 0x2ec270807881eb0c6c0b940d78bb203543bd8077001a0e5c1848abd07320bcc266876f0b1a01840088a6714ca293c05781730c9e0c6c31e817103d2308a006c775178200341cc82f2817708ac2e940b98ef60a12057c9d1000627ac0578a6119d6225c3db8127143201843bd80b9136a3c9435e82af0ee502be03081270ef6000c05740b993a2286400189eb1b0a28b405c8a61015f035c05740b985721a3c3348cea815f190c1cd839c80ef01dc53240a9857207cc07a40778152160405485d9000627ac06a80110ef6049c50c8a6714c61afc55e80af13a201dc574833314c102be531877b00220f4411980ba8153176406a8127143200443bd8a6314ce02e451f80a9015e039c008877b000627ac093819b022a25f44da81310eea1dcc7ac858d0612330452782a319360d0c19e4131936a000c4f5877b06e20e641cb819305e639c40a48d030a86293a093c7a5072212bc0e640b98022299c5328a630d7e02e208ac68b08c103d60e28ae9042a1af43fe8773155e0dc456c40d7924a1ae470840b98bb2035416e80d70ef6000c5338a6313d6286405c89d101522ba451f8a6103ba0ccc03b8abc81af1e941c883508173298c06a877b14ce02e451f83d10466160405dc33702e2293c1c38a2d06e20baa05cc5d9000627ac53180d50ef6299c28380af163e29840df868f149e03f451686650e9a13644da8abd070e0dc477c40af805a077405c40a993a21afc00189eb15d23f4c530889b03ba2d1455e8077186a36244da40a38f1a077203bc6bf145a27441c28c1e807313ec00e90090ef613cc01c8a6b14c6274411d86c7159900e601c8a6b0c86026411e4039947e29844e889eb1cc228b200dc01d201200742a480a3003611f473b878d14e5006e05180390c3a00742a484f3002229cc51189db0f1a006c03b836d1525028e00e854909f6028c73b878d14bd028e27987050072187400e854909f6297c3c6846100ee07742ec40778e8a0c8c3354039803a13ec01c835514c500e627d80390146004453384fb13a2006c27d80771431006e3c6812b002207dc00d866a80ef01dc09584f309f61e3405481dd0c864482054c0a9004e2a040e28115068a28447b1825e81530df43a980a9068602ac12f8f63213a44e2054c2b91ebe07147ee81f11f5101de27d89ea80af0df47af4039a012007627d803914be02a427d8a6b09f613cc51f84fb002227ac00e89b509f628b453384e1130e251c48184f309fa065c39a851b186a21944358b451626344c44085cb0baa165c2ca818300ae274418b8077015e2984531835f0d8e2f1c0fd88ab0e25015e2708c35168a22042ea81830b9616542cb886b1756344c4c389471206325c6b78a6107da0fdc02b884d08561b1c3868ae51695015e02b87ad0d9e0992057c197160614a443f40778cb601da00ec4fb13d6004405484f309f602bc00e80bb14c228fc1fc8a67143232dc4da40bb801202a427d80d4815f028c01cc0110072150c3cd8749062e2dc427f88c50cd603d405785a5017502be05781970e721cd4179820501ad03d60f3837f0c1502be041818f0b5213b201cc12b015e16942d482f30a86065c39c8735007207fc3c68749044e035e0db824104bd00e62a180390f2e035a01cc0a901ea00e433540f5815e16942d4852d058a049a057c543015e0c745a940af825604c42a184ff09fa19843c680af0a6e182407a4131825613cc27d86430c9e0aaa093c4f309f60aaa05dc083017502c60588117849e0522083c0b101bb05a427640b189da0ed40c940af888613040418254815313f405480af01621dec06e85430642169c6f48f091fc2421a06ec4f301ba039c27d8011015202bc06e8a67157a298c11789b5145a090c4e840dd89e602a427d80b106e228fc50c8a03136a27ac6d18a5e81af1d144788748816302c42dc8ac281632b0c05481970e721cd429385bb05e61dec3b987450e9232e4113831c815f02bc3bd8162815f065c39a80af0ed602c41008f2a816302bc3b580b109f613cc054831d1db20aaa05dc43f01ea14da058c7350e7a14a431b40af815213ec05784f3063a1d1c32182aa815f065c3278ee3160502a63c383670f0e13cc27d81970e721cd405485270b7616e46a782f3062e0e4c3b98cb9037202b64da8a63147e28b44f5838b13a102a63c38775072a0e4c1798f03078613ec2ec40a389f6297a01cc4fb0012035200ec15f1451002601680110bd21a9c04b86430072001c00483230ef61cf43c68089010213f4051849f003a24c41308c14814713f4580830281131a9c2f48ec106062d0434140818a6214d40ba85bd0b86132434140098072025c008800300121dec39f873d01122a9c0cb8bc90a6214d416c8d5e8073025c32186a7002214f42798c1b17921dec040820312c2000c01c40818c8617a4202822d015a24340d980f50d121a14040875e812f1a9c016812b052e025c04c853d09e61d2c5e482ef0346073a04cc5e90d4e184c14b9157093e000c6eb40978bd21a9c3098297080a0f6c8ab800306b501de2f68f86805b034c01680070cb604ac52f865b03420de4016809900ee025c0698007143227ac4da8187017e06b450140998cb606840ae83130261025e069802d000e28fa04ac2e90ef6035a016c02d00ef034c32d812b01cd01863bd8304805b179c1bc865b0342) (ReplayFast.packedGroup 6 0x41c041811680eb01d402e404580ba011403ac3090de60182022c05d001a1e14022800f0e92166469587752042139c77d404580ba036415483ab001a1e1400085991a56011403a80e300562d8c11a8a6313a202a44f540e382ba018206cc7850ee902e64128aef1fa62992050c7771fc2041a02ec0610f0a017203ac0030f0a00340768015022600442e883090ee2041c12f80370d5e1bf2006c00d1b3e0182006c5430002293c0008a630aa2000451684210a86154c00080b910f620a4006802b0aa600042ec827300e9003600685430aa2154c00080a111421f545278a63145a108405cc1710a4502860508399072e0bcc3c283090ee21b9c35e800d0aa2150c8228551001a150c05083970f0a0c243b886bd000202e406c8a2a8173003405083970f0a0c243b8815d00021af405c80e317be2a0a071cc0514c503665318bdf149d031e000832714ce05c45328d23145902e62a882a080931e1402440a1829a018203ec9b5017e28fa03aca1918de26d2024cf4906121dd2006c785001a05ec18440458aa21994817403f8b7203fa01bc78d11b100ae0bb807513f6012401f864d13fa00dc4ff8011141a190c503802b140a064432789c711de25cc49981a3008a0df441c88b3183e1b3c0754045809200fc326803713fe27f432180b8807f00fc03e803713fe01144d580a11402409c024861d12e624cc4f080bf186a21944378aaf176a1f6440e83071c3a12e408080e3197e06743e882130ff1028601f80450022012405085451b2610dc3cd816500960c5c43f40a18142281c01f8045135600dc4ff89fd00fa278464b80f7138d028601f8045002228340248b71140a02844fe84e100fa0de406b80490bce00dc28a81b9008a26ac4fe89c7008227fc4f081e1197e069440c863b1756371a050cbed074e0c5c025403f93f601144d5803713fe00fc5008197140a11a43c6855100c2455c0558a07018e0ebc4f0403f814201140088049025600fc2a2843702ca012c1108115164500fe022812b140a028401f89fb002228344d589fd1a5e222c3db8883152e00dc4ff8a1103621d447a78a0b138e00241898a071b162782050c045135627ec0088a0d0e961d1c3c6877b140a28440d88187014215144fe804d1a5e220c44588230f6e3d3c1d989c7055a377411b40458022283401b89ff009201144f082c1120e0c541368a010e9627f42a98a0509c21dec50888e51f9e220c8ab80b9952e2b6c5034045865a011402485490e8a1dec50880b901de13ec67140b9809215243a2877b06aa070c1708011141a00dc4ff89fd076e17bc04b8a0707f2280c05c83110692105c41f82ba808b070c5028011141a00dc4ff8a01008a15544fe813109c2281c1fc8a030a1200045a281bf1421011601b89ff0092070c50089fb140a0b8407d874b0e8a0c6c3bd8a110b222e5c03085ef01b2011414b8da10d7a1bbc15e8edb18e10116224804911de280401b89ff0ef628445028591140601842f78011141a271c15c82e112e6281c7ee805700b60d2c1f683fb0f8a1efc2bd8759008a437410d8da719661ff206cc74b06361d141708011026203620e1c55308d104c601b8130837f220447241b58a962dba0d9c64d0c7103664fe8a0d1402271c02489fb05721e343bd8a05142213842c88e310b9617bc44188851002344c06c81b518e607a435e868d1c2618fa0d6c54d1a55068e3668595089233840da40af8c9a13ec057412f8082179c5bf812f1ab22f8a0d0c79b11b1066e3298b1a80d3102c25484ef179e186c03481de832f23a40bb41938a7a1d2a0bfc17f027d012650185770091048e2aa8122810b1e14230407582be280a015c0750056176203ac79513f60214508877f00ea008c50689e1141e367c02e85830b02282435e824d13fe281c0638ae91356271c2a98e76810b15cc671405d81560174055800104be09c4738808480eb000435086db0b0a097c2c18075015506461fc869b056e38fc4588c72831f1a6c0e18d94830715145c8804b1b26330c326843708ea059410f85db09e63c520bec59702f905de01f8a1081d70ae46258e7501d60f9c0fd885282e705d47bb416b80220e1a086c0010219059e13e806082c71bac2eb415f9e660182061c4f702bd01ee061807a826b04d403d40a7814e01ea0afc4f900f5051e08e8bc8828305040a3400f8f0e32443b887750de20e54007415d8f0a05341cc8397048d05363c287750ee61bcc184414783b227e208ec2db05a503260a989250aee0324137832e81f30184068c0230645031606783150a9e013c0688cdf023a059c062812701f213d416c840d1c8e35c417d4127824e3352062c11d062a153c66f8167018a3dfc07c41459c2a04fe2c48c4c8263455c0304025804a04c452440258a0e0a1c5498a67004a4142098c57714cd005e2f786eb0e16367c69a801704ae0e5c10b816109922bda077c64d1b3a02bc0778f6a824f0c542a4829d0bc2337a03bc0770c5a03bc29a41158bde0182078c09700c1035e00c843d052103560bb82288177153c18d887e817313ec2a480f108bd02be0a38bbe80530b5c01440a1935628144748a0080ef17c42f9807a80c3018400080a11bf501862ec80d50022000c3bd812700ee299c030800d0b1a035c7a48309157a29944f58a19149e02bc32780f50e8a26d405c8187147e)))) (q (q (ReplayFast.packedGroup 6 0x267a02fc78d0e8d00260048a6a80871c2c00781af01a900f62c88982804f00044a340098aee057c01380010012001c086803b142200440d88573144e270c5268a93001229dc6d1805f0215009e0008009000e193c086803b142200f400880610bde29345498a810aa6155453b802714761424432886b155e2eac68884170c7607a404e8194807b000401e8577000e2a5201ec001008600f2044c11d067d00f60048a94804b1f243e288310f7e00f41a74019803217dc06f401b8cb2006c012806100cf17a414b86a71262184c0a18688808f196426c402580ce006e004800300e9002600480250cb201842f480890c2a006c33f8a6a8037277c0088a930012009432c806101961e3c51382b90bd2022430a81b90c261004204801b008e27e41ae80a2811300943538060808f17a432c86a7179d00960088089144e002404c854d1502011c54489df004a27e454980610572025c44b88a30f721a3404f802b18f2038c35e87351daa030a04fc0251289025e4ef8a81004a27e40238a890112289c54981c5100e39ba044c0890131011e012804700c23e64004864d012e1b6421885ef004a3f9408e873a812f0024326802500c217bc04b873b128a00ac08f811d08620a0a04bc09901861ce400480610bde277c00d8025013a2a4c04b864d128a00ac12980d90eb60d8c1bf8e5f0d0a101c0db849d0c6a369a04cc025008d025e51389f914ee06b46c289c314d600ec0158345033e20e449a4047813e3f92012c009004a025c1d08046812f09b40088182808f009400d800904da29ac53b804714b900965408009003629dc4ef89a3123e258c5448097144e026416a8347036207cc41288231a262dfc57788390566189c63c84bb004a02c44e14025862a062c0128e7d01d5026604b8a27003629dc4ef80991386000c1a381b1104620e4058c0111e9e2a4a04cca6b062a001c2bc80cf17ca391a04bc00906c20182044cf5100c102060588804801337cc5268009003629dc51d8a5d013a289c0088a9300c207940278a81004e29ac01d802b0a1221944358b45155e2eac4408c6d1a22147462b404f8c860262004c04f00120224526812713f213cc2a4801b13be00448048a9300c2289c15c8097151203340a280e3150215dc04040e383e607146688d74819b289c01583452131025e4ef9009144e004454982b900c2049c4fc801b01c6071404b80a3805606c405140978bde40242798549028a3fec08f843d1eb62d9414181750e7e0b7c10b8121107a033455240898a0e0184535803b000e00a47f24081812e190c2f486a70022022401c80808013002404ec15f14d50026072801b13be00444e18a2714ee061c5268a3b0082268c48f89631526018427080091502009c7668d6f10a221646a48ba5168a1f6440387b71166063c0c08d65020a056c65a8be31e9e046404e828f037a12f41f940e581ca002403040e581ca15d453540e581ca0116279853d1eb614d40ba804481cb277c4e184f30a7a28ec020801b14ee105c0088a9309c21154427885917562c4c3ec888518f610f42088519016a040406d8c590a65006e00d80111525038e4fc8a810c86050200dc01b150201843c68c1b01a1006e38280610cde038c51d89df009e171c48f89630f1a02143ca80ab076200ac513834313f20ae40e289491032204c5d68adf16fe2abc415883707de2f8c10a89c30aa6006c0d88a5d18da07ac0f783ad01b603a40bc811b0f3e1ea40a887ef101a0dbc0ac825d027a08fc08440e3806e039206fc6850d12132c24640dd8d7a0184106863681b30ce40dd816f054a18e206bc6590816064c0888124818f1e3c1878365078e0f3c0b488fc81672ab406a8aaa8163221c69740a7899a2ab2051c3451ebd02862a580ec810b1e340f840838c86035a03bc6431a6500a62f78b17035600a4245843d016605b2034c40b0cb2153423c8475098201a201fc7710ee60e5c01f4067928a00ec015405d856a32d2024c78d003601742bf804880bb35a402e84f30a86386202ecd6900ba13cc00d808307b2385c06f80670c5a01da041c5431ad20174279801b04062584316843d00ef3b74053873a80bb13cc00d85430f1a35a43a483130afe19ac024862d087a06ac39d404989e6150c78a85350b5201164168e370822146200dc01b0a861e345c1401b8a86171c00d804502561e3423080770b02012402e80758ea600aa02ec78d0a8606640b381a903e23fec21e853119e20fac2d28490809300342b98a6a808b028c006802b0ae63402006c061008a1e14024800d0e920c648178659033605740a686a70bd200547e1808280931e14006804900ba01141398b2f0b4e40bc32c819b0b1a00040638a4e80bb09cc3c2800d008a1d24597819b0ee21dd477d83bd02910126022800d205e19643c2819b009205740a686a70bd23f847e18309020d0126022800d205e19643c28b2f033601242d3805d01424474058405d801a1e146f440498f0a00340228b2f0002298c0008a19008a0034817865b0002274402489b3008a028c0878581005627a435d8a3c80930114006902f0cb200045168045221a028c0154045808a0174006878500ea1b8437b86f50092020e18482f30106037203ac05d001a1e1481780750eea0aa404286e70e3a166c17940858f0a00343a4902f008a0174042866b062e) (ReplayFast.packedGroup 6 0x312c728803110a5005615c81c515f2015c51680091b0a02a4531400b94d201840268a6114be286401189eb00a2338c0158009068a0dcc00a800b0d1a1d8403488930bde0e7c53180a913a20f4419b89b5010e28b2005ca6900c2008c4f58345009a29840288a5f1cba27440058a6300e228fc6d189b51cf21d34527806d145a095c35e80fc80e329a4030800b14c6297c02880d3066e293c0368a2d04ae1af462740698ec20554449836f073e09c415880de809b306c02640458956385c02240638d7a1b1c555800880971e3c6868070808f034c008804700d2018c0254071818e09e4492406f85022492036c16105e640943ba406381ae01a202eca63185e28b202ac34d03090136381865b01a100d61fc8b0f0bfe09a401a4025a1362742003c0070049008601080071cb100de010800700e500d600381c88067001c010838280630084664402f800e1f0a014c0750011006672f84a10031009e1b282cd063e0f3c13c82cc8043257c0148943006600c401a802112960c1c41387d50a4a1644036402180e2254c0108037127500860108577128d00860148943005e00d449f805d00aa01c44a98021124e190c01381c31295009e03889530052250c017803509c2013422883ed00ee009c4b187510d4e255a026c031109e2ed455d806c804300a44a1893f089200bc01a8021126e013402ec063129d013607d893f0052250c03889530c860174497830f06d6156476c4021889203ec0268029128624fc0388953074a01bc4a7864300ba24bc079802112b624ac09788771c0d01760178031017e040402e87de80df00a44a1893f005e00d4031c3f908a6213c02ecbb51c0d00a60388953006600bc0188035010a253c02e8d931276022c4938029126e01bc4958081127e0fe422988590fb2201c6b28cb51296256c2a18062810300a449b808b124e01bc495807112a601746c9893b010a00cc017853d1766256c0248cb50102252a037c08b124e01c44a9805d006600bc01880050c9e24bc6b4846b127d00a6038895300ba2ddc045892700e2254c02e8d93127602144a7802f006a24ac037853d127e0fe464b8453125e21441878c69174a256c61989570052251a037c05d175e24bc0428e0f00de1ff2045c07112a60174042894f006600bc018854919aa24bc046808b125502363279162811707145b5405d80e2254c019802f006200443c7895b126e022c1aa805d1255022e008895b00e2254c4a380610bde02bc3c789370f1a252c0178031124e061c69888590fb2040a042c94700e2254c32185e7015e03c2038cdc3114620a413a406f955e09d2036c02712c50156008895a80a71c143c9805194ce0044534400b8c9e1bac2f7800a807b315c516400b8c6e029c0594007800e15dc4c340078016001c4cf400b848a267c005896f000600f2005c99f011e002c4b5864f00be0634029805112fd014e4bb898b048a002c4b5899f0176034c4b388e913050146005896b133e023c327818d12ee017c4c58245011a02440288983012e174c44587b701090146005896b133e022c038806f00da0154046805100a600b4564835506ea25ec4b383f9017e24143f28104811f0914005896b133e023c045808d06260c6c18b896f12ce25dc1be83b310721f8c4118eab1306034c070897e812f1644122400b933e0914036806f00a601c402880550016359c008899b0d8e3a5c5bd4007800e261a005c00b00c2267a042c37d1c7900f63a98972801700f44c7800b041e267c027c0cb0ef6021403385770036013a042c5ef0d4e184c14b800322de09fa01ec99f007a25dc042899b011e023404c800312e6025c1d983770489025e00585ef011e022c41c883b1002344c04b40998016267c01e8977010a266c2fd85ef041e023c048896f09321ffc4008bad1166252438a8b7b12e61a3435e82e30c6e1a0c56a8138812f2dec5ae8218810b00444cf403d82be261a005c99f0c9a25ec324899b00a60154036806f00e2014404b8375041e023c046800b12de12643ff880516fe20045d68b2d110e20ec459890507f225fc7a88977129225cc0a280850ef600f2005c99f0c9a25ec324899b00a60154036806f00e2014404b8375011e022c00581e9043220145bf8801165a221c41d88b3120a0fe44bf808f011a3d440bf89770ef61e3401ec3b316f61fd43b380088017267c326897b0c92266c2f7808b0122002c4028801165a22cc22a84170c7e1af45bd400b933e1934324899b00a60154036806f00e2014404b8375041e023c04582191b36027400581b9013e0bf2005c64d12f61ce40d580b110a22eac44280ab1316002c3bd873d0fea002404c803c801705fc005897e81571e3405540b185aa25cc4bd808b0122115420b8c8901471d4c004409d8c9a25ec2f7808b01220d0c051873905aa06ac1788973013a241422a83ed07f2105c4bf863f07d6146433b873d1ead02761a188590f6e0274047808d06e60eb2051c64d037219244cd808f0116023404f82fb061e0c5439f897712ce028c42c87d90f6e040c18083ac814725ec48283f902fe25fa04fc97b0bde023c045808d012202d404f890508aa0fe42fe841712fe18fc06286bd12ce1c4459d8104813f02d4045808d10a221645a287d9020a259c067892312fd02761b28976813317bc21e863f0a6205cc29a40978c86)) (q (ReplayFast.packedGroup 6 0x240c41c88b31896312442980310d7a1b2c01f801714c500560088a67000a27440078a190572004c3bd800b14c20d0c00a868d0d5a32744f581c50033084441c88b319ad00561a1801114ce00144e8800f14320ae4009800d0ef60e7c250816314c600544f58003125a00aa00ac00b14c2004c3bd800d073e12840b18a6306860044533800f143200144e881c5057204dc7af837100c5003e009800513a2002c530801513d601842d982e5001e28fc527858d1cc228b465681231369005600681290096006a009c013001200144e88015147e01847a88051143200746718003002201840a28f51000a002c49287590eba092c41e801905a2078c037401580120144005800514c2171c4e8890319c63404001801513d628640e28b4b1cc20ae40e28057069a0d2c02d83fb000e1ffc3fe8b45155e36ec7248020803700443c7830f06ca009c0a78156802b1e3c026401394be1e3403440058016001451f8015066e0f4451689b50022299c00d864f14c6004c52f800d0a9601240048749149e1b1c18b8bdf04762bc2009c01b0c9e298c0028a3f002a0cdc516801114ce0f442e3801314320c5c5b68a4f08420a9c0048c3f02d629941b881711e6d004e0028a3f002a0f444da8337145a006c3278a630022299c009800b004a293c153801f0011009632783d1066e14f40228202803f299c697888b0f6e220c6508bdf0d7a0184555813f06e20a4a00dc005147e005419b8a2d001629840088a6707a226d400989eb041e240c6b487450e8e293c2a5831714be28640b888e91a5e0024441872d0fc6208c5f581c721ca2b741bd8e1d060e298c05b83710e1600dc532868f1da500560088005147e299c3c680d30ef61e3c52f8a4f0012286447489b5063602ec00a82a714c5005651680791581004e00980030ef600a2009c005147e05fc03040058026297c00289b50016298410780510d1628b41fc80150ef61e3c0048a190036298c1aa850919ba2e4a00dc00b003e298200ac005136a1a2c51680510026297c0058a6101ea39e45319151149d004e00289b50aa61e3473b4005802627ac189800514be1e3402f81f90e91001600989eb00a20c4c0058a61002a001443f807f0ef62864004801b145a15144748a4e80370fe46ae8d2e802b004c4f580030056028c00989eb0626006c5278ac9145a00542c68051041e2ab435e804309c2002c53083f914c6240c50c81871a5e2ee474a8883017a1a643968ca117d200d200dc01514c6171c028801313d6002c530851b22a2337402c8a2c802b298c00989eb000600ac028800b14c200545279151145a16843bd80a2802b298c00a888300a2004c4f58313159200f200ac0510016298400989eb000600ac18989030e5a2a5c6a48225149e2b2451683f9161e248c68885ff037202d405e841f0d1a1a6434d82ff005e04a41a18033010e2862009c0bf001629840098a2d124621ac4378b4515be20744408015143201446198d2f14ca297c6ed80aa802b002c53080bf002628b4491886b15be07045338c3314ca0c5c07d85070f1e2d543ca8559009a0b9401440138cca03dc05f800b14c2286461a886510de2d1455787d9103a1edc440853f0026293c05f88db15ba0ea461440139432014433289030256025452f817d030e08ec12d85d500aa00c2005c00b00261e3c50c40138016004c3bd80088027004c0018ce2802701443b18013005a274400d8015003b426c531401b805a011c00d40158bce004c016801513a227ac005878d14be01445168039183e1cec45d87b71bc200ac041811c802b014403086c714c6190c03340138026298c2f38643002a1af40308c090d4e037200ac01314c61d8c005878d19ba293c52f8015074a08ec66782bd119e105c4118b8b05e900560098a630c86013c030401380a2009402886c70c3a1d8c005878d19ba293c52f88e9199e26d4467900b17d60172005c00b16ea274400a800d003a28b40208a6300da01842f486a705ca293c21081f300261c9c34184c902c1004e2c686bd002501b600a8043801e0182020c0150bce190c0218060803b2dd419980f8802b01440388a6316ea27440368a2d002a34344da801d061e02845b68a5f149e33742108bf104cd00760208b7500da00546868009003a338a036c333003500765ba89d1136a01c453181f3145a0054185854b149e080c00e822d080a036c0a380b9060d01060368008802b00540388a62802b28b4534800916ea01cc00a804105da01b2020c9b500822742039c009063220443a48747149e154c3298a5f054e299a00aca2d14d22dd44e889b5002a01061858a4e802b29a400a8a69003a28b44da8b7513a201044f5807d0c3a00240268543015a07cc0dc8e8901b614d4760875114ca17a43538369028e10e4851407194d22dd43218eb916d20c640388945009a00aa038c9eb136a190c2f389d1034206d45b88a2d00fa05c4167804103d23a22036cce3009b29a403087a5095e07341c6838f05e60dc4346800313d60d64008804d1ea231343578a6101ce052c0a789d1059a0d0414a8319040e298c15585ef0dda06ca005ca69001601a6030800d03e200566718008801729a4030802313d62864028890314be01340058a61028a28fc07389d1038a0ae45a589b5002a0d0c1a5834d0ec21a34300888d112e2e9455787b71162) (q (ReplayFast.packedGroup 5 0x940018005000200540058020800b00140008009006a00040048011000a000c0198016800b000400480110042000c002801505aa008c017875900820c3471281d100622fca001c001002a010c0298002800b0084000802c800700140078002800b006c016802b002607140048029003e009c00a83a5000e0074002801903e62f1c44d88a111462e945d6888710521aac00682e715b20c1c0608765031100160028002806b003c008402d801200b40084007800e0052019c015061a00dc0f6400f8d4e00540208037001d005e00a836503aa005c16a83bf0676331c48c8040801f17a40078033007d00160028034806320bc03d85f500621a2201acaa5002a17bc0238037001e01aa017c01506b20b540118005006e01ac1258c51051a0efc17c4017802a0d9416a87d7002e2fca016c01506b2001401b8aa500d6092c16181cb009100963ca80158002000c01b8043004a1a8400a8363068200bc0168035171e094401e8fc2806b0d8c19e824b008900b6350801506c60104016824b00620222012c043006a00940048011000a00dc1b18c4c802b005401c82c8802b00ec02586a30029012e01885f50d05012601e8239001d00f639b85f5002a0cfa007c24b207e003c01e9092808f17bc37680330d050116002806a808300140204017998e005a020c03700d5005e1468465002d008601080010081010e01080418ea2002201fc06508fd00162be8004807b15a4002403b825a001201cc133000900de2bd8004806b15cc002403389120012018c48b000900be1958004805b15bc00240118ea60042001c0031fdd00ae00189dc8053000c53a40278006246a012c0030f3900860018a8c803f000c548401d8006292a00dc00313ed00660018a86802729fc001c00300561d4c0094017834e026a009c0010011000e0098002800300040024015826a0012009c577000900460158a0e8013002454a400f871a0cd2006c1c5197d000e01d80028017002c2bb8f5119c62a52005cc3f05aa15dc492824b18a202941df80c917e5001e7a8857714d10016534800380c20044533800513a2003c50c82b900261dec0058a61000605fc0a2813f13d600ac1a18e0280070044533800513a2003c50c82b90026003452f877b001600543b081570d5e054c00389eb0006024c015831506e626d470284df1072293c41184a30745001e009877b002a00340ab813b0ec21a3451f801114ce00144e8800f14320ae40058a611206071400c83450696005c3968801102e35ac6ca8cbf000d005e009877b002a00340ab800f1432002c530801114ce297c00289d105721d8434681c500320d14015834b0276) (ReplayFast.packedGroup 0 0x42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173218 : (runProg 6 (evenMask 217) (s2173218,get4 s2173218 0) p2173218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h45 h52 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2173218 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3510,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,Z4080,Z928,Z928⟩,Z1722,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3759,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4152,Z1105,Z1105⟩,Z1880,Z2745⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3920,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u27 Z1339 27),(R u121 Z2107 121),Z2857⟩,⟨⟨Z751,Z3994,Z751,Z751⟩,Z1544,(R u126 (R u110 Z2367 110) 126),(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3574,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z985,Z4097,Z985,Z985⟩,Z1754,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3791,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u71 Z1150 71),(R u110 (R u70 Z1940 70) 110),(R u126 Z2781 126)⟩,⟨⟨Z579,Z3938,Z579,Z579⟩,(R Z1424 u91 91),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2896⟩,⟨⟨(R u1 Z804 1),(R Z4010 u60 60),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1585 u91 91),Z2411,Z3318⟩⟩,⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨Z1031,Z4115,Z1031,Z1031⟩,Z1794,Z2674⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,Z1193,(R u71 Z1991 71),Z2808⟩,⟨⟨(R u6 Z647 6),Z3958,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1480 u125 125),Z2254,Z3097⟩,⟨⟨Z856,(R Z4029 u60 60),Z856,Z856⟩,Z1624,Z2431,Z3372⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3690,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),(R Z4133 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1833,Z2691⟩,⟨⟨(R u27 Z480 27),Z3902,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1269,Z2028,Z2837⟩,⟨⟨(R u7 Z703 7),(R Z3974 u60 60),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1516 126),(R u110 Z2304 110),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z894,Z4049,Z894,Z894⟩,(R u65 Z1679 65),(R u110 Z2477 110),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z948 u91 91),Z4084,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1731,Z2570⟩,⟨⟨Z315,Z3763,Z315,Z315⟩,⟨(R u7 Z1120 7),Z4157,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1892,(R Z2751 u125 125)⟩,⟨⟨Z557,Z3924,Z557,Z557⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2863⟩,⟨⟨Z760,(R Z3998 u45 45),Z760,Z760⟩,(R u27 Z1552 27),(R u126 (R u110 Z2374 110) 126),Z3300⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3579,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z993,Z4102,Z993,Z993⟩,Z1769,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u65 Z403 65),Z3808,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2785⟩,⟨⟨Z610,Z3944,Z610,Z610⟩,(R Z1449 u25 25),Z2198,Z2906⟩,⟨⟨(R u65 Z826 65),Z4016,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1590,Z2415,Z3325⟩⟩,⟨⟨⟨Z187,Z3641,Z187,Z187⟩,⟨Z1037,Z4119,Z1037,Z1037⟩,Z1799,Z2678⟩,⟨⟨Z457,Z3880,Z457,Z457⟩,Z1207,(R u71 Z1999 71),Z2812⟩,⟨⟨(R u70 Z667 70),(R Z3962 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1484,Z2259,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z866,Z4035,Z866,Z866⟩,Z1636,Z2444,Z3378⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3710,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),(R (R Z4137 u45 45) u60 60),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1837,Z2695⟩,⟨⟨(R u27 Z490 27),Z3906,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1294 u25 25) u58 58),Z2045,Z2841⟩,⟨⟨(R u71 Z720 71),Z3980,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1523 126),(R u110 Z2311 110),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z898,Z4053,Z898,Z898⟩,(R u65 Z1685 65),(R u121 Z2519 121),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z4089,Z952,Z952⟩,Z1742,Z2583⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3778,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4162 u60 60),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1902 u69 69),Z2756⟩,⟨⟨Z567,Z3928,Z567,Z567⟩,Z1415,(R u110 Z2150 110),(R Z2882 u52 52)⟩,⟨⟨Z784,Z4002,Z784,Z784⟩,Z1564,Z2388,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3603,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,Z4106,Z999,Z999⟩,Z1775,Z2630⟩,⟨⟨(R u65 Z412 65),Z3827,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1172,Z1958,(R u126 Z2790 126)⟩,⟨⟨Z619,Z3948,Z619,Z619⟩,Z1465,(R Z2217 u123 123),Z2910⟩,⟨⟨(R u65 Z834 65),Z4021,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1610 u28 28) u64 64),Z2420,Z3333⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3653,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z4124,Z1045,Z1045⟩,(R Z1821 u44 44),Z2683⟩,⟨⟨Z466,Z3884,Z466,Z466⟩,Z1214,(R u71 Z2004 71),Z2817⟩,⟨⟨(R u70 Z676 70),Z3966,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1506 u62 62),Z2266,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z876,(R Z4039 u45 45),Z876,Z876⟩,Z1640,(R (R Z2459 u46 46) u64 64),Z3385⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3716,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1091 70),Z4142,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,(R u61 Z2702 61)⟩,⟨⟨Z507,Z3912,Z507,Z507⟩,Z1301,Z2063,Z2846⟩,⟨⟨(R u71 Z727 71),Z3984,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R u110 Z2356 110),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z905,Z4057,Z905,Z905⟩,Z1696,(R u121 Z2528 121),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z976 u28 28) u52 52),(R Z4093 u45 45),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1748,(R Z2592 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3784,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),(R u6 Z1921 6),Z2765⟩,⟨⟨Z574,Z3932,Z574,Z574⟩,Z1420,(R Z2167 u122 122),Z2889⟩,⟨⟨Z790,Z4006,Z790,Z790⟩,Z1576,Z2399,Z3308⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3616,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z4110 u60 60),Z1003,Z1003⟩,Z1783,(R Z2642 u123 123)⟩,⟨⟨Z425,Z3831,Z425,Z425⟩,Z1181,(R u7 Z1976 7),(R u126 Z2797 126)⟩,⟨⟨(R Z628 u69 69),Z3954,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),(R Z2222 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z845,Z4025,Z845,Z845⟩,Z1615,Z2425,Z3341⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3660,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z4128,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1827,Z2687⟩,⟨⟨Z473,Z3897,Z473,Z473⟩,(R u121 Z1252 121),Z2019,Z2833⟩,⟨⟨(R u7 Z691 7),Z3970,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u126 Z1511 126),Z2271,(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨Z884,Z4043,Z884,Z884⟩,(R u65 Z1670 65),(R u110 Z2464 110),Z3403⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3722,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z4147,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1851,Z2732⟩,⟨⟨(R Z526 u91 91),Z3916,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1318 u122 122),(R u121 Z2100 121),Z2853⟩,⟨⟨Z739,Z3990,Z739,Z739⟩,(R u27 Z1539 27),(R u110 Z2362 110),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u27 Z913 27),Z4062,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1707,Z2537,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,(R Z4081 u45 45),Z931,Z931⟩,Z1725,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3760,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4153,Z1110,Z1110⟩,Z1884,(R Z2747 u125 125)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3921 u45 45),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R u121 Z2109 121),Z2858⟩,⟨⟨Z752,Z3995,Z752,Z752⟩,(R u27 Z1545 27),(R u126 (R u110 Z2369 110) 126),Z3295⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3575,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z988,Z4098,Z988,Z988⟩,Z1757,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3792,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2782⟩,⟨⟨Z580,Z3940,Z580,Z580⟩,(R Z1426 u91 91),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2898⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4013,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1586 u91 91),Z2412,Z3319⟩⟩,⟨⟨⟨Z162,Z3625,Z162,Z162⟩,⟨Z1032,Z4116,Z1032,Z1032⟩,Z1795,Z2675⟩,⟨⟨Z450,Z3868,Z450,Z450⟩,Z1200,(R u71 Z1993 71),Z2809⟩,⟨⟨(R u6 Z650 6),Z3959,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,Z2255,Z3098⟩,⟨⟨Z858,Z4031,Z858,Z858⟩,Z1626,Z2432,Z3373⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3696,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1071 6),(R Z4134 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1834,Z2692⟩,⟨⟨Z481,Z3903,Z481,Z481⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2034,Z2838⟩,⟨⟨(R u7 Z704 7),Z3977,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u126 Z1517 126),(R u110 Z2306 110),Z3211⟩,⟨⟨Z895,Z4050,Z895,Z895⟩,(R u65 Z1681 65),Z2480,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z949 u91 91),Z4085,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1733,Z2571⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3764,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z4158,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1895,(R Z2752 u125 125)⟩,⟨⟨Z561,Z3925,Z561,Z561⟩,Z1412,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2875⟩,⟨⟨Z761,Z3999,Z761,Z761⟩,(R u27 Z1553 27),(R u110 Z2377 110),(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3589,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z994,Z4103,Z994,Z994⟩,Z1772,Z2621⟩,⟨⟨(R u65 Z405 65),Z3817,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,(R u110 (R u70 Z1949 70) 110),Z2786⟩,⟨⟨Z612,Z3945,Z612,Z612⟩,Z1455,Z2201,Z2907⟩,⟨⟨(R u65 Z828 65),Z4018,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1595,Z2416,Z3327⟩⟩,⟨⟨⟨Z188,Z3645,Z188,Z188⟩,⟨Z1039,(R Z4120 u60 60),Z1039,Z1039⟩,Z1800,Z2679⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,Z1210,(R u71 Z2000 71),Z2813⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3963,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1492,Z2261,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z872,Z4036,Z872,Z872⟩,Z1637,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3380⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3712,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),(R Z4139 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1839,Z2696⟩,⟨⟨(R u27 Z493 27),Z3907,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1295 u28 28) u58 58),Z2059,Z2843⟩,⟨⟨(R u71 Z721 71),Z3981,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1525 126),Z2315,Z3246⟩,⟨⟨(R u27 Z900 27),(R Z4054 u45 45),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1687,(R u121 Z2522 121),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z4090,Z954,Z954⟩,Z1744,(R Z2588 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3780,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4164,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,Z2757⟩,⟨⟨Z568,Z3929,Z568,Z568⟩,Z1416,(R u110 Z2154 110),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z786,Z4003,Z786,Z786⟩,Z1569,Z2389,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z4107,Z1000,Z1000⟩,Z1777,Z2632⟩,⟨⟨Z417,Z3828,Z417,Z417⟩,Z1174,(R u7 Z1965 7),(R u126 Z2793 126)⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,Z1466,(R Z2219 u123 123),Z2911⟩,⟨⟨(R u65 Z835 65),Z4022,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1612 u28 28) u64 64),Z2421,Z3335⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3654,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1048,Z4125,Z1048,Z1048⟩,(R (R Z1823 u44 44) u52 52),Z2684⟩,⟨⟨Z468,Z3885,Z468,Z468⟩,Z1215,Z2005,Z2819⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3967,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1508,Z2268,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z878,Z4040,Z878,Z878⟩,(R u1 Z1644 1),(R (R Z2460 u44 44) u64 64),Z3386⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3718,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4143,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1848,(R Z2723 u49 49)⟩,⟨⟨Z513,Z3913,Z513,Z513⟩,Z1307,(R u121 Z2093 121),Z2847⟩,⟨⟨(R u71 Z729 71),Z3987,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1535 27),(R u126 (R u110 Z2358 110) 126),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u27 Z907 27),Z4058,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1698,(R u121 Z2529 121),Z3486⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3569,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z977 u28 28) u52 52),Z4094,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1749,(R Z2593 u122 122)⟩,⟨⟨Z368,Z3786,Z368,Z368⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2766⟩,⟨⟨Z575,(R Z3933 u60 60),Z575,Z575⟩,Z1421,Z2170,Z2890⟩,⟨⟨Z792,Z4007,Z792,Z792⟩,(R Z1581 u91 91),Z2401,Z3309⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3617,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4112,Z1004,Z1004⟩,Z1784,(R Z2644 u123 123)⟩,⟨⟨Z431,Z3832,Z431,Z431⟩,Z1184,(R u7 Z1977 7),Z2802⟩,⟨⟨Z633,Z3955,Z633,Z633⟩,(R Z1477 u125 125),Z2251,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z847,Z4026,Z847,Z847⟩,Z1618,Z2427,Z3351⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3661,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),(R Z4129 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1828,Z2688⟩,⟨⟨Z474,Z3898,Z474,Z474⟩,(R u121 Z1260 121),Z2022,Z2834⟩,⟨⟨(R u7 Z695 7),Z3971,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2272,(R u126 Z3199 126)⟩,⟨⟨Z886,Z4044,Z886,Z886⟩,(R u65 Z1673 65),Z2469,Z3410⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3724,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4148,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,Z2738⟩,⟨⟨Z527,Z3917,Z527,Z527⟩,(R Z1319 u122 122),(R u121 Z2102 121),Z2854⟩,⟨⟨Z745,Z3991,Z745,Z745⟩,(R u27 Z1540 27),(R u126 (R u110 Z2363 110) 126),(R u126 Z3291 126)⟩,⟨⟨(R u27 Z916 27),Z4077,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1710,Z2541,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3514,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z937,Z4082,Z937,Z937⟩,Z1727,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3761,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z4154,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1886,(R Z2748 u125 125)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z3922 u45 45),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z2112,Z2859⟩,⟨⟨Z755,Z3996,Z755,Z755⟩,(R u27 Z1546 27),(R u126 (R u110 Z2371 110) 126),Z3296⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3577,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z991,(R Z4099 u60 60),Z991,Z991⟩,Z1760,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨(R u65 Z399 65),Z3803,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2783⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3942,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1428,(R (R Z2195 u44 44) u59 59),Z2902⟩,⟨⟨(R u65 Z821 65),Z4014,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2413,Z3320⟩⟩,⟨⟨⟨Z163,Z3629,Z163,Z163⟩,⟨Z1034,Z4117,Z1034,Z1034⟩,Z1797,Z2676⟩,⟨⟨Z451,Z3871,Z451,Z451⟩,Z1202,(R u71 Z1994 71),Z2810⟩,⟨⟨(R u70 Z661 70),Z3960,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,Z2257,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z860,Z4032,Z860,Z860⟩,Z1631,Z2433,Z3375⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3707,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),(R Z4135 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1835,Z2693⟩,⟨⟨(R u27 Z484 27),Z3904,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2038,Z2839⟩,⟨⟨(R u71 Z714 71),Z3978,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1520 126),(R u110 Z2307 110),(R u61 Z3227 61)⟩,⟨⟨Z896,Z4051,Z896,Z896⟩,(R u65 Z1682 65),Z2486,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z950 u91 91),Z4086,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1736,Z2577⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3775,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4159 u60 60),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1900 u69 69),Z2753⟩,⟨⟨Z562,Z3926,Z562,Z562⟩,Z1413,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z771,Z4000,Z771,Z771⟩,Z1562,Z2382,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3598,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z997,(R Z4104 u45 45),Z997,Z997⟩,Z1773,Z2623⟩,⟨⟨(R u65 Z408 65),Z3823,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1163,(R u70 Z1950 70),(R u126 Z2787 126)⟩,⟨⟨Z616,Z3946,Z616,Z616⟩,Z1456,Z2207,Z2908⟩,⟨⟨(R u65 Z830 65),Z4019,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1608 u28 28),Z2418,Z3328⟩⟩,⟨⟨⟨Z189,Z3651,Z189,Z189⟩,⟨Z1041,Z4122,Z1041,Z1041⟩,Z1803,Z2681⟩,⟨⟨Z460,Z3882,Z460,Z460⟩,Z1212,(R u71 Z2002 71),Z2814⟩,⟨⟨(R u70 Z670 70),Z3964,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,Z2263,(R Z3103 u123 123)⟩,⟨⟨Z873,Z4037,Z873,Z873⟩,Z1638,(R (R Z2457 u44 44) u46 46),Z3382⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3713,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1086 70),Z4140,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1841,Z2697⟩,⟨⟨Z496,Z3908,Z496,Z496⟩,Z1296,Z2060,Z2844⟩,⟨⟨(R u71 Z723 71),Z3982,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u126 Z1526 126),Z2320,Z3247⟩,⟨⟨Z902,Z4055,Z902,Z902⟩,Z1693,(R u121 Z2523 121),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z973 u28 28) u52 52),Z4091,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1745,(R Z2589 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3782,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1132,(R Z4166 u60 60),Z1132,Z1132⟩,(R u6 Z1912 6),Z2759⟩,⟨⟨Z569,Z3930,Z569,Z569⟩,Z1417,(R u110 Z2156 110),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z787,Z4004,Z787,Z787⟩,Z1570,Z2390,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3614,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z4108,Z1001,Z1001⟩,Z1778,Z2639⟩,⟨⟨Z421,Z3829,Z421,Z421⟩,Z1176,(R u7 Z1971 7),(R u126 Z2794 126)⟩,⟨⟨Z625,Z3952,Z625,Z625⟩,Z1468,(R Z2220 u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z837 65),(R Z4023 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1613 u28 28) u64 64),Z2422,Z3337⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3656,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z4126,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2685⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,(R u121 Z1249 121),Z2011,Z2823⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3968,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1509,Z2269,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z880,Z4041,Z880,Z880⟩,(R u1 Z1647 1),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3388⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3719,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),(R Z4144 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,Z2727⟩,⟨⟨(R Z521 u91 91),Z3914,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1312,(R u121 Z2096 121),Z2849⟩,⟨⟨(R u71 Z730 71),Z3988,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1537,(R u110 Z2360 110),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u27 Z909 27),Z4059,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1701,(R u121 Z2531 121),Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨Z979,Z4095,Z979,Z979⟩,Z1751,Z2594⟩,⟨⟨(R u1 Z370 1),Z3787,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u70 Z1935 70),(R Z2777 u62 62)⟩,⟨⟨Z577,(R Z3934 u60 60),Z577,Z577⟩,(R Z1422 u91 91),Z2188,Z2891⟩,⟨⟨(R u1 Z795 1),Z4008,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1582 u91 91),Z2409,Z3315⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3618,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),Z4113,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1786,(R Z2645 u123 123)⟩,⟨⟨Z434,Z3854,Z434,Z434⟩,Z1190,(R u7 Z1978 7),Z2806⟩,⟨⟨(R u6 Z635 6),Z3956,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),Z2252,Z3095⟩,⟨⟨Z849,Z4027,Z849,Z849⟩,Z1619,Z2429,Z3352⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3663,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,Z1830,Z2689⟩,⟨⟨(R u27 Z477 27),Z3900,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1261 121),Z2023,Z2835⟩,⟨⟨(R u7 Z697 7),Z3972,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2275,(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨Z889,(R Z4045 u60 60),Z889,Z889⟩,(R u65 Z1675 65),(R u110 Z2472 110),Z3425⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3756,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z4149,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1874 u5 5) u45 45),Z2739⟩,⟨⟨Z528,Z3918,Z528,Z528⟩,(R Z1320 u122 122),(R u121 Z2104 121),Z2855⟩,⟨⟨Z746,Z3992,Z746,Z746⟩,(R u27 Z1541 27),(R u126 (R u110 Z2365 110) 126),(R u126 Z3292 126)⟩,⟨⟨Z921,Z4078,Z921,Z921⟩,Z1716,Z2560,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3515,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z945 u91 91),Z4083,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1730,Z2568⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3762,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1118 7),(R Z4155 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1889,(R Z2750 u125 125)⟩,⟨⟨Z556,Z3923,Z556,Z556⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2117,Z2862⟩,⟨⟨Z758,(R Z3997 u45 45),Z758,Z758⟩,(R u27 Z1547 27),(R u126 (R u110 Z2372 110) 126),Z3297⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3578,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z992,Z4101,Z992,Z992⟩,Z1763,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z402 65),Z3805,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1155 71),(R u110 (R u70 Z1946 70) 110),(R u126 Z2784 126)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3943,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u61 Z1437 61),Z2197,Z2903⟩,⟨⟨(R u65 Z824 65),Z4015,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1589,Z2414,Z3321⟩⟩,⟨⟨⟨Z164,Z3632,Z164,Z164⟩,⟨Z1035,Z4118,Z1035,Z1035⟩,Z1798,Z2677⟩,⟨⟨Z453,Z3875,Z453,Z453⟩,Z1204,(R u71 Z1997 71),Z2811⟩,⟨⟨(R u70 Z664 70),(R Z3961 u45 45),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,Z2258,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z863,Z4034,Z863,Z863⟩,Z1635,Z2435,Z3376⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3708,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),(R Z4136 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1836,Z2694⟩,⟨⟨Z487,Z3905,Z487,Z487⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2042,Z2840⟩,⟨⟨(R u71 Z717 71),Z3979,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 Z1522 126),(R u110 Z2309 110),Z3231⟩,⟨⟨Z897,Z4052,Z897,Z897⟩,(R u65 Z1684 65),(R u121 Z2516 121),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,(R Z4087 u60 60),Z951,Z951⟩,Z1741,Z2579⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3776,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z4161,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1901 u69 69),Z2754⟩,⟨⟨Z563,Z3927,Z563,Z563⟩,Z1414,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z775,Z4001,Z775,Z775⟩,Z1563,Z2387,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3602,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,Z4105,Z998,Z998⟩,Z1774,Z2626⟩,⟨⟨(R u65 Z411 65),Z3826,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1168,(R u110 (R u70 Z1951 70) 110),(R u126 Z2788 126)⟩,⟨⟨Z618,Z3947,Z618,Z618⟩,Z1459,Z2214,Z2909⟩,⟨⟨(R u65 Z832 65),Z4020,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1609 u28 28) u64 64),Z2419,Z3331⟩⟩,⟨⟨⟨Z190,Z3652,Z190,Z190⟩,⟨Z1043,(R Z4123 u45 45),Z1043,Z1043⟩,(R (R Z1820 u44 44) u52 52),Z2682⟩,⟨⟨Z463,Z3883,Z463,Z463⟩,Z1213,(R u71 Z2003 71),Z2815⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3965,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1505 u62 62),Z2265,(R Z3104 u122 122)⟩,⟨⟨Z875,Z4038,Z875,Z875⟩,Z1639,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3384⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3715,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1089 70),Z4141,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1846,Z2700⟩,⟨⟨Z504,Z3911,Z504,Z504⟩,Z1297,Z2061,Z2845⟩,⟨⟨(R u71 Z726 71),Z3983,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1528,(R Z2328 u125 125),Z3257⟩,⟨⟨(R u27 Z903 27),Z4056,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1695,(R u121 Z2525 121),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z975 u28 28) u52 52),Z4092,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1746,(R Z2591 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3783,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R u6 Z1918 6),Z2760⟩,⟨⟨Z571,Z3931,Z571,Z571⟩,Z1419,(R u110 Z2161 110),Z2886⟩,⟨⟨Z789,Z4005,Z789,Z789⟩,Z1575,Z2392,Z3307⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3615,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,Z4109,Z1002,Z1002⟩,Z1780,(R Z2641 u123 123)⟩,⟨⟨Z424,Z3830,Z424,Z424⟩,Z1178,(R u7 Z1973 7),(R u126 Z2796 126)⟩,⟨⟨(R Z627 u69 69),Z3953,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,(R Z2221 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z840,Z4024,Z840,Z840⟩,Z1614,Z2424,Z3339⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3658,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z4127,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1825 u44 44) u52 52),Z2686⟩,⟨⟨Z472,Z3896,Z472,Z472⟩,(R u121 Z1251 121),Z2016,Z2824⟩,⟨⟨Z686,Z3969,Z686,Z686⟩,Z1510,Z2270,(R (R u61 (R Z3129 u45 45) 61) u62 62)⟩,⟨⟨Z882,Z4042,Z882,Z882⟩,(R (R Z1661 u41 41) u49 49),(R u110 Z2462 110),Z3390⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3721,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z4146,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,Z2729⟩,⟨⟨(R Z525 u91 91),Z3915,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1317 u122 122),(R u121 Z2098 121),Z2850⟩,⟨⟨(R u71 Z732 71),Z3989,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,(R u126 (R u110 Z2361 110) 126),(R Z3261 u125 125)⟩,⟨⟨Z911,(R Z4060 u60 60),Z911,Z911⟩,Z1704,(R u121 Z2532 121),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3572,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z981,Z4096,Z981,Z981⟩,Z1752,Z2613⟩,⟨⟨(R u1 Z379 1),Z3789,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z2780⟩,⟨⟨Z578,Z3937,Z578,Z578⟩,(R Z1423 u91 91),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2892⟩,⟨⟨(R u1 Z798 1),(R Z4009 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1583 u91 91),Z2410,Z3317⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨(R Z1027 u5 5),(R Z4114 u45 45),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1789,(R Z2646 u123 123)⟩,⟨⟨Z437,Z3861,Z437,Z437⟩,Z1191,(R u71 Z1988 71),Z2807⟩,⟨⟨(R u6 Z644 6),Z3957,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1479 u125 125),Z2253,Z3096⟩,⟨⟨Z854,Z4028,Z854,Z854⟩,Z1620,Z2430,Z3353⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3670,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1063 6),(R Z4132 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1831,Z2690⟩,⟨⟨Z478,Z3901,Z478,Z478⟩,(R Z1263 u91 91),Z2025,Z2836⟩,⟨⟨(R u7 Z700 7),(R Z3973 u60 60),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u126 Z1514 126),(R u110 Z2303 110),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z892,Z4047,Z892,Z892⟩,(R u65 Z1676 65),(R u110 Z2474 110),Z3432⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3758,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),(R Z4150 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1876 u5 5) u45 45),Z2742⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3919,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1321 u122 122),(R u121 Z2106 121),Z2856⟩,⟨⟨Z749,Z3993,Z749,Z749⟩,Z1543,(R u110 Z2366 110),(R u126 Z3293 126)⟩,⟨⟨Z925,Z4079,Z925,Z925⟩,Z1721,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173218 ok2173218)
