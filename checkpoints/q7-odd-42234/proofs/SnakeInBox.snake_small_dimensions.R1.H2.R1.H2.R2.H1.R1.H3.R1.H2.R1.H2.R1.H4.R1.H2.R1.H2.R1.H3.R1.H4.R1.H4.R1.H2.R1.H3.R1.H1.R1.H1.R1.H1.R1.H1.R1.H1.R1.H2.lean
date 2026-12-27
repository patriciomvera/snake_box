import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3178773) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 1925227)) (node (node (lf 119307817394325) (lf 3440961) (lf 119307817394325) (lf 119307817394325)) (lf 35737953542169) (lf 14966972619) (lf 69826572574827)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 6510321693) (lf 132506789224625)) (node (node (lf 10920724719606218129416) (lf 126454038577176) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197744825) (lf 7181459523) (lf 140754603065566))) (node (node (node (lf 1679517) (lf 3244321) (lf 1679517) (lf 1679517)) (node (lf 62126769446957) (lf 138553766936676) (lf 62126769446957) (lf 62126769446957)) (lf 8560262138234951729288) (lf 130857723322538)) (node (node (lf 1270046982769180699) (lf 3457353) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 106115288604825) (lf 12396716473473078771788) (lf 132507192090855)) (node (node (lf 106113677893785) (lf 3375473) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 8523620447) (lf 25233924152)) (node (node (lf 8560118009301034107016) (lf 136350717116456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933327044768) (lf 129757943210180) (lf 141304224751841))) (node (node (node (lf 10109040946669330530323) (lf 3162411) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 1080961229026328744) (lf 139654889193596) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 7315529805) (lf 62129722662957)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550665754) (lf 22817767492) (lf 9372026984762366017742)) (node (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (lf 11732696719070832476190) (lf 53332690051153) (lf 13946306041455445884986)) (node (node (lf 3020251173) (lf 1572928) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 1677910035) (lf 3506485) (lf 1677910035) (lf 1677910035)) (lf 33538661720085) (lf 5436465227) (lf 139104127639725)) (node (node (lf 4228112411) (lf 3375457) (lf 4228112411) (lf 4228112411)) (lf 35738222026781) (lf 136354476007576) (lf 132507192107241)) (node (node (lf 56628003282983) (lf 3539325) (lf 56628003282983) (lf 56628003282983)) (lf 35738356228145) (lf 123709890961569) (lf 139104060407996)) (node (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 5302181955) (lf 136905372803301) (lf 3227913)))) (node (node (node (node (lf 145138219417609) (lf 3277079) (lf 145138219417609) (lf 145138219417609)) (node (lf 12819226795) (lf 139651399532616) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 61030076801067)) (node (node (lf 119307817394313) (lf 3547567) (lf 119307817394313) (lf 119307817394313)) (lf 66524279119897) (lf 16040845519) (lf 62129856897103)) (node (node (lf 53328528777241) (lf 3539303) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472891) (lf 8389369885) (lf 9445818464107209818288)) (node (node (lf 128104447402121) (lf 138548666662936) (lf 128104447402121) (lf 128104447402121)) (lf 106115557171377) (lf 59930162520101) (lf 140203706269886))) (node (node (node (lf 647199) (lf 3195173) (lf 647199) (lf 647199)) (node (lf 11216124835161333678124) (lf 136354877866086) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1486230763086635074) (lf 1941613)) (node (node (lf 102265185861787) (lf 3195211) (lf 102265185861787) (lf 102265185861787)) (lf 864792845361676440) (lf 123709085573321) (lf 140203907735783)) (node (node (lf 864779649745649816) (lf 3482023) (lf 864779649745649816) (lf 864779649745649816)) (lf 9298023808194401632412) (lf 8523604047) (lf 136904835801273)) (node (node (lf 1342130966160048171) (lf 102266661453876) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 6644342851) (lf 1062977070777794724) (lf 141304224555201))) (node (node (node (lf 1946329107) (lf 3309867) (lf 1946329107) (lf 1946329107)) (lf 3557187603) (lf 14027432139) (lf 68726792429613)) (node (node (lf 12684894365) (lf 3424599) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 186923151294484) (lf 9372026984762097385646)) (node (node (lf 11611218085) (lf 3162491) (lf 11611218085) (lf 11611218085)) (lf 140200686117039) (lf 1585320401457348688) (lf 1711436586065690716)) (node (node (lf 4094042157) (lf 1884262) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 127558852591782) (lf 3260675))) (node (node (node (lf 1245335) (lf 3391803) (lf 1245335) (lf 1245335)) (lf 11363464594523139899412) (lf 5302214727) (lf 139104396091597)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 14967087259) (lf 141303419363561)) (node (node (lf 15503532199) (lf 3441023) (lf 15503532199) (lf 15503532199)) (lf 35738222010401) (lf 141302345375905) (lf 69827243663423)) (node (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 136904835899561) (lf 3244301)))) (node (node (node (node (lf 11275534473) (lf 3522841) (lf 11275534473) (lf 11275534473)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (lf 128107132035269) (lf 109412288176133265261412394)) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279021593) (lf 62127843434569) (lf 69826438324327)) (node (node (lf 10625756950164884652056) (lf 3457387) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 139100906021037) (lf 15101304989) (lf 1007667)) (node (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728433) (lf 1603340847750594596) (lf 141304359002305))) (node (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (node (lf 106114751783081) (lf 136355146301546) (lf 106114751783081) (lf 106114751783081)) (lf 15772278987) (lf 62129722712109)) (node (node (lf 6241361947) (lf 3440975) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 1008911880453062808) (lf 3424627) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738356244527) (lf 17114603743) (lf 136904768684216)) (node (node (lf 15772000427) (lf 125356405981236) (lf 15772000427) (lf 15772000427)) (lf 11880144576919061954627) (lf 1612349146651181126) (lf 141303419248833))) (node (node (node (lf 3556974613) (lf 3309873) (lf 3556974613) (lf 3556974613)) (lf 33538930286643) (lf 14027432133) (lf 132507057873125)) (node (node (lf 14832607389) (lf 3178845) (lf 14832607389) (lf 14832607389)) (lf 104466222637226) (lf 22951804950) (lf 62129856946225)) (node (node (lf 15369347237) (lf 3277179) (lf 15369347237) (lf 15369347237)) (lf 864796144299262110) (lf 1585320401323032608) (lf 1711436585126035516)) (node (node (lf 7315365933) (lf 2064508) (lf 7315365933) (lf 7315365933)) (lf 15302492357) (lf 128108608659657) (lf 3416479))) (node (node (node (lf 13745439023113) (lf 3309885) (lf 13745439023113) (lf 13745439023113)) (lf 103915996881045) (lf 7449731143) (lf 9298240007368016167116)) (node (node (lf 14966595743) (lf 3309923) (lf 14966595743) (lf 14966595743)) (lf 35738221977629) (lf 1827019) (lf 141303419347177)) (node (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 9445746397716005126304) (lf 1720444884832075838)) (node (node (lf 7449485359) (lf 128655746220096) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 132506789159081) (lf 3162383)))) (node (node (node (node (lf 630813) (lf 3277083) (lf 630813) (lf 630813)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035209) (lf 131407546245291)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 62128917192781) (lf 69826438324271)) (node (node (lf 123705863954589) (lf 3342701) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472885) (lf 139103322218653) (lf 3080313)) (node (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7121298999747529801888) (lf 130307766132933) (lf 141304358904033))) (node (node (node (lf 1812111379) (lf 3408169) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 138554572243056) (lf 132503030833321) (lf 132503030833321)) (lf 6241755211) (lf 68726792478797)) (node (node (lf 4093878293) (lf 3375445) (lf 4093878293) (lf 4093878293)) (lf 34638576115755) (lf 1080987069898670284) (lf 140203773485263)) (node (node (lf 11409866916) (lf 3252619) (lf 11409866916) (lf 11409866916)) (lf 69823350956063) (lf 17114587343) (lf 8389615675)) (node (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 5167947843) (lf 13208364209366475784230) (lf 9482770506746634698944))) (node (node (node (lf 10470228117) (lf 3375413) (lf 10470228117) (lf 10470228117)) (lf 29140480991253) (lf 15906480325) (lf 139104127639781)) (node (node (lf 2214846487) (lf 3162463) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 136904298930329) (lf 1657386792662171696)) (node (node (lf 125906229469349) (lf 3416479) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196232862) (lf 123710025179297) (lf 139104127525053)) (node (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (lf 56629748359235) (lf 132506789404841) (lf 3547567))) (node (node (node (lf 10330428900450345582600) (lf 3309887) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103366241058964) (lf 14027448519) (lf 9298226494919463764140)) (node (node (lf 12819095703) (lf 3457381) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 122060556288154) (lf 141303419347121)) (node (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421857) (lf 7181475939) (lf 14093884496544365527102)) (node (node (lf 4228243495) (lf 139650862661696) (lf 4228243495) (lf 4228243495)) (lf 1477224663142154248) (lf 8855486620552901755048) (lf 3293455))))) (node (node (node (node (node (lf 17314627602) (lf 3162391) (lf 17314627602) (lf 17314627602)) (node (lf 12819243183) (lf 131954818023496) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 61030211084387)) (node (node (lf 101715094446217) (lf 3473729) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023605) (lf 16040714443) (lf 62129856929871)) (node (node (lf 53328528793625) (lf 3424615) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187765) (lf 68725987057741) (lf 9445818464107210014928)) (node (node (lf 101716168335525) (lf 128653061865496) (lf 101716168335525) (lf 101716168335525)) (lf 106115691323553) (lf 13060772241828668530754) (lf 140754603065534))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (node (lf 62126769446953) (lf 139653278580836) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443769480) (lf 1071986469458493610)) (node (node (lf 10671595675) (lf 3490121) (lf 10671595675) (lf 10671595675)) (lf 136902151184553) (lf 114912858317001) (lf 140203907735787)) (node (node (lf 123705863938201) (lf 3408241) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 6510338079) (lf 141303956185305)) (node (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (lf 9445602263833815416992) (lf 129757943210148) (lf 141304224751809))) (node (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (lf 1080969475564880044) (lf 6241755205) (lf 68727060930637)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550600218) (lf 22817767444) (lf 9372026984762366017710)) (node (node (lf 55528894341157) (lf 3473785) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 53332690051105) (lf 2072701)) (node (node (lf 4094009387) (lf 1638472) (lf 4094009387) (lf 4094009387)) (lf 6778593349) (lf 130857454854342) (lf 3195139))) (node (node (node (lf 2080579607) (lf 3522869) (lf 2080579607) (lf 2080579607)) (lf 11363464596172608782372) (lf 5436465223) (lf 139104396091621)) (node (node (lf 6375596059) (lf 3408225) (lf 6375596059) (lf 6375596059)) (lf 68723839311931) (lf 136354006106264) (lf 141303419363565)) (node (node (lf 161631296618535) (lf 3359103) (lf 161631296618535) (lf 161631296618535)) (lf 35738356228129) (lf 123709890896033) (lf 1153060608667254972)) (node (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 6912794691) (lf 132506789388489) (lf 3326217)))) (node (node (node (node (lf 145140366901257) (lf 3375385) (lf 145140366901257) (lf 145140366901257)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (lf 119310502125705) (lf 109412288176133265261609034)) (node (node (lf 119309428072601) (lf 3391811) (lf 119309428072601) (lf 119309428072601)) (lf 35737953443865) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 53330676293661) (lf 3359083) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 12839492374438441746460) (lf 9445818464106941382832)) (node (node (lf 101716705222821) (lf 139648178307096) (lf 101716705222821) (lf 101716705222821)) (lf 106115557171361) (lf 55531981545509) (lf 141304359002361))) (node (node (node (lf 647215) (lf 3227941) (lf 647215) (lf 647215)) (node (lf 11216124835161333661736) (lf 138553901154406) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1486246156383649867) (lf 62129722712165)) (node (node (lf 1286173) (lf 3244363) (lf 1286173) (lf 1286173)) (lf 1116998273120764072) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 1008894837821505688) (lf 3506545) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9298010295745849426076) (lf 8523603999) (lf 140754200363224)) (node (node (lf 102816082665643) (lf 105565196386356) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 1892455) (lf 141303956250849))) (node (node (node (lf 3556941843) (lf 3326251) (lf 3556941843) (lf 3556941843)) (lf 3959840787) (lf 13758980293) (lf 110016382146554406048989228)) (node (node (lf 14832378013) (lf 3473751) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 6375923735) (lf 9372022478413690945710)) (node (node (lf 12148088997) (lf 3187075) (lf 12148088997) (lf 12148088997)) (lf 140200686117023) (lf 1585320401457348640) (lf 1711436586065690684)) (node (node (lf 7315267629) (lf 1917034) (lf 7315267629) (lf 7315267629)) (lf 13691846853) (lf 130857387475110) (lf 3293443))) (node (node (node (lf 1294487) (lf 3440955) (lf 1294487) (lf 1294487)) (lf 11363464596172608667668) (lf 6375989323) (lf 139104396091565)) (node (node (lf 86441664369572614550798358) (lf 3539297) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860077) (lf 1810635) (lf 132507192074449)) (node (node (lf 127005338443943) (lf 3473791) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568176) (lf 9445746397716005191888) (lf 69827243532351)) (node (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (lf 13826064583) (lf 128108474212521) (lf 3260685)))) (node (node (node (node (lf 13423018121) (lf 3162395) (lf 13423018121) (lf 13423018121)) (node (lf 8781505959783715651750) (lf 136354475212896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 109412288167125515646877738)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11511308769138242289688) (lf 62128917192783) (lf 61030076833871)) (node (node (lf 10625756967207516225564) (lf 3178861) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139100906021021) (lf 16980353229) (lf 811059)) (node (node (lf 101716705222793) (lf 105564391079976) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728417) (lf 1603336999258325028) (lf 141304358969585))) (node (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (node (lf 132503030849705) (lf 138554169589866) (lf 132503030849705) (lf 132503030849705)) (lf 128656686547147) (lf 68726792478821)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (lf 34638710399027) (lf 132506252353737) (lf 140203773485287)) (node (node (lf 1368229) (lf 3473779) (lf 1368229) (lf 1368229)) (lf 35738356244511) (lf 15101321375) (lf 1153058409375531192)) (node (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 1612349146651181094) (lf 9482770506747171700960))) (node (node (node (lf 3557007381) (lf 3162419) (lf 3557007381) (lf 3557007381)) (lf 31339638579237) (lf 14832771277) (lf 139104396091627)) (node (node (lf 8117414157133615939732) (lf 3195229) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466222637210) (lf 188022797156374) (lf 62129856716849)) (node (node (lf 15369412773) (lf 3342715) (lf 15369412773) (lf 15369412773)) (lf 1144019871287689390) (lf 123710025212065) (lf 141304224653533)) (node (node (lf 11879686315) (lf 2080894) (lf 11879686315) (lf 11879686315)) (lf 125358017413317) (lf 128108608659625) (lf 3449251))) (node (node (node (lf 31337759301653) (lf 3162431) (lf 31337759301653) (lf 31337759301653)) (lf 103366442524836) (lf 7449862223) (lf 9298240007368016167084)) (node (node (lf 10671579287) (lf 3375461) (lf 10671579287) (lf 10671579287)) (lf 68723839311925) (lf 1826971) (lf 132507057856721)) (node (node (lf 26940786663461) (lf 98966247473176) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 9445746397715736690848) (lf 1720444884831944766)) (node (node (lf 3154468903) (lf 131954281152576) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 136904835670185) (lf 3211535)))) (node (node (node (node (lf 630829) (lf 3359007) (lf 630829) (lf 630829)) (node (lf 62126769446959) (lf 128658162139236) (lf 62126769446959) (lf 62126769446959)) (lf 8560262142083443769540) (lf 130307900137643)) (node (node (lf 32437673631771) (lf 3375433) (lf 32437673631771) (lf 32437673631771)) (lf 101716973658265) (lf 62128917192777) (lf 69826438291535)) (node (node (lf 106113677910169) (lf 3162479) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472877) (lf 1135030266232406172) (lf 25233924152)) (node (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545776) (lf 130307766132901) (lf 141304358904001))) (node (node (node (lf 3422724115) (lf 3424553) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607917) (lf 139654083887216) (lf 132504104607917) (lf 132504104607917)) (lf 7315497035) (lf 68726792478765)) (node (node (lf 6241361941) (lf 3391829) (lf 6241361941) (lf 6241361941)) (lf 67624193450011) (lf 1080987069898670280) (lf 140203773485231)) (node (node (lf 1351717) (lf 3375481) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 17114587295) (lf 8523833451)) (node (node (lf 15772115115) (lf 138550545711156) (lf 15772115115) (lf 15772115115)) (lf 55530505150531) (lf 131407277777095) (lf 9482770504547611443392))) (node (node (node (lf 12080840853) (lf 3391797) (lf 12080840853) (lf 12080840853)) (lf 33538930286629) (lf 15906611405) (lf 130307900350669)) (node (node (lf 4228128799) (lf 3211615) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 136903761928345) (lf 13577312605488510795824)) (node (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 141302345490641) (lf 140754468831452)) (node (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 5302198343) (lf 136904835915977) (lf 3383707))) (node (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 14966989007) (lf 9298240007367613317292)) (node (node (lf 14966579351) (lf 3506533) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 1810525) (lf 132507057660081)) (node (node (lf 31339370061861) (lf 109961363914776) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744829) (lf 6778806339) (lf 141304358887647)) (node (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (lf 1477224663142137864) (lf 9150634525732254580904) (lf 3326223))))) (node (node (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 136352864600136) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 61030211084331)) (node (node (lf 119309428007061) (lf 3506497) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 14966972615) (lf 62129856929839)) (node (node (lf 53330676293663) (lf 3457383) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 68725987057693) (lf 9445818464107210014896)) (node (node (lf 101716705222823) (lf 131951596797976) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744817) (lf 1876069) (lf 140754602934462))) (node (node (node (lf 13691617436) (lf 3326241) (lf 13691617436) (lf 13691617436)) (node (lf 11215908654132681343016) (lf 128658296356966) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8560262142083443753096) (lf 129758144315562)) (node (node (lf 12550643867) (lf 3539273) (lf 12550643867) (lf 12550643867)) (lf 136902151184537) (lf 123709085573325) (lf 132507192090831)) (node (node (lf 123708011454621) (lf 3441009) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697964) (lf 69825498701903) (lf 141303956185273)) (node (node (lf 58827831894059) (lf 139649252048936) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 127558718357668) (lf 141304224686305))) (node (node (node (lf 29138736029715) (lf 3244331) (lf 29138736029715) (lf 29138736029715)) (lf 1080969475564863656) (lf 7315497029) (lf 68727060930605)) (node (node (lf 14832345243) (lf 3359063) (lf 14832345243) (lf 14832345243)) (lf 94905178115550791936065562) (lf 22817570836) (lf 8855513644349823500462)) (node (node (lf 1315079681447624741) (lf 3506553) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 106115691405471) (lf 53332689952801) (lf 68727732019293)) (node (node (lf 7315234859) (lf 1835104) (lf 7315234859) (lf 7315234859)) (lf 6778626117) (lf 130857454854310) (lf 3219847))) (node (node (node (lf 2080563219) (lf 3227961) (lf 2080563219) (lf 2080563219)) (lf 11363464596172608782356) (lf 6376005711) (lf 132507057823949)) (node (node (lf 4228112407) (lf 3440993) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 1827037) (lf 132507192107217)) (node (node (lf 161635054764071) (lf 3383707) (lf 161635054764071) (lf 161635054764071)) (lf 35738356162593) (lf 123709622460577) (lf 2089087)) (node (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 6912860231) (lf 132506789388457) (lf 3178765)))) (node (node (node (node (lf 145140367032329) (lf 3424537) (lf 145140367032329) (lf 145140367032329)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (lf 128106595147913) (lf 109412288176133265261609002)) (node (node (lf 6789122479188201341064) (lf 3457347) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023593) (lf 1712209) (lf 69826572574799)) (node (node (lf 53330676293657) (lf 3391851) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 15101305037) (lf 9445818463007429755056)) (node (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728441) (lf 59930162274341) (lf 141304359002353))) (node (node (node (lf 148439304618014) (lf 3309861) (lf 148439304618014) (lf 148439304618014)) (node (lf 106114751783085) (lf 139653412798566) (lf 106114751783085) (lf 106114751783085)) (lf 13893214411) (lf 68727060930667)) (node (node (lf 2214830107) (lf 3293515) (lf 2214830107) (lf 2214830107)) (lf 1116994424494424216) (lf 123709085556937) (lf 132507192058031)) (node (node (lf 1008911880453079196) (lf 3359091) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9298023808193998979228) (lf 12913288357932668928030) (lf 140754200363192)) (node (node (lf 129204361732267) (lf 109963242962996) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 61029808365639) (lf 141303956250817))) (node (node (node (lf 29139004497941) (lf 3178801) (lf 29139004497941) (lf 29139004497941)) (lf 1378133375302656018) (lf 14832738507) (lf 110016824881924623630434348)) (node (node (lf 12684861589) (lf 3490135) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 22952001606) (lf 1974385)) (node (node (lf 15369314469) (lf 3195259) (lf 15369314469) (lf 15369314469)) (lf 140200551866543) (lf 12986944728738600452128) (lf 1711436586065559612)) (node (node (lf 4094009381) (lf 1966192) (lf 4094009381) (lf 4094009381)) (lf 125358017413317) (lf 132506789404901) (lf 3326211))) (node (node (node (lf 1253401) (lf 3522875) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 7449731147) (lf 139104127590605)) (node (node (lf 10805829787) (lf 3162467) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 1810587) (lf 132507192074417)) (node (node (lf 15503581351) (lf 3506559) (lf 15503581351) (lf 15503581351)) (lf 11806208975238779568160) (lf 8302034753247350751392) (lf 69826438225983)) (node (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (lf 15436677319) (lf 136905372803273) (lf 3293453)))) (node (node (node (node (lf 13423149193) (lf 3195163) (lf 13423149193) (lf 13423149193)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 109412288176132714901618730)) (node (node (lf 7969822190145161576584) (lf 3211591) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703145) (lf 53331750395977) (lf 61030076833839)) (node (node (lf 88521357631641) (lf 3195245) (lf 88521357631641) (lf 88521357631641)) (lf 106115557138605) (lf 16980353181) (lf 203417839222834)) (node (node (lf 128105521225897) (lf 109962437656616) (lf 128105521225897) (lf 128105521225897)) (lf 106115288670369) (lf 13134568224772871192612) (lf 141304358969569))) (node (node (node (lf 13825851550) (lf 3309863) (lf 13825851550) (lf 13825851550)) (node (lf 132504104607919) (lf 139653681234026) (lf 132504104607919) (lf 132504104607919)) (lf 1679437) (lf 59930565189709)) (node (node (lf 4093911069) (lf 3211601) (lf 4093911069) (lf 4093911069)) (lf 34638710399019) (lf 1008921229322191048) (lf 131407411994831)) (node (node (lf 1400997) (lf 3506547) (lf 1400997) (lf 1400997)) (lf 69823350956091) (lf 140202833862863) (lf 8523849851)) (node (node (lf 12550791339) (lf 128654940913716) (lf 12550791339) (lf 12550791339)) (lf 4899512387) (lf 1612345298024710182) (lf 9482770506747171700928))) (node (node (node (lf 10182836931263069331474) (lf 3195187) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 33538661834789) (lf 15906513101) (lf 132507057873101)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 136904298930377) (lf 62129722499121)) (node (node (lf 99517413531813) (lf 3375485) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287689374) (lf 123710025179345) (lf 141304224653501)) (node (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 136905372803303) (lf 3482023))) (node (node (node (lf 10330428900450345598996) (lf 3211583) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366442524820) (lf 100949364644900102929465414) (lf 8855504637150434525356)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (lf 68723839311917) (lf 14966939803) (lf 132507057856689)) (node (node (lf 31338833174565) (lf 1245208) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421881) (lf 9445746396616225063072) (lf 14093884496544365527102)) (node (node (lf 4228243499) (lf 136352327729216) (lf 4228243499) (lf 4228243499)) (lf 1477224663142154308) (lf 9150666052579048063176) (lf 3244303)))) (node (node (node (node (lf 147339658756124) (lf 3178785) (lf 147339658756124) (lf 147339658756124)) (node (lf 35737416605737) (lf 131956697071716) (lf 35737416605737) (lf 35737416605737)) (lf 7969930299079227113608) (lf 131407411765419)) (node (node (lf 32437673615379) (lf 3408201) (lf 32437673615379) (lf 32437673615379)) (lf 136901614280873) (lf 12396644407632502292552) (lf 69826438291503)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472861) (lf 1826911) (lf 25233924152)) (node (node (lf 8560118005452542083208) (lf 128654135607336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545760) (lf 128108474179749) (lf 141304358772929))) (node (node (node (lf 1812127763) (lf 3457321) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607913) (lf 138555109113976) (lf 132504104607913) (lf 132504104607913)) (lf 5436448837) (lf 68727060930661)) (node (node (lf 6241624093) (lf 3424597) (lf 6241624093) (lf 6241624093)) (lf 94902964506261946789871642) (lf 1080987069898653896) (lf 140203773452495)) (node (node (lf 29140078370853) (lf 3408249) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 1144037465621381278) (lf 8523833403)) (node (node (lf 1053944579064430763) (lf 139650057355316) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6778560579) (lf 131407277777063) (lf 9482761497348356702400))) (node (node (node (lf 12080873621) (lf 3424565) (lf 12080873621) (lf 12080873621)) (lf 33538930286613) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (lf 35738222026805) (lf 136354476007624) (lf 1657386792661942320)) (node (node (lf 1026919682631073957) (lf 3473789) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356260921) (lf 141302345490593) (lf 140754468831420)) (node (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 56630151028807) (lf 136904835915945) (lf 3178761))) (node (node (node (lf 119307280507029) (lf 3375425) (lf 119307280507029) (lf 119307280507029)) (lf 1515577) (lf 16040730831) (lf 1957999)) (node (node (lf 14966841503) (lf 3539301) (lf 14966841503) (lf 14966841503)) (lf 95507501207548606221221916) (lf 6510321741) (lf 141303419314385)) (node (node (lf 10920724719606218145828) (lf 123155503644696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691389105) (lf 7181492323) (lf 141304358887615)) (node (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (lf 114912455614661) (lf 9150666052579047833768) (lf 3490067))))) (node (node (node (node (node (lf 40134926082057) (lf 3227927) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452199) (lf 138551887888456) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 59930565173291)) (node (node (lf 101715631349897) (lf 3522881) (lf 101715631349897) (lf 101715631349897)) (lf 66524279119913) (lf 16040714439) (lf 69826572574823)) (node (node (lf 35736342732825) (lf 3506535) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 8389369933) (lf 8892402629997261095088)) (node (node (lf 128105521160359) (lf 136349643374616) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744801) (lf 59930162520133) (lf 1153061708313116862))) (node (node (node (lf 385055) (lf 3178789) (lf 385055) (lf 385055)) (node (lf 11216124826914795126824) (lf 131956831289446) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1663051) (lf 130857655943338)) (node (node (lf 12550660251) (lf 3162443) (lf 12550660251) (lf 12550660251)) (lf 136901614182553) (lf 132505178595533) (lf 132507192090799)) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697948) (lf 69825498701855) (lf 141303956054201)) (node (node (lf 1342104577880981547) (lf 1474612) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 5033730115) (lf 129757741613220) (lf 141304224686273))) (node (node (node (lf 1677893651) (lf 3260715) (lf 1677893651) (lf 1677893651)) (lf 3959857203) (lf 7315628109) (lf 68726792429645)) (node (node (lf 10805813397) (lf 3408215) (lf 10805813397) (lf 10805813397)) (lf 94905178124557991190806554) (lf 186923151294484) (lf 9372026984762365821102)) (node (node (lf 1315106069726691365) (lf 3539321) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 140200686117051) (lf 53332555735073) (lf 68726792364093)) (node (node (lf 3288703013) (lf 1867876) (lf 3288703013) (lf 3288703013)) (lf 11953940561512800755778) (lf 1071984270166769830) (lf 3227907))) (node (node (node (lf 1252017190694215698) (lf 3359035) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11363446580124630417428) (lf 7449747535) (lf 132507057823917)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 14967087307) (lf 132507192107185)) (node (node (lf 11745435815) (lf 3408255) (lf 11745435815) (lf 11745435815)) (lf 35738222010417) (lf 141302345441441) (lf 69827243663455)) (node (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027736546106405347394) (lf 136904835899593) (lf 3195149)))) (node (node (node (node (lf 110512261243017) (lf 3490073) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (lf 119311039013061) (lf 109411845445267746617638954)) (node (node (lf 7969714099905612644488) (lf 3178821) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023577) (lf 53331750412361) (lf 69826572574767)) (node (node (lf 10625612834976808796184) (lf 3441003) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139100906021045) (lf 16980386013) (lf 1007715)) (node (node (lf 101716168319113) (lf 1376296) (lf 101716168319113) (lf 101716168319113)) (lf 106115557105825) (lf 1603340847750594628) (lf 141304359002337))) (node (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 131957099724906) (lf 132503030849709) (lf 132503030849709)) (lf 15772262603) (lf 62129722712141)) (node (node (lf 1946378261) (lf 3342667) (lf 1946378261) (lf 1946378261)) (lf 1116998273120665752) (lf 132505178579145) (lf 140203907735759)) (node (node (lf 1008911880453079192) (lf 3391859) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1564735) (lf 15101321423) (lf 140754200232120)) (node (node (lf 12550774955) (lf 123157382692916) (lf 12550774955) (lf 12550774955)) (lf 6644392003) (lf 61029808136231) (lf 141303956119745))) (node (node (node (lf 1946361877) (lf 3211569) (lf 1946361877) (lf 1946361877)) (lf 1482805) (lf 15906480331) (lf 110016824868412175078228012)) (node (node (lf 14832345237) (lf 3539287) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 22952001558) (lf 62129856946257)) (node (node (lf 12148121765) (lf 3219847) (lf 12148121765) (lf 12148121765)) (lf 140200551866527) (lf 1585320401457250336) (lf 14020088513050138345532)) (node (node (lf 7315234853) (lf 2031736) (lf 7315234853) (lf 7315234853)) (lf 15302459589) (lf 136904835916005) (lf 3350935))) (node (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 6375989319) (lf 139104127590573)) (node (node (lf 12819112095) (lf 3195235) (lf 12819112095) (lf 12819112095)) (lf 35738221977645) (lf 14832722075) (lf 132507191877809)) (node (node (lf 126455515512999) (lf 3539327) (lf 126455515512999) (lf 126455515512999)) (lf 11806208975238779502624) (lf 9445746397716005191840) (lf 1720444884832075870)) (node (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (lf 15436726471) (lf 136905372803241) (lf 3326221)))) (node (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 35737416622121) (lf 139653010145376) (lf 35737416622121) (lf 35737416622121)) (lf 128107668971721) (lf 131407546245323)) (node (node (lf 7969822190145161560200) (lf 3227975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703129) (lf 62127843418185) (lf 69826438324303)) (node (node (lf 106113677910173) (lf 3309933) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138589) (lf 139103322218701) (lf 2039929)) (node (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197695649) (lf 1603340847750348836) (lf 141304358969537))) (node (node (node (lf 1543675923) (lf 3375401) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766697) (lf 136355548954736) (lf 106114751766697) (lf 106114751766697)) (lf 5167996997) (lf 59930565189677)) (node (node (lf 6241394717) (lf 3342673) (lf 6241394717) (lf 6241394717)) (lf 33539064487979) (lf 1080978823360118984) (lf 131407411994799)) (node (node (lf 1400999) (lf 3539315) (lf 1400999) (lf 1400999)) (lf 69823350956079) (lf 140202833862815) (lf 8389615723)) (node (node (lf 15772016811) (lf 131953475846196) (lf 15772016811) (lf 15772016811)) (lf 55530236715075) (lf 1612349146650951718) (lf 9482770506747171569856))) (node (node (node (lf 99516339658901) (lf 3227955) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 14832738501) (lf 132507057873069)) (node (node (lf 2214846491) (lf 3342685) (lf 2214846491) (lf 2214846491)) (lf 103366643761306) (lf 123709622395033) (lf 1657386792662171728)) (node (node (lf 125905692598437) (lf 3391869) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287591070) (lf 141302345490649) (lf 141304224522429)) (node (node (lf 12684992683) (lf 109963645616186) (lf 12684992683) (lf 12684992683)) (lf 4899528771) (lf 132506789404873) (lf 3514795))) (node (node (node (lf 10330428896601853558792) (lf 3277119) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101167217803412) (lf 14027448523) (lf 9298240007368015970476)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (lf 68723839311901) (lf 1663131) (lf 141303419347153)) (node (node (lf 22542605918217) (lf 102264782405656) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421873) (lf 6913040483) (lf 1720444884026638398)) (node (node (lf 7449468971) (lf 138551351017536) (lf 7449468971) (lf 7449468971)) (lf 1477220814650114056) (lf 9150666052579048063144) (lf 3260687)))) (node (node (node (node (lf 1417373) (lf 3211553) (lf 1417373) (lf 1417373)) (node (lf 62125695672361) (lf 136354743648356) (lf 62125695672361) (lf 62125695672361)) (lf 8560226109437932765320) (lf 130857723322570)) (node (node (lf 1270031589472165906) (lf 3424585) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 136901614280857) (lf 12396716465226540220488) (lf 110620845065368920025317422)) (node (node (lf 123708011454623) (lf 3309935) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971885) (lf 6510338127) (lf 25233924152)) (node (node (lf 8560118009301034123400) (lf 131952670539816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595480224) (lf 130307497435301) (lf 141304224751857))) (node (node (node (lf 3422740499) (lf 3522857) (lf 3422740499) (lf 3422740499)) (node (lf 864788446912544936) (lf 139654620758136) (lf 864788446912544936) (lf 864788446912544936)) (lf 6241787981) (lf 62129722662989)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665770) (lf 6241689621) (lf 140203773452463)) (node (node (lf 55528357437477) (lf 3424633) (lf 55528357437477) (lf 55528357437477)) (lf 11732417495893935505438) (lf 1843297) (lf 8255266875)) (node (node (lf 1417261) (lf 1523770) (lf 1417261) (lf 1417261)) (lf 5167980613) (lf 128108608413863) (lf 3162371))) (node (node (node (lf 1237015) (lf 3473717) (lf 1237015) (lf 1237015)) (lf 31339638464533) (lf 1695823) (lf 139104127639757)) (node (node (lf 2080595991) (lf 3342687) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 123159866572952) (lf 1657386792527724592)) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (lf 35738356260897) (lf 123709890961617) (lf 140754468700348)) (node (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 6912811079) (lf 128108608430249) (lf 3211529))) (node (node (node (lf 101715631349909) (lf 3408193) (lf 101715631349909) (lf 101715631349909)) (lf 35737953542185) (lf 13893198023) (lf 62129856929895)) (node (node (lf 8191210140627843104918) (lf 3359079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95509714830349899919622172) (lf 8389402717) (lf 141303419314353)) (node (node (lf 10920724719606218145800) (lf 125354526933016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691389089) (lf 6913024067) (lf 141304358756543)) (node (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (lf 119310502125765) (lf 9150666052578913616040) (lf 3522835))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c12382dd04c5316e3f2801c98b314742b84c5785e60a0c62acc3d0e99296652c893e98a701442614c518786163a627cc050b1d3136144871c989707dc0d34c4984921f0253ccb3b0b1d1f063e08a78988f0f7c2664c4594b222f2621c71900a230fe61f89449883257c61fc7d7098530f65ba895a98770bcc3a64c3980a2099261bc58f14b223da61ac7370c5a30ce3a48bfb97f6255a618c3c30b1e30be47c84c0923f00b434f87f911ba247a616cb2b0b211dd619a8774914f252c453432788960f42192c327003e0c925d2c4b117492d0618e8b409857115422885a08d5b1ab4614c16d0b89309e61385170cda1d6a613cb5b0eb61d7428c8b40984b1e043c2834b15c1308e22b83ca9843115c1e84c1f8d5a1c2a60dcc170cda19bc60d4c1d982e19ac3348c1b9826009460cc31d0ebd305e3ad875d0636304a60ac285000e01e2609c5151525304624184770e15303e15081270129303626b857298170c6413a4bd987d2170a42dcbd910b52b5e3568ad69813175c2e24c0785061c72602cab50e31300e3868c01840a1c0a5ffc16703392ff626288bb17f71f445fcc93d0e312fde3b98bf592d22fce5bd8718914324a44504b27964e1c625f8c6290b412fbe598893c97db07840124beb8eba14545324be98d0e2f0a5f3c29f0e5d2f9614f872c97c71f6c46284cc97c31d245efcb2312a92d163438b4497bb1a8c5664bdb8c521b6a5ecc95910712f5e2908b9917ab2c0c2664bd3928223225e8ca9f09992f3e4b288c4979b2bc44794bcb805a0cfc5e4c7f7123a21da5e3c4a508b92a1e54388d2978b15f45e1c3df0b612e262328b88969b0a545a648d9929623625e0c30304e52efe46f87fb805a1f3c3fd46d386e21b4c2a74bbd85d20b025ddc49b0a9d2ee647f896511352ede45d895911c52ed62a383fa97670c3c3b04bb18cca00925d7c3190ebd20fe3ec883e975b1a6c3b7483b928220ea5d5cb2311e52ea659d8aec974f14943bb4ba58cca1c325c0c66917012e8e52b885c9743295c45e4b9f8d0e2e762bb85b0973715dc34385b2973314843b94b978d7a1e025cacb2311c12e4e10680348fa71f4c4724a95952a258a5c8c5d50e552e3e1ea85b0971b2e1443f4b8b8a4a153c5c4c4670edd2e1e14c872e970b256442d4b8396261dba47ac95911e92e06335802496ff2514407c8e9101d2df62f6872a8b731a442dc4b7b8fa624fa409c94b10252de649f894111012dde4408b758fa624fc38d4b738be62cba5b8c77308e61dc240ac94f10292dbe31e8aea96cf2d9c42c4b6d8e3a2c943b94b6b899a11c43b74b698d1a1dba5b3c7db12c61dca5b2c23d07412d8e297843109f12d8618782d296bf1abc2558708907b0b8c3a647d58faa20f25aec71510b225944964b5b8cde00925acc5dd16af0a8c3964b55927a2d4e4ac895696a30a643964b4f8fa224025a6c23d07452d2e57c826296930b7415f48638fb2218a5a3c3130ec12d163ed89630ee12d0e49e871c96830c6c0124b3f8e3e24f44ac885b04cd1f5e3eb88c0967b1e8c3974b3b898a23e647c8929117d2ce61338b3791822cd6474886096672274598c95911752cbe14e8730965b164c595caa310bd2ca63438721164f1dc4592c93b164725944b14b218e422c7e2d88b1d95e224ea58dcab50e3d2c6649f894112492c5e2bb8592962b2284494894296272c4c4b14833927220ca433c7db10cd2c4e3ed8b1192761c7a587c7910eb52c160168b050fe52c362e7872a961725141fb88a38fae228a584c6590eb92c1e1f284cd08e616c2582c7c5102a027a581c8c9128225a2580c29915ff1eb43964afd8fea225e49c889695f70f942664af98e3e2ace559885a95ef1eac3954af59032211e48e884695e7091c174826295e3259447f4aef88ae0092576c3c30b252bae2bb859095d31e5426c872e95830c5c18a8024889b11345604ae7874e10dc21483c7114e252c4474ae58b4a168c22c866700492b8e2d285a308b20f2a570c487159d2b7e35f848700692b760dd862695b715e4315860c95b305a42ee85c895af1aac01a4ad58d42189a569c5790c66182a568c955121725944854acf842200d2566c7930f012b2e2bc86149593113c0ec8024958f057c09c4ac5836a0b62561c67f14192b06227875a957f029c01a4abd83560b5255dc34f069a00d255cc6af156f1e343c04ab591ea2ace4ac893c95631c6c50949059252241252eca5d00052abe02184c2955b04ec2d34aab826203fa554c34505a52a9e1ea848a954b0ef42c74aa38faa23e2550c3c309812a7e54a88c4953b14540124a9b8a762a6629c8034952f1f0c0014a958fb622e2539c003028629ca549c51300492a461898a64951f188431381e5151b113c0124a8b814a2992544c42f00492a1e4a7881e950b1fcc541c01d15031f143f34a7f841e00d253ec67f0b6529ee3e0804b14f31efc0014a778096014c53ac00314e700743df8a7192961f92537c78b0f01299e53387f094db2314535c7db14d324ec38c4a67929622ca532c6610cbe0092531c30305a5298631e8a5f85e61d2a52ec02d0f86253c3f94a5b8fe600b252cc74914af1f4c4ad4a55925a259449d4a5382d21722528c14b04ed29365268a44949f0a0c4e04a4d948e0564525c9c114930a344c74a4784fa09cc522c9c10506269a521c0c10049) (ReplayFast.packedGroup 6 0x366614a8d989c07112c2194e018bd21cc23dfc5770afe000c0a387bf1296209a6ffc10d05020db26fec0d10a3637ee011832c9bf3003c04a4df7886218926fac5710ad6049c2714df392c61dc26f8c4310c3d37be09083a29bdb122423d870a9bd71c1423e870c9bd3077c1d14de787e61b5a6f2c4310d6a187a6f1c43109152446494891092af255c38e4de18a3a15b26e9c00f012d21764a0885c921b055c2d147f392b224323f3c7351baa1a5c01687f3129e1f9c6e9863b0c7200722d4c3c90b51255e4ab893c81ef03dc1694ddf896215c26eec6550cae00926edca650eb937660d982d08fe31fc40164dd78896169a6eac50505f61d326e9c74b0e920bec17c85030039374629387729b9f02ec1324dcd826a0b423f6c01d11ba1fb26e5c6d91b932fcc4924dc78e6e3716316874a9b871c1422a870a99bf126c66f8d3a9b8303c41d04dbf96a6231a6decbdf19d936ee092839e9b731cd43a54bc9979200b26dbc7df0f871f0c0014a81844a0074540884e912324e44484db586121d726d9c5f309b61cca464c9411192133a6d8c5f30e5936be060805c9b5b003c0464dab826e0b426d4c9630db1369e00784db0129369616d895792b2255c3a54da389b61cc26d0c6b30f1136166c287189b3f1a443b74d9d893e299e533802c9b3706ec1684d9982b22f026cbc21502be065a6cac0ed017e04aa6c9c11f014e03fa6c8c6d9027608540cb4d8f8bd21cb26c6c7351b1718f43a54d898c7a360a66ec6d711ff337447f4d878f6212cc3854d85927623164b288c5099d360e36c874b1b032d4c4914d7f87921682547c2d905a2030c5474bb1805a1fc43ee46738cce2ec2338c671004619ca6bec73715b535ee01687f1109935e63b88d77866a27026bac021003e19d21aac44d00490d4e1aa802f06a5348e4ad88e50a0a348c3a64d738a561dca6b8c7110e2634843b84d6f87d611e4243870696971c445a54d6d8a2e14640124d6b8a3e153c6b4c4630999359e01080230645359624d867f0c5a1b5a6b1c27704e6033402c4d6193be0b8c4f84d5f88aa12d2618c577186135762f78c9a925f24bc38a4d5b87e615226acc14d0b45355e358834d0f05355612389be965705045958cc69aa710cc27c4d518aee15e45124d4f848e2d3e1ef8715169e16c23f8c94b0fe12cae59582629a9b16c45e6858e91771c5445d84cc9a971e243c083470f79246e4a5891a9a9300b403387f7123a20226a3c24704c523e626088f90b2535161e183f5166613026a1c06f09853506174895b0e9d34fe3c9872a9a7b1cdc31987489a771cd46444d398e6a1d2269bc2230dbd31060288c409a6b1e5c1a848bd928222f42604d338c7a0f0c698c7491a5f2e842604d2d928222f2684c7351a1134ae359878091ef250447b480d92822032690cd2112d534a63cb872e9a4f0aa43984d258e6a18f45cf8ce30e91227e4a0889e9a4702d42a54d21920a16c268fc73b0ee12c5658a83f49a3b15dc31e8c509a3719f43104d0992b2342268cc32f06e1345e3c686a90f01345626685b1120a232a689cb250edd220e49388829a232e7c65c87729a1f32e43b74d0d82d21712685c5cf0b8934264ab87489a0f25ac36e89279252249a682c3df1a07126c1fa4d018e322fbe5f784c0966b05642e985a49183230459a826499ff0cd43b84b9d87be2e7267ec62b192533ee34383df19f32f543b74cf78bc61c323fac7f5005933d61ef84d0963f2c7c38c4cf38b9a1682678c67d0e112e565ca854a99df1544473c8e911cd33b639b862d0e912b46568860c99d72d543a84ce98c7a163a673c13b0b21339639c82e90e9920f639c883c99c72bc44aa4ce18ede337e36b896392c633764b2892099b72f7c3a64cd98e92335e5ef876e94b3296438d4cd58d0e334e5fa876e99a32d4c4714ccf8cfe15f42d84ccd8c521d72665c32f0f05332619786d90cfa1e0a1afc35f0a95331e0a08aea99571cec6554cc58c52163a661caf111712bf657e802c998332ec65fc7d30e3132f602882669977126c2a44b4f969e24ba65cc9691207250448148e18282098c5958aec8fb70f7c24d84cd118a1f6c47085489177231c4ac892e8fa322ec3e888e30a952a7e1ef83c3099a2a7c2604c3f987e1c7249fc28f021a1c742a587d38fa624fa65bc2db0e992f465e884c2996b04342a54cb3979e24ea658c2230db132be27d8570995b14c42b84cab8d021dba654c67d0edd329e1ea841e994b13ec2a44ca38cfa1e02650c73b1911327e6028aec993b0b6c3b04c9b853a1cb23f2c01d0852229c3f24c99980a164264bc721156a164252ac71514aa1c7a64ac50f0ebd324e2bc859099231e343ae4c8f8f1a1d6a443caf904d51f663ec8886991b258c3ed88f30b21322e34885b0991314843b74c8789fe130c5d0874e990b05cc36c4a5794ae23da641c49b0dad320624d86de98ff0f7c2da4c7d8d2216ca63dc3c10b1d31e6319874e98ef1e943ad4c758f4a1d8a639c4fb0ec131c6314876098df15e431a8c6d878a163a635c7370c661d2a634c78b0eb5319e1ea841f09bd31962bc8a978c56163a3e1c94f0f851f163e283bd152d2a160858a71950a00b2425c01d14e220ba3e7c84b08521f3c4574c6397720fd221dc6150c1a10ec2144c618e6e18cc52f404d809a099262fc051098929ae53588fe98bb)) (q (ReplayFast.packedGroup 6 0x1dbc013896910ba3adc77e824712da239c4b388691e2a1d7c16d826505820afc02580d70a9613f462d8e8d10ad3c560a082470ede13ec73a4f1392de1f6478089c09e1f263c3b7896912ce21a44b787d91e12217477e82471e2635dc7878d4704ce0b6c3af875d09f6145478a4f0f8ede050460b8f1b0ebe0c747874f1b8a2a3c3a789c98f0ede25a44b3886912de1f64784885d1dfa091c78982db04ca0b040258051013e2064409881d021e25b447387cd1e3313f42a54f13931e1dbc4b4896710d225bc3ec8f0910ba3bf412388f70ebe1d7427d85151e163c4c78a82669e2f136c73e4f1580a218a44b688e712d223dc7878597078a39842a54f1392d2217477e81411e1d3c4660d89c69e1f25ac49386291702306c50e8f0d8db21b5c10c8e409e1718a428a8c1314ca19bc4f889ed0af205042c84f0990ba3bf4123833505ba0dac13282c1057e085c10e804b013e211e40b8819108e06a43e38f078b02215a782c0511bfe2e341324f0383621882780c2dd1dff04141b64efd848e0b9c77dc05304c93be613280af05813bde40a884303520b1477ac039013d3bce3288eec9de319742d34eef800e0fea776c5cd0b453bae31f84990dad3ba62bc86350c193a1e2bc86991d0d3b9e0a08af91a8d3b960a085969dc700e40578b0583ee2c1273cce6f0a26145473c4ee18d42170a76fc86d12dd3b7669683b309893b6e28084fd15053b661438eb7848e3ada76bc2851673014459c8c529dab13f424a4ed38e5e2704768c2a512e93b3e4f685cf13dd3b36028897096db0cd41468b6c9d97193400e89189d93126c34086d69d8f17b451d4ec5821e1542761c16114b9125624a85489d8304041cf4ebf8cc61c0a75ecc2b09693aee4d08e9b146d3ae6111836a9d6f0b9475ac13d04c53ace0b2817e9d63088c36e4eaf945e126c5004ead914e316a755c2db0ec539d64b4896d1a5a2f4c73a88569d532f8c49d4ea791ce1522752c13315c53a8e3ec896e9d4333ec5034e9f8afa3a761ef8d149d37088c13f836a9d330a943994e978afa1a444448e9592ce1dba749c48707d53a462e785c29d1f08645384e8d90821f042c081a89d1718c45414e8984321b72743c59114b618d45414e85867a0cec5384e83850e1c6a740c5d50e5939fe3e1880500cd39f62ed872a9cf70cec3b7847115fa0f9a73cca6516821d7273bc5770af2277435989de9ceb239c26685491ce70eb426184c100960fcc21e8e6a9ce3091c4444e6f8eb61d7c736c31d14c939ae1e38e698f82223a733c33b1a91399644489669cc718a43ad4e61821e397e3e688229cbb091c5988b851112099c6a3857b00a6012c17287c118b6396e27e8e59878a130272bc7c71155395640e810e96cf0cd45b389289717152c5c584fd14e1394e729828d05062632729c993050e26aa728c96916f6393e38d8e4d931e0a1c4d3492985ba24a2725c73d1c49392623d84850845391e171836a9c8b06ec5474e43942628dc4c3854b0a9204240818e418932124c5384e3f96aa31aa71ec98f052225d271dc9cb0c66271a71cc291000e060271bc0f1025538d6105820f027138ce0b685ca9c6306ec6ee86209c5f377430f4e2d8bae170a715c7390e6e277a714c47b0975389e24283ee98fb15f463e4e25937e388e6bb87729c333864710ca350c66288a70fc9cd1956272a70eca35147628b470dc67f0c15386651a8e151445385e6a886330b1d38562bc858e92a3254451786331439384e24d800707f1384624486c9184f00bc29e4ac38dd21bc430f49658e721cd44f349599586283a4a9c98f051625d24a8c62d0c7a286a4a7c207006925364e3892f134d252e12081df1293074c31049418e7233943a4863d136124e62e285cb081217fa49bc2e90e7218f44978ba30e9524d630f88f10cf524ce3108931826a169a497c14115e524b62ed87309253091c13f891d8282098a48ac5e70e6123c630f81d90c4d23be086828b06e5237609f8aea90f71ea4613401d90f60072001c87b0005209643d88248fc721ec3f1402d91ba00b23e5c8dd0f9522b646e88ac8fd724743f547cd923a1f323e4c91d0f911fde49c87f68f8f24e43e3486592722192415c9391055201e49c88068fc324e43f048ed929e23b22c1c94f0b0509364a7824c91d3253c48a48d3929e234a454c94f1151210e4a788429053253c41448b1929622c240dc94b10351fe64a587f890e7252c439484192962102417c94b105d200e4a5880290af250442b488992b224ba3fec9590ff921a64ac886890ab259442a40eb92ca03aa020c889008121b6444886c9023222440847ef91d21fba466c8e911990ec649483b08e8325443a048ed929a1d02458c9490e8122364a987408e2b24dc38a488b926a1c5242bc9310e292156496871490a724cc38a458391de160a40dc8ed0b051ffe478858288eb22c423a43b1911a0ec23fec88b0761093642a824c8ff3214c12647f790ae0932075c81b01d501063ff80408fdf1ff4020402d8ff200b23f5c7f7005900763f7801c8fd31fa400e47cd8fd60072001c7cd00051f2e3e580028f931f2400147c78f8e000a6a6c5771a9930763d38c1c9c1f1cf43ba4e0d8cfe2f122dcc57d0b7136ce1538db29c1717a45ab4da7854e369a704c73514bd381e39a877095a71cdc5694db58f4636d2702c2991781) (ReplayFast.packedGroup 6 0x3b164e78fb11d8a0a1c741893d170a1cf479f8f289d8b0a1c741894511ce2dec29285270e7a0cec19a8d7713a21e9c3f88f73139a207424c8ec49c871cf43b9833506760cf43b782471f7628f44fa87a7146e1a347d58e43027a3b5a721c06d1c8623946968f429f771cf46268fb5128a239c73d4fb98cb2169a026c24705ce01327dbc2471e793cc602882850e7a091c626893d170a3cc41334fb5850a31347be893d1662011a7d9c1a30c413ebe39e8773066a0cec19e8f7d1f622e2e741894511ce2e2a79bc7f11f5d3ca6143873d1e523cda7d8c2870e3a2acc77e4f7d850e3df27d7c81d1d8935e639e8d789f5b0bac3a581c5057d3a263478e889f570cf419d8a5a9f532e2423883f89f4f192446e4fa5866a3e7a72ece5d134d3e8e3b9833b067a1d343a485491cf60bac2208a709f43112425a4f9f85c63e76086836c9f3701bc2a54f999cf6152c72ac7f10166395201ec0df007a027a7cbc1ef02fd3e56074851f14b53dfe0708f7e95f32be41324f33848e24f449d8b8510d22c8c6a382bf0ee2073c7994ef9848e0ba46ea895b12aa21744338ef89f27257c473854a892b140c24a4f61866a0cec19e824705d23e4c38e893d12762d4c5c28869164633946ea874b1a8e099428181cf008a14843e68c5b0ede206442087e71ec13e4e174871d127a24ec4a28b53170a2c8c4738ce51baa1d2c6a38503039e3e327c8ca570e953e3e01b84ce9f1b2a0c7c38a5a9f171a445144f89827a09a27c3c5251cf62e242818e619cc2153a7c2c60703513e0e5bd8f0a9ee70cd419d833d1ee53e0601e84ce9ee71c7449e8b851d6e2a0c52d85251ee53dfe1238eb704ca1f3401c8819013d3dce4b488e5103e3dcc52d4f7d95f23b627b9cb89021e153a72ece5d13a53d7606d854a9cbb397415889651eba3dcc4e24f7b8fda21240d44f79848e256c4aa885d10ae219c16082bf0c1206a400b813d013e3dde02582689eeb265c12382e914260a1c558893d12762d4c4348b230e960afc3b886290c0a068c33e8621141d3dce27f8ce512aa2c8c3b985250a4e1dc4174824710ce0afc0fb82c112b634b47b587eb10323db404f4f7180a609a27b7c2471dfa0994025809e9edb014c2614f6b8096130a7aec2b11cba25947ae89c49ed324144294b6b8a522daa7b3c47109992f562948bd517593d764c78f5d050a13fc67282e912aa2c8c4af88e71cf6256c5e9885d1a5a091c7b3814104d2012c2908e67099d3d9e2908549099a39cc42a4f65850e1c6c7b1c287048e0ba449e893b16a62e144348ce50e963b6477e8265088e012c62d87e90f8e215440988410b023d8604f8f5f83520b127aec4ff19ca257c47389551646256c42e8d2d06760cf412382e91dfa3adc132804b077239ee2928e7a87731fc41dc8a5a9cbb39744d34f5b878a29c27acc57913693d5e4db868713653d564da8681136d3d4e0278078994b1d6c2468ca49ea31d7c3ae866f182501263f88a5b1db630fc26083c5077a316c02487c2808f1fc452d8edb187e013c02383b998b60ee43e14f4f88523d364548a5a9e9715ec3e14f498a42133a72ece5d13893d1e261844309893d165088681141d397672e89d09e873b6c6294bb590c2203c3eb885f1142014400383c315422ed460a4f4187661692733c33d1ccd3cfe7988c5c9e531c7449e8b851d6e3bf44a288e712762c8c39e8f311e520cf419d876d1715397672e873d13a5397672e89d29e7b0b747824f3b89b63c5279cc8c109853c261e184c497173c240878b8a9e6f1c7449e8b851d6e3bf449d8b2312861f543b887730a4e149479a8f2682cb05940be4f3583e207ec0be4f3383ee29c23ffc889098a0ea43ff4f278e3a24f45988f269e631c7449d8b230ee614942938771127a2e1477e88691662091c7988869166204f40a0824709fa3b6c3f68a5b11121a6434e81f70ffe0ea415f826109893cc67918f3109820ea44444f318f921f1c40c87f5013e07dc1634f2f81320b02796c7f114b6316c76d83c509913ca638e893d170a3bf449d8b2316621dbc3b885270a4a0cec793c7f10fea296c62d8edb07721f1c791c04b187d0ee61dc84c09e3f2dec4354f0b8e3a273a784c81d103e1fc476d8e7b9712152272ec98f1cba09fc4e08521048e263c7848f0b182e3c7c74688f311f62f3c59187d70ee60cf419d84cd10aa11c42d683ad14b639ec3e183c300961312788c8e319753c262908c170ede25a447b8f091e1705047884f099e223a363148f0f0b2215e453289ca9cbb263c7468f091e16148460b8f1f182e397460e8f0f14ca387a72ece5d12cd3c2e7468521131e3c247938f0b12d21dcc19a8f290a2a3cb479189ec9e5b1d7c16d8d4710b22f3c42f8aa3131e3c2c4b48773067a18a41238b2b099a21542bd8e7b1e570f0c2cb4f299702299478d4f0b91ee21746a382db05ba3c2c3af4f2785621d7416d8d4710b23c865918e249e1305047908f090a42388a792c68713dd2bd604f8af503513c8e32c866313e232ac4f94f1380a2099443087d718a53c260a08f211e120cf47894f21982e3c7e7878c1b183a299478eca1d0d02286a784c96f0fb2259c43489691e12270278dc9f10d0227ca746c5211d193c562f3872a9e1f145460c4e8d931e091c3b7896912ce217475b8f0f1d1a351c16d875f09f6397473a4e8d867a))) (q (q (ReplayFast.packedGroup 6 0x351c47982b512162b6a7bac97f13fa296c7ba902b124a3efa816d02d205e21843eb90331cde260a819ce6f140240c60288f08a04b1ebc28e9024a05f40b464a814105b6351a816ce6f143540962878c170ebe15ac22a8b40a047408c812502b800e014414282471a5a203442e8857098a01dc0268eb7077e0ea40308a74a05311fc1f55025a04a2732813c56f0aea11ec25b50259382402613f9008a0470ee47f189cd13a221ec8118e1f12d223dc81189cb138e33f60a08cfca0471ebc7374b37966e1312807c62b139530663b78cab0d0e289243dc7af10f6146460c4f1f857e3c7c38d43b98772263a5b6c8b3093921f66328bab19550ee61dc8f470e7a091c43e41f783ee3ca21dccb6d139a274480783b9139d408615a8770a03f2a8c4294e6f8a1e39ba80ec9270dad406e1e189c6a0331cf419d90178d1e1dc25adc66d16b5404e1e18c64a01f3f8c4e7873d050e1c6c49e893b11ea2e1459187730ede1a348098ebb1db20a1c77e900f138d40561df83f4a0270a1c38d901192762c8c70f500f9dc63a125c5c31b1ad90ee6143871b127a2e1476c893b1646250c493873d07722e2c806c6810ee12e2e294852b050e1c6c49e8b851db224ec5918943124e21a4598873d07721dc43478b8aa01715f44445003893a3dc600e88b685cf091c1738f709dc70f1431f8ee49d772c2418e887a96db1cf41238fe320063d1c43ecb6d1dc63aec4fa833510f93aee38d89470fb235dc75d4ee39e8e1cf41238a3713e60cd416e871b127a24ec5c288691646099416082bf16e21dc40718ee296db3d1c39e82b116da40244fa871b1e433c8449d50098e7a0cd47948ea30ee52db639e8a3716da27ca803c42f096d3d1e143827f13e93aee79489c090fb3aec16e81f7910221fc43e885d10d22c8c75b82c103ee0afa794c2dd1d712e2e52d8843102a3b641438efd15063d1c123804b013e3ca21dcc529170a2cc477e8b8b1ed60ee275dc9f505ba3aea802ce530e35400e3d489d09a0f1a3c10c8d06a0033ff47ff8c5b0a06190c3a44fff8a0a0bb43a64ffd85d63fee322874a9a872f4c6968d43099d32165cd863d190a2baa7cdcd2d17a6239c2618f9b099d08a63f887f5109a20cc1148eb29ff3073c3a542298452072c175874a9fef18ec3a54d079a0e1dc27fac4fb19393fce145810d06e13fc632086d89f973f2c3104fe39fc6269a7cec3351f393fbe1ef83f49fdb1f843f44e5d9cba0fd27f5c54901ba15427f4c499088a1b5a1ebc3d709993f9e08580bb0a953f962bb8a2c9fc705944e94fb19f6204427f0c85d04c905960b289c49fbf141c2848fd11d093dde0a08f771e953e1e26d89149ebf1fb442482e9048e3d7a762c2e90e7a21644318b2312c21dbc672874b0d1a141c28486451d0907de5b8877101c607dc52d86811d8905964c7816505d21cf41238f8709fe33944aa886716460b043b98f7996e21dc4071824712aa219c15f81f7005a1fac42488191ef13f762d185a70bce0f2a5d1cba319c93f5e1428c389f0f3e1c27f824719ca256c696852506760cf439e87f50986012c3e38857075213027cccba304c93e1e7eb8f7f12be239c39e89551646256c42e833506760cf47c38f991df13e1e7bf895f11ce2554591895b1a5a13fc7b6873d066a0cec19e8f871fb73ed42a54fd99f563bdc78387c29f3313fc7cc4fd785d2091c1428f7f12b6217461c4f7f89fe33927afcf7f1ebd348634d83dd1a422eb27eac0391df206a27e9c17b0db93f4610f86450db133466728cd10a913dee3478f7a9f6f1fb44244e5d979e226a423c2811f6d05964c781651cba211c4e84fcf854a24b27b1c3d50999211e3d1879f1f9e25a44b3896f10d21f644238f63138124b626d892c9edf0eb41f3484790ba1cf412389f3066a0b7413f8f0106d6099416082bf1d6e085c01c88471edd3f3e39e8247139a388c29389c1066a0b7413f82230ee20dac3478681110221fc42e88691d6e099416082bf007202bc57a4e238e7a388a7c4c49b0db93dd6142804d1d6e2a0a7b1c3351d370b7474d4f61866a1dca163c039058d3be612382e51f1105960b289ce956319442d0416582ca1cf477c8997050e2ac47ba8f33867a0cec7b14ef99df20a1c4c74ef99626059439e8f610ee62dc4293871b0e7a3be4174893d16a633943a585031e653f3609a86249f9704d42d14fc98a023db27e3c5cd0cc6168a72fc54b0a92036408784991cbd3f1619a8fc385ba37fa0b2c1651f832fd44e74fbf892e18bc36b4fbd83460afa638c2db18e13eee00383f69f6b043c7d8c7eb10453ea60038fa89f5f21a443f4f3f93821e9c4e64e4394ca1d826e7c2471b9d05960b289c4960b091c13282c1057e012c0718b0497173eac79f843f15050ee619d833d16620ee20b2ce5d1c8614844c7816517151ffe32c876082cb0a1439e8773066a0cec19e876f0a0213f43ff8a3d13ea1e9c51b868d0d0e296c3fa8edb106604f410f8eb710be1f540b247ff80a20a1439e877306760cf43b78247189a3df449e8b31170a099c0a08fb50fda2eb434b87fe9b9f0b9c6e74b8b8a02273c39e8773066a0cec19e8f7d17153dce76d8a5a9e7f1db47d586d71e63111c5414ed794b63b1642181a89c87397476289cf131e390c7d74ec5931e3b5c7624f2983520b1a76bc9cf0a4a149c7da833b1e61) (ReplayFast.packedGroup 6 0xc7c1908aeea06f1d743ad85a301a22fb281ac95b0e95230602888c1098940ce2598574a05f19f4382502d85a6075c16c502b8dae409658c871aa03f07cc0d3501d82b2168a804c2f304fe05047bc4fdf8af21a042c78fd999623f5647a89229fa715e480f8cfc9efb1d2c3a482f705ea10fc8014f7991ee21747bbc5911ecb1c4c1314f5f9c1e258c6584de781e204a2692d01f0b1d23fe32e865b04e609dc066802487e70be4324874a87831cd431e85770d0e0fcc3b8876f01d223fc1e085b11a9a34944808903088623d45a9892515d61d2c36b80bd039a316c5c487f087831a1c39a83f30ee223fc3b785770c7a0f04492892311ee2d4c575858f0e921d2c642c443017a073479943c18e6a1a1c1f9876f08de0f043b888ff01d215dc31e86d70fe222cc642858f154625743a4843f0a821272642c46f087a148424e43f38d0e15dc39a863d12d2259c4b588f712062d4c4938aeb0b1e2e6c64287490e961b640e6844303da02f454187ed109e20b41128e0902890f0634385770e6a18f41e0876f12d225ac47b89271bce163a1e0c3f30d0e15dc39a863d124a248c49088f716a62c8c575858f0e921d2c3b881cd078202f447f8f3395063be21f9c6870aee1cd431e86d70db2125c1f9858f11e62a8c591895d0ee21d243a588ff1df202f40e48a8291ff1a1c31e81f903de2e6c47f86d897830a5c5e04f078d7a1e2277cc46f1def03a452d4ee7808a09241324edf8bd63b5e007842094fb15f453e4e679cce273c19d833d0e7a3d92769c6a10b893b1611a80349ccf131c4e88c1d1aed341e287875a99f3143c2c14c778a1e198c63b481b983a27b2302c23b0e11160e3d2875e898f00a44c742e783820afa114c051189a2acc13241c1838206a20fbc68d07b633e20bad01d12b900a60fb8fe31cce00a44e6817505d21cf41238229028218f43a5895b12aa23dc42e886716461644160901916e2038c7bb8a5a84530ba439e8247045225544338b231ef20b02114c2e90e7a091c29f8ce50e963ff428385090c5a1f3400e8a8318b6206445b852b0a52296c3478219203225a44b3896b1206215c4348927057e0b040f9809f0002206c36e85b707be12720bac029139a08a40ba895b12ba249c4aa88671646160c322864310ba1db429484c705cd160e3b6873d0dae2e24263c33d06761fd412382e90eda3f7c7d58d2d0e7a181421e8583098e3c1c464c04b0f8d18167ef8fd11e65160e00d8ee684531db419d82e90e7a091c0ba895b12ba255442e892710ce2c8c77e82651d6e012c11490250dad08a619d833d0e7a2e247ec41758a523be2057c73d10d625a4302402985d21cf4123802909b213540ba80af0ee625a44b38bd316a621a4672874b1ffa0b0432180b10f9a206446440af815e0a142c1897a82f72044467417585d21cf4123898514060a147eb902b000e217c42c885512b625a43ea8bcf0ee61dbc266833d06760cd42d68471045100a6174873d048e14fc4e681750ee625a44b38d2d10ba240c5a9886919ca1d2c7fe82bf0582190c31e862d01621f343f68a8318b6206442488b5005206a4013868f03e6215c04f80010096206c2db8d07093a0fcc2624029805200ac7ea809e82eb27340ba873d12aa2c8c3b7868d048e0ba44ad885d11ee0cec19e8a5b02f6050431e8f770b2105ee0ba873d12aa2c8c3b78687015e402476941758e7a0ba43a5863d0c5a190c7fe8ce5015e0cec19e8509205a3b143e687ed1032212439e868d0ede25ac493896710d225a44819009048e3b4c0d482c5013e012c134817502f616dc23186dc9da70a1413e8ed30e621ebc76740af86760cf4174873d048e3b5c4ad895510ba219c59182651d6e1dbc655868d14b6210c0d482c5015e3bda76bc2e919ca1cf43a58ffd0c5a3b5c321833b205a3b143468f5f1dbe1dba76bc33b067a1cf41238dcf016221644338b23058a1dbc3468ed69ef700b44244e679cce07da173ce851fa60b9a799cf6d1d093b9e1238019087a3bdc2634e838c7a1b5a733ce67139e0ba439e8247050e1c6c49e893b16a62e144348b2319ca1d2c7fe90191b9e190c3168e83057e3dec3b84e839b9e1cf47af4e6785d21cf41238a37050e3b9c7418f7d127a24ec5a98b8510d22c8c672874b1b9e111c3f689170c96399c302c2bf0c0a1dc2733c73d1e65232601e84ce8b07160c4b4896717a62d4c26683db1df1160e762873d0ede32ac343868d0b063be4025895b1cce2322812c64320493be639e8ce51ffa40b22c1cfab05d21cf41238ef904d205048168ce512b634b442b84c70752160a816c5090a0e3a12812c62d1ebd408e754871a9eeb21b44b041f783ee263a1dcc7d711150ad61408c3883ef0ee439e82471fc6408c15a8f75147227dc19a82dd04fe07da7bac51d05621e847ba84d50a1e1d6c3af8d6703ca0c8c06180c909f215c423b84b69eeb1e8428e82b10a1e15bc3ad875f01923a360f28322856b0ad44e84d078e7a296c7d58d06856b0ad44e6487b90be2a8c67e42b590f6409426a84d90f5e1cf4123852b0a520ad4142897f028239bc60b89831d1a15e480f42b58a7e40b434082b510be21644308aa3124e2c8c3eb880f19fa40644bf89fd14b601446298fbf11a6305405b850a856b1cf415a896911ee33f44bf902b13f90ad6340873d20321dc47ba814119fa)) (q (ReplayFast.packedGroup 6 0x259c6968b53234a13025f8c3b317e1475639c91d385c61d2a8e8c05904f1473e23284730dad3326664836aa39b088c1b9481d903a04428e5c62b19311b5636a854e8da31b441b751c983960daa8e3c6290da21d8416d836aa38b1c6455a8592a3870cbc6ff51c18c6616428dfc7191a1313fc684893ca37b0bcc13251bb816646e67b8849ea36f22d424f4c378c7a30da698c62d1a6146d616d826aa36713fc67651b19aca13fc4918b5319d946be24d83c30dae3f542c751ad979e311a8d5c4ff186146a65e790c8a34f0ecc2d051a587662fc43a451a380d602528d0c49f0a9d24fe290893ea33f0fbc211519d805a20d40b1519b85c626fa8ccc23d0e09458e2e99162985b05046168928a32f0c3c16851958c56182a8c9c96f0fb20daa7d7cfaf057d46460dd8624a31309dc13980cd2311463e139918d86160c34012518b84ee09cc2d185a5019a11648c4c1e50049461e290876f099a11c41f3518581fa00d280bc1ef202d2cbe2ee8b2ea3071d243a6864305da316a8c0c29d053e00428bfc4df0022107a8bec2991da245ee62989a6a2f3088c38d8b190db145de22d80d1004935b68b985191ada2e048bac3110eb945ce3af875b06262e028b8ca6506421d7a8b7c8f710ba3d942c9516d82d6171263dc64718f5125617482f9067e21cc62d40b5892a15242a5848f016a29c28b5c34b0f0945a63c88e8f8d7e0d243c14491a0563f4436c8fbf09223a3a8b3c7a7047a1c328b2c77116e243e40f88a5aa2c7176433d516189661ec42ba510d970a2d4c598828318760bcc89f8f6b0e221cdc5a5910d1df6073c53984451233007448c864aa2bf1c6c55a8c64976f014c8ad8bb70985457624c84fd2285456e08585010a9545664d689b707be34548abc67f136945561108a709677050c59d5153874a13327a1c051021a2f2403c8f430fbe003282cd059098545465358e0ca29f19fc74f514d83ba090a8a5c0c301514526063839ea28f032c0954ef788ca3bda8a2c52b06721dda8a1c5210a9145063c7875aa27f0bcc3a84a73878a0ef4539513d83f2430a89dc1290ae144ce2bb912f226a3cd489951398966175c20f513789a211bc267513591ba29d2899cec314b605f40e58a829e6b058479a85b2a263018c26780dd00e939be3d48e6ea25f04fc53a512d898a05041de826704d61c4c124908f0b221f1c0e887e8a257135473e4b3780a22cda894c5ef0e652e8e5d18af2a24f1adc83f51258d661e0a891c78d0f053bbe0038eef21ca0fda59dc3f305f22d2a372c6e50ae12cde1e18b3b166d448626a872a97930bbc0a1826a86832f241a0511f843a04fc0be511d87be0f0c7dd511b924e32c288cc2dd048e2caa88bc529175944565e98f48966f050459b871315d9444e3488d1e876f0edc2bd8592a22312ac381510f821a01d2250cb89094144363a28d00a21713fc6294e6389f6398a884c21b1c81441e19b9105867229c2881c7970e59440627f84c0a1ff1e8c39650fd8912187a87dc6b90a721e2287cc0db01ba1dca87bc7890dd21e1287ac22305e6360a879cb5310fd43c639c874aa1df092444450ed8e6e1d32875c0e9179543a608f856ca1cf07e4873484b9096058a873c1ed06d5439623184a08dab1b541b950e3861e09e2870c4fb0ad5402e39b900aa1bf1eac5c850dd84463e2275ac2ef1d69436e177826321b3071c1b540418096010286bc4ff20f943567f68008a1a720ac0a350d188de16c2867c21106ad43360dc834d05b1432e179836a9df70bc477d4b798e3a2de41b650c98a520f6c26650c78d02347a46ac7cd11aa142a862c5dd0e61430e3e18ef8a1830bcc02884ff1e7142fe10582d8a17b1cbc39585e90551398e731858e976b01445da50bb8f5a17b43994f999f321d2a85cc6970fe142de5c4849ca16b11fc2e54ffb85f23fea659ccb309a142ce17f90b18f9a21ba857c5070e9142b613b837504f111b623690ab874e10a2854c89707cd429e1528ae89ebb148c7ae50a58f9a21bc17e50a38a6e1e12800c739200129a642a8a68a1430c0c168509f840a0902780c3331e01427639e833d1ba108a61448228a1371e446124ba78d1a2e9a84cc68d0a521dda84bc7a9192942561b880b506d5424e21e843f09814246847836d016e02cc261508f817a423605c84c2a1171a34292876e83ef14a40fb50898462084a843c5310f0942163d4875ea1070ba44ab508197f61d2a83fc1b90c4133fe39e8cfea0fb1cd461d507b850e05042bc8c96a0f3049c1d050778282325a55cc535157141d63b9907396e22c12838c05f02020232837c7af170d22164518884a0db15ec3e04bb582822ed41334b3782822cda835c9270db12cde1e18b3704cd41a6153872ea0cf088c0be50658446418e39a86871b05217e1ef800700a2217c42c886111422f3c3eb880f07f2311c2618c15091a147427d810120c315c4391856ca0bf05041118f7911020daa3e8c10d0fa2314a82ec5db07d5416e1a387970f0941667b5814320af014c82ac3c5077a29d2829c85512a94146080854aa09f15f468a504d840a0e82825c0f506a1412609881290ab203bc3c2504781e204b2725c5211c95411632482f50ea1324e0a18c92a087197432d8024a083008400f8678a07f2ee41fc503d8bda109281dc3e307ca297281cc31f06420092577c75d0eb6) (ReplayFast.packedGroup 6 0x4cee2be933a9e3f0cd478f53618dfa15ba9afc307060a00929aec82302214d6e2e88bd8a6b31d849abc313062200929aac75f0eb60c4c5ad535395ba188454881e5089e19ea9a8c78d22e535b63d28d6ca69f15e4635863315a14d3635e8789090a172a783c5351e0d4d2e3b88b71123d47260e891c8a1b3073486c5349835e0b429a3c27d04ee39329a2c6a50d4e00d29a1c1d121494d0613182670b2602e422287e8a67f050c57581d104c54cf63298622a677091c1418a54a6731fa404d87f4a38315e48e0533785023b9a99ad0390eba078c13c53338a7600d2998c63318614cbe0ac901d0b4a11648c4532d8ade15cc22984b6a65707940f1827a9f4b3e9487991d4a653015c14b8274a3731c644a288e712762c8c49e8b530a4213fc69d87351baa152c6218e7b0ee643e40fe8fb49fcf15247f391b8a64f13fc69e53258e6e13fc7a78749264704142918f92a643176c20f841b09b6004298fca650c414c76189831105960094609842f09f11b9637186e4995b13fc6568996a6371c644e740f781fa03da247c3dd091e0fe298cc7771972484a910c68724422e6a98bca390e6a28ea98ac70f192d4c469889170a62701a407f4ff184423fc2988c5130a2a40e46ed5171a2e21d6a987c7a31cf14c3648388cd2617148462353098a4233ea894c2a30f5a44a2983c5dd0b894c160a68e34a6071afc3c4530181e602a237bc56f0dee15b297fc3c307e94bf62e885c4a5f7029416b52f98d2226d297bc5f120114bd600791a2a5e703f495c52f1828a058c4178826a5df0bd4110836aa5db049c2b94fb79f6e407a975c41b083e4ba600784e0a5cf1abc3c052e58be21c32971c00f08394b862bc8a54a5bf0d2c94152dd81fa15c296dc629091a1c0a96cc4ff0a422a7c39a896912ce25b46968bd316a6239c26084c3099a34e43a69143078a02e41f2864923714b5e8cf81938326004296ac2a71ba54b4e23b8fa0a5a3047c01a4cd98e6a3362967cfe313514b361e089b6a5971c14964c1d3047d4b1e6a1854aa58b26a4961ccff17be4752960c169033935361e18d4ca57f1cdc66b8d3c9e9f13fc69e895d122235f4569892712b623dc31985790e6e30dc63786d70db20ef424981eb1e9d4af62428b9289a714ac3b980e509a54aee3488d4ca57314bc01a52b7a3aa4ad65ef8f60a56710c41f552b18966135485d856b054a0a8c008903d984240f2957c3c3255b0f7c6a652ab93de27ac4f989ed0aee13fc31e92a9a0a61d22953c9db028226424a6c94d131d4a9613f898ea54703e41a852a1803e146a94fc9e10c7a276a94ec0512499340e1e18d02a53726dc4d98d1d13594a662bb858ea52f26cc506910b1301455e4db91571365101e201840708b94a5644f83f4a527148c761529188ee112425c528f9ed2333a887c0510502443a946c1a30c4d4a2e35d87829cbb0f7c1e1849b1cba311a944c2110d894a1e1f784218842108c22883d0a50b18a430f8950a5070d2401a52818406067a93fc7950f0149f600781a0a013003c0cf4fdfa012266a24ac2f30929399e1278e66805305c40144bb5850a2ed2725c62b1fbd385e1ad8e4a898f1d942634165849e0592649c6011c2d1b0e31b8c928d831b0401986c29f1b1cd47c6449585f61252733c1711ccd417e13f905e80531d940144b678e7a2d9a698c7371a61131e12784c69f5b1ce47d641658eca059274bc73b1d2d41de1439076a32b15e48ca4f618e7a3d8288cc27f2231430614090c09d6b09fc75a4fff8e723ffa7fec7391ff9322e2be8c8aa48f1ce4923527b8d66172a7c2c1c51f0949e613f893697b32f6401a527789fe2fbe5f78720a4eb3d24520527386121d7a938c70f0edd49be49d8b2324b149b60a98d62a3cb14841ef91e507e949ae0828a84a4d31e8c3ad52678e9a152c0e890f90169499624d902a808b011413352638c7618e4538526185060bcc5a58c3aa4bf372436b525d97ca137a92dc1330b91337624d867f19ba383292cc52119553dce3458f72a4af13fc61e8d38a4ab475c69d525392b63e6c4af52518bc22c02927ca831ded420e39c9082a49b1ce41748f98a49714945d65249853609da529c3eb14a5491e174874aa163056414a8272860342c41804b8f971e10725d8cbb10011491672086dea4871324920c04304f548fe0dd8620a47b1c3c2c7523b9662130291cc009009636da91bc791175d48d60998d62a4670f0c918c4ff186d48be31586d8a39715e48e54c098d523022916c69d1c0e07e4909522b888a42ca914c2db244f2fec3a6522582763262911c93d0aee23d42c7522199721dda90fccdb0ee1487627f8d38a437148427f84cd1b7e34e290cc3c51a01485e0e581d106e548563ef800aa42715dc2d9521182ba04e2907c4ff187548365fa8e06a41718cc2bc8c6b0b220b6c904c13b04e5481e146871aa40b190462d52038ca61d826f9c6811be632c2900c1a10266067a8ffc6530eb547f605b836ca3f707ec52d51f98ee647de07284cea3eb19f41978e06a3e70bdc8f8c5090e9947be28383bf0981455610d9154a3db191411086d8a3d7017c04751e9878634028f3c5cf0e5947965f1889aa3c70d5c09b82d8a3c30bd43228956a3bf014413551dd80c614ac2674f6788e63d9a5b5cbcf16462daa8edc15304f130ce31e8c32a3b325a43b751d792d2)))) (q (q (q (ReplayFast.packedGroup 6 0x27bc4cd8e4b14494c665138a2f143a1a4498c4ec7879e28ec4d28a231d8e26f482f89f8a86b28e45208a3314422854315858f28672eac92c53f19aa214749f84d519aa2286c2be8a18a7e350ac4a8832f27e250bc3b98969286323dc2c789c6a85b05bc09c542b8e6a1cdc51a53e3a23600c419783b327c61214240852f09124644a11942b0a3a0cbc27985cb026e4f5c16b830913a24fec598942f0e6a1dcc4b48b7b0e324faea168a36a7c74f8c88d832f07665024a128413080210442e8942708624faca15d42b1472290451e8a33142a49be9378718a85750aca168719127a24ec5988b23285e1cd47038b9912b150be8808a16a85b28c4a068a12a85728dc508942989fe3402a13d1910d82122aa12c59d22360f2c9fe844b232213e436082cf0b7a04e29f5c56b0ada0e1c9f554118a42284a9f1d11b07660c9c8c893e30a3a14bca0894238ec21d6c18487baa823504419793f10982505e27f89c4a7c70ecc88d8327079e0f44011841323221144a0484f927de0b3c16586c10bbe16f409c813b02ba4f8c2b5856d070e1ed29f1d3e3147228f451991cb14414f8e197941527c62544a0b8e190b2e50862908a0aa7c723ec3eb93e2a83f13fc505541d9546250c98d541b84e609e4a0cc29b00b1505ea0a93f127c71314260804309fe09d413e93e2a82b28bc50e8a37282715e48e2541194722904519887d14414fc645c88bf16462a8c70c87350ee54f8e5058a0f22be284a992cd011a6228c288dc0330a7250249f8911b0bce16742e785e902de04e41e582cf089613e288dc53928124fc41a3803300620ecc1e88327079e0084228919109f24fbc20985db0be60b3c3be93e302de04b409c813b13a2254433e940f195b4c9465684c11a6222fc4f8911b133932b627f8cad141627ac6588fd5162d4c964f78a0d144a4c9450c540f944e2874508857709fe23e2a06c4ff1a6150269ff842d26b14ffe27c82cb0ec14fc69f8859d0a7200cc9ff8b97281217ac0b78139059e13e42418780a81316741a3832f079617f42258451232213e416782cb0272061c13994090ae20404a05940d147228f45038a2b22a228caa06c9cf149a1c644a387d9274227cc4f489ef22a227c2a05c9b3137226dc4da9151135950264e889cf0e32250ca03c927280b270c4e689cb139235944e25403935e26ec4dc89b7136a500627f8c34a7ff167429c834700660cbc3be87bd27fa104c20885d10bd60f242b6816f020204e416481af004a031c13c89a713a2273c729871b128e1f649d089c0a7fb16741e5844b08a213e424582cf07da4fce2df8138a7e314e49f882cb064e13e29f8c539068e4fc45cb85f70bea1044209856b27e60ecc193919127f3269c9fd93f927da28f29fcc95127f14fee49e931aa7f323d45a993f70e1e1cdc2c78a1aa7ef297c9fac74909fe27aa9f9c14b064e13e41678273030e04e29f8c5390efa0c9c9f7c3d1079e1144200848aa7db28e44fb8a3314420a0c8af53eb885a4fa61e885e726b21ed29f3c31300494f9629980ef0ad94f8e1088acf0ada15ac077877d006a1b049f0c43123214f7e207845107954f7605280cd05ad38be012842f1c5d4f6e31086551bba4f668c692faa7af08341ab53d581e601aa9e9c5791a494f461ef83f51146222a9e7c02100460caa9e6c0971c0200529dfd3bf24254f2e30687f312014f260b086950b654a3e2be928ea78f18f464c53c5878648ea9e1c31f0cd61d72763c62914460c9c1e8861f08a228d4211862b1d8d0d7e0128ac106bd4f060a592c0a77f2c7438f4c0d896630329dec5e5265d4eee1258854a73f05a49cf53b98ba64ede0a68ae2a04b0a34111902497e3249c45086d717e20fd286ac10b021a4352812d02519014ed62e985c4a7670a3475c53b1864e107a9d7c05112e94eb667e862b1fb14eae4d18e13931228e47098a14a7532c3c3af831d16b54e9e3589122a74b08c40cb53a3908e26029d0c2f306d94e7e2e985c8a73b12dc2ba539b96821d8a7a9c2030e11160e3ad93750b052b3e24480fd159d041e0838f52a7331c2c38181df047d4e5e41587e8a72b1aa43cd8786a727088c6c14b7796ee4dea9c8c0cf00b143961fb90e507f54e3e0088422a71b067c0ce81db04852dfe01080c7096e15b203bc291000e1c845bf8076a717076c120538988f20faa8b2c15304ed42e600a84dd012540560ad91890b4d159e00a8093011a159c26e4d9588b61e8c80a839f0736032c152802503b20b542878d94a02b116c0ef8025018a0b4a74fc699217132ce849901486d31a4474f436399661c621afc05704e90d76290873509fe0d8c3a6835d0e3a24ec4a28b2311ce0d7c5cc435d8a420d741b48b9517310d8e27f87350a42256c4aa895f16f62c8c473871d17320d8c2a54f3185e61cd4440895b12d2432c1b68e091876072c8b280b71e614e1e09b8626a70b2f945f384db0bf14e0e1b58b8d04c537661888dd8a70325d414789c09bcf15d46f3856aa6ff05342d2537d8d22343c63e537b84463fca9bcc14b04e54dde3af875b26eb19a481c4e938b8a3a4c2e45373856e18329b6c6af0069428e3cd936d0d621abc01a834b21454dc6008841ca6df06dc01a536d8f021e0c07e853525054dae0a7831f04f14da62be8a54a6cf04dc0de80331c6a4d962e585c50ba20faa9b1c6bf0f05) (ReplayFast.packedGroup 6 0x46442098415080232b407e8035172606d41a1834d27fe06442f985ed28562ecc908542b8a3a4c646a889d3138e1dcc4b488f70b1e25445d5ca330c5628e20c8c0fd006a0d341a181b5172614748c8832f17562ecc02e8139027605740c8806b0126274ca1589cf28e34e0438d542b9aa224f449d88f51646164c91087769757464428e832f26322eac5fb89d2a7ff06d428e85d70bb6177c09c815d02762ecc98c93ff0ee625a45bd8719146e287c4d08a311c9627d29ffca23146a504c51f4cada3220cbc9ff84f9014e0b3c01a8b9304220d0c1a681391c6604ec65685f30bda274c992cd51138e164ca1588f314664c94515542b8b2623cc591942b27ca266aa15c3c1222628ba9f2ca27144a392c4f74cad995a4c66a159318930f269490389f88eff0b24a3a8411082a104c1d9877f0b3a17442f583c90bce178ca388e0328f200d49f280fd28f200d407a80ef065e261c3648621036200941a9945928524fec9d789691a5a2deca3f8fe31c9e278aa3fcac101a6010c26253fb92ca1cf44f253af8ee61dc482386872235261ea3c803501de03e41a5816f027206c430e80250f021ef43b0903905b603344d3808f27f62cc45c293af18be261a9d7cd551ca64ebc132547d93c608a44bb547984220824310477f859251d4208840108260ecc1e8832728e60084a388023006a02a410884f90c3e1dfc719853d28f217cc0ae906f06a5503ea0789a51482288c51689e7146a27e451d82230cfe0b8c6c45479a8f21d843ad87a50f5217dc0a58d66a8f304ec1978cad281f259498cd31914814fe62c988f315462c8c4ae8c19148228d49938a16995b35445d591c519593e2e3d8870897572eac51f4cad9f16288a3bfc0a909f200d41018211065e0d243bf85310e1238cc096875b195a05742f993f8995b04ec0a585f7270a35446568a21147228cc3159478995b35444a8940f28f232b2a3dc7d926f532b650d8a190cfe32b2a3cc58f11fa1f644e089c528ef263c9bd8974a8eb0f3c1e5859d089651c6a38947381fa03d427c5471806a2e4ca37c209027151b606080a8a8d7007c0de5457936626bc4de89b7135a4c3424054539fc6278a992cb23222531fe5168c7f14112ef61238bbc890326cc4da8e0d13590b26164803300620ecca29859d28ae109c2168431090611dc2408fdd0796104c20a85d10bd6178c1ac93250ad61e741a85469933627744f78e9b13655196a328bfd28cf28a44d089e313ea28c451e873f044619fc3168d82a8cb28dc4cf89f3051a2de2992d325161e0d42a31c093012a031c02e54618afa16caa2fca0d13ba27bc4d98fc3130151764f089f3136e28444238984a64b05bc4e883510272068c0de81d70f020e041c391a304e638ac9f58719127a2cc43f9945b264a283c506857d0c5a184a992c4ff2649516e4db8c5f1309515e16480330062515c1ac545996821d82a2bd4530b3a0b2401980310a7251440548021003e0f2c20084110ba217ac24586b928ab06f4a165453859200cc01883d1064e0084054835928a314e427c544f91ee240ca249444a89b00cc0188356a8933544a1f5445943628644fe944187be322aa1fc593192626d49f7c14113394c6639a873b14652eae5188a1f145228f48898bab19253e2e6a89455244247147c58a30a443286c3488a189d8f1e642b542c99d8e0b242f685e1079d0b26763803300620ecc98c85e30b3a17942e683cb0042112c8c893ef2442147429782c9183a0d5a164c033065e05bc09c82c9287e50a4a219441140e0da45195441a8561dcc4b48d2d16f61c648808a12a85328fc5209429142d488676393190bc60f2c22585cd0bca1674019922109f14ff638c8a28a7df178c29c86af27f94c66763803307660f4419383cf0042008c22891910bae17c4a2893ef0a5e1224279931902ba04d45d982d70606511298cc51d00660cbc98c8761287e5102a04d44913794fbe763832728a20ecc1e785d70be246446a8832f281213e49f782cf0cfa514c09d944d289e50aca2ac77112d223dc5bd85930e32287aa29c0332859510ea218a2aa8a314e435793eea89f28f48e28a20a89b28fca25d1c51445511e514899b288e2862a24ca3f134a288ca23c141238951066a889d1285651043b9896911ee2dec38c8a311926287aa22c23f0f6e1c22a21ca0d145226cc8dcc35d2371510651f89a51446388483b89bca87f00cc018827900b22f041ab543d940e50f451c5439853a09ca95dc9511476289c5178a1d286e4aeaa12ca4127c7148450a511b8a422832823ca3b0a422842763d3e322360cbc76385e70b3a173c2f483cb284a0054010844b0a3a14bc8c894391b6a2ecc3b0875b208e017416487230e4a025c09c815f209e50fc9f886870eee25a44818c7d0b6e0f7c500543f945a27bc506899b144a260492c8ea39d464deaa1cc51d0bce173ca1c543d948228cc50a8a2b261a3832827ca3b144e28bca1b8691209d50ee50b8a09145a13fc3ed5439a872281c51c8a33229e28aaa1cc32f28564fc43b9940712d550de51383df14054fc65048a3b146a453c5165319859250b2910c2cf28593b1e9f1911b065e0ecc1e88327079e008c22891910826105420085db0be61b04a13851d0a5e35449f894351b6a2ecc3b0815d05b60b2409c815f1d8e4c649108a1b14321cec9be5221a442)) (q (ReplayFast.packedGroup 6 0x287c51e8a292a1a28daad2c63d248d253e6d08de5224a14ec3bd927b129e1882ad1c4f90ada03b4054550185925402ad0c15504e5567e3da857101da04a2acec9c72b370f044e65599878227caacbd247135d54069f595010e3224f447a8a970b1e507aa57c4831c053f067f194ae956b3f0455a8c212b25565643482bcab2747fc1938ac29f0740e4a884ab59f8206441d98c2107a20f3c19385d70be2187c3128ac30d461bb4352813526de2ad42999570956b19f455a942927f63e0cac983a10236358aac9c27d0cfa273c5c195918a4227127c1d47504f209cc021827d1f062ff44f14f839f0635e255acfe313c6276c4c894b3135227741438ab4ab1f26fc16282e9134d563617482c4ab174dbc310558981465612ac3c9f913d64fec6444ab58e362ad458b55859e060092ac1d46d04f156064eb957f988e2772aa6ca2b2957311c503544b858a543c4e8541d9aaa269a7e0c3b32956524c61083d1079e0c9c0108023086a175c2f88d51283a30743ad87a52a9a13e428e944b1f823892a25ca2313ce28fc50b8a2d134a261ca258d01127a24ec4448501179e092cabc912eaa9b02a401781bd02de553409c557d941e55945cc557b852e0252abcc3e309993e0e7c18968aaef23d4ab75575949e269aab9c3b3283952165118a351482521452b8d3ca83b2744a0e956eaae3104c208856aaadf271c4e58e3b1c2955b64ed89df296615e42c9556b93b60cd44f6556993ca0cd44fb55678d2233faab2c9df066a27c2a55c191076643dc61083d1079e14ec2988c8f0042104c20a85d70be22a6c35887830f3651d409689d1295609f48d1950b00b209d2ab1c1411375557e11a8708a957557ca559561943e507c680555f9462557693b8a0ea95718cc6498aa3128652ac38c89e2aab7541c3a68d3d1ac15566aac86870d022892aacca270d2228baaabc29904e95556297848aaaa7082410181e6aaa318b44f954fb985e53ec6808a3118ca28daaa7c1b30c49553609d89cf1aa251faaa5c73513a133a65118a3b19d22902aa4c521141d551e889911a9bc714e435c8de2aa8b51e40d986210c4a10c43645543a1ea28f2aa0c9cb2a7f1a444e4553d8e9254ee4e5862d139954e660983111ea154de0d984eb0c4954d64e88d0121e954ce67689f2a1eb28c44d08a29146e27d44dc87370c5a19fc87a553189ce187c24486c8aa5f06c4312552d8f46306aa95c9a5137a3f5c4c555298a220092a93c62d286d5316a9294c50e9154966729523936e33b44da50ada15a2b0402c829704e554861238228aa3f256c4aa8b7b16461c643b88a3eaa3b033c0688278a9fb00c4a7e551999da277a240c481136d53fe5198a071456383451c4191a9fe1674a8c8190aa370dfc1c08572aa33115c7ee84fb076634044e755178f22306a5bbc28f16ed545617189f4a5db1e7497655139a024faa6fbc1b11bee00d2a88cfe3137d543e17482e31355543639c8577186d542e729895313e9542639c89beaa0f276c41e89ec9ea708447a955058f5a1812a18c2c9291e1d24a18895aaa07023c1545501aa022fe4a7bc2c929ed540650f8a3d186e28daa7fcc21032153f60198358a9f7340450f53e593364f9450c54f99a0228f2a7bc8f516a61d2454b54f5a31a09e2a79c5ed0bb61b22a43ca1f147e28f4a438a28a9e351fc50f941d0b2553be65c9112a9db50bc52054eb946a282451d9151145953a64f38a41134a26f4a61828721052c2e51f8a09134a26f4516898b07be31340038b0a9f7728044ce8a251f76260a057d11313ba091c17480af248d539ea6f89d2a9cb27144e894e389fe1d32a70ca351482282451d8a2d2362285aa6fc9a729bb131c4df54db9c9e534aa66ca31299a28f2a00d401148140468088718a80328d451f8a3b2802285aa6cc9df0d0227827aacf551379535e22583caa9ab2c7453e54d393c628fc26389b8a9a3279452084c71375533e4238988a99b28145098a29236228da7ddc3df1f75532e51f8a31140a28a4a64d11307be531e65c8c8aa7574eac50354c593be18b44f054c3946a18b451d54c193e646c44f554bf93d227bc70689f2a97b091c16e82c0a97726dc4d989ad135e46c44da54b99fc6279aa5bc9f1222627baa5ac03306a152ce95389a89d9327f450d8a0b1d922872a58c8f71206163ca2254af93be276c4ec89e10a4221f297cd2f9136552b620083eaa957250c4ae871923aa27d2a54ca330d2228aaa53c9df13b6278c8af89e0a94b0a6c13a54a396462f3c3b9873b29432804a4fcc471449527655a8c92949f293c4e7549b946a28eca428a2d141223cc5788e0ca933495c4ec5435944228cc2bc9434a92f288c51a8a09148228ec50b8579246552563d38708a92328fc6029490a927524c39e873b13bd524e4f3873f146952465118a3518ca28eaa47ce2b13ca1cfc51953eba7d628f2a46cd51286a411c1e0911a952f28845198a971471522e4a8874aa913295c8ea5487878228daa42ce191481520e4f289bb13ee24a44d15481882211441e9547fa38a271aa3ac02100460ca2a15c401079d2eae4f682f313611dfe11189ec859325445d58a2083230b243bf81910b3a2aec9ff8035014e03f427c8e03085e06ec1e586210ba2178c36453ff841a48460da8138995b0d3c01a41918efe0b2419783b307a20c9c1e780210046) (ReplayFast.packedGroup 6 0x10c487e54e58a422762980c9bd050627e2792cf2513e52d8e30e827129ca2d8c2e885d326020ecca6b861f0cfa50a44e889cf2bd31c6449d95e79646579669d89c4a603379498055e383ba0caa980c3b329ae0f2c587802108a214cc08f90e909f215c42719301071a159caf0c04317fa273a5b1c61d16c6547aaefc5410db957763b789d2aa3f535c1e5861f0c4a56dc01095b900621b225b1d4e50c3a09c420984112a3e43a42ce914b16c653b2a72c27128ea53942e883caabb71c8449d8b232bb6279450a89f71c2e2902aedc9652bb55396a3a94e50795576e71289d2a9cb18743da8271076617aca728411082655c42ba80c90652075c2788624aa3f0ecc2f583c9158249de7f194d329a226444ec89a9050e49daa76d36f0c4229fc09c50e98a6643a2a72cfef13c628f45098a29147e28dc4fa8739066a1a1c27f951f196d3fbe38c893d166253b438c893d16622c5449d8b2327f63fbc9d7828d066a26427f7d3fb0e4224f449d8b3116464ebc58a833513ca0d744ec4b1593ee44044f5477b944a28047578fee8c3b09c458a875b191e1d84a8b81910c3a53948a595d50a3a14e43bd94ad2b52576cae28a31140a28a48a78a36abb70b6c20984150bd60f2481c89cf00d6269ca0e82ab28c608a44ba55d993b228344f589af141e575e39f933aabab1e24a5784f8a9cb09c42ce819121f64d9c30f84f10f114d9e71a80348c3b09c458a9141191e06441d9853b26ce1e246d0861d139e1c644a188a12b7a273230ec02f0b3a18720e5c6dd03961b5a85bc9af18be25f258ac2710b3a0644a72802f0a76572c9b38da10f0a1e2433e8b150f3a187485b544b858a0b040fa81a8a16f09c42ce83b3079617f4a6b802128ea05c431284f92836068c04c89cf283a1c64526893d128621a448290b713ca28ac503944b0e1e2f0a85bc943120a249c49e8869170a50745fe89cd216e275c4d489dd13aa2f0c02587bf85e647b43df8f64a16f1ce4a254b15805e09c42ce87bd162a18762f583c9285a18740d884f90146009258ac2710b3a0ecc2fe94d70c4a13e40d18099216e28f451c8a1514562c5450350b7a16e28145098a29146e574e24d83df22022ccc1fa50b78e3224f45988869216e5074ae6958d22022762ac6c7392b1942de85b95d180862ff2631ca05142628a451b849b07be318c2db55cf87be16daae6d101135d4d9e29d802f006216743c486c50ba216f41e5813900464d9aae5c53b032243daae4c2f313a9571e4e795c5938627344e491511395570e3518786962b1c6424d83df162956f64e189c5093656f2ae0c0bf073d56fe4e18c47139156f64e18fef13915396138859d0322539429887891c6a56ec27c8483006956ee0548021017e0f2c20984110ad953961d994a793a2273ca0b8d00a29303348a4549180a22ff2587d4d7156b56dc01a474585b65392138cab50e8a30843ad876107a20f3ca40832705b600842098415292200c40178f7104e2187c58787bb0d920c641c683930bbe017404b941d1fc651f44d44b0fa9221d1419382710c4a068c30f8c2129020f4401083cf08263dc421a876105b650ac55a8191076614ec4a78b0f09f217dc6b3809902e2093c4e78719127a23d4ade95bb0e26529aadec719127a23d44ed89d913c239dc6808501282956ee38c893d10d223d4162870f294f21f44e689c7282b47142c786411f834e5c0a2487d97fa02ec68042718e8a3084a40832707a200841e7841329223dc455a83b304e2524c3ad87610f760c647e085df1aa250744e9887d14d25042138c02f004606f4018841508261d8416d832703220ecc29d8b0f09f21e246b3809901da19f436285df0b7a04e409d826d04e2505404b89cf0e324e0449e8943294e23d449395bd2b76165c36c877f8efe2662adec71328fd56ee43495bb0e1e0b1430389caab774714444873f143552461e88021064e3084a48861f2b721892a48c32718420f4401080a909f2147455a83b3292214c443e5491864e30841e88021015213e428e8ab5076621f43a2832718420f4401080a909f214741e7841508261d8416d875b28562ad41d98539161e1dec0968d672b52273ca48805904de468aa48c719127a24ec4a28947179e239c3ec84cf00be023ca4855a99c6600d2a86c9cf2a1a24eca38550d964626fc71189d2a92323d49c089cd138a27244e389c112ea4a6408686d490fb52444e389cb10fa27327e0c75b0ec21eeca4883191f811d1655a8191076655cc61083d1079e52041938021086a104c20a861f0c4a56dcadc87451ee314ccad14745806204d40d18f710bee1b24a86853b0f0a13e43de809901da03cc3a2805d00b20a5404a47458e3224f4598808f216e5074ad68719127a2d4c47a95a90e8a507c2bb923d89fe283285bc29504ed3dc633e83f10d6650a44e793fb0e3224f44a1893b11ea2d4c4938b230ede271c82389d10c7a48f436b85970e96150485b80bd039a3dc2adcc0a926de122427c55b78c3e082c31255b5851225d2ad9c9c90d0e27327f2d5750e3533a65118fe519d156c69fd8b82ab5b26ec62f89888e8b1c6449e886911ea56b4a0f858f253e1d1c3a282c4aa1b28f450984ff2a1956be0a48138ab5b1c6449e88f516a656a2ad5c7510e9a1ce494f55a9ab4e25044ed923d8c7a48f461955a793c233944db550d93c6))) (q (q (ReplayFast.packedGroup 6 0x56c62f18c22a56b4ad441e461d92ca1d3203ac9cf0c3a01d2a29c68719fd34164b2874d2a1e279c4d4907d13a92c864fd8a0d141e265c4d7857d16412dd65038bc514652a1e358936c92971d34a8789a918762752468ca2b147228546828a06904b543cae489a88c3b13ec1d98d00871b256c7298b7484e31d343a48d610c5a278441e89f280eb09c430e80750eb61d841c68a870b9a174c41287bb0632514ca4994b91fc657bcaf6899113b226a434082870a422e0a412c271150e18741c680750eb61d844a587430f52174c2e682db07660f2c21a89cf0a7e16ac41288d113be278485cc7190d023fba468c5ab0a7e2094a49871912762c8c85c89f113e627a46558d0103ee14ac80c87f110fa234428550b9866a1c644a387d9131e4ecc4e6482593ce28ec4d28a0913f20a3411187191a0221f44a189470a161f543ec88d111ae4ecc1b9882f104a0ccc1988eb3000e0442543c9cf0c3a0e3413880750eb61d8454390b8aa8f1794a8850b9a926252cae28c1d13a61c6449d8b23179e55f4ab395472172275c98589dcaa8f27bcaf989e8a1730cd4aa38f60950f18741c6827100ea1d6c3b0894b0f4a57121c6c9cf150e379413885d30b9a187403a875b0ec2252c16d95b10f76516418c831d071a112c5878fe3283a03cc4d4805d217251f2ad8c75b0f5256c2addce532bde1c6c4a387d9137e131c4d5898d066a4ecaad8d4d70c3e19f44e9946d8e323fbe49d8b231f0735e44df4a8784e2187403a875b0ec2252c54385e52a3d378639e8f611e4a1dba543c75b0ec2252c2fe87a51586112c7c1494b85b61d0c1d98413082217442f583c90bc640e45a087bb29a614fc729871b128e1f644a595ef150e1a1ca759468950f57bc729871b128e1f6449d8b231286249c49e8b311bc226444d489d51a02317c43e8223228a3ac41b9909302222a1c2854de1898e322667f89aa9297394c38d89470fb224ec5e789e7147628b44d289bd13f23a6c5fe822306660cc40258373207604046f084cc80eb09c403a85e329ae18742e685e51fde252ca47859d0766274c4e78c8928ca1c6428e893d09f22cc4a369455268e579a644c9cf0c3a252c13880750bc617944e983cb08a23fbc0c88c890f6237d428e852f006a08d47c5867d2b6209f483c8e3c9913535ca478c892b75559e50689d92ace27aaaf9c52106d12c8614383df164157c638083a0aaf714bc2b54b1d8d222c745e1555d93ae0cd44f440a9815213e2a32d46527fa1c64518946786d22812a32c93d12762cc4591876f28aa1a445159101141951565199101141d49deaae8a32a0231dccab2869129d53c865168a09098a46b445c40759fde252c30e807504e137dea718dc514211d1631686d880eb01d46fb807529ae523c2ce83b3139e274c79092770e3224f449d8b531646387c28e84f928da1d1413c4f2193a63c8428e90109e4301d4a6b95ba9bef174cae34c898a3a3c8438c4075939e37dc03583c90ba2523c2f589d329be2b04aac859d00ea1c6449d8b23072f32244e2407593a6537c20a841300ea049cabd407593a6537caac8411082638f438c8b831286251428e8905101e55c42b68101072e27344e489cb12ea09ec66784cb008601d26fbc5d10bd61044209859d07661ed46fb95710aea5154a33810129be09f413b9455137e35dc4e794670086293416d9464a8cf1474a2a95592b62519c51b4cdf99be2762af7c9e1098e26daaf6c9df098e26d2a8acfe313b1519ea3389e32a2a28f2a2ad48f13ce28fc52089f9134a530c171828d12ad3fbe4a582710b3a3fbc2f185cd0bca5152af3c9c90d22271429095b0abb728fc51a8a2d0e3215f44a1890518fd515601783cb00465152aa0d5410edd570634889caab1f279427f89d8a9d7277419a89ee9fdf252c30e827103223fba079c0fb01e55046a088a3e9fdf3fbc2e994d98bd6571a874d4eb147d03ce07984f89fdf00c470183b31fde0f2c228958f21d250049f58719127a24ec5a98b2329b213e4a74c51d1c3d53663d9802f00460904a4780ed0e8a0e7a874c0d50a6643a455a84f901e6138c4e787191286249ca7495c129a221f4aed8f55098e5362aedce4d29b6277c4eb899113c218b424854e9a9d257065fe82970086159aac7c7b528ea2ad4a00948f27d61c64526893b2bb62c8c823957d0d022d8a7f7c3b3082610442e88fef21d2529aac3d5b30edd529e4e893eb0e3250a449d95592bcd3fbe20880311c060ecc3da8ab51bef3fbc9f54b63ab0e33fc4f28d3b13b1252e138894b0bc60ecca6b83cb0c3e189456184510d4a4dbc55a94a692971874138819116c6252c2e885d31bca37daa76c6b70069536e26389a69bef0ecca6b83cb161e187c312952f08a219f484f81a31bee536c3d9839f01e203b427c54dba1d214cc08f84e309f20e6404c8297283a536ca68893d12ca21a4ac74df78f6a2ad4a1489cf149a1c6c49e893b16622c8c58a8cff137d2ad629984f901da15c24a5c61d2a3e2d8c30e82710b3a06442f583c9156a57b43d9894b1bed43f611681e69bef53b4019843121fa37dc30f86252b7213e412095c0929700c401786c912960e7c08b9584abdb2ad4208841321d209c42ce94ed086214bcaddd5bb09f12ad613885eb0c3a0ecc55a8fef139d2ad630e87b52ae214cc29784f1156957ae9b78138a1fb) (ReplayFast.packedGroup 6 0x421cb0991911aa24c643609555006a06d416882db06065784122955927ca084c0af85b313a224045a9948aaa034c649f595010e3215e449e8b3128a95896018802f014e1b1c16c9623826e172ab10cde5224e00d2ab9cdf700ea06445219572ac3f324c52b8c6aa4ef28c44f8899d051a49daab9cbb3232255cab0ec035242238d41008708ac3734ec5075619aac2164c8e28c2f147a13fc5095561aac22882b0bd22d14e1584e053853309f158169088167006937de03a819114862ecc2ce8df70bc2173c2f485e71fba008422895f305b65814b0991912c2b50f4a7095592632271469d8bdf29c5584e8c8960fac22583c09c5611859a06d4aea94512665583e0b781371c6a0b642798788ac1b289c512960ba47a34c2b02cbb323220fb484386c12aaa0b6cb0585332c0a057c908560b85b6421c27c82cd158e581698c8ce3939627244e689d114fa338c6e255e1a63229045168a3b134a27e451a94c30cfe4e4a6fbc59d00ea06445218bb31bee3bb42e883cb004211448e88f072b4646441d98a430ba20f2c2ce802123a23c1ca0096052bc1582634089ccac0b14749f58719127a24ec5988b2328aa32ac4e655e18ba216741e58451076613e405393eb295a581424585bf2bc158162de95e182720b34ae88278a95b1674a5655a38b3a3bb43da856b156a14bca56d4ad26cd48469088034a6cf4d9cad44f079c5e1ef43c1878526c61af49994e2f8a623c1c27c9303157d37de2ce80750322290c5d983b31bee178c1e58021086a47449928e2f23224c6412782b128525194a08911b0e3224f44a1893b16621fcc4828b23162a515463e8c8b22261a442be815f08de03a419b88550272296c0d188a9049a185400084289c5f01d40c88a431bee16742f183cb00424c942288023076638bcad195cb8a5e14cc79055b9836a56de27982d8ab4713e4af08279059a274ca79c9cf13962b1c38c8943120a523663e89c89c5f38bc56195b70d4a2ad401a51d186062f048e85325ab9601d40c890f70a723c862798ac500693b1e2988ec69c971a8c7174df780ea2ecc2ce819114860ecc1e685fd07963664010845128360b6c6fb8e4b23224c64a669401287a519438c9047127a2cc45a98dc528a9392e3da856b1bce1474297924900863c84918955926321dbc4b4896712062d4ca7f8e4b1b8a2c3a918c61f2b6e1b226fbc0750322290c5d983cd0bfa16741e5802128360b6c1d992312322533438c893d12862cc45a988a128aa234439b8df6a463064452185fd0b3a506c29884f9059a1894ae34e4b97fa28da587cbfd14610f362ce83c9231a0f32521c44b064e46342ce83cd85a20b4ca7a81af148501d603a8b0f24d248c4610875b0ec21e843d18e4b1ace0f342f995109c9748c49348c2100ea1d84190903908961d6c3d1879f161e0ecc1e785f313a64c944e3898f1382272c72589cca8633f8caf695ef13b626444d489d50d024eb2613c033184d4fe61e089daa64b56dc30f862529e600c4adc5231a46201d493483cf0be617b4b02523180ea49a41e785db0be617b420a841307a2308458795a307660c9c992829924624feca188273027604d43128d51138e52349fc89cca8634fec16d943105922744b00c74b12b623dcab754318532189409a96011ac548c65118a41145a28ec50b857712ca48c2992c02128ea57cc09d81350c4a3544a0789d1264a50c46bb958eab4701d493483cf0bb617cc2f6841329022c3c0c895a3082641baad1cc21064e0f44011802128ea0914af98135026618947b895a30d8214bc1098034aa3f2734a03c98f1d362702934d40700ea179c2e785e1161e0ecc61192692a3e1d6c3d089d3137e55646bc89691392581e44f8903138a1dec6459437113e56f2a6ec9a729ba52e2b02cb0f29cd580e4df84c713a5501e03a859d161e06447ee80230042179c61185e90bc21674a0394e70bce535c2f480150bc2167414c95f304ee0164b00872301020e8412081ff040204e2b00c29917ce0e4c8d180f3012957fe26c906ea80f00842f485e128ea57cca734b0f80ea501c58795fb8b9e176c1e7540780ea1e2c3ad875d08ae308460981e11fb94f3e4df93cf143a267c4db814117454f3e4a0927992b621744a6509f9432266c4f7892913652e1e3588034965b501c4ae4b0f832201d484383b3161e0f441e783270042008c20985ed0be62cb43cb8b870f0a1e0c9e7853b213e0e6c1cf82a502552cb659692792bf6276ca5989dd0aee23e2afdd5fb144228ac4d189bb0aee050447c55fb8e7257d6697894aa4f32cb4afa813b026a18946a8943111f22882596d0872b1e57ec91e95f724f213fc51089a313ee26ec2bb8141165a24a293cca151416265c4d7927913d557ee843958f2bea04d4312948f1aa20b2491e95f72bf613fc4d189f714662a5c111867f11ea57f649186d8abf72854505899713d6256417182231b112c3e03a81910b3a17842f395fb0f2e1e143c1853b0a7238d458786c4abf70ecc0c88075210e17842f3859d1fba17a4afa95d32bf657f2ae9c9d713ca27644ee95d313c157f626088bf1a5a22844ad88d10e72252aafdc19100ea421cafcd41713a157de51c84ff142148f691e8a2aabeb008c01095f328ea1e5c14c8b870f0609dc6b18081213e0e82af9c27904e60a7c02c50878f2a421aaf3c7d91d35)) (q (ReplayFast.packedGroup 6 0x57546a884a12c0a00cc29c87850b7e28f450f93eb137228c43ce961f05e627d22dfc2c90b7e313cab045bf8f3a0cb41218dab032e09f438d89a7127a55dc9f644a1827604d4b0c82d10a620cb43ce856a892306241e8802328560c9ca4083cf00ea022c2eb85df02ba12843b084912846584c2df9366894306241e8802301160f3c2ef815d0bae104c21a942b064e520403a8191076612848c8962526ce273c4a782c90ef628844d189bb20f628ca4a7d5012ac11dee22f93190a5e15b42b58d4b0f6a0b4409381a31c9e24f44a18b3116a61fcc4938f0689430624248c08b07a2008c1e785df02ba50ac19380750322253c521418989222c2c2e680750312104ca6b84dd2c260f2c21a93df0b3a06441d99191148652b42978d4b05a2068c25089ce8aaf24f44a18b530fe6249c58a44a1a632272c38c845f0942155c4e844a188be14fc33e955507aa24ec5e784d1099a039c2508a3b0a5a1a145df44a19286228449d8b230d023a7c50188b309420fd22abc7191286249c49e87f316a62c544e6449180ea022c2ce818908264f7ca6b84dd09220fb4b0983cb004600840c891910ef6155c9a4934d8f6237d29a4c4dd2c260cb46d592112aaa19f44e78719128624144e4932593961efe5e289c28ef7535c03a919101160fb41e58023004206441d985fd02e258142979555284e19f43df878489230fb43bd41898116062458585d10796114421a802329ae174c2e6859d00ea06441d9919114861244b0995a3295a117c297856d1a96049c16881a3139e4c6438c893d12862cc45a987f3124e56b4783cf07136a317c4c14f07a8b62c547aa868118be262a58acdc519da18b405e86d90c1a18440e485810fc9124698c93eb28061c6449e8b3128aa2c543d994011e0e0b6c16881b504820e6c13e84910d0257dc68044918e3224ec591876f208e14ac38c8943124e24f45a98521142a27ec4cb8ced0c5a14242484f078e3224ec591893d16a63404afb8dc524b228526a5cd4b09f2122c16693f29a9716f42448139059a13e2521d5d5148636ac9a69210962b4fac38c893d1662515449d8b2316a63c1c58a93192802352c6558a392bee44326a5d0471c5e4f8a585c0750ec217441e5845129ae17342ce81912322290ca119613295a16fe29784f9059a04e42df85bd2aa9290eb0882d9027213cc2de8788831316745218189161601d4a6b961307961144011802107da022c0c88d4b24ee0cb43d88df50a5e587293bd61305a636ac27992110ad61ba4aaa4d4ba9ae01d48c8961301160f2c228802300420fb40c883b30bfa05c4b02852f2aaa15aca13867d0f7f1e74196940b05a2068c3df8a3d140a28a451b8a310e6e15f4706862d27952c3e3f9860c8f7f1c6449e894316a62e143f98927120a53fc6a58a2f1402289458789f11786012c14187be9a97352c39b89ef144e38be1798dc49a971cdc2be85b12a4e1832585c08b0312290ca6b80750766464458585e5264a50a458e931928865194a088719127a24ec5988b2328aa2c863488d3b16412c2ea668719127a250c59888a128aa234438c893d1662340488095f7247a45444fd418994860f2c22883ed29ae167403a81890ef735b48a096130bfa464436095552c09062603a87610612022c52183cb0042535c2ce83b32322062464785e50ef614745854c638a3a2312585c9cf200a24ec5e795be8ef7005402e84f9014e0b34096806b011e53cc5854189a9ae01d48c887610612022c1e5802100ba06441d985fd28465754b08812d05b204e4279815f030e06243c480970cfa318c38c893d12862cc44508905216e12043bd946118be2602521c07507924d640458075032217ac1e485e314860ecc6a59429288638bc8c894a69c5f0ecca14842709ee38bc16982d91c8a068c0eb931927d655640128719060e24f493b87f30afa18526a5cd4b09e213cc8c882d32c220b626a5c7851a961ef471784f9014a473601283052691290e2f183c90bd610442ce808b00ea06448e695cb082201d40c8856d0ad64fa41c9812514854736298856d0f0a1e24080879d0cfa38bc8c884f9014a00940d782d102720b6c0af91cd147a28ac51c8a3329aa1c628e6d0f51ca61c6c49e8943128e2d4c48287d91e421cdc6e29461144d3c8651789f1239a2672717d4af09ee37de0dd82d894874d2401243cd829605a4908408b80ea06440458c21079a308a045c19100ea290c5d98df708264f7c1e783cb0b3a00848e893e50b9e173426e84e32c2638bc3da808b0ae214bc790408b8102022c8b253e580ea06445218df708260f3c1e580210b3a2ecc9f284dd0bc217a4af9919105b6583cb0a53e59bee104c1e7859d27ca523639484d91ac54f960c88075148637dc20983cf0b3a4f7c9f291912ae6138caed96130aae5232aedc279010a09ca58eca3d148228ac5198a070e3215f458e45578a5e155cb0e548d89f20b3409c815f2bb6273c38c8943120a52344e555738a6243da9f2d1912b8d37de03a819114862ecc1d98df707a20f3ca40942b0042008cab985ed0be6176c9f291912c520b6c1818d51059253dc2c78aa311ea257449195fd134628ac51c8a3313ee58ae33f8cb0ac530b44b13c1352be557f6a0b8750a9ef35441648a19144228744cc89ed1436507c39b867f044653dcafe55d5814e14ecaea53e59766) (ReplayFast.packedGroup 6 0x943ce92ed05a20ab40e9839a871b167403a84571fba0e32200d18d2be50e36a40859d09ca01d422b8191071a304c28a850f06223d443dd8d570796100420894310d8252bca56438d80ea115c0c8838d004a52c605280d105a50e36a4084e500ea0644a538401082250c4360838d295f13ac245438d832201d4a4094a728624c6404585eb003e167422b84fb076653e41c68d57295b00d487ac0a720590e3687a838d2939529e6118074a93f158c1cf549d8e9a1d24a91946705e65542a40d5b100e951fe480890516a6250c80289d3137241f44fa5467946a26d483e89f0a8cb3404518545b895655526bec7b104764d7c1cf839b024e0ab20ead4f503aa35f2a23c719127a2d4caad89d0a87b281c5e18a2aa86350c4aa7543585c6279aa18c4ef205950ae4d788c112f950a69af82d4a827280450787db144950264eb89d90fb62772a02d4312971500e3d18c16a803041452d4abd86222af29f9cbf5189d4fbe5fd894a89cb139403a4bb5976a26ea9f6c7ab15694faea4794e3141e523c1388dc52bed3eee1648fbb14714fa66a894b0a7cb122436353e38a5e242a5daca071346288450a8bb513114f2e4919404a6fb52fc4f84fbb9466281c5108fbb14294d9e181829926114d269a48e1513694d864e3959b13a14d2670a8ee513394c2616881ff073549de500899d136a2cdc4c14d57a6be355c012524f846a0e7a8f2c9692a81476680b81c9249d449e8a59582a1fb4d842b650b79462519c514507b89fe4ad2808d0110edd413e3158fbb8af21a048d74f4793961ceca9f8b829e0f1c64a4e8a6c9afb46341684d57835643f26a5d2f90d2228ac17989ee94db2804536949e99c71cec4e54ca193fa288ca22930d141531a63c98d5698c70b343124c4faab21dba5dfc6b10f36557a5dcce5317052c5689381bb161700d4521c0a705b1242e29980348ef7504c70a8633148516fe65586811b51128624284890b951056908816d006906260d7813880eb01d42df8327232216fc1e88023011606241e785f302ba17b420a841300420c9cafd8075076612843bd8db50eb61c943d08b0b01e6518c4854b0b80ba04b404b890b93a6272c4e395591392354439d890b02be271409c852103461dbc4b489671a5a1fcc56d945a929f33f44c7490b8e764df42d9852112022cc485b477b876606242df83cf0bda12843bd9435263257ec164808b07a2008c2f9815d28560c9ca4080750322242c05382d309f20b6c28e89d30e96556466b490b96160b6cb00477b894216fc0c495fb079e17b436083d10046022c2f9815d004250ac193948100ea0644b099555161600d419681b50f5e0b642799570894306242df83cf0be617b420a841307a2008c01095fb00ea022c0c883b32baa31a48438d5102ba017416484a10e4a1e5c19694f7025a0b44169858f012e068c27988f311f61e244e8890b0fae19f4a2a8d7d28b516fe0c480750bce535c8c881890b3a3f7422895fb0bce0fb4a6b85e100ea0ecc2df875b0f161e843bd8a01144a28d45078eaf23c91dee3bd80a709f214744e9904f139232acb0389688ef7274caac873b1392581c4b4876f139a1474a13921102be29f448388a32b7916fe0c4859d1fba114401180212bf6179c1f694d70bc201d4045819107661dec3609319129e5384a1e95592c1a2ccc2df8b15014e0b4c27c82d905b614740d18ad1209d2cce5008a2f2612283a58acb0b05b650f4b0694e12ab24c642df8b150a3a13cc82782d903462b4258ad4272422581c0af895b26fa37148234b0b85a636ac27994272421253eb0995552422057c6d582db19c51dee02e85e70bd217842ce83b3210e575425087230e4a1e5c196812d05a20b4c9e681a309e61e2433e894f16161deca5d4b0b9f762ccca2a477b8bc216fc3bd89cd15a31cdc3168ad11b89253e4688bb929fd1dee2f385e10b0a0bcc76794c113d116fe2be8a272c1628aa250c7850f0614e4248ce350d89062603a808b076606241e883cf29020c9ca158021004610d42098415092212843ad876105b60c242df8c8f2b2617c46b686e91aa205744a78719127a24ec47a8bcf0ef6029c27c851d138e27248e2858f10fa2ff426684cf039e00dc1f18a748ef7253c02e812d0ef5253e6a894091342287c4dc8a29146250440a08f470d221cec8b791d88ef73544a04871912762c8c3bd89af136a4be4650477b8e32250c482893d166224ec6a894470ef6122c631805f011e271ca3f8c5f028225c23bdcd512422057c4e3947f18fa4fba2dfc07503120c9c8c88491031217dc03a84a128560c9ca4081910ef6508c36085be8ef70ecc0458189092201d42508d510ec20c241e8802100ba0f3c209832703224504b0895d5025a0b6427987890cfa1dec09c813b29e11dee2fb815f030e374c4d38a4f139e354438c893d12862cc4482945b0b6628648af8a248943062419380752322064403a8189092212843bd83d10046022c1e785f102ba104c010942b064e52041d993191616584c4a74b0b9aa25584b0c8a43289223cc47d88550fae5154ae682552c3d290eab189a2929f49dc19687b12af658723bdd0f709e62b1454d44a1892206241e78415082650ac1939481011601d40c883b30bee12848c886c1129e16feb099555006a58140da8167031a084a250c32723220f4401180210766))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87409a8151094e4db43cc879b1afa02949ee82d9069e2744155806b0ace273c38c893d1662544e4d389c5221625d29b6c13526da0d341a382cb157608fca2886af08ee1c229b6c13305b202940538d7d2a2600d429c936caa271ac411a8212894f01d425382d70dfa029401284f708b953de4e5871b0e6e24f45a98c3b13814b9e29c92e68dff087403a85a70dfe054ca7b550187be281aa7bc79b0f3204d46fe84ed05ad53c63578708a6db1abc3c346ff80ea169c0a985e5043a04d437f8151094e03446fe8025068e114c16c8bbf09d2029c9b68786894f0b5c16880a5069a0d1c55d8025047e1abc25387088dff04d475981db03c20b441a6834f16be00d210ec075043a1bfc2d394d529e250c460987ff06260094a79c42f232150c60f0954528621ffaa78c6e929c304d431054d5aa721d6a37fc9d3139e01d42d3814d0dfd2afe39d8cd28dff087403a85a709ea1bfcaac86c10bfa04d40a8813318261d6ca1187610f520b6c1898e53048a009438d84ad1276251c22e8b230fb210b455f832f1a3e52dc51793b3133953361a2834300693d1e7298f468dff274c4e785e500ea08742d384f5026a35b460e85e302a204cc609875b0ec21bf437486ff0626009422e842d157e0cbc802893b29472c8ca51911b2226552255fc2d904262afa27acbb302b6304a10ec4f5043a464421884f7037637dc31094790d914c968c881bb027210c4310820f0d9113d610e931909ea29041588a3f264a26f403a85a702b2269438c8e1d946a28b451d867f0afa530c49e894316a61fcc493890519da371470e860d1fa216cc7dbc0bd08723eda992ca35145a28ec33f857d29862fe45a987f319da37147178ffb1c3a183405e84390fda2124428901f14fa24144818943124a1c6c36c828703d608925f0cbe10ee113d699284f4a98305342d344f589ea0534a5654bf89f6489a568c1570b4d13d610e942700ea2b442d38135148614742d381352632313c4b58927284e5564360813305b20b4405284e909ea35f49af845d091a11ec01a8213042a1b744e654bb83460b42568c21d284e01d456880a72963169c09a82d8a84f556498c8e51139d2b46a56821d02a204d4aac931905620b4416c82db018635f401294271452268451b8a3d14623714316857d12b625546c18ad112062c8c10f8219034e49a4627877110863be2a13c2db026604d42fe86c1284e00d41098391071e52bc98c89d10e3224f45a9874d29c657dc6e28a0ea95f3acc94b542780ea509aa56c0750b4d529e1828dab0311509eaac84a3085a1174a138eb307aa510c38c8943127624145918c8b2c3628ca94bc571082e15ba927d297145539461978e510ee1087610e89d286bf0a5c1af421d939e087483f86050bc601d4927543d865e19f485b524f8e32493c2d353098cfa3c0a927c1350c4219f485b832f161542de49d8b23128624143b88e070e1e50f283fc6a720fd3ace28695288c0b10c4352861e843b274c302851d2632178c2f294a7043a52b2590c343249d087698c8107849e14741588b210a5e14cc85b8a2b133627fc51293fd006a24f44a1893b128a07a45b58b3116a61f545918bcf101e47bc3b78773099e0cbc0728e9f1002041c036821d0a1229c431d874b05b60bd44f787b1052e4c2210ec4c30e9a02e401b8054820f133c07287eb10ee1fd441989810522001c19f8eb3020e087453854a78c0a178ca5354ad9452281451886911a1e2f12a53d3190a3a3fda85bc71912762c8c5e7876f0d22311c5004ff7a16e1c6449e893b16622d4c5918bcf294e1dbc3b994a1145627fc4d981fd0d2e133c8f780e5295a142453882f91fed52b6261874d00a60be453854a796462f3c3b7869129412c8638c893d127625145bd8b531646239c3b78773164207f434b8691145627fc5068d23247a487476a874d0a9618ec53881052685499e31d8a7496431dcc3b781fd1466280450784ff24ce4872302c5e30bca01d430292ed06d3274c58e944306d21c6449d8bcf1642283c29094a096431c6449d8b2316414a8601192a0a823250c4828c8b13950da65028a3128220da27bdcf7b034d352e729900512762dec59194a68c0b352c98c85e30bca52b49a684b10956354c0528605004952b62f185e524c64c9603a92ed82a6169a931d31913a64c945148a05147a28c44fa89b929960ce419b92ed07be256c5ea91f324c6297a992d00512762c8c7298b7b294e250c4828f4713921db499254a7a96e1dc497c94a722263cc451554a79e6228ca6bec1e10659352e2868511004a4c642f185e51a961816302815b23a118163d88d7d065e0d0c1a294cb13a6393438d893b16461dc433e8605290312ac01a4d4b8bc62c7403a85e50bc6143428880251a9651fe0ad85a69a9713ec976895b28ce4c643a689d328fe352c3df89c8a5db2dec976900514520f7c50252ed92062dec8028a3f24d328a46458a309d93256c4ae88f7124e4d247644f899412285c7c48a3a9aaf23dc472407580ea022c2e894a680eb308403a408b80ea115c04583d08b3b27d417989b88117022c93444e583ae1d720c8cd7713a5022e2ce807508ae3f740c8807501160e3660982ad89da40b2045c38d2902139403a845703220ecca538413082217ac04582ad1aae52c428d4d578a2250c401242ad89f654d4a89935f0a22) (ReplayFast.packedGroup 6 0x1f3e0fc80e908de467436181f908de1cec733907702823d1a057c10726321f3c1ad80af1456288451989a3295226ec143871b17064efc4a1893b02c224145918e51191502be08380af13953946889846f01d2399c5e540afa632393c057893d11ea39444cd89b3143205048e04e519c9e24f43f98b531aa21a4472889c718d618cc16d943fa97618327a3cef90b2618d442188a9074a407c2148aca8f9f041c98c87ce9a9726cc4f78c6114311f3e802893b1646250c482893d0fe62d4c47a8d4b1aa2271c7a38d77139627244e8943f245a47043b68633191634f463583a508860734569860d08de1f3c0d352938962009270ec28d051e25c263bc9dd0d22277a559cc0715663172083c10713a508761da9292820f041c1b48c77043a387432c85a72a7228a451b8687029a278c4d095491cde557c7f1554993c628dc4fa8cff066a054c4b795e7137154e61b481071c3a19642d3814d06d2041c70e86590b4e31dc10e95392a92557e18c815b18261ffaaa4ce6f2a2154e632c953905b6054cadd5547a07616c2aa1c15b2a7f304c3b054cb945e283c75786d6a93b2dec4818481180e4df2644cc89135138764e78c77043a041c1b48e1d293a0564a9f8b5b0cda0c84a658295231154fe0ac85a6aa731d847a8850f0f75527670e8c77043a041c1b4949d16b6166c1908f5129961ea49ee95358e362c965929528a7bb09f49ee8e3caa532734a93c9cb24b22712a65d5591f0625a45bd871b28e209f49ee549daab252743b082db063226fc7c18d7712de1f64a51c9cd131e4ecc4e0549da8fe304a70ecc77043a38742f595c4a8872c4c7c14e1daab2524c72789bf12762c8c70e540b806214cc6a9421d820e08745ad8313014a31dc32c89cf19c62fd4a0583aea84f24444b5540b865e0b4a63bc10706d2198c9768c76a7274044980c5212acd31de0838c770cc60874aa34bf397e6243a083c10713a54056284850718b537d631494c08f7f0b8c9c94107939e405408387bf06d237d42f589bf26021c6247fc59b11fd4f7602b827aa6034fec4e895b312762c8c4a18927127a2d4c3b8876f131e27347e892651b7234e436b91cf05da10fc74252658c524bb2931c57f0b6147468e7846f124a240c6454b278d0e2c9a85bd53b13a142b60e48f32a02b041c3df8df50bd6537a556cb8516a6491c5798629155937d63df85fd02e2041c9fd8df50e3227344e489c319f61a1c2948fe49fef24f45a98b7b05d2491c3148d1a9beb041c4df47bf93a60da46fa87bf0ca24bb26facdf5139d346e4358969057e1dc40d18d1a9beb041c3df86510bca0da46fa4fe587be250c48290b70b6e0cec19e919c9f2f0ba412382be9e1705847cb4df5a7f6393c49d8b23137e37d470ec771131e399c4d34df58cfa24ca3dfc9d30bc6273c38c8943120a27244e586910f7d0da62cc808a815f393c49e893b16f62d4c59189bf134e272c0578e67131d041e10e83690cb6410c08386f5814a155e8c68da4820f08741b490430cba196c08385570bd6273c05286291c9e24ec59186f51bea274c05287b51622147427c8a630c2e186c0648a8f295e0cbca128735275d1bd627d89d31c9e24f45a986f48aaf273c05285571beb4d7c6d2c1bb05ad298e27c861b05ad1bd669c89d08aaf274c31495750dea1c6c49d8b23128624143da80a514c6185c30d8431096e2c4428e85569623552cac345578e36029454782d7065e032485b85710aae510c34395f694c713e428e95870e1e4c5c39a8a2b17d2281a37ac71b127a2d4c27d8eb30aae29044fc913f1379155e38d893d16a634e45158a0714722854343926486d30da4083821d0b36166437a8a630aae273a531ca630cee00848e84a638046007c8568b108aaf4c6431485570cee0084227845b08aa27444e9955914c6147470f8b8312ce36945264a6393a655644e884f914c657a22abd3190046405418581d904fa0b4419789d30e362c941d7d5590ee10da6083821d06d21bd42f593190c52274ca138b110cee10d44e889cf2ab239347278b83127a4f745a987f30e960b6c05e852905a2068c1d789b70aae26d21d7c2f91396184430683af0fc92c4618281d905a11bd608395c686d3087408383690bd618a498c86f513a21d2c2ce95750e36250ca05890514be4df237ac95b16f63f944e74369a63218a415885fd0dea55641b486770042113c22d84552a86394c5c1851d09f2298c98c8e530e362e0c49e8b53208e5094815949d27ee15044d74a638f6a15ac26b959e86d307640f283688deb4c6451f8a41134a4c0470e871a86d3274ca1382d0820f08742cd86290ca217942f186650ce61bc437a86f32632029493183691622298c19789d3020e532a588c51d26323fdc4e94369a6be02941b494f5231e547453180c704fa0cbc2b889d32996528c58843699e1637d41b44f0ba63213ec06583a304fa3c2c9eec93d16a61d244e85263a4c64f74a7a918f29ef015c15753dd8a3a18a498c89cf1ca61c6c7a3893d148227e44de8b5314bd498e05293190de61bc43149263231a53d4a8e82d3018e0cbc2b894cb163a1c645fd893b0e92528c27f8a16a6db493c623923ca49f159c5034a6d9ca653dc4d346ff8e3229b449e8b31249e24ec5e7893d16a61334a8090ed07be159e27f89fa894f01d42d3815300ea169c37f85e30bca)) (q (ReplayFast.packedGroup 6 0x118c2a6c8b50a9949a60d98c12997328a451886910e6a32143b78cb924d1582e8c88d9b085e4d7ab03c73512b63cc4aafc3372abd564e34d83e50b6102be05789ce8a9b296c24f81050a99559e323886f14ae48727d3cfa714ae57a29cdc8f510d23e9c3f68a831092296c07181a9058523264d49077132102be4e49593020e02bc2fd96151192271a901d35724052d1e7f189da9193194c03a963107e21b34abb88c9132e1c6449e893b128a23d45988b2311ce2d1c388873d1cb626449cd898d2ace30744c955678e322514473893d170a23d432987430c021b348ad8283267e1fb448b864d25322bac539804b1e463fd41324b47932e15dc3b78bad0d3a58bc27d84fd0a025894ab38fe3037e26445a38024919355dc32980752c620fc44649606a40f15dc83b828d240e24f447a8b8504c63ad458b82f1088a3b2a9cdc653207258949888c130dd206ccb05933c9193271438885770ca618043668719127a250c4a288f516622e1448288e71cb623249cd84fb2376152434d954988c616c29cdc7430d9a58949cd85771ca626ac99f814120ee58648e251bb89f6304c261854b0a9206fc8dd48c98e32250c48295d50aee24f45988e5b128a239c3a18601051a23248ad95490ed20ce4b1485b109f658742318548ac1713bc16b5607ac620fc4b03871912762c8c3b7869d0e3224f44a288f5170a239cb055607851a481c5c1893d12761a745988b232c0d58c6329842f095e144c22e560b975a15dc32986cd2c1658bc27d84fd0a025894ab388dd027e074458b84bf2c624e6e3d3939aac63394c13589aaac5f152c2a490f90fe222cc24f83c50882163ab03c773175a15dc32987430c021b3419c88c92c0e5874b14962d885e12bc22e5629ac4a269a9f3d5bb1bb24f9ab12d0390ec158761468c13037e0122b0ac107138e58544c7561b975a3a143b95615aa965852b0cc3bd1225585638c959312762c8c3b98943120a57542bb893d179e133c266888901ca00fc81d554992762c8c7b089470fb21ddcaa4869b1dfd58461d1823b1d6556ee16982d1014a56eab06cb532b3e557aac9c0af2c1a564ab07cc1d13dd581eb0389aeac1b55dcac8560b983a27aab03c32f066a27645d996019bb2304aac9d593139157f632a80752b61564eac9898e81bb1c6c49d8b231286241491689470fb224f4acf8b530e6a47ccaf495830fda2a0c5b8885114b6089c06e8370abd3192417a8db8abcf127c2a855938e3252ecac989d0abab058434e9212ab9b46346cd5549928e1f6449e88f52a91572e1e294f92b8b111c2c755bb83660092ad8c655085e568e286845ca3fb251c3ec893d16a60bdc8fe874cab3f2d4c47a86472532110c69c55938e6a24ec591893d11ea3e9cac18b710aee21bc4a18905245a2d4c5989538ab0715dc49e88f510de24ec5918943120a48b45a98b310eda16c423787352a7155ee07a8034aaef143cab9c7a523fd55c6217845ca3e30bec8f85567803a2a0c45b8a5b093e43e42a7408b876633140454eff95060c0477f8a5aaac740ec2664fa3a43a13fc6918fa326861d32aafd1f3220902be05789caaa93472446e55398a56296c54192bf8a12423c3a6486f878a191c2c740af815e272217ec7cd10de316c39d876f0ee61a5c74f8e8506720bf2774c10b0aa1160e28787a50b05093623590aa815f02bc08394bb049a263a642c73b0ede259c3f98b5312d223dc95f91c1192631ac5698443039a02f42348acb9d5a42aa55fc6910e364efc4a1893b120a2c8c645911308de0cdc43cc0e923390eae49e8943127623d45a98905164647046498d3d18d6322c9168c85222509361268691157d09365fc824f1aa21c644a1893b120a2c8c1268c7c857323d45a9920a849b322c889846f0fe60584348873b1df20ae44218cff049a222215cc0e908de1fcc0b0802d10f20cfc15c8888849b093400d81a71dd10ae612582b91d860eac565424d9152210c12654bb820e271a9a0c459011531d63d887cf824e3032057c1071aa21b3405787430f9e286c51289b5133a41dc0a082870c521c6c49e88f5170a164c22283bd119227c43d38913037e3b6460989df06121d8a489c2870c9a244c48b87ed00a6312413348c982820a1c38d893d11ea164c1de9077088a250c48287d51e6a251c3ec893b16462e14464869b26820ce48e48c750c9a1c4448b8efb0fd94d0614387f11226193400b933f1d0f09248994c75a392193448989170fe21fb487c82f106d923260a082870e3624f447a8593077a2e1483b8c750e223ad49a088c904cd31d6143871b128624142d885b312762c8c49e8b830ee211bc07490ef1d851f3e08380af1aa21f3c4cd89b3143241dc3148637183a26cc4cd82870e3624f45c28a190282427c4ee89ef0e3624ec591893d170a23d439d94bb0d2e31d43b983391d0e014c178826a98eb1a5c38d89470fb224ec591893d166223d439d876d18ea42447434c75a1f2149c1b68a0d05b6143c63a54bb8e762e0c6b6911a9e8f03b4728c0bf02511f3e0578c1d0f9d2ee6645846f18fa1c6c49e893b11ea2e1459186c318de444c07481f91e6600b477e8879067d1f3e08390051286241463e893b1646444c0fc86910e762ee4645846f127a1fcc47a8d51138e1f3c4d58ef9066a31bc42188a91112093612680010852182c30a8637203d) (ReplayFast.packedGroup 6 0x241459188e7245a1dccacf8b5311ea15dc62886492c1a3e8cb1d89d8ab0756c487293fb01ba02bcafe9583004a02ac5fa85771a421dbc3b9869d065e58742bb8719127a23d4acf8c510c923a14b17558397ea06fc9fd85771a421dbc3b9869d065e560cb178719127a2d4cacf963b9d0a1424176861cac5f275438c960d1279560e11c9582ab6315dc87293fb049e037405785f113ae56c4afe8bf51ec21dcc4f4832f2c3b08f414a87b115820e6aafec4b12bf956c638c924f13f624f449d894516f64ad4ab38b531646239c7d15583852a0c543d8839aa1cb180408380af0be21b348728a2b1442281c0d885770786327c38c81cf127a2cc4550924390fa111c76550e581ba3fde39a871912762c8c3b787730cfa0cbc7224d09a49e58bc4fd4c058a06191c69c40dd81ba273a43cc6572c3913264a1893b120a2c8c63e8c8b222607e42378878875726d417489de832b19241758db881bb065408380af0be2037450c922113fa286c38c8943120a2f120d8cc052c7d03760838195015e17c406e8719127a250c49d83ab263235440b886cd127a250c47a8b3116a622840d8824f127a2d4c47a8d5102e213248e08c6b1a7a07347fb44c9927a23d498c8d511402327c628813b039e342206ec1952632041c6a880af0be205c43668719127a250c49d80dd075723d44828b23145628cc503963f18fa322c88983c318de18dc26440dd927a250c47a8b3116a6228406e81b183620eac27f8a01136a31441f983d281bb093c49e88f50562037428490e5075718cc62883ab13fd439649e88f510de280464f8c51039e3f0206ecb531a7a1d3450082db193e04ec06e4d09849e35440b8893d1a123fde49e88f51fee31444ff83ab14013fde284893d11ea21bc3198a010fd22bb47f2c82b028934265a98b311a7a32dcaad8a01052a0f0c92144c983f221f479943d38c66191c50083c30a12317c54187df116a002487241b191ea2cc45a98d3d0e9a28044da8aed0786098426440dd849e2cc45a98d3d0e921d345128a010c8e0f0c2648043017209ec9a1827d01b9065628e80af0be2041c0d886290de21bcc32b8ddd032a28847f287191a12282a0cac1b10caa377432b86f30de218a40ca93fb020e02bc2f8851d07a63f947fb55398e92491cac74ff78e3224f447a8b532b061d2492784ff2c7a28327f2ceb32ca506c60ca81072a72276c51080af0be227f450c93fb02e21c640d889b1048e14a47fb876d1fc906c6a9c81b10a3a02bc0839651284154e60d88075015e17c4a9c9583940e28ac2bb8c9f0e3224f447a963f039e2cc41e186010d9a560c50a8e5b10fa3b2aac1ca07145615dc64f81cf0c021b34ad89635004a111c0558ecaaa731c640ca81b127f602bc2f88171127a250c49d8b53120a2c8cb2a95392c76563c27f893d16a62834b2b824707e6560c7fb563b8e9a34e40e8963aaa7301d4ad88025015624ec5918943120a24f4b2c9539048e21542bb89c8aa732d4c59888f5136654e44d6565992762c8c4a18905127a2d4c4d489dd07e6567c91695af18b6560c06a8b710fe159560d880af2caa17c4127893d02e21484b2b55af8c0a56bab2bc8f5141a27ec2bb959f078631445768649028a20b443e87eca48304ec92056558a3a594675980752b6200942f896510dd21bacb29c56b0ae2048c27156518c0a052c2f8958b023243f42718057249154e61e185772b3e48b429491c52532073ca9c55af806a1a9cac553098f622d320d8c19527f6041c05781b1144250844ed81bf0c021b3438c893d12762d4c59193091362339492391f10a0e2462984c9db2b5e4c244f6563b8e9a34e4323964d0a4a149cb1d8ce505da585c4d9564d93b233944d7563b935258ec4ee41b1832a06c44e880af0e3224f45a993fb0472052416d9647a82e1d320d8c195015e06c49fd8a2b13ca15dc38c893b1646591c4dd9649848e2152b23c9e52b5e27dc984d30919fd06c6b248195015e06c428e82392c8e1ec478186050dd61a9c9688570ac8f0c940a4c1492c8d06c6ad781b10e3156be0aa8239003e008c14a87b11582592c02c827a836324ec5918943120a06c478195af0cfa057c703921329d559260ca93fb015e17c427d96492c6a2fecb26564f80120feab26c719127a2cc411c84fb1a0a1ec430e82db2c965074b2689b318a62602b26c5771111158e08f8563268a3e2ab25c2a1024e0e8ab24cbfb015e17c40ca963502aa08e49fd8cb72c8f06c40f3564593ba20f44f7564193ae20f44f441958a3a041c05785f1032a18a46ee80a50e3224f447a8b532c82590eb1f8a20ac8318a469c8db909f60b6c531563f9456281cb1ec3c3253158e60528eb314c650f60648570832b041c0ca80af0be201d438c942112762c8c51095b12c7250f40125639836658e2b1dcdd52c2d06560ca871912762c8ca1281bb2c731884312867d09ee381c19782d8ac6f4f64b19c42f0c494f669ec8024832b06544e4543d814a50f20cac0752b6202bc2f881952c6600940528719287b06ec6fb943d0c4158cead881b3047258cc0a48f03027219f40af9575277d58ce9af9632ac6b47a450356338292079a0cac075032a56c625895b0832b58cc0c68195231d587618582392c3958ce8c6961d2c630094b14c0a51b4958760d9815503cd3e761458f9cac33456cb0ac5491506))) (q (q (ReplayFast.packedGroup 6 0x58f46a8965120724d0481c84ad001e135c287841d2ca611743aa8e272821594e21683eeaca3143c912c7610c524894139563d8a1e299403a963d0ec158fe26b829b00ae048c6e9563d8a1e45c481c87552c7712b4ab8563580ae299299ac043266958be98895590a26304c81c875d03b251c449d8b23075e3e0c1979196851f556451389f3130a28bc1478abf8e762afc5c153c7957e0952130c63d09fe1c649e3893d16622d4c26182610ea1583e5a98749245b110c916560d96a61d2c8f982f51f8152eea5d89d2a45b2d4c3a58749039a1424852922d18b5579e12c8592ab770f045085573891a1b72a5dd4bb2ae62722ad8c4fb091a15b29d2c167274955ceab989d091af235c28555838ee207e48ce5573815e566aaaec1bb0271531e32185031a71514e51c89f728a62792a4ac0c7019209d2a1ec97712f2514c4c254118a1a12b42b54cb999721c7a7d0c7091f42188a9ddc7a70ec60e8c0908b80a5ff316c9dd87c0a5a31954a795243826a58da916c3bd1112092c3e051e9a3d21d7a901cc5b15061fc445a81052bcd47a63788760a1cb09243e34fa397661bc48b940af815e274a76ac3e30ff9367e0ff87089a1f1bcca1e8b8092370824169481b860a4d7c7598dde89cb10b422e86e1091513269af8343073d0bf614a8155032d02be05789ce81bb27fc12a8a00815f2724057817101ba1c6449d8b230992095206ec0dd1395095639d8d9e83631f7cb2740dd939e139406e80af020e246c0d8825513b61c6449d8b2310350956329825529e6480a12acc1309ce553a0d8c5f11f4606c44ff825513ba2fd48f442558c021d0c366922d141a1c6449e893b128a23d45988b2311ce4b443878ed504a906c62bb86010e8617c436692ff03621cf44eb87190786327c49e887d1a0223d417e8c50836317c497f8fa30ca601d4a0892430ca6589438c893b16461dbc33e8df10e3224ec591876f0d3a19f45d687730aee24f468784b501aa296c87281b12aba08f4a4a54118be23e8cab952ff9f461c6449e88f5166248b44e285770c021d0c3668e5b138609565508c5115da140412a52d18ca601d43b9832f27ce490e217845d0dfa1d6a916c6530f4a57f49ab87629f47194c27d8c1309ce1c6449e893b16622c8caa78fa29237139406e80af0be2041c48d8a1913fa1c6465cd1ad1275206e7b0881a923717c448d8cb90e3224ec591922d13ba47a67b0960e997317c448d86010e861b342bb95770e3224f44a288f511ce47a439e89c5245a275c1e18c51193e3b5465c522d8ca61d6c3b086e9263a39128f4c71912762f3c591876f0ee619f41978e45183a311caae510584b22ff2687c4b50e3224ec59187730ede1a7433e8bad128a239c2bb893d11ea343c7d590e50362270a872cc851111343e4eb803518a2327c11981cf292a343a48dc71912762c8c49e8b3109f6246c7d1cfa30e7a3fde55089d69f4713ec3b98c1d23d25572687c9d913aa3b548ad910489cb273c08380dd015e13944e34d0985ba0a0c1b544e589ca55dc88d44e58e32250c48285f12aee2c742728767173932e643e825489cb15dcabb8719127a194c272875b0ec222243748ac30c4210bc0eb9625004a0c4c2908c8593b2091c4d74b1d8a4227ea272c653182613ac56184e50c49246e60986532a6d03b6076803485fb111c12ac1cf1d9506c638c893d11ea15dc64f8c51039e3b6c8f440dd820e03740d88255143e32e451e4255820e02bc2f880dd03624c6458e82552442343ca224255a632354464289ff144a18cc38c8c99127a24ec47a8b53164631ec48d8d3d18d602f417e825510a9321698c8c8507be504438c4c8594021a443b78c85298d246e3248c99039a36e2474c9a91ec226aa326c3df07f111c69af95ba836306c44e74467878615dc47a8b5310de0fcc8f88c5b0fd2229c215888904921f1c1ec87fc8363180406e8107015e17c4366864d08ce06c44e393fb0c02119c2bb847113ca26ec1238a688d3f222449e4471a7f611c42bb93fb1a420f0c64f8719127a24ec47a8b3116a6567c5918c510ee61924474963b135111c64eb89ad0e3224f449d8b532b3e2c8c0ca91f12c35119e4ff8a19145626cc39a8719127a250c49d8b3116a6228459183f323e21dbc3b981fd23de316c48d869f08e2119c97f41b183623fdc51041b18c0217c436685771a12281c0d889bb0786327c0a192432c6934262bb85f10d9a1cd48728719127a250c49d894516f623d44828b2311ce48b45d68d090e6a2c8c3b98bad2b3e2d4c59888f50aee0f0c64f8c51039e58344748fa3135d439639a85f12bfa1c6449e894312762414591922d175a1dbc3b989c30cfa0cbc47a8b310e6a15dc1e18c9f18a2073c314960d11d226ac11e935f0f623e2c168839f095606e496848e990aa0964262464d8c02037408380af0be21b3487293fb2b0628ac5108a07036227942bb8d21193e1c640e7893b128a2c8c4738773065e55a47d595b111d2285476a864cab0743949fd80dd020e02bc2f8962f2b0627fc4ee8719127a24ec4a28b531646239c0ca876f0ee60cbc0fe94eb067a56c491e8a0d016a1872b17c24f0be227f44ed8719127a24ec4a28b7b16a62c8c47387731ec20cbcab595b114163b547d155b1abfa5872ac1d0e527f6093c06e85772b623484ac18719127a250c49d894516f6) (ReplayFast.packedGroup 6 0x310a0a4c075020e02bc2fa81490d3e29ae2178a6a8d3f041c05785f50bee05c4a5d893f011601d40a494590d3d11be2378d128d3f3224b1d869e99131a7c2bb8719128624ec5bd890516461d8416d9357287a346c3438b9b191254844ea947d228a564c38895829a37346c4db4d1393521c6439e8d129fdf26dc4c289e105121cf478fc24714a91a7e3dd875a8293022c49f94bb020e02bc2fb81710a26304c34f8b4102911a7e28787191286241449d8b23127a13ec3dd8e950d3e50f43438b9b173e3c7c23788e89e3f2cc4629446f88de26bc4d485270e7a560a74ac51326ae1d72736cc130ea608dc1cd4d978e7a2afc74a408b939e022c4e44d91944a1cec88d93f297d7079c311c1a315b5022e3118d97020e02bc2fb85f501160a8400787191286249c4828b9b02be403c5f546239b2e041c05785f70bea52ec04582a1001e188c20b84130e32250c49389051736057c5f586291b222d0428995709b232e3c3b04beb8d0e364457e4b8f982619840a44623820e02bc2fa94bb0116188c5a08e6d0a2610bc03a8a6b88ba128c91846239b2e041c05785f70bea003c311862917d5188e31187612975188e6cb8107015e17dc2fa94bb011629ac150800f0a26304c33082370e3224f44a188f5120a2e6c5c7815f252212e40cb847d026a188a6cbc0af13992afe39e8e7094d70a84007850f0f52049c26b92970a66468a045c9cf139202bc78f8a6b05b6041c2fb8171127e022c55f95591b2e18a483a8afd02863fbc4f5926f13e13fbe6038283127a250c49d8947277e40ac598890516461f648738b9f278e118c50791450091365e0578f1f0f76041c2fb8171127e022c55f95592976365c3ad4f1f815e041c2fb81710bea0fc449f808b1aa22afcaac853f1e3e27bc4d98a2505061cec3158fee9e3f041c05785f509ae29ac2fb8171127e022c55f9559001e52ec78f862b13e226d4603893d128624ec47a890516462e3c67f84ad26ae277a535c9c9015e041c2fb94bb127e022c53587bb02e22afcaac875f1b2f13ec60981bf20ea365c4f88719239641cc49e4d97980e0a0c49d89451646239c6cb5075935e49bc4da5073a4762cc482c4d97a78e283c2909143228a456c3bb83371c8129ae05781070bee05c42fa83f1127e022c6a88abf2ab214fc53586291b2e27bc4d98a2505061cec7f7d15f0e3640ac5c1893d087a11943f9849d0c1622cc45390aa9b2f18a408380af0bee05c449f808b1e3e2afeaac8a2713e626dc5178283157d022e04589ce9567144c3ad4a6ba976156e2878760811724fca5d855b05b6022c535862915223fbc08380af0bea17dc49f8ab30e321a1c0078943124e241436c8b9b20ea365a535c0af20e61eec535875b297541d6343827d288541ce045855b05b624fca5d90730c522a4478f8feea0e7041c05785f50116156c16d8a6b127e52ec03a963b26ae3cbc7f7c9ef136653ac4ee82830e7a091c38d8af9127a24ec0298b8510d22c8c83a8cfe9e5f1c643438fee8117156c535893f2976041c05785f5144e27cc4db857705061c6c49e893b16f623d4591808b1e5e1eec3ad8a910d3d3cbe26b8d1b0eaa2994548812313c215bc28e8de09a3727ccb1d93571a3627822adca6b297602bc2ad87bb0ebd2ace09d8afd13de26cc55989dc95fb15dc64c455b94d624fca5d8107015e17d42fb8afd1c86048c3b086290ab63c7c4f789b329d6277414182dd048e1cf438d8af9127a010c4348f2f01a53c7e08380af0bea135c2fb800f17d71c64343893d128623d449389050dae12345c7455b8246135c00780a514c614cc3af855b234609f438d893d128623d448289c9171f15dc343808b171d2bf63a18a2713e626dc2bb82830e3624f449d88f516622e144348b231c8602ac3b086290b224a640a18afd13c21cf419a82dd19fe41cc6f04afd824602ac29f80a501a6010c1e288d5098529ae49f94bb020e02bc2fa85f71826145457e8beb06220774535827d0e3624ec5918f1f1f0529ae34f800f032e057c535896912062dec5cd871b241327bc14189b294d71a7c78f8a6b13de33fc4ee4a6b82be29ac5cd4f1f9e3e1a7e51389b713c215dc38c873d048e1a7a5f5c0af2976143c3dd8bea9e3f19f479286871eae4c7c4ee828303461cf416e82471e3d346e39e833505ba091c68d4afd815e52ec28787bb182614540f08dda927f273ca5d8107015e17dc49f8319052a2bf46a8939324492bf6a5d893f0632425c08380af0bee0a542fa83f126824e4c3b0862924121c6449d8bcf164624f447a8c9915d61c3c2bd8a27141a446c4c0908b0ede461c8ee868f15f94e4e14a83192b42304a9a0c29506324d043b08a6500ae048406993d51b594d06988831918261d4c0a4c237029124fea5d8107015e17dc0b893410f764c44aac9393051e1c6449d8b23127e1d7c18794932afa4c0460c493fa62213ecb17873b138a27c449f8982a7274c4414d950d0ebe0c3ca49871912762c8c9c9957caa1b144c60981550e32463c7f75341a976143c08380af0bee1c6449d8b2326825564a86830f1f0554366a887610c5235d464c813b28354d0608380af0bee17d4a5d93410a1e58f4b28814b2a1a1474b2ac0212c4a0c841398279030e0304b29c4f90c3604e2b28c50f00425894190801f014a4f9c9ec8a6304124f8a9a0c29b2c7e)) (q (ReplayFast.packedGroup 6 0x2ee460c85390a7600d411987091f4212d40d680211c95306635187809773011c35186fd158f14c43c046fd808e1bf487b853b2b5d20be6238a2a8dfb045444685f1008e1e6438c893d16622ee43c683250dfa01d43518ac72ae256bc781958901de392c0698043105d2b1e3518c18915b0d34456488d808e2234351879b158d32262a4964c911b011c4468c891826323a644c115200a24f45a98bb9008e1a8c65e87810a62322265ec047022a2ee43cc9005127a2d4c644c9d1282e252c39c94b3135249844ea4c1989d6187a5dcc88d008e392c05295af069e37da3f1c1b30c41045602381150de21f8c3518ac790e21e0c46bd2e725051f8e02386a3022a1bc437987e30be2052c1f68de30f061e0429d8b932bd521e6503924f2c811f8e02388d70fc61a8c08a86f10e3224f45a986551bba1bcc31485fb10f20f444e88bb905b62b1c00884e1083a389c3c04ac780ae2b1c13c4bb98ea21d2c39c958e958f04d431384f10f0124fea84874890f3195432b8ddd061a4f6409a918929ee09e208ac0470d4604543cd95af10e30d2c29d87868deb4a0c3c141158fc6011c46b86f5022a17c4438482f8986131492783c3283e288208ac0470d46188409a8115055e358a08ac5fb07e22b1c02386a30c4204d437a8021105e1f8c46b86cd00ae56bc29d81152b12034c16d934721ee0cbc4e8941713a21c6c49e8b53128e1f644a288e712762f3c4a189050faa2cc447a8d012c8a541c3a8858d0aee192443c488d927e011a438c719127a2d4c59895f910e22a844464ac7808e392c49fc6a31e0521e6b22950710962704583886f107a42449018f3513211bd643c80210de921e60238e4b10f220bc03a80470d4617ecb169584905f011c41788d78f1a4c42456d2e719592236a838a2090e359045034851a5ce00d2417c7e3105e011a425c9eb107a2762417c6a3105e033c0688621026a09e2417d2a11c951f8e02386a30a621e643c0469f8aee1c6449e8943128e326447a892702864a6404583c504922a0c00e8889109e22341d382250dbe390404e806500810e9e48289270d16484c0f686d885ff397c267428f8d161b3c7f58a5a820f012c539404793a6041c02389c6829342ac4568850811715dc04540af94ca1454548875e81172bac539858e808f011c4e7404d97922352023c9c9020e02bc2fb85f507e224fc04580470c5205c40a49559074e1a7c026828e83e71f8c449404d8e3255640b882ff03e61404026428faab20a3c1d3469f815e041c2fa893f011617dc1f88047029255641d3862902e214fc147871903e7250c0f98927120a006436c86d7173e2e6c0f68463093a22cc4178162874f15dc5634149820e02bc2fb85f507e252ec49f80470c5205c453280ab074e052438c82ff8d0e24f44a181f311ea249c4828aeb25321b647f48b9b028607b442541498d3e02bc08385f50bee05c4a5d893f0116011c3148a6501560e9c2bb8149130a313449e88f5253218a44c28c990286313449e8b850512299405587431fde0f1453982b115221fb4773875f10e21eec1ad82fe8d3f02bc08385f50bee05c4a5d893f0116011c3148a6501560e9c1f8853f0d3e1c640f9c687127a250c47a8927120a2bac94c86d7173e050c21e81f28d3f14fc3a1898505121c6c49e88f516622bac94c8143078a11be539801d11ae3daa1d3c577136e3d5c1d389af0e3232644a189270db23bac0e38fc0874f0fc429f85770e32326449e894311ea249c48292990db21b5c5cf83c5038e07ce2319002829318a427d8c130a1e1984026869f13650136aac8171009a07cc147404daab226dc4d789b50e761c6449e8943127623d43f9923b124e24145918c6f232a1b645cf8c4f2226422c855901711523be2023c08b127e52ec08380af0bee05c403a81491aa255642378047144e26cc4c08a2505121cec315871b22be40ac5c1893d087a11943f99195111242ac1d382491cad011eaac8c89158e0a3c5dc871906b655643a1893d12861fcc49380470e7618ac8ca86d7084e123422e9458808f250c4828b9b2ab2249c49e88f512762c8c5c28b311306283c1448eeb03e6140402680470e2208a499f90b2808f556460c83af2116150429381f90396011a5dcc7bb1d562ee2644d559158e1d8416d8bb90f52305a5f5c9832a42277a5dccbb9051e24f44a1893b16622e144828b23173e2e6c5f582891dce08a462f8711077a306489e83ae97731c6c603828912f10a3eaac828f06b62ee2563c9b7136a1cec3158c990e3204ec49e89430fe6241456d8b9b14d7068c563446f815e05240838d51011624fca5d85f709f6144c609850f1b2255640b88a6b1fde07cc38c8943127624145918b9f08de2e6a535d55902e24d5c5358c8906b62ee40f9c719127a250c49d88f516621fcc4828b23173e2e6c62189830e76319456d825522263dac1de81f321852ee64c28a2f0512313439d8943170624145dc4c898e3224ec5918c4317d725e44c18283278d29ae4db89b50e321cec8e5875d127a04ec3dd87f3046e2faa0a4c075011624fca5d8107015e17d40a489b313020a2438d893d128e1f6434f8cbd14d651646444cbd970a2cc4b1d8c5f26b227741238abf0b1632f2026c2890e7a091c84e9019009a422c1148cbd039a3c9a644ca0d13de1eec7e2876326ae277234fc98109f6) (ReplayFast.packedGroup 6 0x12cc3cd8531127a2d4c3f990f713a20d2c65e85311a7a13ec054842719462b4a37ec5310f361c6449e8b5321e213ec9a686eb0f0117ee0d68c1d035a011c2fd83470e3224f43f98b5311ea04546a889cb08da27422fdc1ad183a1c6449e893b022a3544417948f16a62cc447a8a33141e44f4a2a89df10de1d241de8fff0c924bfa1e9c287125d06b64e386fd008e06b43bd920307a62c5c08a8c930bf63b1c27d8f1f0e31324e37e877b0a7e06b490183d3162e093c15881151aa205c42f88719127a2d4c87888f518d644345034c6b96a623d439b8c6b0c6647046498c618886073405e960d21492c5e9e18c131f451dee37e804724060f4c0d6877b1193271c417c719127a27445a991e88ef74d449e18c128dfb04544e543d3808e06b408a8d510d9a0f4c28e85310e3224f44a1893b128a2cc44828bcf11ce1bf41f885f1105e1dec4648a191332282c4d893c9099e2c1c26683e3162e3dac2a580d914b923263668d510a621474417877b0a7614e44648b1789f64d42464c719128a239c49d8bcf127a23d446489b313de283401a86c318de07a4489d619099923267298719128a239c49d8bcf128624143ea893d166223d463784cf098634045838f8f077a27142a585490166036424f9133116a26343618a82905f394c38c894511ce24ec5e78943120a1f5449e8b85166223d46a88a1b144a26d44f88a0f133a3c1c0a08743240e2c5c79a8b071cb609241de912d0f8612fc2a646fd808e480c1e985310a7614e428e81ad022a1b342fd882f170e1bf49a843d3808e480c0d681150d9a0f4c2f89005127a31844898ec709f623248614913835a0f4c2f88c61008e04546a886cd12261dee6f1877b1441318671380468ef7401449e8b85166223d47298de30ef626ec4d195cb077a1b0c53b912c9227401449e8b85166223d46a886cd143628944da8a0f133a3c1c0a090770e864d4458b8e5b18260ef40df891287a7011c0d681151aa21b342fd81711a9614fc1e9904918c2271a824c50f26a1318638c893d16a6412450389e918c226b2824c719127a2d4c87888f520924436b2195cb078618dc859c87d11a941261e18c9287a7354450d8a25136a280438c8c9f07860f7c49e89430286519443e88f5166222846288cb307a623526a5c047035a352c713d351182619ac1888c909a971c6449d8bcf1286241449e88f5022a354436689cb2092493c7138943120a24f45a992030d9a011c8598d4b19462e72236c7371a7a324c63586332382110c16d80bd039a0b4462d81a3114e18342368612a0eb41d44fe4de38e3224f45a987371bc642ce38c893d283e42ca783ca33136a27c489e910c905f1c6449d8bcf127a41249279075105e0f0c7835203822a1c644e589c7008e24f43c689d116a6011c3cc91e9a82e34f26f1c63327ee4c9c4d748c9a00a24f45a98de31191389e7138a14a27b505c51950f19a7a281c1e194f8a09342cc82490c3946626d488689f0a16728844f6910d136141265a98d3d278a281a78fc93d1bc72d4c69e89d0919323245104d91927a2d4c4e589d11a7a232639b89ed187626c20d6c0471bc606b446485310a1e3aaa464c0471bc606b408a8d9107e217c4859851d0e3224f45c28d510d9a430c8248e531e3e394c38c894511ce24ec5e78943120a24f45c28b3111ea35444ed89dd13be27544ec88c9132226a4ab6915b18de2c1c31b93c9225a12fc90150c38e3224f45c28d5109f6304c0df93c31ca6430c78fc9a7048e3c7c7f78a1a9e3f394c878873f1e3d43c64da89f1133a050462e50c38e322514473893d1662276c4ea89d91a0226a48ad83c5077a3dac53a50b39b2217c40238de3035a04546a88eab18264f0c729941d139626fc7f7c73f14a936460238de3035a1c6449d8bcf022a35442fd8d910a3a14e429d94a1170e1bf47fb90491fdd41d66238a18a0e759244d65049991e4dd48f44ff78e7e560237ecc130cd61bf26c8c0471bc606b438c893d166204546a88eab09f6304c6c893c31fdf55d47f5d41d14a93f1650c8bc313f93c0e01880330d5e0d443c34ef993b64f144eb4eab8f021b846474d919b221cfc50d8aa1140136467fb89da835b378c08a8047291e364475581ad1d8d3b9e5fd955a9d8f12cc29892971d8e135c9739049004202fc6a94eab93a2011c6f18d910e3224f45a985fb0a620454a478d512ab613ec7558ee709f21e0497384330dd651d4763857109c60204a524ee7808e378c6c8853125ce1e0487b86b12af53aae49e8e57a83a22226c8c1151b21392e56989ca9c4f28ac5838a2118de281cb21954d07be2f0c1e186370a4616d40fd887d14e1378e08a80470f1a1e646c8c7191a3724f45a986f513a1344e25f85928deb523ca0b955a835b13eca234115808e1a8c0d686f10dea045265ec5310a222ee609285708deb011c43887810a721bd208ac047035a1bc408a8ddd014a43343518a9b0f0122361a68e44822b06b402386a30de2194c31481150e3224f45a987810a3a22342f888c916be2742464c9db13ba15dc464488d8e3224ec5e7954d127a2d4c5af888d13ad2d7ea8790f0911b24ec5e7957e835b011c351888d0be206b43cd823d0e122ee45af8c190a7212d25dcc0210046392a5afc6a30f3614c45af92df0f0d1bf66098513047212d438441ad808e1a8c37e888d0be2)))) (q (q (q (ReplayFast.packedGroup 6 0x2744023807b017e0da484685eb1d6604546fa81870d7600d40a685a72086412630b8fa3814613e20c3c04700f602fc1b4908d0bd63acc08a8df51f461e2449986290b361c6449e8b53209251cc30d8139030e23fc5af89bea0932e4ca3783509beb0da4018845f0d7210c449987810c4e13e405487890c52166c1f6879d03460264055832f224e122c2468df513ca1c644dd89f7048e24f416e95949beb1c6449e89431276251c5988b53124e2f3c3ec8b5f13ba27844eb95811352275436f8cf523de039c14192ef043629c2635c57d03592ab6a4794ff2092531203dc07b022a24fe4e88719127a2d4c4e5941719da2732270c7f316a6523c33e836909c257dcac7923d227a37142be900b0c5a4dca270c7490c52169c0a98c6a822f13849b8407b93a202fc6fa85eb127e011c35d86b906d2045438c893d16a600d4a8490a30b4e04d49c58625085e13ac27b815102a600947268aad12961d341a5811705b603fc1cc80d300f601a26fac0bf127e27441b480470d721aec08a85fd0e3224f45a9867d1bea00d4a6090a38c52410c30b8749014613ec27c508d82ae3bc26fac739138a27844eb87190936250c4938df50dad24fe4e88bfb022a24fca4794172a794126afb924f247a383489e493f817e0da449f4fa3a5be1e2249fc719127a2d4c4998629138a13fc49f4e1b8afa386a786c98f139619fc7864f078e9218a42d3815b18d75494a8c95a6962f10c447843a9a08624ca05fc9d1008e04542fa83a9162e17dc63580bf0e3205c4783878504222a9a783cf07209102fe01886b90906523c1648719127a2d4c3a484fb252e514405f80a898d7011c1d48780962f2c5c4e84935886224d258bc3a9022a011c3c2878104221c6449e8b170d722a9ca0b8c6a962f2d4ca4782c9162d0ea64e8804707521e7408a85f70e323e8c824ca27143227bc4ee863d1f672fec8ea4fa382e23c1a7cbd1370a593c7e07780f901293c1e49e9509138e2d4c47a85770dfe3c1c4e6863d16de4a648ea924724593c1e5a986ff13c227545308b5311ea278494f8b6f0e96318494c4c6b927a2d4ca848891aa0e1bfe3a4874d253e18f417189f28753274408a85f5008e1bfc38c8943120a249c49e8b53166223d433e87bd06b6378c4488739075257dca0f85770c7a2dbc923960f25310ea639c8b5307e20ea4ad54891ab1e56ac8468c6a87530bb417587491d8e2874ab086430fd222441e383a587520e942d84ec78c7a2732635c67d13b627844ec8e7716de3bac13081cd21491bfe08a86ff18d5378e5138a1913ba48f431e87390e9131ae0238c6b0f11322611b839898d74b7c3de4aa7869600d237fc9d1022a17dc37f8c89008e2a9c38c893d0fe62d4c33e879d0592523c6a8817104e21d2c6b088890c1a0adc4ed8d5518d52a9e02381150bea3224254879d0dfe0b24a478d51154e378c7638ee7895200c424594510152102405f856c954f28e45158a2114661c6433f893d12861fcc4829195199e109c5534ec7884e1c6449e8b531d8e1d2c4f782e313b93b1e5a987f30e963584305867f13c247544f94de3a91e13ec7734c89822a1bfc164948f0e3224f45a98bbf93a22c5ea0b87488dff00c408a80470d7210c437f893510f3008422d80a88dff10c402386b90c3d1a4e62989ba894f1ac41a48786822b273c08a85e50bc60054023869310f22efc28e85390a7614c426e8b17094e199433980a5006a0d3416982db231a4d7c06480cd0dfe0aac04b4b17962e00d243cc66310f12efe08a8693008e32245df84a70dc22aec3c34c89808e045434992e7177f1bc42534a878ca248fa43cc78d29a91a4e08a85e3008e1a4c29c853b0a6221e4331878d191e3244609851303ba2a1a5c3cb870e1121e602386930a6204542f1853b0a7214746f1871912762f3caa6871912762f3cac0893d16a61ce443c8c89250600d49b682350e9a1d2416d8629073e0e6c5df8297096a00840954c898e3224ec5e795810e722514473893d16a64db46444a87896a2a1c3844c898e92322401a8629091a2efa6f1c0470d2614c408a85e30a3a1e6c6a5c9d110f31c6449e893b16a62f3c43c8c4714db48f4b224693822a0da402386930cc6323c6488c1303c2169a349c04721ee274402381150d26378c8518a6d06d23b1c759866728fd29b646b85e506d2352c53684fb1d8f1e0437586b10ae203bc1a84de3808e1a4c08a88d706d2352ca4785e30e3224f45a98879282e1c644a18905127a2d4c3a696451ac2328c5e248d78696235a6a5c6a30ca224ca349c69313a11ba61468ed91e023bf47934693808e04541b486f10f321e6c37485e31266352c0f49417291e1c6449e8b5310f224ec5e78943120a2cc442596450e9a1d240e88d610c7215f43494d4b808e04541b486f10f321e6c37485e312661c6449e8b5310f2505ca4787191286241449e8b53166259143a6874903a2358431c8de317891a4e5e18c470d26148c6a54de38d2a1a4c1a880d51a97423c5384aadab1e2ab427f89ae99271ce47cb466b982619ac8ba4b17a0fe377405290cc88db23d45a987f308d920be104933d09ce47fa3bdc78d18311bf641593388bf70b8c39c8b5310d2475415f86291f6504564e78115138d06b639f9648822b011c0d685fb0a62307408a834721ed045602381ad0bf604544e586fd0e32) (ReplayFast.packedGroup 6 0x847738d5298d7289c5178c6b136d3ca64f0899119622752783c57d139133364da8c5d13e12b4651789b51e5227c2535c99b133a15f44ce81ad131921ae241843288331d845ad859b083117de5ad87610b4e078419145f5a76626aa230c9e113224ecc4ea4419818209e215ec5eb211907ae507810d130506a638c949d127a250c6fa886b11022e14482848126fa091c14182dd18ba52f468490d9057a1cfc0f581470352210441342bb982619bc1b48ad0844f1e3c28780b3218632543c2914b08c24a220a4c1150bee02b403d8047044e1e4478787810f0a430c0a49289090602a2113c2270832430c15d814b2199118624184f885771c6449e8d512bb2507444489bf0e7e1c644a387d912762f3c4a18905127a2e1459888f51aa2286c51289b513e2091c15d82831e022c1c198933f0091106638c8943120a24f43f98789065e10644df89cb0e7e27344e489c70cfe29f456d814b14d510666a8941d2aea26fc2fa8719127635440d682ba844f13ec6098515044e055418f941a82931e441ad817109f6304ca7d831b272606fc38c893d166219f420c8ccd0e32250c493893d0fe62cc447a893b1aa205247de89b482931cfc783860b0c1a1b6436b843708c206940a482249f7b286c512905915d5089e38c893d166253ec11384189e0f06b44db42bb848e1c644a387d912762f3c4a18905127a2e145988d51143628bc5128a0f13e20aec14190db160e086c78080488dfb27cc8e589ec844f5074aba82270d3f1cfc4e545f59fde26d220cc9db13c2277c4d4905923950b0e4d89157245e26da15dc9b51a1227c20c3c263134d03b60f080c3004902b603d8115015a17dc02395170cb20da42d3813b02a640144df89c1127a2e140c340ad80f602b41b48659298102b603d8115008e17d4056878f0a1e4a5c05986b90d7603b427c80bf8c2e4502059c78f0f0102b603d804717d6011c34f86bb0d7219f408a85f500f61c6449e894312762cc44348927120a2f3c57a80ad137e00d406a814b2caa2994a0d80752c4a0b6c8a6842f2ae213e4312848d083202640d18137032e271413e80bf0e221c4c16189cd1382072c19880b2817f1c6449d8bcf12862414493893d10d22cc416282bd0e1e273436e81cb03de02ce4e489c7160e0122056c04700f61a7c35c86bb15ea1c6449e811502e218043a180bf2aea00d4056876120922992056c0d5283a19f430082db044e270438c89470fb202cc15d86fd015a0db205fc76513b639dc4d480bf1aaa222257acc1309d61984a9740b3934e1c3c38d893d170a251c3ec8943120a21a447a8af901660cc402595471391035e1b5836d03d6035c57a4c6d934e314c4ba469f80f6011c34f8beb8f2239e234fc04700f604543c0878911e21a7c3a08a65029659523a0d625085e187a34fc8f10e3224f4434832f02e218043a18765283a55d45f5874118da18a4532875501563c1c34f4c6d8ec2188416d8fbc97d723c438c893d065e18043a18765017e31b43148a650eaa2faa636c7650e86180438c893d017e5074434832f0ec2188463682db1ace068c0eb80d5057a009405589c10dfb1c3c38c893d170a251c3ec893b179e250c4828b31030e0dac86c9175136226cc4db89af028a086c72d8b070df945d638c89470fb24364387893d11ea2be401c809f102e206441587cd028e44cc0838d00a267110cae24f0781561c644a387d9127a2cc447a893b1e0e1c4c1238c85136216442c78e5b21b20ef497f4f0790d22224783910d936215dc4d94beb815618043b28beb0d3f27cc4f689ef13d61a7c4d54beb8e221c6449e80ab128e1f644348b3111ea3c1c4d889af262a396c86c87e910562faa783c2dd06da2be4080804301a6026427b928d057931b63108df126dd23c660984eb11e12fae4d889b3028a2baa113c9c9044e271a3a0c9db13ba089e2bb8a5481671c4416e8d09016607ac15e40b3830e269c86c87110e1e342416e836d15f20af405981a91092211442087ed105621340a382270c7e31b20c3cc5d134d02fe5c28b3111ea1c444ed89dd13b226a44ea87410506396c99f8efb0f9901ee4e880bf00f604540c3948f06d2011c88690c317d643dc3ce8719127a2d4c783878521e24a22783c4fb1e0e3aca87bd0f7137d43c624184f902a6449a5f5c07b022a43c42fe8187291e011c4df9133137e1e7472789cd127a2d4ca6284fb134e4a5c17481271b8a2faa899d005127a2d4ca9d8b5ea21b01ec08a8187008e26fc3c0879d21ef1c6449e89cd16a6272c31691d5138143c608a818729b202fa866d1271c6a13e424186c497d72fac4da50c3806200bc362508d822a571a773c031296937d64ee89e113ae45444ef43a98f3a45aa0c3c04707521aec03d80bf022a061c2fe8df506d200d47d185a702a63b9a7d1d0430c2e14447d14ee78cfa169c09d813502a21894759842f09ee009408c94af0f3a1df47299005064a03fc49e894301a62e14493804300b601f42b6941d091a099c4db898d1d6226aa1d4c07b017e061c77383a913a13b9e1b4802f1266166c8218511014613e430d942c8753011c03d80bf022a061c2fe8df506d21e043c4879d065e24cc1d48b930c52166c2888ee7224e594a773d005127a251c5a987d916be27844c889a913aa0bcc9d94df58d7210c458b8eb31dcd37c635c8df0830f)) (q (ReplayFast.packedGroup 6 0x119c4e9807b0bce25944e6868706d24bb4314856719be18a434392c318f5159e58e856719b131ee47f82991aee47a44f54ab387862822038c07113a110661e18b9d255a2404320863f083101c60388467156619c403a92bb18f6271a95dc07b210e1e543c090c325122b84568847d09064aec14e872f1dce2b0465e8025015208dc2b083a2a57717e49c284d526e131ee559846700f631ec2f992ef0782280c1e192baa5df28241e1949a98f7119c559807100f617e463d959b281d31ee26a906e9567271c038807b08ce31ec2f98ab30f2a1e0433e928313994aa695789d6a507270c31e92aea2df0ea401a4f73939a18f41e08a0922de27e263dc07108ce01ec2fc84d51566421c3ca906f0f0219f435d835101de4a5c2b984fb091a26fc39c89cd0c7a05d60ba87489567119c46849599566279a468d59b13a5026e50a85771472281c1e183df093639744688d450a3e148c44e889b11ea2bc4576858f173a073c7b9407193a2119c038948f0592026c4f089df13b62764ac7867f1e9e1d24291895b12be2f4c47384cf057303642a5409b80e2119c03d809b0be60ae44fe8a1d143646c450542b980f6026c2f9829d08ce01c41648d5118f644744ac911d141e0ae44fd511da356270a63dca032bee30c204dc9c708ce01ec63d89d300e20b246a8948f01361bd44ad895d12be258447b88e70fb227044e683a705c64382081c99713d625643df40eb990e284204dc2c91aa21e5c3c293850f020cbc33e89c5139a13fc0a48c370e92092c1de83c512b625544e5898f12ea23dc7a78063226a148c081809b01d501c663d846700f644742f9807113ae276c1e195d280e30a744e9928313fa2874505941f07be126c6de950712b6257c696889f17a6239c26183f909a21544021800500be01c4080808d12fd4a0e39c8dbd2296270431e91d512b623dc68e89c2a2df522468e514b940657dc1e18d2f0dfd44764df89c70e72119c63d807b0aee274c6de89cd0c7a270417191d5015a256c4af896111ee239c3ec90e190de3e9e2bb88f70b1e0ef442b824b131e271489a87c30446456c0858f9506dd36f63cb878509221e0263dc4672b392ace9fc89e090bf217c4fe8a1d1416507ca1087da90bf1d941e095f71406411c54f4747943a286c505941f1b7a4962233c9c900f62acc5ee89d313a201ec23390f089a7217c7eb446780f617b4559914b0bc22f749fd85ef0aee119c26987471322275c4ea89a929660f7c1e18fa704fe0bcc47c8bd522de141cb0347478aee17bc2f68747132a27a483989ad114b216449447478aee1eac5ee8601078650743a3885727a213644ad848d21c23412269c9bf00f617bc559914b0bda2f749fd846713861eac5ee93fb1a260f764c783df1aee15dc4ba911d113a226c45289c111ea2cc45918af1179e1f644a98fa718f6424426983dc9a2713645f344678aee01ec2f695fd0c0217bc00a8d131322275c1ef8bd524c226a4233889d118e4474268897700be3b4409384d90129498614c8ac11751344e2bb807b0bda57f430085ef24c24a0c4ca9073135a23cc4aa8859048e0ba40a08ce51a2609a2941d41d251a1d1e2bb85ef07be0f0c5ea928310aa1d1c45c8c5f13194a363d585ed0bde0054152812709b202542b991a301f257c23a3c3c30aee447444e889b11ea2cc45788bcf18f6163c2608b9d2baa311c28487470eda4e6a941c97312e2091c0a0885511e62bb2937c51100b9498614c8ac1245a270a917c12709b202548d180f9073948b62bb8ba9878609d4139804302762ea2912c9ed28424ad2903c9e90ace2c7495a5203866a47a61ef8bd6a2eb13fc866514b80f6452c2f689c3138a47a4463930a87bb15dcaea917507ba29c28f4cb31282e2a828bac5b10d3629c28a5c07b21e317844e34b63aafa1a445b142b997860ae448050cd8a422a7a20ccb3108321302846c3c328912ace559807b0bc217b44e48d5113a657044e189d11786240447a901ba03655ba20cc4190989412697c89bc9f7b28043488a089b1348845114ad180620084286842d015117d648185f4956701ec3c987810bc219f42f68871939217f64e889c7138638ec95745f790a624142facbc31385124635c92de88c319b455944198176235215ec4b115810aee8618870837b186409c41a9806e0b8c39c874d12b634b46298e7e820f014c083414989fe4aa203dc07b139d02b610d868b1b1101ee08a804700f602b4113814906d206a486182bb182606f48788153092106f603d8047022a02b4113814906d206a415d8c130cfa545c38c89431276249c48285f7004221ac27c80c30ec218a42cd8e35037a04e40af82bd1e5231ac5358cb113de29f44f842bb8cde0aea0d4c07b008e0454056822702920da43c081a908c217d42fe92ed16b6166c3368755083209e427c8d5300ae4a4423f81168beb1e0423087892a2e056477385a70cda1d5420c8d5288c3304c3a9947e8353011c3c4832f0f02045403d80ad044e0524a8b83690e3224f44a1893b128e2e1449387d90352394c7de84610c5217d46358a6b28d22b442be867f035a3fbe65889aa8beb27744f089df0cfe3ca2230ce530ec2169c16d813b08c231ac5358d470be93ef66098753057705442d341a9808e045403d80ad044e1e2419781492a2e0da42c281710bd60aec0d485f70132) (ReplayFast.packedGroup 6 0x39e4314949328ae087496789e71a9e282220cc41913f54b3e2bb92af220f275c58e8d969ef33f8c4ee4b2b8d9a276c4d888f9898e288a41bc6cd0aee4dcc98792cf1fc652e44c894b313b227543438521044634541f183e5106e23e416d87610c523ca47ea8cc691f3088c13f85210d0e23e428084fd165523e6111827f0a421a1c2bb88f9176e0f14595cf7916564e0c32091069ef31c44124876f0f8e25a43f486411ef120de13f852109f6304c47c87d1176e06fc1e287e90fc2201c0058181107220dc5988b23179e3dac8a280671e914dcea49937313ce26f44d28a35048e3f4a9b9c6cd259e3f8caf6899113b250cc67e5371a08e50dc45d536d8772130298ad27f00e201ec67c85ed13c228ec50e89b7133e1cf42bb824710aa23cc42c8cc7125218a4a0189f299f301c403d85f90f3e4c5467c850f1a1e1d6a98ac07b00e217e43cf927f262a2d1a9a0c995135a44644f453158aee52e498a8fe309f6275c4ec91ff07be148463b8d14a62b52e47f189d7219a276293fc07100f64d1c98a927f0be632844e450719e92153c021800520e132869969341194149fe93f89c8a62b01ec98a8070a68f1e842878c950eb640e42278455156a21e2650d2ad19414d063d19393175d4cb698a9311261e1e8495689db13fa288ca10873d19f54ab64e98687265a275c95689d8a65b1a1c6bc89691386227c1e195bca62b217c4e6530d8a42397295dd5712c494ab69868b9ca51f51cc054527f80f601c442f85f9139a452c68e87a109aa3254a089038a297500c3d1829906322ebc60990c383c609ca853c9e713b626444ec89df13aa1484111862b0b7d34764df89c51382263c68e8e1393a61a1c2908f5e9a3b271c320863f0aee274c39e868719fe148468a896912da0f8c5e9885711ce3d2401f915b14e9217e3cf93c318264dda269d3750ebd119e515923d1a6501c603889c88207052c6b1407193a2119c03d885f0bce452c03885e90206507484387950f02084433e8e13291e2b4436290c3139a3474853848308fa32f405484fb134e134c919c2e9137d134e6de8f1309a625ea709c07b06d226fc2f490870f2a1e0435c89a70422179c8b783511f4603bc2d3932d027604d426c8625085e12dc2b884fb131e2e8c6dec28512e934764ca8d1d1339134e26983df251e260a081c9d108ce01ec42f85e7229601c4a0e85e9020627344d389bf05d201ec6de89c509fe33944ad895f12c234b442e88e70fb2270c24d85510202263c7eb8975002a384c3928723155e025a709c785065e547a442ca39044628544c48e13110a23ba8a5c07b10be17a498a503f8f5e136409382a5265a00c48d14d1d8afa2d3a651c8d1138d2ab64e389a7137e452c31e8b5f12b623dc556485f80e2119c42f89d1138e01ec4df941d139a18f42bb85f30e72215447989a7155b331c4c7485f90be01ec2338aad14722884503809b0a7e1e546518418955b271c42f807b00e2119c556903f0c7a34744eb83c32ba649fc956503fa46640fc93fc67d24fd2ab642f807b00e2119c3cb87810cfa48cc31e92a908ce01c442f807b0f2e1e0433e92330c7a1e141a58349283a1ce4556916f090611f465e80a909f6350639c85771862215c6a089ac955b15dc6de88571112256c4808aaca46715dc4f08a03136e1ce45ce82471ed1452e4f0899f2bee26dc4f9814104fe2e8a0d4d14b143a276c4fe89b11416507c4f695070e720f7c12387db12b6148c6968bd310ae130c268857f0351452e81f863d1a3a27648d589d69a3b18f42bb8b5f0e72256c4aa88f71a3a41ca81fc9e10e72452a42fc07b262a17cc42f50218786280a42fc07108ce217c29f92bb283a27344b289c70aee0f0431e8a091a4b0f0c692485fa04240fc92795f712ca217ca0f8a170aee48ca99ed5ef14754ce650e8c3114054c56038846729cd4c2e51c868714813dce7b98958a5ff28743438a22a5f315dc4e352ef93ca290450a898913ee26ecab48846a57728e45108a0714821a1c20c529ba53626c2932c693131141be22d867aa043408481fc09b144140864b2885f1476288c757cd33141137a6789898a9b8b27441e089c698f70a64568c7850f023b9c94444e1853234a210ed5590cfe28d2038c9d118f601ec038836908ce087408190870f2a1e0494490c308fa120c7738ad1197a0a648378ac1004a02a40ad85611bd2169a081c07b0bd2179c23384e10f2e1c9408144e180f6179c233878109c24f2a10ecc7b00f601c41b4821d210e1e543c086bb1b8a0d447d192ec9b8b0d6c85392ba843b31ec2338071043a19f403d8369139a179c4df89c51b8a270a10ec07b0f021c9410e4dc58e72126c27f926502e908761b488ff1265040ea478015043a371433f862d0206275c4ca87bf13d1040e31691b1020627626e2d48f140227c46b0913d141e0f7ca718eaf12b6257c6968bd311ce130c26885510086017c080808d03d50876a4789e1145e267c50195f7286e28442be827112b634b45e9890310ae44046238b070b6a092c10e4cd9a07e16c263dc9d118f6523c03d80710bce119c4e989c3137e55644e6953b139615f47068901120a2d4c3f9896b1b8a40843064c7b93a2119c0388c7b13a601ec1b492ed2086273431489bf0d0e179c66c92c32577270466fc29924d9336614f84d900ae048c9e64c7b80e2))) (q (q (ReplayFast.packedGroup 6 0x17f60d48aad00e21eac26a873909b217f41eec9d32536507414e83dd138517f65ee8acd0cfa17f259bc285166d4b6e02882e9048e1ce442a88b912aa216462f92470b1a09a2955c23d24014a7609981a0a53715dc444890123574b6c4e150e18f56235c8434f69866a50b2661cf6925b52ab60d4807108331eac39641a993a206a4a23841904fa0a641519417279d106620c81a90f2e330a0d4c1a913a124de51584db013506a64e489c7138a511c0d48937053a13fc4df85770e72270437f89cd05c6256c4ae895f12c218f447b88e70fb20e9c8704937938e27144e489bf288e13fc39c86ff12b634b447b81a90986010c13b813b16de27320d4d44703522ab449b897f13b627b450593f3136124de49b827d235627645088c85135e25f431e929c955b511c0d48937054e2ab28d5c9a7283a13fc8d589d5218225da8d5d41d0aee414e39c905319c924de13e89dd144e28644d991ab126e0a9c4cd51ab93ba28344f789b327e626020d4c9c5288e01c40d489dd144e28644f789b30e72091c86084671302368c4ff41a9a88e01c40d487110e72276c94f89d5135246ac86089d71b4625da0d4d44700e24a6c3898577221a4aac860897f1b4606a294dd44700e213fc4a5895f11ce256c4818bd31a5a23dc9b8929b13c2276c4d48b6f04b2130a94dc4ff2a1e091c12589b7136226ac94d873109b644040568b0712e60ef408687c30a96148c52d537189fe4dc2a23c4190f261e1497392df13a210643c9878500e21cb413e832f17ba511c14f89c50dea25843ec89bf1f3f27047cf8974a88f10645ee8d51291e1bd4a1ed41d20a531e64ea89ed13e2543c63c5433942a282c50695bb142d106620c89c8a2832904a128d969cf3091c0a4441993a2328c20c86cd1cf227144e884ff228150b614080511fc33f8479854118786587a73cd23d1cf14f467b08aff957e259a076d40f04ea09dca3a80ec8833504457f827d05460a944e289d109fe106296dc57710a62a8c1e18b9d27a2163c33e92da95ff01c457f541180e22c02a07c0c100b14fe61538730955f2abc13a5141a28226fa9e2d3c5148227e44c589bd27e7091c86053c5a7f648941239371278948964dd90cd135545d6903917524494f365d0910aa79729044fb9569299d4f16a1289f70fa226229b8d053129545064e989d1244a270496c8e16a19b148495a4e7993ba28ac516911b256a27ba687c9d3138643344e34b2b88b62caa661c0710e592cae229870c883350747f189a929662ce44bb407b9b5e0232038c07100f62cac20c85e119861e2c2308f510f0a29bc3ad865916b621ac94480c328a1330e03d84190bc22cac038878b1ea2545c1b48c1303c23bc45684729848e3c4c4bd89830e7e2d3a20cc07b00e22cac3c593710832143c64a914103ca343c68e8323044e030c9cd441980e201ec5958a6f0f161e14108867d0e861ca42f985ef1cf22b441a880f5273613ec4e48cc30832271a9b6cd4513ad106620c93159a8a270a77ccd4513d1330e5018a1d07862e7466184c09a8b0f7c24d8d449cf301ec39485ef165617cc9b880710f161e14537867d28060a8c73c941d0c521cbc6a8928909be120c98a84fb18261d6411b81e3074602240cb815f1df2277450c89ff144a0f0c39f936c9df316cc4808ef911121cfc50d8c3114014e4e4d989b1186226b2755d339144d1ca69b8807100f62cac537878b0f0a08441978eab0bf21ca4a0e8ad106a203d44e6939b0a2a376c16d9393134e136c4df93c513814f1e789897ca78b254c9c18997108e25c29c9c07100f62cac75587290f162b443c28a6f04220d4407a939327371e2c537875b0c2e13e29c9c07b00e22cac3c5872f04fa4dc475587290f0a2b4419785151bb60b6c4d389cd283a4e4a5c6d469171a427a9c9c9c1131e4e0e11189c702824e0a9c2c73f13da3f4c4c9537593b626444d489d5275a277a9b9c9b10c5626d27f7cfef13191ca675585f9165601c403d878b0f0a29bca018c251e1e39e41a59289090611f498a8c130eb2077c9b98729054a0044610841ca6e71cbc1d184db02553aae9b8807100f62cac537878b0f0a08442f68c1d002a3aac28a8351254603bc02e93730e52540a9b9c72f011a137a9b8c07100f62cac3c5885f2622452c56853158f161e143ad8d75251d4c062898c132072078c3ae4b2b80f601c459593010f42143c64a84610eb619645ad930d818603246a984f908ee15c2980c07100f62cac94bd52d0bc217a42f39297267a3de4a5c86871fc626444eb89d913aa0f7c290849b04462f8c49086dca52f179ca9685e106d24a5c4e989c9255b5564a498b330afa17d44b493011c3d4a5e32c92eca4ff3d4423090389a9f015c5ad4b2b80f601c493f8b2b0f42143c64a875b1a1e079468e8d67064619d406180c909f215c42189297096d347664a850f1e1e2d042268455156a02a267cc3a329fa03bc5c94b2ba4fe01c403d8b2b0be617bc4e4941d16ce271c6a792ac96cf278451d8a27143a1cf42bb9370965749fc038807b16ce17b467c8b2b1ef24dcc9878d1c99f34c545134b67a4fe01c42fc8cf9183a27745168a19133626cc88d8b6713dd4b3e4f689db1362288c505897f066a211a838cd2d113e2f4c47384c520e20fea883c5770d0e1064967930d220d4b3e98689ac9a9f15dc36694030f46) (ReplayFast.packedGroup 6 0x26446b8fe30f5a382a46bc7ad11ae1e1204cc09913a12d8e26c9120813326fc4e08071035202645b18cbd24ba40bc4e989c91aee09f44a984d90e6135de1718d77139a263c3438223232633fa947c68725854a0e4e995592a764b0a92eccbd00e21eac5f88f731ed226fc2fac9c1205e274c4b285f5139140be0ac829d231517d64a9902f22f6272c38986910be940be19a82e31102256c4b4836b23aa1dc410a8629205d3da626c829f0e6532f665e925c9d330144696885d18be3a641354b6393822d8c94194e7013201c47b484d927f14a0e5b1809924ba06a2728c5711ca213e292ec0710f2a1cac26a90870f02084456883511f4643325b1c09916c606a28d5c651219b1684851d0cd0b452d8e0388b632145448615387329d8f0cd476350a38f561cac26c89c11ed350744df950f13a6269c7b4897497e31eac8904b638f5601c469f872d09aa13649db82a88f9734b45f88e99098104be16e8247021a01441408847056a3ce4199833110b221845c28bcf11ce21fc6b5837314b6088476d409993a2272409780990f962d8c4ec958f13ce275c4f085210fb52d8e4e281a9025e428c3e5c7cb0132259409781a900e23dcc8d589d913ce14845b18b032b0146ae03881a901322ce44e24f738ca234be0a985a28f970264697812f24ba06a403891ab1ee601b44e2950f09fe34144ad895d12aa257c696889f17a6239c3e54d2f813206a40388d2ea4bb2764ac789e71a0a14844ad8bd32b0134be4df8fe31a5e19446ac50d5a9ae16825f8c3df10ba2f4c42b8269188e13442bf804b01ce39fa3e5c601124e13fc2c29101076616843149043015643543e583df188e47bc24d8c8117e2147c291855107f24a0c5eecd3717b91f2e43384ff0e7226b483982471ed615fc3e480030f9620644498849078e006c21e944b19a2038c04f50d5a20213fc4db8a03286e3dac62383b509a2148c73f4099813226fa468cd3f0f26497204cc099025e06a446889c5214701c44e084ff107a256c4ae895f1a5a227c49388e722020ecc2d08629138627341ef849b23de0fe469b86df0aa22f7611090d491a301c43c98be511a102664df812f035201c404c806d17ba46ac4e2873909fe252c4ad8d2d12be239c4ae91010766168482180ab214627cc4f48cbb07be126c28f85230aa22fc4941c68b1f69428e4d389c3139a126c85151abaa1e2cb49f54bddaa1e1ce4a0e807117ba2b343c986b10d5e1e143968351054e03d475e8ae302a208fc38686290cca354c27d874f12b645ee42b90bd8afa272a04cc12f0352234426f8099217945be0a98ae2a19b535c7e650a387be1ce44a58cd112b625744b0851f0a46227c5f887d907f219f434587890fe20cbc3ee8e9b001140f6153872c825f04bc4df4b39938213fc4b2883d12b640f4696865116721682097c12f138a13fc4e0883d12aa2c8c70b89d2a07b25545918b6313a53dce436941d198613fc682895b1a5a45ea697d41d12ca34bc7a0c95b12aa2c8c5b18a350afa215a5d1c86d174632146614ba392ca13fc5d186510b420eccafa4cc3aa1e27ac4d78f69142d2e8e4b284ff1a0a4f144aa857d164655f451a486d92fa25e44c584ff21990c9614f8f86825f26fc39c8cc3035201c4097891504fa21b41929181134e505c5d195f51d3304ec7a04b3987661302436cc2b097211f40de432588460fbc24381bd9dce1e22097c1a9198606f426d872724da026639c80712a1e01a474c8099065e25d43c490fb0d7600d409785a32086185c05184f9019603fa097d41d027605344d389c509fe430459c8dbd1325026639c950f1d32016c436941d064a0afc16081a3013204bc3c490fb0d7600d4a0e886d0e72543c160809900d201c407f8131019613e430b85a10766271427f91011742252a097c77d0c4e1884275904301a603bc0974e99a83a4fac4ad885d10ae15f44d38983056a27c2436c73910da2584697d417129522f61538f86837b330c0d480710e5a1e143c08f3b15a208441a880ef01ea22f414e816f02a606f42d148bd8e720c94154805b029a168c2d2904321460ecc069895b09f622f2661c0711a7e136c4df88d18f261e140d480710e5a2b343588bdd06a203bc07a88d1197b1e4c0388acd0d622f746ae816f02a62b94a35813891a3523c192950f0552016c0a68ae50b4616940698629076613ec697874e835306a44e843dd8aee330a0d4c9c7035223443d783dd00e232f44ee929f12b21e047b9867d255132f665e89c89a831ebc26c8e98997b06a446883dd207a1ebc03889cd078218f44e990870f020d248b7848308fa32f494784fb16a250746a0503d835223443d783dd00e2135439982990546539c7b9c7af09aa1ccc84383a90692546c254803491a3271c4e488d107ba06a481e87951ee540f646883dd139a0f044e987810cfa4a0a468c8d113913b1e1718247285923460d484d507ba3b1c3ca88d09d8f01c43954c0d9d8e2d7a556c3d5091a106a1eec1a900e21eac55683dd25620a6415182a5138e50742fe8c0d135226444bb8b3713ad303639c929a8bfb26cc4cd8981166e27fa1eec9bf1392271c0d48aad0bfa15dc39c87ab00e20f7414f941d111224048d587ab096630342b5808720790f7639c87ab00e234fc1ee87ab096615cc2b580cb1d6604a4018802f25ae1c3438586570d95)) (q (ReplayFast.packedGroup 6 0x365a84fd41d137e1cf40c893af12d225bc42b87d90aee517a7d5ccf913c13e2614f8da29e2719646974e6d8bee274a5d8c2a71b452e7e50889e113e6480c5014b8d945a28d44fc8a171476282433f857d07be383424d93f119b2240c28f8523124a3e24111821b1761037e06f89c88b53354444440df80e202640c985f701be1e8c3d085a91e26026406f87a10bee50744e98e6d1392037c04c87a30bee064c4e995591af225a4a0e949322f516a64df85f70326026406f87a129261e8c0c889d3275e25a45e989cd12de1f645cf8071171a1e843d189c1138a25d49bd8521131e56fc0ac829d04e61d542d49038971b524c0c889d3275e25bc3ec955928be42f45c64b9f937e064c2fb94930132037c3d18d5113a655646bc896912d627344e389c912062e7c5e983e507c6215c125897513961f0c8ee862b074e296a736c9dd224227625c6ce6d283a2e344df4f3d889e19d2789c29f13a6368c9564ef99af225b447389c50a42152c4ba810d138139b65f289e696cf27841238b669823304451d4de993d627c456889e89aef399467f4cf993e60cd4a2e4be5931626f44fc8a17025e28ea5c6ce651af1037e04c80df10d7143c9a38c950eb6079468e8d67261a0c8a06fc5f703260264038886b0ebe0b6c3968b8d2a5a49fc06f82a729b9037ea0e827d29260aa44df814d032216941d9942b17ca55646bc852112d2259c4b78bd310d21f647a484cd05820afca2f89751396018406f81a520752f964c589bd108e27e25c6c09900e21cac396875b0ebe07940c98d750cea113422c8455015200c41f78b8d1ace0a7c14e917e971b0a94151917e90d7026403885130a2a21ac5ad903690d702640c985f700e221ac5f28b8d207a5012608ca23145a285c6a28a0890d70264609851309f6064c2fb886b260240e4a1c914b182130961e189c2982327246088c2498f7254c4e04c25a14e2782608c9cd043a274c6bc89691a5a4cd4261486b89f617dc0c9809900e221ac5c6d4e71826500c0ef81e30a262d041518e6d19f20662435cd510bee524c0c9886a95a318ac8d7486ba83a26fc0c8888910aa259c45c93af0986262c02889bc832702640c984778f3e2bd48ff41938132307442f879f0326143c64a875b1ace2e0406480c30ae212ac6a941938132217c3cf85f700e2064c23b8b8d15a226fa23bcc1d0f3e1d6c3af8b810cd2030c39684f91aa60a9c435803308ee4e625c6c5130a2a304c5c0875d03ba2382568cdb31fc523863868deb0969064e04c885f283a17dca498c1d0f3e01c44df819111ae217c3cf819311c23f8a0c9c79f0eb61d7c5c0866901861cb439583d109f2354c26f8c1108fe11dc0c9841e91c3354427d851518262e0411c875d0e0a37ac16d81e10cfa1b2c107819904fa269c6f48e650ee117de04c80710f161cb42fb88e1262231ea470c09900e21e2c39585f70e5a09f4537878504220cbc470930f06a203d49cd84fb0a2614542878ddb14ca0b6c81b837f054e136c4e689a715a227744ed936d13b12b46a0e8b8d15a227b477c89ea95a34e0c4cc9315132d238604c80710f161cac2fb872d0f0a29bc1138ad12512306c15182a5184a0dd423e801109be1d7c610841e8bef0264537878b0f0a084460e83510bee03bc28786e5191d17de04c8c1d10be1dec038878b0e561cb413e8a6f0f0a0cbc33e88d706fe09f415384db0bee26fa46bc4610cc640da2fbd41d0bee27bc4f689f113d21cfc1ee45f79aa2507446b89b3136a1cfc2fb48d79aa2507416e88c10e7e06b442c85f7213d230650d8a0111c226721bfd41d137e27040d4c9a7138a3cf44ba409980e202641bf81a90f5e2d4217fc44f0b4106a64e888d700e206a404c837f11820a64881896505fe48cc4ec42ff9392026446088d7139a3104036835b0d0e57944b4896712da2f4c5a988e705fe271265ec15323150bfe7fe84ff0a423ffc17f4c419392273434395e512d225b44738975138a505c29092c691af01c404c837f0532440c4e948c180e20264580837e8e53091c67291d712b64ebc88b8d2d10ae3eac7b5857f0f851c566208ce48c9b25f46bb8982892328b43268cbc86ff02640d488c113a226fc1bf871513a61ebc70594da86ff1c540388d410f5e421c3c0872b0e5a0dfc26a827d092219f44df941d2512269c23e8caf05d23c4c4c089830afa1ca238ac0710e2a103e6a08651235618142d084d509660fbc207938e8e2b26fc4e490e112ca50744d380711a821ebc1748975139615f438a88631fae382c4c748c193a206a403888d7118225948c989d92466279a8c9c1a911ae23044b28071232628349198a2ca32706a446b88c123262594a0e809900e219344e2923389fe475cad98d3a8c9b3f8c0b88a17137a28ec27f8ce512b634b444f8857285e314c2618f6b0afe0ecc4c580430f8216843ee9043001204849198a0909361932919c4db25a9464e4b2941d2466464c4ee5233939232f4aac95e512ce2d4c805913d2a4932f650b94c3146a15f40a448c191ae02640d480710f2e1e143c0872b0e5a382c6128349054a137c24882a50022507436289a708fa107c1d9923304fa230476848d7813206a403888d724ba32f44e4525d8ca216848d59511081f1eb4894823d081e1c3265ec099283a235c65e919393b2279c890c9df1aef148474b4cbd8352) (ReplayFast.packedGroup 6 0x232c450892707be126c3ed84fb09fa1d6c1fc854f0c522f746404a6b943a280c1e18c47153e29ac4634e6393a21e2c4e68e63048e00d44e3898f25124464197862b0f061aec4e54e639b66271469fc9c71cba270a662c177138233144e64ccb850225d2662c975025e2712648ca1513ee28e40978988970f0a9c6c7417782ee26fa535c8f51cc51a7e328947882ef2d9c12388db0a3a093c0bb8fe30bde1a7c417879f207a36cc23b949313860f744e3482f93ee4f44520469f848e12d423b949313a6399471244b5a79628520bbc8db02ee40f44e8417796ce236c3c9853b0a72091c28e8ccb168a331468e851d11b6091c29c853b0f2633140bb803513d21ac49d383df105e1a7c45d4177848e0b7425a8a0b20ea27f44cc8bb7118e232c46783df04fe2cc45c288a1120a1f641318eb5196616d47808c5b21ce05dc24787f0896b1e4c53585130a2a304c25a8b81192207745c34a6b849e1d6c8ff8a6b0c5223cc9a083c32691331601a8a21140e1ac41ef83c3188e1e0c45d88c704060824a4788f5198a3e82665c7930a7614e428e8ccb13821e4c12382dd251e137c69f872f0bde09f48dd907512fe231c5c282b4a3774ac48dd91ada35a2162947c2470f2617b4396827d07e20b7494791bb1332282c4bf8fd70fa2216427d81ad23fe286a8ddc2dd048e1b34958885910c22f3c3eb88e7099a0f9453584fb278e396c8dd4a6b849e1d6c8ff8629223229aa958c2dd048e0ad44948970a51f1e4c94791ff0ca61a8c60982390e094a3e16e8247139606b442c8f05856a25d2665c247142a27dc4c4803505ba3c143588ccaa07b1e7c2f088d69a3b1e7c2f7903c968b17b426d8d3e91b7236c4df48df9ed6022a46dd053138921162f78704902b0e543864473846e055c85e44659a3a305a199c3c90049038e2bf857d0aee1ce4071864504423ff44ad895d12aa2f4c4938867066613442668465251e2052232c47308ca1b6a40ac0e70a5a236c46f88150ff600f419894bc866716b48f640e38e720b7412380e30a0e20ac1998859066a2d12071c73905ba091c61d895b12aa34b45e988671ed61f1c40b8845289600f404f80e3099d0cce39c82dd048e20ac3e68c5b10b2217440c88410f82219c5e7895b289600f47c09137066520ae62d87e90f8220ac025826504d209fc0a3433385ba1ce43a5883d088e091c95880e3066652f2958c52d11b6237c54187fb06623eb2956c6871b2d3db672d92a915063b6c7b652a98c82050c575528985ba4a223f3c6990fcd460e7fe918298f338ac63c529f8eca4eba6f9c62b1be545e614691789b6b14fc0b247598eb236d2946c317265101061248040843b1b3410e4ac78d661e545634f4385023d0a582c47316094a2613f9382a4fb1cd4aaf524d8532269a8c1c73923053dc6b098f709be71cec6f94f0585023c123dfc7390f7d48e600f9638a4074c64a4b42719c5609c28dbce2b2ab5399e3b28e6697ab0f945ea51b5a51a350240dc7b1103538be39b8e2e9b2b06ec9a94b7f819e2dfa3acc7591b29464e3d692b0976f14045db4029849e00a27d1c5331f45462e1a19366a2ff4f7472641d5804607528bbc57d2791448639b934ea20f091c9264e178562385a446c6bb11190ea629b83a885fb08dc17e421d8b56087260dc2472b192ef639c8bbc894f1ea460d44378f36129a059c5310165093621b824ca15710dc8554ebb8f523aea870c76527f543360f29176a0a7091c27f9052a17b0a8493e4fe998b63c9c3e085232af10a3e7f483c68093190438c89470fb22514473893b179e250c493893d16623e3c25f8523051e0124198821b214f1b742a2837096f30ccc0828b78a13f19642d1507180a6140479c4e6d820a1514ab14b9f8a4604142a545b38d16439c2d94b678132273a41bc3370d3a1dda302c52104a917de3288604832750f44a540dfa83a215a04cc0710132064c06f85f7261e1e842879347192a1d6c6b38a650186032439584f90ae2135421884b68bef17dc04c80df261e064c3a180711cda20dc5d88b67173e429c4ee8a0d29d6446c4ff8a190e7a427c24d93af07860a7c4b4907112d9429e0c9809901be4c3c2fb8e6d106e01c43a18bb1265a2d9a84fc1930132037c98785f71cda20dc5cf80711762429a5cfc9e1144e1cf45cf4b67a13e01b45b38f8913ba28344d994eb223627fc50c873d00524ebc24d83c312d234b444f8bd3098a0fec1eb92389f131a1c883942113fa26c467d89db0e1e365a5b3cb67136d2ec632c90cc906f01c441b8f8900e2026406f88371e260fc473685f7261e064c5d889bf214f272477cc1910d0e35e44b787d912da239c4b4896b1df227044e28bd30a423d248ae8501099a0f8c4ba810d23ba01844e3903b0f8e086c1d387e903a20dba5d8ca1113c2289c4f98985208e287439e8577021a3d844b4896d1a5a2f4c42b88e71cb61334125854f1ad60f8c3e191b6906f39b42fb809901be064c03888371ef22ec4a884f798cb216842d1813b07664c3c7d590a71ef23c947ab8687066a4e8c50650a793b227544bb89a90a4201441408c5f0fa2230c27d8863236a1ffa7bcc6590b420ecc9878d7912d234b44d38c5f12e920de1f885f70132064c03890a717622d1c99e88371ef1429e73685f70132037c9878193213f427c9674d778e7a091c6bb89eb0a42)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3744f380350ab21ebc417850f2a5a4c3ca01909713b631dc3148b41255e115432689d6905f093c870882f13ae0f7ca0e88ba905f43841ee89e10d0e1dbc4b48d5510ad15660f489e7049e27542ac850f0f421d6c3af81e5064602ac064882f13ae311c465890510a62fa44f048538c5240f432989db18ee4aba417c6290f42279c26a840f0aea2784246868719c2524c32c89db0dae249449088f712062c8c2c792a92b2645147ad455993aa07a44f290e10ab2275c1ef8c4711762f544638bd304922cc44b491ef0ee6095419c87fb14b622bc3e1842b076a1ff22acd0e1049e15644f087758d0e1dbc06fc0df12d115664ea89e521c2093c3948629287a382206ecb67011214c429785330a3a091c06e850f0f421d6c3af85592a5a4c3c60e8b4129261b0422a864d14d6222c4298889043a2334482891112ce311c5008a09006a27f47e98adb0ef22e6c4ca81a3065e057c844464d89aa15d41c5872e8ab31e84287875b0ebe079416d8247049e359c19180c90ab2193425b857509b22d7439e8a09235a20ba326c7a109aa1934314873d292627e432c8a23223226942f9872a8c9b091c444896713a606444e686870ef115663d0850f0ebe093c3ad81e50646032412386532926103c4458889119a259c62389e914123ef43ba440f89aa40ca06ecb67011203744e843dd902a17b457f40dd8e7214cc29785310a3a19343d780dd07ba15642078b5d1b66179c47c440f8e72103c2f98b5c8ab31ebc6a0840f05461ccc2ac84d5002600d411883a11726067a5aec24711760f7ca1b92ad1411103e39c82e9048e093c2638b5d2a550f7639c824710aa22244aa896719ca47c492383f30a0e18f4b0d8a3a81bb1ce43268247102a0f7444588cd188e03742f085ed13f9037657f888b111222ec466896707be41d4504840f01b92bfe26a84b3225200448cf48159a82049c15284d91b4e2bfa1eec3dd0bda1ce412388bb25b60f7c4bd43dd8e721ebc12383dd10aa22244aa896719ca47c492383f309f6141c31488152c36282240ac7af09aa12cc8b0881521752bfe2f78015234521b62f7884585464aaa417c9f9056a262a326c247049e20bc39c888b10aa2224466895512ce311c5af80350c5219343948aff13a51ca63d585ed0966300a326c9e91ec22822248c9ed056a25fa23bc233108902265b3808913921c4c387851d049e15dc2be8d5f08ee39cc24889d913ce276c4ef958f1cea1dbc34389e10bc24972248c70f1abe11dc2bb8be5049e3f8c2bf87130a3a193467c886d0bd23244248872917462842648c70f14823a8451c4729849e48cc248464d8c9a285c6208a148c9b093c7f1864d0bd21ca45208a392616262467d876f12d239d46968bd309fa56b47a483c700c239a2394c24f092213fc3944be5849e32442f68be49923307428e824f10da17845f2c7151fc521b6510941f20ea0ba46df861c8e2b1eb4151823d1bda14f407e8dc08c9b2884a0f871512fd11de23b89be896b1964a70909e88ef357c12784771fc61c3c2be85770e2612d43a1864d19f221b42f48bb1166628d2436ca231f122872326c24f1fc62f949678fab0bd23de44f88a0f025e193225ac24f1fc61c3c2bb851d096a33e40c8886d1422285c5d1ccfb13f521b62bb870f19a229048f48a06896b1c4c1278c9110da334466144779abe15f42bb87130e1e12d481e84771aa112d61278fe30bde12d467c8ba323563d045198f7f141d2e8e5108a23283e45d450544b5849e4b3c5d184b49abf15f428e85390a76357c3cb8bdd1cca398c739d52d261e3542732ce4913bd398e3cb857d006a0d243c186bb1aa228cc517913d141e1f6c38a8a011e76260a724ce370069357e29d85391abe1e2c2be803525f2272c6bbc6590d7651e43c14d5f8a3a26fc4e88577138a3346387824f09fe252c668895b1a5a2f4c73984cc8d3f1c2c6af870482ef1a7c46d408993922d9c0bb8089137d25664f089d913ce1a1c4f2958f21c2256469d9409188b179c8eb4089811235dc28e8c45261e273410e8d9713a53116622905314224ab450b4c45a6164502044c7970a7614e46bb851d011227844ec803506921e0c10286bb188a0a941d08101198a54b469489db09b639744eb4cc593be2764a4789e52b1e18b47c98748988b1e5c1a487830d76093c4bb8c4506363c3c0954c4593be523c4f2958f0c5a311462940899aee14e429d851d198a0a94724952d21fe34a426d85f9006a0a9469484db280618a4987952d0f2e093c1a4831b04621e0c044867d14fe065c68a813b07be28044fe81ad11e62baa724c2470f2e39245088a15006a0ba439c834910aa1e0c4aa86bb1b8e283a724c2a50f2e414c96f8d290f06136c33e95011a2938de1a4928a998b1e5c29d8539049e33147878e37006a0c6ea96879706921e0c10283a1073e0a8c18d815d1c6935de6bb89be9b4f0a9426d90ba9aef3074662c9c520a627425eec5390a762e3601a834911b71e4c358878282ef26fc5b3817711b614741278bdd105e3f8c6628cf9198a01b457f8a17147628245c68e5d14464a5c5d84cf989b6003c2f98e490a7a03ec0788da695ff2bfc6f04cc5849e2f9467c86871aed2f765b3817711b6147429c853b198a270473189d10f163cec4e689c307be345433e867f0f06272c32c947906a10fe66238bd311ca) (ReplayFast.packedGroup 6 0x452c0c9864d12b2452c4e881930132193428e8ca30e721c543ba89cd19f6270a3bad43b14751c564e98325188119368a589d124a2064c58085ed138a138627f8d0e8327452c14c80990a3a14e429d87970c9a064c732803513c218041a48cc50f06040482641938532440c27087150bce064c4e84715938a27444e689c709fe1ce431e911d0e92136c351c95b12be3e6c4ba464d97ba026218dc0990a3a26a40bb89b7063626f439e8774863702644d48177136e26bc28e85390a761e5c96f80350f061aec4da91590e7e50743268f0f063604ac92684db1a5119364dd885509fe2554676417797ba3f8c2f78714815b02b44e440df88c63f9a056c9bf015a15f42bb87130e1e026428e80dd01be05dc351864d138e4a5c7898a35202245ec4b4464d813238442bb870f0a3a19340c8885313d627e44fb91e92466179c90348538afa1c4c0c88853142e283c50a8f610bf6259a351c099137a1a8c7f1910d136a4a5c5d88cf91ef105de04c851d0a7214ec0bb88f90f164c4493f8d5091f3026428e89c1138a214e4e887418afe15dc38782e309fe1d344ad895f1a5a2f4c47391010986311c2678549006e424c73541778afa26bc4d5910d136a00d40f4817713761e2c6bb41778e1e0b8c27f874d12b6257c6968bd311ce130c26784cd173e00dc81d40df8132147406f817710be15dc32689c50bc22ce44e8464d9442288c4f6907b141505de351903d2219037e04c85390a7615f497c803502ee272a056c9c9137e271447c80dd0132193442980df015a064428e8741252e3c4ca4989cd13a6561c8f4896f0fb2270c4e0832528ed1d0647c80dd0132193442980df015a06447088c27138e27344e0898f1242384c31495310e8124864e98df3139523e606e809910a6037c05688f9053a4a5c65e48f981ba0264326885301be02b44e68ca119f23be44e940df8a3a037a429c64d01321474056878b10a62712468c29d1b61214e4d3931124fe214c4e089cd1396271c4c7862b0cfe1cfc68a8cb107c6249449588f710ae239c63785910496456c8974853853a1cb42f98d3f14d502b604c864d0a3a02b2415cb3116a632dc55746ff89fe1ce441e895b12be34b45e9885711ce440426191530496456c2a587c1021a200402a40ad93a202b40c9c9c5139a505c3ed89c2815b064c4d39417138a1ce44e6882b053e3e1c4e389c10c7a1bfc1718c3712b6257c4b080ad078a239c3ec8fa6905720ac4e041938e72064c5b984db13822714a0b882b92ea20f40868f928327064c4d7464d81321474326882b10be037e4de873d01be23a2415c51d13a227044e9941725691a8e4de89af137613fc912464d8c9a217c4d3464d813214ec29c864d0d4620ac87888d0905702643c98b450bda1cb413e89d10a7214ec3c9882b11b600d2415c32f159e0d44101882b0c521c12351c79310a627444e284ff11f21a8c3c18351040608247d08629223923e64e593311385214e3c98b450bda1cb413e88530d461e0c197835104061c1431489d1105720ac436c73923aa4fd2415c9610fb220aa429c9d10b0a1bd44b080350fb2236c197882b9f3e2712326c9af13761ce40c9c4ff0325038e8ca8c6f085103764e7808996ce022406e80e3137d0f7628787a10cb21d6a071c5310a5e14cc28e80e3139239cc389870f0aee15f44e983dd0c9a20ac4e882e9098e17a44e689cb0d0e1dbc4b38b530e9618a486a92308c9b205432685e12356272a326c013144227f44bf82e9188e231c5c28fd710da26621eec7af09aa0f742638491854617cc399440f824e13648d140e38e2614c4297851d049e038c28787a1192a1d6c16d81e51ace0c8c0648491081e28b44f78de1098e25a442e82b5130213646d9939c881f1c4c38785770afa1574207882b0cb21932415c5770e1e287467d89fc892340f48ff8d50881f15743d0840f092219644e54491a5fe27b47078969098e21746d984908abb288c32c8a3481c71c4c38785310a5e14cc28e80e3006a28b44f78a2b03d253ac95a92b70ee6141c284896716a621a47d68c930ab31fb44248f8481c7147429f85310e1e14bc2bb857d0ab215740718de1098e20ac4b485e917a652ac6f0896716a6093c5af86290b42535c918864d945e33ec50040e38e1e28ec4fc8a411412311c07188c716a647ca2aec55d105617848d595650c9a2802415d56b13fa19363b98b03188d15765118a350bc246aa2acc5770a3a14c4389852f0a6613542ac89d31bc2131c4b489670be621745a988690c9a1574415885313ee0b7415a8989054e4bd2429c24f16be18a46ac482b8afe15dc389870f049e2884ab589ed143a250417491f11f5a141c415464d90ba17cc26a87331b6609f432689d105d220be74c89748c9b288417484908ab315f42bb855925f21934314865114664adc4f8464d8e5200d22acc035144628d4328872881bb2d9c04485310a5e14cc28e80dd13ba28b4123873d157e21544b388f30ab21ebc4178a2b0a1e54b49879403183a425c50c8a25144e2d0480984550c9a27fa417c7af13ba28b439e824710aa216444587d705d220bc40a83dd130227fc0288c5f1fae09941e1899b04fa363c50c482f93ba0ba4516873d048e21544aa8abf12ce289c9238d970c3a47c47fd8773088e1a3474245599ec227ba06ecb67011214c429785330a3a)) (q (ReplayFast.packedGroup 6 0x243c49289cd13921e2c1fc880b115229e424984990a8e150427d85010ebe0b6c5ae867f0db2345411083e3003a1fb445788490852183c10d81a696bb267413f8f2091532e7c95288a905de0bc47864a799a6e1b5c33f899c91533324110821b04462f944ce480b8f162d7427d84fd0a021d7c16d880b140222a433f88c584361b621fcc78b16ce0fe2454c50109fa280433f86d90dae0884249854114f1202e0b883f10be636cc396827d1992088410d897500a204346ff8a830fbe3e54006854f139601e4454880b00c623125aecd45173e2d746d98b8d14012d765cf8bdd117e2a8c1d392a917d204345ae855097d3260c5f2c67f11521b5a5eecc5313062e3633f86d90dae088410d88a896cf1474957867d14dd022e6a8878b11ee34b4406885d16ce022c5128cfd2026266c4ff8f431b662602045cfc90f16163c1e18591171a13ec25f875f05b6270c5ee808b04924a941324bdd8be61cb413e8ba384ca09245394b8d9ed629ca5b3cd2d1f92217447b8a27198e267c5c684fb0ebe0b6c663899f0b1e022c1e1933716ce280a5c6cc5326722d9e6d9898496bb04345cf854b1c82147417891c30f09119e74a875a8137153438b80ad013626cc4d789ab136226ec4db83c1137a2ccc4db84ff136a548c8ab93231e9d026e2a68717015a0ac404d8467167328ac9b08a40924341f447ccbdf1a75026e2a68717015a0ac447c8a15145627dc5108a390aee026c5998a330592248433f890f124a3bac54bc6d90dae088410d84931152148c5db8a799a2a1fb400e83e3109222bc21481a70c1d22a6249867f0aee296c72088431152014c5db8fc914f2093445c860f15e2407c53e4951806a0d3c5354921920621744068d2d11ee0fc45108a2b147215dc50a8a33152e33f466783b313463d0c1ea85f3131224dc76b48f98a9a1c5c05688f913da282ca0f8a1d05e62ccc4a88a1b227e1cdc698895b1242321a599c9591281248650e8a1b0e6e38bc4ae895f124e24444738b9f1241250655d8a6b111a00d2490cbd314322484015851f128123e62a68717015a27244e6863d11f2256c9fb89c50e6e13fc3a8913f05b627c44ac8abb1b3523e647c89c495cf136c557c5f327f123e627f8d2d11ee3f247b588f894d7029c6fb495988621ae456e4941899a3e3c81d47c58aee34541f288e5124a25a48ae8837228a1fc47f88c5a88cf50cc3dc89410e6a13fc2338a1913da508497f8cd720f9119e27f87350f8a446c4f78a270fa241f431e84671302256c4ff8db31fbd1f161e087c4928350cc51689f9144628ec27f82f30c7a1d444ad88f71a5a33a482c8b6e9243287450d89511aca2b9c70d48f98c7a022a429d2a120dd153638b80ad0a9a19ae3cf866b22e51f1627f87350f8a4b645cc8f5d01ca445447247c58e6a214c5ea92d9173234ec0fe8bca8a9b269c4e887c513a61cd42a689ed14165084a0f87d1187625fc4ad895f1a5a2f4c473910120ea13342a483b30bda136c556454d8e6a1b3447c8a0d13de48f461d895b12aa34b45918b6b22023dac5cc83c3066e153247cc9c51382214e29084ff0e6a30ec4ad895512be34b45e98b2311ce3dac41b85491cda152a3edc5ed1b45098e08382628f8b1c5c056877598d21e4c97393330ee9153629084ff20fa256c4af8d2d11ce396c88087c50a991dd63c98c69195a1e122b3c4d50bce1cca2acc0990a6215644e4914b0acd15664e480990a5e15648a585330a3a4be44e889c7006a270c11a8c470786231c9308e9d11ea0084258867d2ade17d66ee8f8a89a7134c4df45598bda1f6a269c9a709a617d42ac89c88beb1e8493f455990a615f42fa80990eea14c42be87150a5e23e44e881910a3a37844b389c110d22d4c3898fad107a475417191f30bf6141c15f86c903d2156247cc9f1250628ca2fac0990a6214bc3d585e11ed21f6c7b985f51465214e42980990a3a1dd4298852f11f237844b48bd3188e259c5a98715139a22244e089d11386092c41e91d523e63ff42f385070c521fa42d092310f8e0ecc2138ed491f337844b38b5313822744a9d91d490a70264298852f0f5617847b487db1ee617d44e847db8f56135425987332302467a3bac0990a62274a394c4d51229134e4e489a7013214c428e84d310be143c3d0875b0ebe45c43148d752072524c22c845513a655640c8877912d22f4c4e68c47032227044e389c31a223d7c26a83d5131e4b8c6f344d3813214c426987158e721cf452044d3813214c426985668c9b56644f64567939a37144e944d3813214c429785330a3a06444e9877312d2270401a89d117a64adc62386290e52270a18dc4ff16622d4c8d29100832719640a98f1306d2169a0bbc62b0cfe2a8c48883a71e9a038a06ec78d2786304c2698c8e815b273c4e480ad01ba064c73989d101ba02b40c981770c9a0c6c2be870f1946271404c8e110a3a1c543ba89cd0d0e33ec59992330ace0da431489328e2b0a642f38cbc8c9b0374056819302ee15dc92889c6863715f42bb8e73013214e429d87970c9a4b7c18d8a328c9b026429c853b0532440c5c687970a3a271c2f389c509fe2734724941282ef064c739870f013214744d989a9135e44340bb89bb0afa26dc27f89b50fb626b42f391d70c9a26f47ab8d3a8c9b14e429d87971c910c6e94580348327272404c851d0636) (ReplayFast.packedGroup 6 0x29e44dd86cd196213fca91862911350f1e38b80ad0116002c41c818112b623941e383df13a20bcc27f874d173e1c3c3888bc3218224044838b31119a44047b58b6709a11516154872c878f022c00581f30302256c49288810e2e02b41e382f309fe1d3438787112182263c2a288f913862d144e6454589fe0bcc2a691ed04fe088c8388f390dba0dcc025854518b6345436ac3e30f810f1e41c89d08017269c0c08969078e0604005896913a634ec4e8400b83e60604045800b171905ee31488e5110213ec2a3876105b61b52005c74312d22494472800b17ca24944728881176e25d4140810d02f61f442a78f1900c613ec24991550db231c41b9400b8b0a01b44c789d304fe32c411185210c0a45143b7883722ba1b745db8711092600b43f889170c9e3ad442d800a83e7269c045818112d2256c4928717015a07cc3e483c71072203445c8af10f95203641c83df1f921f2c48388a3119a27446598c472216147c29183a511f11f2e5e1871312ea43044e847c98e2e02b41e38839170e1e4c3e588b915e21f223e5cfc907be1f2448388a3119a32cc623851f0a4627341d2c49b07491f265e1870f241e27421e3c9d30a4249c474e41f38e2e02b4045818111ca24944ad896903e622f44e143a5a2aa1b720f9c1710f9225d40288281021a07cc45c88c315e2204409e910f00f201846db800c83e725d4086828100a205c42c281f31196233c4828811027a0e920f9c92102e216144ba8051050204346298c5f09fa0ecc3e58d6b078e241c4078079001a07cc3ef91531db615040e59046878f161409e83c71126274c29091dd106e1fea3e5d03d156229043028a328f9320e43e488c310c6274417984ff18761c4478247c9907225d488589d0830327040c089a6874b314c62f807909fa07ca0c0c9c50f962dd45e9808b18062fa42c2880d1a5a3f24481813d1076263c3e4827f044613f41d2800b14f6131209ec3e324c5002e3ee8c5b001604f40c043a5920621742c283a5078e2f7444982491d6a00723e4c903131e088c13f8bd31a5a20ec2c284c11ed60e9449587c10f9204143ee88090016019c0bf91371d8520365e98d2d12062034028810d18a6443c62f84fd00c20e947358c47182a14844d24c0396ea2f4c5f4808b16ea300c57389c2980705c44818bd3101a34b42c2897500a20a040868c5318be01e427e83a503e62fa66238be58a42274a0f9c00d03e60f1a5bacb75134d24ae3e0888f1cd60a3c24c8cef12552dd638b80ad011620e44e887cb0116271469684ff1ed6440488589030a9a0e945ee83f116e92f762c28e6a96eb2f4cadf89c30a4633d45b3c3b51cfd23e63ba89848f97022c3e588f9135e26dc4de85e1207a26ec27f8d3b0e6a475a47cc9c50f96022c47c8b8d13a123e6696874305e613fc88083b316ce2ac498b8a3b11f21d32558c5e115612d9e179874326321d344aa8b231a76274a3e5c717015a29e438b80ad011620e448187cb16ea2d9c4e24b75947217845a291ab16e92d9e6969101076627342f0879325ce16942d081350ce62aec54bc0a505b11f2e38b80ad011620e43e58a97142225f450a85e105020bcc74c4a97907227444818d2d09fe442c8808f6b130a25c41d985e118d21e4c55892e7130600d42be917701aa551a3e5cbd301161f2c54b89af136e26f481e85211376311c27f8d3b135a25b445e88e7196a25ca54bc7cb01162a5c4e28b67171b40f44e64b6793a217a44818d2d09fe44041d988bd16ce2ac498b925514752d9e98c8c3b12aa2c8c69d8a09178a28d254bc7cb0116273481e89c51a5a2744490c4ff221624844c547cb81161c5c05688390f9629e63ba89b691db00d4458c53b069e1e123e5c5e9120622c403688bd170e1e4c51c95f7286e280c17985b10e1e1c4c3e548b193a222a64e28d2d09fe31b244dc88d1be2254241cc78b0f8b3d4423093568a9b190c24c85030dae360489f408b934e022c4e34365a2aa1f641b8408b81162702084c5010212152a04dc969124a239404d854e8117022c4e4417d820a153a04dc77706ca1b72045c9c50a9a022c04d8717015a22a40be85210d0e2edc72e88390f8905f644d83f102f920e64c7827f04462a5a0bec7430562269413f8223152e2204472892514f218040be851f0a4620e43458a5b11da22c431f86410d9e3b6c7748a829163088c13f8577198e34dc47988fb0a82151442a87d706e6095c2614839844609fc36e854506e60dc416d832f1b3505f613f8223152e23940a08bb710721a2c344817d198e3b8c95486cf150650042a7417d91e623f45e7883f099a16bc0be4839976e09fc1118a97124a05042bb880b1dd61b7468a864109260f8c5418c5b0fbe22c45b38839118e240479a8181099e296c031800a96cf31244444a97828223dc696883b10ba3b8c8968f6d0302014490a48a98a9a022c4548b67152e226e2bb8a091cba2d7428f8523113a226c47a8b3115e23db463f91fb17392d9e44f89c316bb0f7c68148a98a9a022c45489d3152f14843438a9682f7443c0bd84ce94f3087453c8521152f2edc3e24a79924a0874775890f0aee28d43158a9691530fc4573817107f225d22a6c54d1399202e7ec8cc68117271c4d3809b0e2e02b43c58467015e18a42a689c1011627121fccd2d101a21747a1408b9aa20ac4045888111ca))) (q (q (ReplayFast.packedGroup 6 0x2c8c551895b0f062dbc98b87490c8e411c4ad84ff0e9a1d2469193428f07288c97f8d3a8bef002c095914b13a104ae01d800b0e2e02b440685f70f2e0d1c3c282bb0f0614e436282050f9627143cb83470f0a14744e4812b138e274427f89cb22fa2e84993412b8f2e0d1c3c1867d1aa234a41cd83a1060e04ac74e84db13851f2e1a387970eb31d6493945f7807620346a88837059250cc3fb931902921f2c27f874912b6255447b8b230bee26f451182590b2120de4e2800b0e2e02b43d192732806304c0ef880d13a61e8c93984fb106e1d6419788c312d234b48be48378f4649cc27d830907360e8c19781010a422e54461480d8e2e02b4599803b00164c3c3fb89d32b3a27223fbcb390077002c38b80ad0076054c70247cb89fe130c45c8d2d1646256c3a494c30bef148462744f58e6a13fc2908773152a130a01dc717015a00ec3ba800b007654b438b80ad0932271498c85e1101a274a24cc5f70ca241fc01a83452c1500ee4e489c5001654b401d84f50f2e1c5c05683470f0a14743c1867d13a216144e587370afa13fc4d389cd2a7646c4698814902ea3454124849907c639aa27ac00b2a5a00ec4e2931913a61614aac85210ede25a44b38d2d16a6274427f94e32a46130c12b8e7480771c5c0568b331392274c4e284f50076002c1ad8717015a1f2c197960b0aba37da3e5c52109fe4a7c8f4896912ce25b48eb8d2d17a62d4c47385e709863d2490e89ad1406014c02886451cbd1576052904289eb00ec39a89d282ef0a947c3404f8cb653ca01dc00b2a5a2742005c1770e2e02b43ba87f709ea002c0bb885f0d9a157438b80ad056227244e893191aa227143e5829f138e13fc41b81490e92256c4aa88f71a5a2c8c8808e5b09860ef401d88cb134a262c0279134919718144e548378c66272a3fbc00b02ee1fdc3c98d5c8fef2724005817710be157414e84f50d9a1c5c05682b1138a1f2e98c8d510f961fdc4e884ff0e92256c47b8d2d0986010c6738276905710a41268afa8fef1f2c3fb8a0f0c6628523fbc7cb2632093c3fb8e210c66191c32484ff0a4227c44158a9f25b2231c471883712251fde98c89f71482509451994a90ede3a5c31b863512d225b45e988e71e92456c01f87f70fd11f2e98c8a0b144628846c487ca82ef27342ae84f50e2e02b400588cf11d60b244e489c7138a274446589cb0cfe33b439b8d3102ea25744af83bd092605dc4738b9f138107ae4f881eb1e4103ae51c8a2f0e6e03aa41cca0b144220e450d48eb861e1e2c3ae875f1aea4c04af948cf8aba13d447588ce920f360465848eb8e2e02b4005830f11f223ac4e948f98a2a304c0a795f291d713d40058717015a0c3c4e2855d138e35445d986291aea57cc09d8135232e0cbc64688c2919f0b24a19931913a213fc3a489551646274c2908b10919713fc4e848c38a4255643bb455d8e2e02b4005855d114706ec44093db0d4a00d405382d725a2463244dd54b0edd220635381b927b515762ae8717166602b22aec4f50e2e02b400581bb0aba1ee444093250272226c0b7820d041e2a3a44dc62928720a7416d82771ac6010c6d98be72866226c27f8c870e6a304244dc9371441220638b80ad001613d42ae9433037604ec0a7924327b218a4837844f15ba19f470884f9014e433c6cd82db13a2220427f87509103256c4aa88f7164634ec5168aeb144515760dd830f232e0b5c0528a652be6551492144f58e2e02b42ae877509e9218e3328d7e89eb1c5c056800b0aba2ccc27a815310b6179c1b485a70c5220ecaf989c51102218c515483b804220ea440c4ff05b62cb43a848639472281c66e8a3290b7168c2d28459080220ee00f867690731cdc64347c982a655722aec717015a002c3e4855d0bc220440a98ae50042547418680a527b20b4c0da8357006210cca394811803e056c572480d93a2272c4e484ff23ae18123e8c2230b7d1f2e69d84ff1056259a3e4c00b0aba17847b9455d80161c5c05684f50ab91d4e2f4902e8da346348c7827502b6015c012455d93a227244e289d3139a13fc39a852119f62c4462289c28a8f054c0dd93250cba196c9ec44f5a4fe0c3c41c85470aba1d4c28a84f52be515765d98b5b0cda19bc05293d916c206d42a6c35701fa00c46a945478cb213d40f9c5a700ea168a0c0c4ef05a9002e00589c8811713ec1b5837105b6151c5ed87608017271438b80ad0116002c0c081f30eea2ccc4f9867f13e107ce33e89f90d223c9454389f083031c5c056808b0016060433e81f313a215342ae85390a7600d463489cc8abb2b344e6454d934e13fc2a68d2d22163dac2a68bd30d121a2c2ae84cf09a2148c81d455d85e635240828b9f01ca238c4758b530fb21b4489f454d8d121a2c472895b173e44fc36786450c862a142a841f3801607cc4e9869b0d3a269c29084ff20fa1f444ad895f1a5a2f4c4738f6b1e922e7c6a441f38e2e02b4045800b13a2060633e903d1072060451d95590cb248fa0c0c8390cfa161433f8687043a157491f400b81161c5c056818112b625a400589eb03e627dc27f8d3b13f22ccc4f887752a650f1e2188adc83e727ac81e883913e627e492c852113e21dbc38781f31d3a27a20f9c6591072179c84f85a1079250c49ab953e8017271438b80ad0116002c41c81f30302256c49283c7131a) (ReplayFast.packedGroup 6 0x462c0ad938b04ea009406383a28a8f002c0ba87af009e4d7c0038e0b002a139c278804f26be14bc918805b09e6410c09280d289cf1ebc152922e82eb002c0ba850f0b36002c0ba850f1d66001c28884e70a8e2a360d990430c4905d6003851d151a4fc40ba89c7180625a43c14c0391ee272c4e69013138517e626c90690bf21caa546c17500162426465859a91831c4439d88c11369232e3d080ae82eb002c1df80070a6614740ba883fa6324fc4627896917a656fa1dfc7a126a905d627984f115ba433c6fb40078016001c233859a81e72f9454685a0800f002c1df8eb30a22143427d80f30f5e382c00a8467186e304481f89d12632001c4e99559139a270ca9d849702e90efe00580f30f5e382c00a8c3708ce20fc197903f19be274400389d31196289c4ff8a250a0e0efc69848cb938653244e5483f801603cc3d78e0b186e119c0058015207e01a46c98c03014a503c41f8007086a473241fc29922c9001e4e889d3139227344e189cb2a76269c4ba898f07be38348a78dbd000e232c48089090a562d4c41f8db91e16125261bc00b08ce30dc2cd4c41930226141e0897e986f002c0798c370aba10c402794cd08e115768c8855d09f130de02785111d66410c0d995452a9e305627794288a8f13ec2a34c1182b610022a3c9d1139227344e5854719d903ce005846701e6166a326ca2d14124abc51143698c9a27ba079c0f300160da47598c1106ae05449ff4c1180160da4360c2ad1d65151e4ad89031c1a270a1b4c00b08ce151c98c80f306d20cbc1ab93ff02a6274c4e8953b2ab21dc44b4896712062d4c9be94ff1c121202252c3df1ae10da61f685470d8203cc00584671806029427b836905a206bc0da8025006a1294aaa436985b60da41968d7d0256008c7ee43698ea6054c57183690b4e18a4af089c1139227444e69065131d300e27c902d05b2535c0da8135006a169c21686768a8f002c2a385111d66410ca9b45478a8e029427b90432321151e005804f01e6119c27c8431096e37dc19793d7219e0d5c0dc9479123604e4821814d019215b426c854697d343e41b64be58b4a078c2d040f38016119c079859a97bb029c5f2961296ff03bc0189473200e15b22cdc9d326c22722079c00b08ce029c0798b7f0b364c645ee832f01de274c4e095590ee225a44b3890316a653fc5f4947328162f6c224906097bb029c03480ff0ac2584ca0594d7089e52c22cdc00b08ce03cc018802f0d92029c5ee816f14d60cbc2a3c9c112a6274c0dd85470c420b5c09c862905b6166c4e8882f8e6a36e44ad895516461dc44178f5697bb17a49db4b7f8016119c07980a716fe4c644e9955917ba0cbc07789c10ee225a44b3890316a653fc5f48be528e52fa627d85111d6630ec3a6805909020b6c0ad827897bb029c03480ff02320b648168eb3004a04d4b09844f1bad2f6e05396132816535c17f4b7f806200bc364804f17b6046482187e3004903ce018800b09b204745ed8bdd002a03cc78f80f9053e023c5bf805c81e7002c26c811d014e03fc8168eb301e62f962b6844928152f761538e0097b700c401786c9009e12dc2b685111d66410c3f144678f42143c64a846724e60c4c9ab8455089a15c42b5961309b204a2483c9d1138227344c79417120e1d425e8ca3b0c7a288a5e6c9b3137a26ec96689b0972b01441344b8d88b619da5c3cb6f14452dd622d85a08eb31e8c3ac4a6d94da28aa5b3d5f316af029448d4aeb89fe2baa48dc91b05ad2d163868703040a08fa59cc51517010fe61fc896896671d346dc913d0c66507a575d467264e2bac4f64b2d89fe27044ba89a7279a41f257dcbcd18f92bae69c907d28ce18cc4d84a9f92f6260c998897e80f3014403c4a95a6321dc4889946729512a3e4e88c3b134d2a1e111898e950b04344b84a7b93b227ac4be89af05ba0ad253ccde3145524de71189be925715dc57585930c520ecc95d4921941628444fd9013141d244e4f58a11142a283c71789ae91d7282c50e8a1b13fa266465588cf92c64372465d4ef1915230eaac88b9938e20de4d389cb138227349d6898e901b1d8422e93568fef27cc6f489ec8fa34dcc4db47cb938e272c31589cc8f07272412a89ca8bef272c4e089cd0fa2263a27ac51518262d6c48644e183c205721dcc1e302b904ae0f2832c815f02bc233403b8772314a005c00b0e2e02b42708e05060600ec1a38dcc8077138400582990e2e02b41818275008604ac60e87ad007628345168a2b247a446c26184f516620cbc4719051073900ee4e284e100160a6438b80ad060609d4021812b1c0a00ec60e88a3026a0b5c168940f065e369c2fb84ff098622e45918783245a13d450447839b1234ec51145f7944248b450344e182561c5c056877513922714095803b001630744e889c717ca06343d686cd09c217b44d389d30e5a09f439a8bd50aee13fc768917d131e4b6402888b9117e2cc46968b9917a22bc442a8aa30faa238c69195671eba0f8c743418d8f5a17bc5ab412b80161c5c056812b1c0a0c0c14c85f70f2e0d1c881918b073606349c545f78256002c14c8717015a0c0c13a80430076452c2fb8647a86628645138a2d145648f431e84c3174248722fbc03b001604ac8a5943305321c5c056830304ea010c702813b049e0d6c15885f709fe130c45c88bf1a5a)) (q (ReplayFast.packedGroup 6 0x1dcc4b4896711ee2d4c37584a51ea51bae4e986291b722eac375908d13851f8e16d87018e6a1dcc5ef8db885ab075428e818b000e002c6b681571c8a4c644e889d313865504117896883ab074c0c58007001635b40ab87ab03aa0cbc4e889d305aa129624684a485ab274c1978f530c5215844e1822f0fc627020eac1d503a6062c003800b1ada055c0d587011c8a4c644e889d3138608bc4ad81b5042636ac16d8e3b0e9508be47b8903211a51120d5c02f0f562ac475981ab045e1c2410990cd1b5507560e9818b000e002c6b6815713a6075424682d5065e12964e089a7254a12923f1c96912b61cd452f90490ee11bae01780330cae057490842d5801607542588d6d0f5606d456280a5004a08bc3828213025636aa0eac02f0f561c2c101822f1d662ac20e9c00700161eac9f181d503a60b5437587e306ae2ac42868511231a373420047e38062311216ac00b000e062c0e993e303aa0b5425884ab0de600d48c680a70aa60b5c288962685ab1eac16a835708ee2ac4384850d0a223acc277c1e308010b563d582d501de418428685111d66053c20042d5814e11dc169902d05b21c241868eb31592584a0e9c00b000e4f8c0ea82d503a61bac3708357006203bc36590612a6e3aca0e9c2d50016001c0ab818b27c607541ab80a701de1f8c83084ef1d6607740e982d68fc7062c0ab8007001635b49f181d513a2274c16a835701de03e4197801509621bcc2a984fb0a223acc2af87e31386271c02e83c3011e513c2fe895b12d22a522a9c0a7247e502a277c00b0f5641842b9870909f6136431489c3138e30c42fe42d58016001c6b6815703164f8c0ea87ab05aa1bac1198ab109f6274401a86a51386271c1e18c2f21190b5600580071ada055c0c589d305aa11dc27742d58316029c2a9823f03ba074c16a44ef8016520400593e30f561c243148561138641040958c3705aa13bc558cab109b215aa277c4ef006a516c1ea89c913961a446a689c6986f2b2401a856587da516a2b0d2391bb9154e0c5800700164f8c0ea87ab014e29ac2a982a900d203fc39785650ac24fb4384844f2815154e00584d9023a1b0487e41d58316055c003800b1ada1eac2a981d506ae00c40538c37188b228c3654c37a73212c48c682d7259607647598a630cf1075600580070f56154c7b4818b02ae35b423b8c37046600d42558deb0d4a2ac48208eb300b2075261bcdc30e0a4634ae686792082078caf945538316001c00587ab0aa61512608ca21140e26ec4d18b37131130064f789e9255e27b22aaca2b14424abc5034553800e154c00545478e6a487a23bc23f03a607741684233806229ac365418b800e002c3d585ef16c6004c0c5852f0a6600d41198477053a1ccc0cf8555041e1c2a23bc007001635b43d585ef16c6062c2978533006a08cc00981570a8e08cc2f78d6d0f561cac2aa84c90e15062e00580070f5617bc5b18013031608cc23b829d02ce067a23bc007031608cc017800b0f5617bc5b1801302ae35b423b8547865e433c9eb870b033e12342a34477800e062c0058d6d158a029423b812b16cf06d416844778466002c3d585ef16c6004c23b45bf9c42193223bc477099300bc019820b14fe0b64168819b014a35f20c5c00b000e1eac6ae800b000e1eac2f78b631ada062c1ab803509562ac42888eb3047237ac0ec812b05a1062e00385ef00161eac01880a7099203bc0c586cb0b7e20fc2b887030e16077c759483f8962157ca0545bf8bde2bda0c5c00b000e132419787ab0bde055c6b6818b1bba48e4246872d0a8f09f44e984a593a227044e489c3138e269c79883df07864a520c5c00b000e132400580070f5617bc0ab8d6d0e5a12940c581852ab91296005832f0f561c1433e89d30f5627444e489c3138e1cd4252929a8993029c01887ab0bde2d8c53580690d9603fc39585610aca4fb4a05844f0e05055e00580070f561784264852f0a66055c2a38035107e16fc867820304122e94382866727b116fe2df80a5281e19cc0ea8025096230045d245bf85a60b648c681ff1749151e00585bf000d055e003800b099214cc29787ab0bc22d8c00980350466055c9eb814d0335055e003800b09921eac2f08b63002614cc297803504662e940ab80a50f5600d4119872b0aaa42fc38544c9800e178400587ab0992151c01984ab06ae2d9c2df8ab10a1a14447598c110a892d9e25585e10f562d8c55885111d6619cc11c8dea956315c47a3812901920b4a2a3c00b000e13242a385bf156200d45b38bdb8a1a14446088eb296cf1eac5ed815316cd2f6e8c6830d096244ea558c5bf107f17843d585448b7f17842a9c7ab09b21caa2a3c00b0a8e17843d58b63002600d41198ba502ae14440528d5282af08cc2f08673004a11dc0ab8a7f0335151e3d58ab129ae308c1e584b10ad6136472844c98bc2002c3d58031005e1cac2648bdb0d9614442af86730e0513265588a6b29ae308ca39400780161c5c003808909a6269c2ac800b0e2e022426989a705320264299854724d905d631685be818f2f4ca5040078016001c297853302ea1ebc0638553045b14347598035045a1322063c00b02ea1ebc939859b001605d43d79273000e1474063883e8a8f3504152812709b2468c2f48014881f0a9420740c7801605d43d7804f26be151c70282991b32) (ReplayFast.packedGroup 6 0xa642b38558818f002c00380c7077e369c2f68aff0a5e0b548c943bf8016031c3d7800709aa0efc1a28343006a14bc254951b0e5d0efe06387590b36002c06387af000e135478a42d589aa1ebc78a41b98bda2fc2063c00b000e135406385ed15ed031e00580c70372166c3d0850f061e1d7a0dcc007018e0fb41df800b119606e42a9855d05aa19ea2aec50d085e584c8678adc8373013c2a9865d1d664f640dc861b2c260d5a2a9d545037658da1f6c0c707da0754187859a87db031c00383ed077d139e2be860c877f179c00583bf094b054c42d43ed809e5732117ca41144228e44fb89a31be628ca063c0070016031c19784e7045e15742a983ed094a274a1f6c7a10a1e1d7c1f6831102ba4ffa2a9c00b09ce2422117c4e7000e08bc00544e7818e0cbc005800709aa179c1df84e713a2274c39a85530bfa0ebc27d89670c9a2d4c1ab80332a761d2c16d93ff07de246c0a880a5004a12b41e4841a8aa70cbc39a855328f218a482180a50ac2246a2a9c735009e0cbc1ab80310a66029c36485530c5219747598a630ac30b6c3948db904fa25544b08b230fb21dc47ab8f2521962a1c4e644e780160efc00380c7065e13544e885612632274c2fe84fb0c9a139c1ab464d8a6603bc5ee45fd875e259c5a994671a72548c61d95508ac3139c2b045bf8e02274a2cfc14d2c091586027800b018e0cbc1df80070aba27442f38357006214cc05386c90aa618a432e8eb314c60b6c394827d105e274a2a9d5451d66154a2aec4d5001e0a9c78f835700661572252c2c92ab2129439a877112ce25ac5a989271b722eac2b082f31fde26da2b0d59913dd12965158a21147227dc4dd880b1345031e003800b018e08bc06384a50b35157626a85f3001e2d8c153919f0ad2468a252c0c70016001c3d080af1b66230c4e9422f845e166a1f6d3e308cd08be26a87a10a1e1d7c1899357095a379a063c00b000e179c1df80c7094a002c1df80070bce0fb40b7822e87db0fb400544a5894a139e017803302ce053490844e5a60a3912252c00700160efc2f383ed1ab2053441d812b0b4a36ac1e48189004904ae41d812a87db29ac01a852f07d9031e0da82d105b2031c052812b0b450efe28783be87db10c42ae8511151a3aca117c3ed094a13941e4859f045d13966e685a4894b37342d143ed87da16942d0883b1af90fb61e480c70b4608be0c48676818f04d454b8d7c80b745340d0400780161c5c003805b0112134c4d392510ab1016e0058007018e016c7028303053209d41178395a81e08ce09a82d6845f350427385ef0029016e0638007001635b43d5805b068a0d0c119818b002a2744252803527c612ac11786a50ac20fb4104422f93a608bc1ca89ca8467002c3d585e1006a12ac297820903a637ac33386731d6604943724209895614bc385823b070606ae759857080b7001c0058d6d018e06ac017881500b6062c60882090cfa1a9c117cd511386271c2fe908d11e62bc45e14209800e031c0d5805b0016062c01788151ada304411a87ab1c8a4c64104862913a608bc1cd827d0aca0e54119864d02be068c1094395a4421a442fe422f8c520b6c1174233938608cc4e385fd15f64232117c9d3045e40d2119ca25255e286a104c2351f1612c49af8b6680b708d400587ab0bc2016c5d2820b09c906ae003800b1ada031c3d581ab0cfa08240c5801513a2129411980350956120c3529319072a1b8437680752b464d7c1cd827d0aca0b440d185bf0c9b3544117890f1c7618321cac007001635b40d580c704121eac0c58015094a4f8c11980350d4a4c646a884ab13a219f40e98deb0c520e541cd827d0aca1934487943e8c9b1934117c22f1385159693b8a1a872b1eac40d838b0e59082600587ab0bc246ac36584ab0a5e074c5d28deb26be36ec33941d38f5608ec7598571072a1cb20d5c007001635b4063805b031600540d58209094a4f8c0348d93006a0fb48208c3703a613969af82d087db12ac3d5950500ea3acc2b883ed024a139401244a5a36a14cc2074209abfa11c20d5c00b00b635b43d58d4127c606ac0348d93006a12ac3858703047619e40e9c42d0ac906ae9f18a6b006a12ac2b0870283171eac2f7884516c6004a02dc00b0f5617846a0805b09624d7c0c58dcd02ad062e258935f0cce19cc37d8eb3024a02948a480d282af17842d1405b8e161c0c11d86650ce63acc9af8125014a016c06940c7800e002c6b687ab02ae074c017818b03561a9c10582111aa24c6416882db231a12c42868ab10a3a031a0d5c00b000e1eac0ab818b03a607a46b681ab065e080c10484a511024c6437584b10de646349ec81bf2aa604ec4e889d31aa2271c4e18aed11e623ec5518b230fae25743b994b716e214ac8f991ef14e11bae003800b1ada074c0c581570f5606ac44093191ea618a482086eb0a3a274c4e389c307864fa48f246eb89de246caf981e31d6615ac2b884d91e8d13be8c682cb219a113c27c44a59b861c149ec82d5803e13ba0d5c00b03aa0b6c8c684b1035614747228d512632031e16a80c71412288ca088a34818f271c4e183c32a82587c063896885ab28ac5208a0729523a720eac2d305a20294b13418b83a6001c0058d6d02ae062c33e86a710e1062e0e9818b000e002c6b681570f56075428e82d5065e08344e889d30e6a)))) (q (q (q (ReplayFast.packedGroup 6 0x4c6437d920288e34a842e781290cbe2e3409985a2880f0e3400380af0eb24a842039319171a11c435385dd0bb6480c1f586fb0aca0b4410586c68d4f1a9c00344718b9e168c2d0845726be3732203c38d000e02bc3ac840710a62c52203cb150cb611c21e8c7a316b10e36057800703120e3432f931907a219c420384f9014a1dd42ed83e9025217e456c81331b560ecc70282db0cf20b244e887471666256c47b93488eeb0624338931924060f3c2fc85dd0df636ac16881af004a1d5e22e847d08f2172a37dcfbb0e8e0b2416d830316661bce4aa8ec916460f0c352c9fb1406496450045f9825236ac9af845d08fa11e42e14407890610b423f935f1b56172a1e8c0070b9e04a40998dab1d4a16941e4935e871b02bc0c480070bf20e3433883d10bb6199c2cf85c10d8e081471a820b158a0b4427b830326be0c14203815d0546067a1e8c0af031217e41c6867109760fac2fe438d800e17e405781892632173c24384a50132199c2cf8177014a0f543638e3504160544168802505b60f244e685a10c520e3450b89bd1482262c0288c86871b0c444e88dc71152256a188ca0f243628ca0c4c7a324e502be1888033006202bc00381890bb60fa45ec847d071a2b646109320871b0c440038033006206242ed8bd908fa1ad433e812907d202bc6d58ad905b64c841e8845911722ecc1c64679942e28ec51a940d14810e36164890683130c440578007031213ec2ae838d0d4915766f2960110a5062618880af000e197c1e7855d0312480c7dd867105924c640ea82db231a2ccc216845d12ba255424689271646387c82386d70a420f320c4c0af000e0c4432f92030ce20f3c379938908fe117427c80a5004a06bc1688d7d031205a433c46f3a4060b240038ad90bed1b867958a008cf30b242fb455d800e0c4432f80af079e15749c4847f101a1b8431483d50cf217744e985f7938a14842fb4679825205a44e98679208e13345818e1e8cf319e44e5455d8aba1b8618781d48abb0c44003865f015e0f3c370867d090611f42ae880c8dc30c4401880070cbe01ac3708ad9002a02bc2e58dab26ae0c4c216812d00ba122c22a875b0ddb1c8c04783ed139a19e4375ca09137a26944c58b37144519e634086788dc3001c1888ad9015e197c09485c31b5619f418785670cf228ec4de8a35134a4eb451146798ace20dc33c46c98e1e230233cd42111d5197e35a8e4486230c4405780070cbe214c33c85db162a1a9e2cf84ed217e1b1a33cc0af0622197c42984fb0cf21a9698c82c924063eec69c874712aa2c8c70f90471a662c7233ccb15000d197e18887b9000e17e432f85db0e5a167c3638e35158a06d405282d104da35f2333c5c90b86083c363465f87d612ec18880af0bf219c42fec007079e15943638ac5036a38d405284f705a211745f645f9800e17be53594ed1c8917b61f585e9a9da56a2188c38d0621157631483b8879b3d1450b43b98aba2732188c3cd015e001c2f483b90bb6167c36381b51c6a0b44188919702b9167e2e2816d026e2c2a1dcc0070bd20f3405784bb07d60f3c2b286c7158a06d471a84f7101a465c1dc45658b9656a409b8a4287db27c44a98564879b0e34003859f07e217740b880af0bd205a42e286c7005e08141e683ed139a27044e289c713a6269c4e5897507f30fe492c45e9a7ce197c217876118c613e22cfc4d3000d159e4f689f10af21fda2b0c7cb0abb27144e189cb138e15e48d745599a062802272c5c914fe170a269c3eb15b102be00385cf015e1ee439684d3006200cc09484e507d23cec5ec8ad902661ad442d82a889cb001c2e78ea489a7001c2e780af0f721cb42ac8f3b09a60aa425295cd09ca0f245ba44a58b9e1292272d5cd0792196c615957089a702bc3dc80070ab2173c46884d3254237f46cd8b8d1ab1134e00385cf09a629ac27280348ab3001c2aac5cf090f0fac92d8ae2815f001c2e780af006200cc0948ea507d24d6c23e816926420f242434553890611fc2e14487a6ae36aa094c5c5090e1722057c0070b9e04a405785cf08030e340c0c099014a2d6c2d082ff0ec102be0578659213e10043ab813503021892269c099014e167a200c6590ffe168417fc3c926ad04a600385cf071a2ec404c80a516b6168c1f5925a813313e46a9844b05fd001e003800b0a620264843834f0f2a1e04570905b08ce100426a872b0e5e179c2f68abb09521ae42b585730ce2144403a8129010e1072200c00b000e14c404c87750016001c298809908ce134c3ca87810cfa421c1a7905b0bf2154c55d86b9090611f46a882c91ca230042aa84fb0a1a14447598eab080204ec0aa855911ee16444e34559924a256c6588ced1339154e29887810cfa0d3c55d86b9090611f41648e511802155427d9393227e256c69684c300a22a7c4c044d38016001c2988099210e1e542a988ad09a5154e003800b0a620264843834f069a416c3ca87810aa600d4241847d17b639422a9c29f15d1134e00580070a6202642339087069e416c3ca878109a6136455d86b9090611f47288eb309da308c0a881af0b4e04ac16b44d38a62421c1a687950f021cac2f4816f157611f42b58eb302a206221f6c5f3054e40221dfc99d1b7a159216acfbd13fd031e3d585ef16c5022633e8546800f002c38b8007018e022426989a70f5e) (ReplayFast.packedGroup 6 0x267c59b8a0284db23dc2ca825910ad063e0578007031e17543d5826d0d5a00d4053872d0e56135426c883f09a60fac2e4813705ae0b641ba80ef055215c4286918c84db1eac2ea84c91dc1063e05780070616063c3d78b590bfa173c2ed83eb0c9a00d420a918b09c209b2326c02f068a1b1c2b245fd8cce132639584d507d5063e1858007031e176c1f584c904da105401780a70d8e588c16b426d826604d413685ca8993001c0c785db07d60c2c05784670b9e0b242ee931905b6132420a802f0d8e159419789d10e96256c47b815d231a5234286864c82bb057423e86fb0bdf2acc9a444c985b6001c0c785db07d602bc233830b0b9e19c41649319026607842e58eb30cfa1d642fe848d13a21d2c4ae89270dae27320c7c30b000e063c2648415005e029c36382d7026e1712264c133026a1714136c75905a1063e00380af0616199c1f584d50e62119c2f7818f231a0c3413691810a1a12b420a8f711c0610920c7c2c905b609f498c818f09c2105401786c70b3e0cbc4e8815d0e9611f44b087d90df61f6c51d418f82d24c1c36382051c6a1d640c784c88bdf02bc26a8467000e129409585a30b4205446be83fd1d6603242b645e9a3821b822dec74912ba249c4ad88f70db211f49a483c30b7a28222e0c9cd0db2392c3bf45bd8d022802277c9cd1d5e13ae3b68e1e88fb3c74511430b800e11f42ed83eb0bd2001c057847d0bb6173c23385ef0376029c16b82db1b2a19f42de8679027213bc185924288fb001c05784670bde06ec35380a705ae0b6c23e867d09d60cbc2e0415d82ba26f437389b082bb271c3738a3b13f205744d246e78e6a1dc44b389cd16a636322e0c5c113a119e607780f9065e001c26980150cf213645bf926f011d19e660885c193a61cd43b88967139a2d4c6dc851b8c7a271a275c0070bde1a9c07784871f4613548c885a30b4213ac099856d07fa172223ec1bb0bde1a9c05382d701de2b742e185c51b2a13ac1f581330b4a1354203c3fd0ad9057631e905e815f001c0ae85d5015e1ab420380310d5604a45ec85c302d204cc09b9389002a0d5c0358e050f5a1c2c1c1837d06ee1ccc16b807b09bd101e23e800702ba1754356866b015e0cbc3538345014e19e437683eb080e146c379918d061613bc257823f0dce170438346e785b6171433e86e68de70b5c09a95f3004254746a9451b90c602640a9851b019e53d2203c29d0296101a376c5d50b86172433e8133026e0b5c16d830d15ca1b9e4e993190ee2259c5a98b3313a10f861f087c08cf302bc0ae866b000e17543538345014e11f498c86ad065e189416b81a3035e04d409b85c90b8a0fac33e8679047e1b9c4e989c50ee2259c5a989d315d62742373c5d510c63f7437186ec8cf317542e2867d263219e44e989c70ee2272c4e889670c6615e458746798baa17142e488630b4a3f7420186e7033518966fe8d53004237ea23ec15d0cd6001c057832f0d4206ec7188621014a18a416b82db02ef274c4e895910e0105760ae80af065e001c3fb8625101605dc2ee85cf0bb657ec338865f0de638140a78133026a0b5c9ec84f709da1d5a0bbc00710164c640198031025205a40998e0502ee1bcc1f48bd90cfa11f499083b31f9e19e2379d2030de6505c7dd4177a632001c57185a526b605dc1d9867d0cf319e43b889691a5a544cad6480b8862202a2aec5790d021572379c2c92632480c7dd87470de61d22405c6b515b91fde312818909da11da312c0af289a05722f6c4f908ef144c6099357045f06bc16b415d88ee001c11785cf0bb602bc197815d26321d6416492031f760fac3a395a90b96029c09b82d705b62ccc380895b208e2c7447b8d2d0786404ca2a415d800e08bc2ed85cf0bba02bc0dd85ed014e0b5c6ca85bd027207840ae84ef2c6d08be0578477065e001c3538345014e1ee4395872d04fa189498c87590cce17141f583ff02d204cc09b84db0b4a0b5c164822f05b61d2c4e6895512c22c8c3ec81eb201a1f6e4fc8eb91349189600386a7014e0d14017832f03760b5c8a687db28e6433431247db8f72001c217918d0dda365433e89d32a961dc44b38b530eeb27044e89417151d1bb6396872b090e3cec1548ad902d20534205819a8d4f13945c98ae10b8911de057800708ee1d6435385dd0b9e176c00a83eb2b52172c1a280a701f203bc09b82d706260c3c9ab805d0a2613e4376844c8d4f02bc00384770eb217145c980a70d4d1d6610886c68d4f02bc23b832f026e0b5c9ab8513013213e421389d30d4e271a37dc6fb1395157639d855c8df7582441b46a7939a272c340873b0c5615e42aec60b284e347a23bd31d15ea0e2e0dd876115160b5a057c0af0cd6001c2ea838b006200cc355812917b2170c23c8e4502d204dc6d582d9014a11dc3d6870b07121cb223bc3d50baa11dc6b786290ce6157450b8a091482288c27f83c3290915764e8921b1389156641c84c3098a0f0c927438b800e17542ac87ad0d5a00d405382d30e5a0a941c593128ab319ac00385d50d5a167c01a86a1014e40b416982d9026a04dc2e483eb0ab200840688d528ab30cb4203829f08e301a455544078fb6358a1c6ca0f145e156450d40af800e02bc3ac838d080e11c42ae86a7025217742ed865f09da0b4a353cc210eb236ac0b4935f08a6197c1f493208cbf)) (q (ReplayFast.packedGroup 6 0x27dc1ef8ea9180d1bb691187188b3f27d4514859f146228f439b89b914be256c5e98c46836b00d40da8abb05a11bae14d932e8dcf26cc1748a2a8dc30e74af183a08d8335d4746467983ca3cf2338c70f0c1d081e35983eb24f62e4c10391250de21882335c5531c06168441d80f28b33287c4d089f5275a26e203ac59900e9197e35f93030f020d243de464d8f363a3a312cb8516a646dca418a208bfb1afc8b645f9ab2e27622f7c62b24bd17066c887188b7b0cb40b486bd2169167e5188a1f0c6628f2244c223091224946408a0520ee26b2250ca31141e3304500448991ee2dec2c88e4f028226e206bc489138a12844aa896110ce1f644d382f31bfe035c4bb459590f624a22b5c85d129a26fa2b2c16b0b8d15661f585c289e71af40de44ef8d522b32276c0a708e113ae2bc8c2c899309fc4b840d785e64e846498bbd021600e406b44af9dce0d445c99280894b34dc4c744a1aa0e569c31e8476891312244ea91071355122623b941d12b621748de89a6890b47544df447796be44fc4d4446792b6269c63c82f30e9d108633f89c8882b14e45cb440f806a0f3e3cb853b22d50efe1f584e486fb1e84435418993ae276c4ef83c327a503ae35b8626811f001c07b808f006214ec1a780a71162416c3c48da1210e1e2c3c9867d05a60b6416d8625026a04dc1868471055a0a7c26983eb04ee172402185cf059203ac2b388390ab222fc6968aa3124e256ca658cb12416268a047c0f7011e1e4c6348850811f023c07b80070f2e0d1c82d93631531023e07b8007011e14e40c483758bb60cb601a83eb0d7e38ca166cfd51a6d062607b808f0a72062400342ad853e24b20c4c03515761afc2cf408f831203dc00381e7011e17742e785db002a00d4afd86bd172e202c53787890e461c941648671065e01ac156820106ea02546b18133026a172c16b83d505b60cb416689ed1416287450d899912fe1dfc6e390f31fe50dd6a4a812c865b001c40580f70d7a358c09d8133026a053c2e582d727b20f5423c847f05b6117416684fb0bd2295c3a8420185920054a318200855b0cbc1648015014a0b2c0968095281e09d4100cc11055a0fb44e38201249e13fc8098a5712250c2e2bc8ad083cf0d34981408f800e03dc01a86bd02522f640998ae3031200d400380f70d7a170c5ec83d50f120cbc0948137026605a4537880b0aa60b2404781e709f20b5c27d82db06160a7c13b804310720b240758559117e34b455188a112b60e343a89013140d0c2e1648d6304fa0b343a8895b12c234b444f87d9071a130418589ed143a0c463bf836a8617080481042cd93ee268c4428a0684031cdc3a48d3312c227ec4f4899528f625ea0f3c0a5059657ca047c035000e03dc35e806b025205a45ec8015026e29bc2a98b970312079c10080a51b5e023c09687270119080627c8dfd05ad023e0528daf025a023a0f3c4df1a4d062607b9087000e14c43ca8b97157503de043851d000e02bc0c485d50cd61eb40ea82010a66029c07e8b910e5a03dc16c8df70b3e0a941c482db26be068c09b867d09be274c4e888630b9212bc1ea870d0c520c440f39121283d08060038087031217540ea81d38d5a00d20c4c0870312029c07e8df703a5079e39a8cdb0edd074e043818901fa02bc003802f00621b1c326905d0b3d062604380070312074c405853c83a713cc003852f03a50626057808703ce0624274847683cf02bc043800703ce17742e785db09e6074c250852f026e197c16b41e7810e001c0ea80350d4e04acadb40af810e147400380af0baa19ac0ea86ad006a14cc05380fd01ee0b646fb859f05b604d433e89d32632226c4b38b5313a22ccc3a586291dd9075624284890b8502be0438007015e13cc0e9802f01fa37dc363859f20ba15920e9c035036a0b6435382110bb6063e1f58e3282bb081410085c48257081c10585c4815f021c00384a1006600c427991e2810f02bc003818f010e17543d586ab0956154c385870303be3acc2b8856b09f213640e98f46810f001c057818f101600c423380870f5e2d6409585cf0bb657ec338801502ba0cbc20781d5059a079c7028135029e4f620f3c67105924c6460882ad0dd6079c34083bf1ea9079e9af877112d225ac47b89270dae1b64246821520c2049401281af03ce04ec2f489c6855b0c2c4db41d58a1a3acc276935f045d057636082cd26be0cb2095c7af000e04a4396872b026604dc26a8ae3079e19c4095837506fa079c16b8eb3055904ae09481330aa6529c75985f8810f001c057818f101600cc0188467010e173cafd867102560574166918d06ae0752166c42d178d057600380af031e00c4019812b08ce202c04385cf0ce257ec2ed85dd08be0d5c0ae832d09c204e416684f908fe120c2e5432d85a20b4c0d782ad814a13dc5e3802482bb04dc6d582d9014a0572095ceb306ae0ab2043c007015e063c40580330062119c094855302d204cc09b835705b236ac05284ed010e129409585a2810f117c3388087079e05745e3918c82bb0b6c164931913a21d2c4aa8b2312b623dc19681bf02ba273420a842108fa13ac2f744218e962574488892712b623dc2e08d830a12141c3bf8acb269110563a5895516461054277847c882b27342de88370efd021e26a83e909521cc4210856d010e0042185ca1d130a) (ReplayFast.packedGroup 6 0x23d40f489a722b615f40d680df13b517064d781ad13b1167e49e89b313ba091c39f88d70b51167675f8663194906d605a83f10d5a05ac08a86cd03d2147443d859f1462284c4fa8a29147a15f427f87370b3a26e40da8a1f264e256c4af8d2d17a6239c72d84cd0a922e7c1f28d9c8b3b13fc5148c3b12b6257c5e9885711ce1674266459f82d621ec05a83f10d5a0454366851d0b3e06d438c834d1aa207a449e893b128a23d45a98bcf11ce13344e885c107ca1d4450789f1143644f48ad886f208a58523a8cb5316621cdc23689ed1416507c8f9910121da2e7c21e86f385ea29c22e0d23d0ea106d629d853910c606d22cfc8370a3a05ac36680b507e207a449e893b128a2cc45e788e7099a133c4e2859f09fe44042a4854b087a118c24f80d914cd167e0b5887b13a116761f183e5049240ec3e08b9f020a22cc27e91a081bf31bc361801d150622dc52d849f02f902d628e86ad02d6167406e80b51a9602b205ac16b0b3a037435681e90a3a037c5188a1313ea28a45028a3d09fe311c39b88c717a62d4c472874d173e0bd405a40df8b3a0ac40b580dd049e1ab408a86cd0a3a167c06f871d04fa32f206fc93d127625145bd8b3116a62f3c47394a1113e1334aa684ff22021cdc69190ed0e921524261843d1ab618ec06f93428b3f1c6449e893b16a62f3ca50889f2a9a4c9c83a459d8d5a14742ce80ad0b3e1bcca478757249e44f491e84ff07be15f464288ba8b3f05ac35681150d6214e43c6869f0406448a2cec6ad02d6147443d859f1462284c5148a05147a167462384ff1b7e43b22cfc83702d6167c43d851d0d5a045449e893b179e528444f851d2a9a1cdc18d459f82d621ec356851d0b82167c50245c182d621ec356851d0b8229149278cb9247921ee1a684e926a11ab60b588bf10f61ab2166c9e313be276c4eb94b30af2327a0b5c16b111e0b344e6488f800e1afc240c5cf18510b364e5816b000e14e429d808f111e147416685db055a27044e28975021a1a9c9b1878b13a21bd427f8f92859b12044e089c70c56270c4e2898f2026126c166488f937e1204417c5fd0b2b271c4d38595131d17f6a0e89d5270a26aa240c5dd0bf905ae4e789cb139a120478384810a3a1c6449d8bcf099e251447384cd105e16140b5824f03d2571c1f889c5139227048ad8055115a26fa400d1b313a101561f1867f0e3224f44a189270e7e222412587c120762004447806300aa0a3c5fe482f939627344e384810e3224ec5e7893d11ea3544637862b18ca0ef4456882b8fe626fc39f88890496000c4e488af1056386a240c481139d1bee5188a37143e18ac4fa8a1307e2404c46088f311f623d427e8501179e239c49183e10999120638c893b179e147435f84cd07aa38ca1f0c49b07b6320437d854e875b1cfc38c893d11ea15e48e58c6518de22241de824b225e263a0b5c9cf139a22b40b595d90a3a1c6449d8bcf099a269c28e8bcf099e07a41d689f1144a277c14182dd07ca091c0978b7915f2012c6a443ad8a3a2f3c26783ad0afa06b44df43ad93de48244ee82dd16f2091c0d6812f15f20eb40258e7e858707a44e681a78e322514473893b179e250c4828927034e26d44d79157135626cc4d882c31dd604f45f1915b07ca133c110915507c2316a0d3c71912762f3c49e8b3111ea069c5078a1b144a3f2426684cf25520f9472d83e318b629c41f0c0650f81069e4e38107a3961c6449e88f50c5631bc3618c65056224ec5e787f3166213342678107138a3f245398c5b00ca21044538f2d034e1a0c417416b939e22b435f84810a7614e428e83e10ba24bf40b584e5200a0f5475443e18e3224ec1f08a2f136e28744f086e98af206b21f0c51d0e3224f435f88ef07c226d44d489b10e7e15e472b43e18e32251c3ec893b179e24f45c28b3103d21ba44f88a1b13be33347e484cd05060b7412381431cb6316c5418f0115f2296c02583e08dd31c640f48815128e1f644a18927127a2e14729890713b627b44cc8bb71e023adc3748e410d063ac2483c93b0af2472c0d692a68acb177c2b248ef92762f3c49e88f511de177c0b584cd07aa171a477ca0f141626bc67e89968903147426e88ad117e02b46fa8719128624ec4a288a1120a2f3c63588e726fa1204a50889f1fee0a0c16e824711de2be41148cc10936010c25f854f07f6575c0808005130247ac26748ef93fe15f483948eb9406356c26648c39406314450e48c1940a28c451b8a13143e32ec6ab9012917f14e429d832c8d831d7c360875a905f18444178e14915b0d34adc44e9982613a455e489f941a311c4fd4885805e00cc3538da08df31be40ff86209103003c0cd487b8bae0452438ca45104a255a3bfca1d141625fc4cc877f11de27b2435c13b29e9219e2f5937e90b728ac4d9908313b92146ada89a6908b17445f2483f854237e241dc6bd006920e61a790f48dcf28e44db82e913c119c637389dc8c2319c430841b5a31a06d241bca450e3520be23490aa903704ec64c89c6887b110c21e8548902b177c8b6480d946627940d689ba9017359c3b047f7a91627423edc6511f951d660ad8ef084731fc480041a1847205540d04757a91e4fbca478a2b146627dc4dd933b13c91d465128d3d143105460a885a28e9f2d6c012876103c2168a37dc10522a91bce5158a071376))) (q (q (ReplayFast.packedGroup 6 0x81e38c893d1662423c62d81d1039a32620dac041035a223410381b5111a272a0dac719127a2d4c0da8b3105620ae451c95f720161cdc87684c30e92423c12b86392685081e02080b5069a0d6c3de8784836b28345138a2b236628920d6c041006602d4981865f03ce1afc1a4820d26ca06b468d931a835b4c0c106802f006622146048206808302d40508041035a545c4e041ad816a02844e6832d036a02d40508041035a2fac4e041ad93963544056871912762f3c49e894511ce250c482892703d227144e48b070cfe45446678a7d027a05cc14789ed035a133a0dac0b5014201044e0834d0f221e120b9c7191286249c49e8b3111ea472c3158c6f0db205cc0e382251502213c7e48829028905ee38c893d166223d45128a191366171c08340a18d622ada020c0a102f601044e6417b805e00cc35d86592b1501061968041015a02844e2858503d227244df89cb00ab1c6449d8bcf128a239c4a18905124e15f433f91512bae333c583813d051e133c8ad8054814327340f4832d008202d403880ad01421aec4e2817b13921c6449e8b31128e1f644a188a106b600bc0da85230a3e26fc4e38e5b16ba270c3c4832f030209f41469381131e003c25741b583d20cb405680b5138a1c6449d8bcf127a2cc44a288e71286249c47a8071099e13348ad83d507c60f944e395bf0aee396c0da8a5b22aa2a0c320858f11ba1b7c1d9898f091a4baa0dac105173e018c032854f09f625d4246892b027644bc4c7829b001e2ffa0c0c59f14b505ee38c893d128e1f6449d8bcf170a27244e2817b0a3e1ab20bdc35b099a06d44df40a1939a272c1968041015a272438c8943120a333c1f18d51127a24ec5e788f50f96271c2c78c6f105501064e782c3069a02d434f820b232e19f444682b1065a07a40198719127a250c4a38b31124e24140bd8751027a15045088a2f136e148c28f857d28c22f147e487eb0b62280c40c84cb030202840208ec3133d150644689cb0e32250c4938905027a24ec5e7858503d215f45e28b07138a0a3e29187fb14b6224c1478d010a82072c76d475183d200cc5128a0d144e26cc291851f1f921d444ff818113361d5e6588eb10c6239023a8cfbf074905ee44689cb139a1c644a288e7065a22341a68943138a456c05a82c306b61a7c33e80330416465c522892716f607a4ae38181131e32c4758863102f62e7c72047419c823ac234fc34d0f110b0e1a6888d06b60cb40f4869f0416465c16186ff9aa21c644a18905127a23d4598893b179e171c58389c5139a1ab62918719127a2cc447a8a5b138e3db44d345c7944a286463785c68d3f0d34326c0b50f11171e5128a0d143226cc291851f0d863f245384565a5224ec20c0c5eb09ea0602196d169138202d498181e71a2e27142b2832d139d170649e894716621f6472d859e865b147c29191690659167e848915515060b7c1b5432d80661afc1069365065e07a4017832d102a1c6449e894716621f644df89c72946296c72d908f0b3b0b7c5414565816a4c0c10686bf0b960f5426688cd128a4c6a272c5cf09c902d605a8a9a88c713fc49e893b128a2dec5988bcf11ce348c26184cd099e15242a584630ea114ee4e089bf0e3214e649e8b5313a213a6a0b883c836b0f940da43ad8cb252b484f40b5816a1aec29d853926de13c431341b5899e507452289a705ba08a41328f011f1e35220b5c9430faa24f45c2816b138e269c494898e82d72644a599066816b02d40b580070f2e3a3a0b5c9cf02d602d41a4851d036a3074358879b046a04546e187050e1618a424684a104fa1c744a283ad11ce283c89e854889430e6c1d0935f15820794064832a875b274439b89c5127a25145a988e70e96153c16d8ec0836b05ac05a835b03d214740da83ad142228bcafb8a39144e1cdc2be8719127a250c49d894516f62cc44828bcf11ce348c2618b07099e1d442a543ad86b60ae45078a25227a1c6449e893b128a2cc45e788e70986133c266854b00de0f9406c8e5485731c6449e8b53100227120dac51d0e3224ec5e784cf128a239c266893d139602d40b581b52a2e35440f4851d035b27144df873f035a22244d3824b246e272481d84fb057106d63c88349061213a43af416b939e06d40b58719016a1afc326853b0a72147449e893b16622d4c5e784cd07aa15942729169291e174416489d129161d2484795f7227a563c1d6941e82d702d48b4864d0a3a05ac38c41b5816a0d24adc416b82d628bc89e84a082d72514473893b179e24f45a98b3102d6274427f910119da23aa0b5ca11142a505c61a40b58a7205ac35880b5000e236c3c985d5041a080c5c885c70d3e101460f40b58d5a06d4056851d016a167438c824f291e24f449d894516f63aa45a98bcf11ce29b4267859f141e27c44ef8a330e821bfa2cfc3e307ca2cc45a981e90afa222401f859f13a213fc880854b21da10f42e08d2309861d4606c806f1f69170627f915b173e1bca2cfc9eb13b22854425886d23e6141c933459d816a1ab40da80ad106e24f449d8b5314da167450789df136a3dfc519459da91e15f440685c101bf13fc4a540b58d5a06d4056816b01ba291438e89cb0a3a05ac35886ad022a06d43c680dd016a0fc4366893d12762514473859f0afa17043a8859d01bd1d464ea81ad1355037e5e784cd07ca) (ReplayFast.packedGroup 6 0x153a02dc0b51a2e27344e780b5008204b4279805b006a0aac522824314950aae4e083650e3a251c3ec8943124e02d40208d17025a13cc02d803501aa0aaca0e89c51396090c4c781530566528c5bb82db12ea09e40218057187e2d6c63942b384460cbc19882b30f120dcc33e810b0ead0aae1b2871d128e1f644a18927127a2cc449d80b50082345c09684f300b600d406a8375138a272c848873f10aa0aac121898f2946088c16f838d21ba32c404589c30c5213042e891a6871b1a14301924485570aaca0389a686eb1c744a288e71286249c49e8b85166203542c280b509e60cbc4e283310f12272c33e873f14aa16041ba8243131e43746588eb10c62124c720828f22b50dd606a82ab134e263c7e48ed90e810d9609689be8487174c27a901d04860262155c5d309ea02640518b5b10161d3a121c0a316b5016e05a8d17139a016c4e7416b8a3e133202dc12d016a345c4e589c102d60104121827d270229243e589c70af2472c38c813b127a23d462889c304e6003c2ef805a8487010405a84f3006a03540b5824f048619f44e3871d1286249c31591cb0bde271436c8cb10926071c10d8fe50fe9090e02080b509e600d43c489c7065e03544e281ef8e3a251c3ec91cb21b224f447a8c6f12762f3c4a18927166242441558a830d0a3d9c52d416b816a13cc020941d148a05ac33e803501aa269c4e5871d12760d9438e89470fb2250c493893d170a23d477d81ef21b6090a1b2c9ed0dd22752121c93b0486250c49389c7055718ac2f791090db1090e4ec86e9141507be4e289c7139618ac2f786c30db207bc720416b808202d43c4832f06a2035412182cd055605ac4d342ab8bfa27c20b5c2ab148a1c7449e8b8502d6057c2e285cb1272103478f89c72562241c4ef42cd8bbe3432121ca450e3a251c3ec893d11ea24841b289a7048605c474d82cc86cb12bc4f84243948a1c744a188a1128e1f6449e8b310486277c1c68a1b140234241ed8e5b04360602121ca450e3a24f45c2941d1df6251c3ec90db11ea07a42a08d0905ba317410d82651c82012c793809f0d06205c2f790d2825b02d468b804104860cbc1a7812d0f8a1df401a935b08be4ee41ba89cf06ca27321bac30f02a62b8c871827300ea0abc6a785a686cb137415589c1139640144a387d9127a2cc452282b10e860dd44d789ad131a42441b2902486eb291480289470fb2250c493893d166200541ba80270d0a086c36c86dd06d60dc484a86290c5e18c416d81010ec2468c27d8a83103e0fb424d810d12f50fb6629811086eb291480289470fb200544e2898f04462ddc9d98371212a0bbc08081052346296c4bd8a830c5e4092096c243069e010441d80b51a2e04b44e64365a7660c063178631060104b64e780b504860d3c09683650082271c65689cb0e3218ac1f48943124e172c09b83ed09160dd44e043ed89ee10b49ab82d686eb123425243658082177c5ec412d84860d3c020883b016a345c0968375016a345c2b080b51a2e04b41b28375946e28bc50e8a030af20f0c64f8bfd0276010c8714365816a345c096830f0082090c1a7803508be0cbc1f68a13146227d45028a1f06ea15e437d901329f62ea429188fd0a0213f42a1827d06c90fb605a8d17025a0c3c12784010082090c1a78035065e1d0c23f89c70e3224f447a8921128622844a387d90faa2cc422f82b10252170c0af813307aa291c681838d1cb627a44ca86852122447c77f412d880202d468b89cd008202d468b8243065e0d3c01a845f025a284c51889f5140a287c4dc83750df6404c52794fb0a4623f428084fd0a860d92096c041016a345c121834f006a122409684dd0e3224f447a892109da005415591a307d9122605285150aa613e21f6c3ed1382271c2bc862b202612244ca44ed869e00d423fc169025111d61e18bfc880302d468b85ff04860d3c02089cd006a05a42e583d508fe17b416781390276273c38c894311420e348e589c6848702d43c486bd08ea090c2e88400848711d405a87890cfa345c020883b014e20e42f68b6105b20b4c1218427034604d409b831309da167c44085988b3f177c2ccc9cd1396166438c893d0fe61f2c3084475816a1e2435e8785008211d42438075006a029c16c82d3026a1d542d34475816a1e2435e867d1a2e010401a80a70bda0b642138433034610d44e68475142628c4502830b143d11d62b380d50e3224f44a18b7b11ea1fcc49388a1124211d4280859e88eb171c4fe849b074a147c1ed84748b8f171c50085790c56183a2e3cd0307b60e922cfd4fb0ac2408450e4375940a0f0c50f4041816a01040039303041a001c35f802f00660dd42e244e996a626fc4e884e91381106e19392910aca4ba420d4541948a1c7449e88f510d207a439f84af297a132e4d69013136112be4f4901313d907a64eb901313b506d638c893d16a62002020c041139d06b632891a6808302d402081ad036a07a4196c07113a20b0e38c893d138a542418d42578e3224f44e58b53236627120f4c0b5036a01040f484370a7507a60d681b5008207a438c893d16622d4c53c89d1138a13fcad5908f138e13fc38c893b179e25144738943120a24f45a988f50aee21bc5838257139a09862bb886f09fe2dbc6198261039a1ce48524257a08a2e7c53841b5816a0d340da86b10f11)) (q (ReplayFast.packedGroup 6 0x942e285cb25fa4ed48bf83d509ba005403588ff0e3a025449e894316622284a8993aa82173b9c87d40658006015402480650216274405a8041022e01c4161415f9ffa40548c14117954e3682085c0650092015405a832d0006012403280b50d661e043de85cd0fb5038e07189d880cb012402a853b25be019402480b50006015429d810b0e3224f45a98a7916620d6c4e280e3022e13fc4e387391866273208bc04913a1038e4f2958f01c6130a085c79b2b85038e4ed8719127a2d4c47a95ab13c202e41304065809201540018041016a368435980350f020d2c3de80650b8a27044df853904ae1c72032c6b30bae1bc41f58621026e49ea024c0b50006015402486b917d606f2024c003016a015408b86b300e20124a8b86590326427c2d0941d148a04ec1d9871d127a2cc45c284c109f61ffc16d81868093000c5f58003016a1dec08b86b30082015438c893b179e250c48280710cfa27044e289c9139a26fc01a89c700ca2e7490980d50aee270c0af810b06620e9c0f68161131e012413e80e3270101264a387d91a12190449e8b311cb615dc4a18905027a24ec5e78065124e23d42e09091011629d4a0a80490985042e4e28719127a2cc44e38e5b01aa27344a387d914b61fd43f88833040e058c146822322f20dcc320810b1505045e02a8003016a193408b807107de12d402a80b500e2000c5f5804106a206d406a832f0ef61c6449e89431276251c59887d511422f3c3ec89c1138a27244e689bf138e01945ae8e5b1386106c2b28a49131e00140c0822302c205fa08bc003022e196425a80751265045e00180b50c9a2fac020805506a20cbc3bd89c1138a27344df89c70e3224f449d894716622f3c3ec8e5b022e17142e183d5099a147c121825782d22922121c0d521224554684837106d6269c08682db048625d208bc003016a1dec02a864d065e2fac0208351139a271c38c89470fb226fc4e289c101aa045c1f582570bbe292208bc0b500062fac020805506a206d4193877b25220cbc93d8169000649ec02a89bf016a2fac3bd951f0bfe528c4d3811705b6090a12bc719127a2cc44a387d92122396c49d8bcf07aa0fac26684d10bbe147c4c785c122aa2ddc402837100ce150c01b8c3e848723c409987612c6a09e20dac8f128e505ce020803480ab000c02080550d72254202ac0b50082090c1e38034803b054c2d24003939e05cc0da8003291e015449f89d11396007438c40d9826642f200ec6cd06b624f449d8b3116a61fcc4e28bcf220213fc261874921da18e431d80b91506007445a88af139215f4805806501b235548558a5b2686069434a8614836b02d402a8347036a0acc4e641b58006015412b8347016a285451981b514720ace3cd878482e702d402a828f02e62732155c09f05890a3e354879b0f01015602a89ce822b029c1a782d280ab01540018173139a045414789d1138227144e594170e6e315c4d3831b127a1c74a3886eb14910a3e4e881ef938a272c4e38bfb264d01560b98003008202d402a948f09e6273435487892096274438c893d1a362d4c2e6831b013213ec4254055800601544e58719127a2d4c05a86a90f120d3c02088c90b9a4d6c4e8873722de1dd20b9c0030572272a056cf7d0dad015600187bd016a2e5c02088ec80070154001805b983a2732001c04100b602d402a95170f221b3415d81ef015a1c6401a845f12762f3c49e835b0006272c38c8943120a1b3433f8a7d138a1f2c4e383a702e5000e506800313b907be3c8816b868e1e1206cc93b179e148c06c8c47093d038e007938c80071fcc47a8a250e7e28642d48c652026092c1de87c300061f1c44a88af07ce038c26686850a461fd202ac055139d03760ac829b04e501564e5805500b605ac4e489cd137e15f406e873f02f729147f5416b80aa389c4e6405580aa272a032c3e502d5015602d80650e3224f44a1893b11ea1fcc4828bcf138a272433f857d027a2c1c4e089bf0e7e222412587c71156038c21d81a500a9041e11086310db10196032805b020e27041878a4d0e4224f44a1890512762f3c4e289470fb2249c5988585049e0ac43a18765139219fc2be8bc5027a2c1c159909102f6009c2d98301034d05ee390893d1662251c3ec90911286249c4a288e7051e05ec08281ee82f73c641b882211dfd041e032805b13821b346a8830f020e291c3e5881a820f1c644a18905124e1b346a8824f139219fc53e87cb138e325c1d38cb10db2088497840659382016c52280b50e3a250c482893b020e27145e78585124e0ac402087650556117c0bd82b3134e1c7449e8b31128e1f648488943124e117c48289c9027a01940d3862f0c62455453a808b1e45019638e893d1662251c3ec909108be2514473893b179e009c2918105099e3c641b8806504423fa2159c9c922a204f453e81f9051e133c072834083df296c0d3862f1d15069e36c86d7212645520bdc05b0841041e02d89c1148a27143a18041016a0aac22f810702f6271c522871d1286249c366862b0db2086c37f81a682f707f433f817a820f271c38e89470fb224f4598909111ea0ac48e58c6f03de43640138523020e3bfa155c6cd0d8a00d4121c34f0f11016e02080b500b61e443c28b97154d04b616e82470e7e0cc40d28faf1d3503664a288e712762f3c29184cf01b2) (ReplayFast.packedGroup 6 0xc3cc89cd000614fc05a811508be01d4056c62d0e6e272433f91510e3224f44a18b53124e02b203ac9cb016a000c3cc807509f630d44e64075800604543ce8075148a292c01886bd000614c43c4847f02d2052c2ef81390b7a0b3ca284075822a000c3cc89cd008202d4001879d13821c7449e8b531b8e0b6c4a189270d7a000c22f803105621e7429f8e2f02c2269c4e3935b02a62b8c9dc827904e6263c157807f00e905865a98e2f19da371c31688f50e6e472c8098e1518c23df469b411782220dc208ac0b5008200d44e580030f3227345fd8dc705b6045205ac0b513a2045c02080030a6205840b98227157200d20b9c117008200d400185310f0a143c059848328a20b2c64a4161822e0104096c4150069045e00185310f0a143c07a9473089a502a071c15303e501d638e8943124e000c298807502a609cc13c85a7055e010c31495db187e56c469b40a1800614c405982110f0901064e780030a62010405080e3021601c408b812d086e2732096ce2b0e86035c358878704061c143148719127a2d4c4e091d3137d045e02080030a6202843a180e30d9a035c1a487848143038c05089d082171afc3c040a1800614c405980a10d7e089a071c041000614c41a687848083273c001878f0f3a1e6402080d7a1ee2742065c9bf2a763eca020c0cb00061e3c020879d0f32035c0718a450e3a24f45a989a713a2272c4e08e2f1399038e0a98e3481af0d346a88719127a27444e5846d138d032e1a680030a621e2205ac0030f1e2742020c0030f1e1e743cc80330a62079c35f9303041a4d944e782c913a200764e08fb3137d000e0018007003a1acc02085cf0b8a02d43c08797022e023c09b81330c42169431483b3019627ac4fb89d522022e8443640cb8006010400385cf003a1acc04785c5026616941d981370c4218a408b89d1282e02562608d2d12b61212020c003011e010405a8007003a368435987810f2e045c2778351065e02542ed85c501ae51cc2178169026e04cc31086290cf606fc00f81e52be6023c003860113822744a0b89d1019624b413e856b12b611da06bc853026e188204ac117000602d4003801d0d661e043cb808f1b420cbc30084ef0082038c951835107d603bc93d85c30bba1c8c3928015012a04dc09993870c42358c2178629283a2ed433d81bf1382271427f80cb92a6035a00ec1172bf2000c0038117016a13bc85b80b50006001c02080cb0216038c0b083cf1382000c0038117016a13bc06585cf021601040718161030205cc33e83cf01aa023ca4789d10e92256c4ae896110ba249c3ec89bf05c604b4192801d139a254c0f583b31a6104b6a0e89cd05c627144e5898f134e09fc1118eb7025a41c472086da830305a40a688670b4604e422c81d90ced05ce05a8003000e13bc02080cb0216058408b85cf0cd61e249b2947302664a845c685a282c3173c5ec8adf09c9042e05a800301c6000c00385550195038e0478007082a1e5c27940cb800605841e78117011e001c05a80cb0f0a1e0419781730d520b244e08f17138a273433e818113a21bd44ae89270216038a0c0c6a90592176c396827d13823c5c4e2948f193650740d4819282e7000c00380b501961e043548117030103b62ee8c9a8197045cafc8003011e045c0b083cf0f260b244e081870efa19f400381730bb602d40da82ad139a271406580ed0e4e460414e89d104e2256c4ae895f1a5a249c47384c10766109424686db0aa2088c54241b58006023c08b879302c20f3c4e08187036a05ca065c03100d211c407f80210196354a0dac67d059206d457389cd26ea16544e541b5a91e274445484668327276c4f28e770291061e001800702e6176c3c98161079e00c408b808f016a1e24166832f01ea171409989cd030e13ec89e958f1aa60084a3a95f3105d061e2ed8187055a00446b189d10e4e09c44ad8d2d0982130c1d98043084a09e4a3a84b8830f189443f89bf2a3e269a0c0c67d05920ee20b9c0030f26045c16481730cfa0ee20b9c0030f2605841e78031022e001c05a8789065e03e426983eb002a172c2e181330e461c9478f8d63040105860b08003000e010405a8b97006905860b08003011e010469a41618006001c02080b510761e2208bc003000e02d43c58a6f0f0a2e5c359817301ea045c2e78f5108c202648669036822f05cc0018007016a29bc359878b0f0a345c08b8161182605fe18f88f882c3000c00380b514de1acc0b98d170cfa0f3c0b08ad9117105ce0018007016a1e2c5cb817282c3000c00380b514de1acc3c58b970f0a2b7c2dd80f50e560fac1ff8161108a304c04c41618006023c05a909b0f161e140038a6f0d662e5c1f58f17065e19f468b89bf0216271208bc75b0ebe19e4a39410b938227343e58975108e269c468898f1962220c9bd40e399622642032c8cd09a101562e685c28007000c4e7404996622e1413184c0800702d400180550092019408586b90f0243ec1c28381022e01c421889d101c637c43138629026a04dc0cc8cbd1c9a1c742d2893d07662cc45a991010bf1038e00180550092019405a810b06b6045c35c87810f3627442188719127a2cc45a98a7901c6271439c84ff250a1d2208bc0b5000601540248065021610c435c80311b42379420a828f162e189c43c838106f60e1c09a8137126a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102137cea712d9098e00189f884c30b842ce42578aa61562121c1691d25089ea1a89f88413000c103c08f10be17545808095040e02544e242078322274c8708b9909d2259a100c579139502be4e0919b13a102562ea87ab0e56135464d8b01015e496c04a40af87d64e240198208812b175477087ab0e5a326c7b480551602170c2e4867d0d521aac53f8095015e14cc0438200832306444df4201840227044e989d1258626fa100ce3b13a102be0578279063e40e42588b44815f09bc02c80cf0ec5025635485d500aa2c042c190412be60794057832880ab17540a98eed04020154371872b012a135457140958402015435485d5197a054c77686630ca219f4332815515ca18a414f951d0b4a1d4c58089c5012a081ca0789d1044e147427c42279136259c5a9921c840f09e4a7a82db1f06259c4b78b530fb24874103420187aa089c3d58200844f17540a985a50e560ffc57142098d564e62100c1531dda198c31485d5197a0a7c13e8b010f26169404a89c5015e08044e089d11f4a25d204ac3b3148227e450b808f09fe0252103c989134627dc7ce89e48403486c4f241e9a20e57247cc41e78c7e48120dac7ad16f906a61798fe082f7177439641558aa610ca000c7fb1132133c2668d4900020f9a06cc473066501f60128b5b1afd011e150800f02f6011c0f381b4808f055426d804701b2010c0a5807d054236b413d838f217903660aa84d709b60a8406c83d5081206a41038003290e50cc38c893d12762cc45e784c3099a13fca1241e780fa0a8402b81211b59036615081a9001e055426b84db008e03640238215047a000ca4394330e32191c49e894317fa2cc449383b30986107cafb84ff091a4c2c36e40d98542003c06c415580fa0a84007883f023608040aa81e9001e0a8403e80930086079c60780030016011c1038209046e0094251842507660f245fe94868413055403e800f181e0a84005804701b105560f3800f0bbe0fa421184a3004a055411b90bc840f0a84007823d01b303640cf420182964e9401a41e983ce06d20c9c0030a7901f60c9807d0be6011a0f3c2a100ae04846e941bd85fa0092023c003008d06d60a58319283501f60c9807d0542003c0358031197a4a1a0c9c2a1001e05ea03ec2a1001e01f40bdc5df278105ae1f484a3083d01f600182a100fa06a426b84db00be05ec0b5827b05b60c641818192835317ac65e4193a866521c38c893d12762d4c5e7927509fe18720b5c2a100be136c26b807d02f604ec0ac8c0b02d505ee150823d0be2036497b416ba866521c38c893d127623d45e784cf24ea3d248238b87145901161448249008904b62e885a082171e843ae875b0a2e40e206bd0c5000d032e53984c4817f38945ef8d04816b26fc92389a68143410c976409da11e0992020c00313a500f65598a228007010401e80030a621e5400384150216103a020c03d000e000c3ca84150a62042c0478ac7210e412c05f8041017e000c01e9087011e14c43ca80070216412c04e80a10f0219f420a8ac706fa13bc164872b09aa294c4e080b5139902fe001803d0a62001c27789cd000600f40038ac7011e14c41be84ef0f2a1e0433e90870216412c04e80a10bba173c16485db138202d68ea87bf12b626744cc8995016723dc80940a1807a000c29887950f0219f4003841509de023c56389df13c218b40508041007a001c04780030a6213bc3ca87810cfa2b1c4ef89e10c5a028420a872b09aa07a452988f512463ca2050c9e10bba173c2ed8f291faa07a204ec003007a14c4003808f158e0df44e84041961a026426a850d1d660f2c5f2403d939e01040018531013a00f435c8780807b010404e803d000614c460c89cc80e3195c4a48704807b010404e80030a6234ac4a08071014200f471b812c8143000c29880a10f0a00d4001850f016602fca39409d80820274001879d00662564018835121f502b684980b5205502760018799008202b44e680030f3a1e3c4a0853100e200f6300853f0eca27444e089bf13921ce41718719127a250c49d8b53120a2f3c8ea8ffd02be04548f986290c7a229c4e3803d0e26092c58387c108560f8c2d083b30ff900f646c8841102621a4444857f0f82512c01e8f81013a3e5a05ac445088e2fba056c0030f32273402080030f321e743c789410a62368419786b313a227044df82e30e3224f44a38b530bf61f648ea941d294618a431e89c700eb174c80e4041939e272c05680030a6201d4020841500e2032c05a86af04121e1a05ac0750082105405a8743015a523c4e489bf139a54ec33f8719127a2d4c3f981932015032e05680030a6201d402080b50e863c0c06b40419396032c0018041138204b61d48034819702d405680cb000614c43a1835b00e2523c4df89c90afa05ec7d986291a5e38ea065c0b500ea02b400185310f021aa406540ad9396010405a8075015a22c401a92e7139902b60018531015a05ac4e040ad800614fc458812d006a117c056412d916204b20c9c4e7056e371a0c3c993052225e20c0c49d0dad05ce10c87f080eb01d405a80030e861e743cc80d682c3473c6b486d680eb01d44e541158c8642ba03ac0b50e6e01d408a845f00061e743cc816113e627bc316857d0cfe1c6458f893d07c62d4c3f98ced1b8e386c27385090a0e10a40e18eac82c3) (ReplayFast.packedGroup 6 0x3cc00180f7013254b4a0187a30ebe2d0422a8b59175e138420a80c1006a2ad4a8840c18062075443c4099800e000c07b810b0b9e02645ad874f0ec2168c0a98d668133001c08585cf01e6000c07b815d01320754094837d09f204cc06080c304f2544204cc0030216001c0cd85cf02ba03dc0788099014600d420a81530322076c1bf40f181e60774003810b0336173c0f281eb000603dc142851d0326309c07880a327ca034c685819113a6010c09987730b4a3b744b441eb83ba001c2e7800301861d5427c85a3184e04cc9f28d0a83cb001c085815d0b9e49fc2a2419b800e173c3d0912b090d05760ee80070006173c9db814d08fe05a456c8867260e100c363815d0335042e0ee800701e6000c07b810b0d821e840f28d750ec2030c27c8c2727ca1294a0241e5800603dc0ee810b0d821e84079940503ba001c2ee800301ee07ac23f81690d8e4c1a085c1dd0256016409c810a825700846ba962482170164008800726d60094085875f0ec209d413c845908aa1c943938133084a3a4a085c059000e03cc00180f726d60094142812b0bb6079408593470c521474297853307d600d4ad4819113a638d433e89c702761de41008c8c83cb0774003800301ee4dac012812b2bf6176c4e981e508ba18a42fb41e5897638a401880a882570774003800301ee079422c844d032227144e9812b0062075405441eb800600bc61380a883cb001c00180f703ca11543aa872b04ee000c07b819100220a144e281eb13a509de8959347156a14bc1df41eb8a7e319c5eb41e583ba001c00180f7089a11740c889c513a604ac018847b015104ae142866707aa2f5a079c007000603dc0f28761280609dc0aa80211ace016409c844b01e604aa09cc29d14a104ae0ee8003000e09dc0aa842d03ca11343b080f7280613dc278802105b6109c142835308e200d4095816d0272274c33e8f83138e259c4b787f30fb227348ca89f112a607aa13bc1e5000607742269403000e03dc2ee85cf280a113c0f2875b0e4a077400385cf0bba176c3b082db00061134a0180f72c4a0c84216805904ee04cc1f585cb0cfa159c4a989d31f0625bc3ec89cd0efe18ac0f5444f83ca1d6c39281dd000e173c2ee85db0ec20b6c001844d2806109c07b828b2c4a0c84216805904ee04cc1f585cb032219f44e98f8312d625bc49387d9139a532c2ae877e83cb0774003844f02aa17742e7867503ca1d7c3d0872521861e8c145c1dd000603dca0242858006023ca49424593e21cec4fc4213936a1cec4de417b854e05ea106c20d02dd076e0ed8979099225ca0edc1db050a0a044c941db93560a2c4c64139842604e40ed8244894b05a498344939416283c3158a10856b132c4db40df93ee259406f89ea83bb07742ea800683bb0ad43cf849326ee1cb40ee8b810ebe0c7439584a509b60aa2252c79f056a07745c084930ebe0c749bb91730ca618a481e84a5000626f45118a3513ce27e427589a4894b1e7c396827d09261d7c16d9377056a0774329903d0d921d943958b81063a45cc31484a509b22d1ca0e84af1a4a21544d689d7132a22944f444af893e15e40b289de894b1e7c15a849326ee1cb40ee8b810ebe0c7415444a3933a51044ca42b583ba2e043cf84930ebe0c748b980030ca6524c68e9377283a0b6c81e82b510b2215410089c6856b50744d382b512e910164d389c71da210144e5449f9eb226c2249cb3903b910162bc803a8713269c4e3891d131d07763cf875b0eba0344396872b0712009481c8b4103ba1c342af88e109b610140058ad905510e263cf872d01a2008c595845307122d140478d5d06450cb6196875a8923049c3d883a28917178c43144898e321f4c5dd44858f521d8a241c00314450ca68b88329219a042a137c26f1ec111de29080031379028632c917116122bbc06880a088c314d42304473a81e09d2236c39d0746080c1204467a1ba258c67f44618a6e00d2079c5cf01e50196032888a88bf2f24133826b04920bc482a4045989a24f45c280510c822ff402882890b1a011413580bd20a911363d0875a88931a24aa486d687771f0c1dd8a8288771dc45ef8b5e86af0bcc8ef40f585ae0b4407a8356886f23d459888de8867149c11c44238d3a0cec3b844218f622ee220dc03502da4dbc35b8212882b05b471a85c4881f262c3408982881b174c99744019286249c20044098bba090a200c6d913990fb61978bf687d30c6414a937887cf004c9e043e38f462d421edc7a9023e4b741ce43cf8bb208f40cc43c78d42195438384490c3d0ee632a84b10e050ea69af8345073d0e9e26c90de871b15c42b784b309c50e1e3d48b4107390e161f48e2c8587135c00782c286eb17ac37543658ede07f43b943518baa1774263434f85422d921a6cd0716b61464189875e866719643ad85a1065b115c81b42b98f420cb473787a106520b6c15c8d55056a21843eb833180a23c244e142b5856a2702196c4d51cfa001a194c75f0a32376a192c00314590c7e4fe862b14010c0631d82f91b710bf628386391a7102e63878711169616448e282670172074491542e18c8242ca167c43d09810ae615c8d06859b0a0c79842cb9cf63f6a161c4b30be2108a15dc23d0be2361a15cca9119290ade00f81b3263d0ace27f8a40851f33ac38c427b8f5e135424842718a42)) (q (ReplayFast.packedGroup 6 0x3ac32c8651010e046482180ab01e627745158a2d27fa24f449d8b5316462dac0c440f380060464020827d0a7e02ac314868717f604cc4f2871917aa335449e8943127604a42958b31124e2c8c5e788d30dae1b643b894532032424c10a832f024a1fec28580f3116e130c34989bb093a012c6a48cf482671a1c05586290e961c6408a8943127633544938b230dae1b648ec87708253250c49d892716461b5c80c876f1dee1dc2056c6290ca2196482180ab0006021c05180eb025204cc29f89cf02321c7449e894312762d4c4938bcf015a279c5208a2d022a3ff40af8a8311b222d40d491cf0a5a039c2688cf5030106a62668c4707ca06062d78180815b1c7449e893b16462d4c5b580ad13ba28ac0c4d019022a3ff45388e851ae502b638e893b16d624f45988943124e1a1c5948cd5015a1b6407481f90fe21fd462d8833043e058a099c119026504a6051800301d6196432880870232410c0558629025204ce51c8a3b146e289c4f08c3d0e9634e4175850718b61c6c49d8b2308462dac7428d730fe104a609480eb139104a631486510cb2410c0558003010e028c08c812913a2274c4e786870e3624f44a1893b08022e0c5a989051646405c08a8ffd0b6e3ccc70341298232278c4f289e70e361a1c49e894312762e0c2008b53120a2c8c80b874b022a16dc8568e0682331c544b289e481d703ac2188617023200d40b69364823303ac30b84310146197475980870006410c32d86590ca218a408c853326ca05a4099812915c616942e183fd07fe15b2094c5d1096e15c42b687b509c60d7c09440eb8cb2194400180a30cba3acc043862901d606243138135026e4d94018852f09f2449c9da8129a9a2534c38c81291279062635a8fa3006903ae0db80ea82532d4c05a40a38352410c05180070b9e13dc0c486b5270e04a20d4c65d1d66410c00385cf031e13e4218861704ae342c748848109aa04cc01a85a50232101a0c7c5330a5e13c40c4c03526de03aa043c00313a6021c82180a5031e196428e818913a1066e001871d127a2d4c69c89d2831f37dc5678adc831318a430d82d905ae0cbc3f141778cb22742043d043014a000c32c86291bee369419782db02ee410c0528da501a213e421880030cb21944043865b26be1ed406482db031218a491c856f096e4f7c20b84d710ce1694a8589d10276063c39a8a3f169626f20c7c957139d062682180a50cb6155a0c2c12709ae15b20bfc0350d6a2f620aec003208d0526101938a827324ec2318b2306c9042e2e78f3b01ef3a9474940f3862e0e62078cf910b2d02664ba89a705022702045c271138900ee003803b054e24b42048006807700ec0c68099000603dc04082850116269c0c889d313a250744e08ccb01e2014471d81e881e3260c4bd897f1e6206a42bc8633078609b2045c0810132010401d8007000603dc142808b09aa437a059c5c5030a1c2a045d2cf25de1bd44ad8955164655f42bc863301162c8c6968857190a442c29088e8811725dc4be8e7912e500ee04c800301ee0204142803b13a60b2407889d1283a022c05980511e360a040f440f1930a26244c5840f12ee4b0c4bc408b93563d5496289bc8077026400180f701020a1406087af13a6022c4e8803b075503065ac80068167064421d89be8077507404582c90e8e15e401d82e9029226ba01dc9771352563c01d4099800e17740018209165e0a7404c80b303aa199c26f840b278102ce06080b309f24e4409c40c1800e17740aa802100b204e2059d40f027102660038b2f0bba1354121408b93a6564470f896716a61fda040c08b0132304c0bf80808117026460980070b9e19bc0a84081800603dc020941d016605c404580990a1e020400181dd01ee4b3c4e680c101e2277c4bb89d913521a0418583f881e3030404580990a1e020400181dd01ee27341428191259e05744b3896f170a22243ec8a7b0af2127c7e189828183022c4e040b381160264287828a8117020404c85130a1e304ca0187a31682077c04582990132143c04087a30a262d04609940303be022ca9684fb000603dc142941d0809022e1d1839b01de451a040c0990a26143c6098007000603dc04580c1016654b4a0187a3167a2d0431481df02f60e8c040932b050a03ca059c099182605fc04c850f01160774003800301ee02cc2ee84f501e1030604c850f0116000c07b81dd054a0a9c14f80b383223f8c06094b881330774003800301ee026405987a109b22c343978be7054a1b02078c9d31396271c4e689c5209e270a059c099000e02cc04584088167000c04c808b01ee0a14059952d28061e8c3148baf01e502ce00180990116077400380f7050a064402080b30b9e03048b78fe28183277c4ec89e113aa26444eb8681119e431a059c1910166277c4f089db13aa37cc4c840b3816628744f68a0b08fa042c4fe40b3832227340ae80c101e225a4059899c81e303c44e5408b83ba001c00180f7050a3f3c156892d15ce09f40c8941d280a3f8c2c289d913aa26a44c894b92bde57b40ae868112d625bc11185211cea249c3ec808a82bb431cabe410b88ce2662078c6811be6159a060c9e913fa28046f989948133001c00180f7050a0264a9694030f462d64314875f175e138406085db01e203cea0e8fe3031103c623293e30a5e38d40c740c1800e) (ReplayFast.packedGroup 6 0xa8c1528af304ca031c09d805112fe173c1af8ae2804f001c0138765170a2d4c59882e90e86091c12782b101be055cad289f30baa1eac13f873304fa099449780511326102c4bc427f89aa13644f4903112f1055e00385ab170a2d4c174824713da3b3c0ab89f3248e371c31489f108ba168c09d8fcd1a8e535c13e872882af1eac74083a704fa30e44bc40c785d2091c132892f1d99009e4348b531c120cd43148c930346009c06385851c76113c00340c7804e1b345a9907d10d20cd45de80b11c12111c31482471f5a2e140638af30fda04ec48b864b0c02055c71d40c796a641f401382810e864a944ba80c72bf1009e5a9907d10d20cd45de80b11c12111c64982471f5a2e1439c82e904fe00e43f68c5b1092204c04f80271f0a2222156c027013d09fe132826904fe27343f68a61055911fe2ec9198881717740638d4118190f8e2c4814686671c6449e8b311ed634047e4905485c70b8c62a4327814e2aa2188c71916321b7a156c82d028d05fe32c83331f721d6c2f58c2282db140425f8ba2826318e4205411989b612d2085c10b0622002c4e98007011e176c15689cd06a6046433e84630b8a01a409b816d270e18840bf842f09ee13c433d80ff003e04c2188c9cd000e002c15680110216176c89584d513a60c4433e84630b8a023c1a9806902da4e1c0bf832709ee13c4212856901fd0c46003800b055a042c08cc9d313a231ec04789bf03223e0c4b3896f16a61f644e0842705c60c42085c10b06be001a085c47f000e0a6439884db0216022c4b48bd3053248d47b185c882170a6439884db07c6038c085867d246a1712085c08b2bb9038e04781188017179c071810b0015038e0058007011e26fc7f184872255002e26484cb094a274c63d800b08c6023c4df81911af2259c4b78b530fb227344e089d105c6371c1b582231339002e00580e28997132415680068993274c04794de896b13041d98549155a1332257c96d11ce25a45e98d2d098245748a98f6b1cd5129625280f3087512962f38f1301010df6003837d0101127e00385cf0016428c22e44878f5e3f8a240c50d0ae911fe2ed800680c7018c0308a5c88e3000c4d2446784522c0c8ee44658a42450c2a586cf1a86256c90e4463ac12272a078c0f10a5604fc538421d843a28b222ec5cf0b41113e350862085f30be47fc8f6488930c6421fc08704e5098e290826288773f8c219c08f137d109e31e91d487eb0f0c1ef8b9d07ea1b3c2c74241823e0e741d083150481108e3b28fe2882b0ce46e841fb8b6a07ec2d8440f86722fa2204c7b1047a1022205c63b04aa444c7998c8a881312cc9724407823e1ec437784b10751100629b8400880b1e6ca7844038e0a37ac36543ff8f622b5c88883fe88030d2c9ca43ff95ae00d411a8704879f052c1e743fd89ae45821fcc52b23f10f9611d802487bb11843c341b1975a1a6c868401b8036111c21f81e51dca06c2089d0f902250efe38c8b5523e10eee09387b1069d0eae26184c11ed6415a1d2c7a1225505f6293817c86ff126c8aa83a50dbe1a3c3f881e686fb173c5d8435f8f5e44aa1abc52916d10c862f08af68617073c46a42d98e1e0b268999218813b1c44029809c85671cf44df429d8936320c36f91cf03e21fc2147c641027e3caa145c71d127a2d4c2838bef088a34e2142d1f305fa316c93e8e9f0ee1082634e820884ef567cb0b426d843208a453842398c820bbc0a18f7684530ce46b942198d1e082619b8770840b149c87c854a8407000ca4941eb8492012c13341e59e960eec2c741dba48e3dd464941d5823e15c20dbcefd160902fe4b280be82531d0c09441a98e861bd20c4c5770891060639e842282ef0a041ab4149840a1be2099c8cb010103ce1ee808081474c3c0404087874605241ce400b814603cc00580f3015a173c043810b853232f2043c087015a03cc2e780030cb2194405181190c521ee4085872b13a2137c0c889d302a616941ff8e910cfa505c5f0412990da563a079c177139e000c4e98087137e000c32c86510146021c08c89cd138a1c6449e893b16a62c8c8459019213a08e2056c6590006028c0438629015a27144e8811909fe022c3518748815b03cc05680030cb2194405180870252060409995148303000c0c08f171f9e1ee20c0c00329a504ce09480f30006194404394d3025202b432c86510146021c2e789cd000652e4a6881190a423f8cac789d706363c42094c0f3015a273c32c865b0cba458c573824281e7000c32c80a30c5203cc4de89bb237e26ba079c65913a2000c32c80a30c52021c08c8bfb2a7102b600186590ca2028c04390430cb618a405680f314721b9cafb828e81e704640558629025204cc0c089bd137626bc07989a883031c6449d8b231286249c49e8b53023254e45208a1513ca4c2c80c909d0dae2624123822905ca3902099c98113660a2442d41298c5204a4515923d0ce20a3a094c629025204cc4f38a17056626f4174828e826704a438b87b3023218a44388b27065e04cc13e82a11fc65262099c629024212841ce821505b6418a094c7170f6604643148a412616534438c89431276249c59186d928a61dc410a82a1065e1282079c71919aa24f449d852516a62c8c80c8432815b001c4e740a38ca2273405180ad139d03ae80c82191b5102b605680a30006))) (q (q (ReplayFast.packedGroup 6 0x271407987b911a22cb2079c8bd0be627144e9874301c60a8c045800707e204cc4e680f3134d04ce1608b3507922b02079c58509fe25d4257831b08ca34ea039c9d100e6269c3d08329010101ce4e880f313a201cc4e3808102660ae44ba41338f42136439782a51a2607742878081026632542268d6714ca048c813407393a20e94003406f9a5a119c030915514b60cdc82a84c500e601bc1b841b597123672063c1b5018e002a270ca4b0e35137e0c68fe28847108c4df44d3885e4e1a268c71919aa36144a1893b0e7a24145918bcf160e2e6c3bb81f901ca2f2a265ca23146a457c51d4287850e050459f44b585ea485c4ab44a589f62fba075c68f01d5121e3468a5a890b18f49298d3888cb238c23244819682121223bc0fd257911b63f689170c9d11a631589ec88bb1ad431343c1863242120e1c7f116d905e60bc857d0e761a1c8e8876f12d2259c48187f30b6211a470d417997ea32ac5f983c108ba03a43fa883314b61cec3438e1b09ce070c4ad895d12062dec4938c7d0e361b640bc8162838736e43a480bd038610e4541445d8e762c9a1e0c57d0e761a1c22e896b218e405c0fa83c10e8911763438927120a1b640f68c7c88b706cca1444499c761d2221fca3f14464efc51644338c7618e462d43c1961e248a1a1ce4d139d0c9e0a98bc080b7239402d42cb933626641e0899e84c7098c4f5412982521d22129c73d2b0d077e18c928d1c85016e1b28d230595011e39a804080030d6c00089c5008e022c00189d30e3204e44e881df00b504e639a813883bf0a5c605827300ae04ec0ef89c72396272c721814f1825077e5ad9542808f0c644e88303137e1ce400082db2bf2489a000c1df0892011c3d889cd09ae094c4e8800313a61cd414b812706b6000421f8ac10e3214a4295893d128624ec5a98927164610cc0c2848d09523a243f587f110ee057c4df833f064e1dc486380350cfa272c1a18e44886713ec7598c330866271a21fc4ad0a1a15b2000c0470f62273426b825313a2000c4e9873500da0fc400041df808e1ec44e684d704a6274400189d30e6a01b41f8851d00031c6466a893b16462f3c5b5836507f20002023c4d704a6274400189d3052e049c02389cd22c2584427d87352451011e366843f052e135c093804703be2b04256848083bf077c043846d073a554c979443f89ae049c02382970ae61f3c2568ac1087d113e8e089ca8893011c4c741df8746077c236443382b609ca129c127008e0a5c3d4825308910ff609383fc88170a549de43eb88ee26ba1f1c5c3126a0faa0cfc169033d0f4e19d8967004e10ca1afc08b09990cee0478f8285d318f450542c58a0e3962006cfed00190afe11e82be8583056413942bf85424bda156c02916850a4e27d845b19e2151a140c5e5174909961ea836284a7143c8b042259c7e1c620e2c651089d05ce80b822482c31b640b0817282af0a5c24840df80522fe2058c2370049027e129871c8073479c00340298006274c01c802916a61ce417481570e9a2e141278e53013e071201ccb530e720ba401381570e9a2e140b880df149e373a014cb53004e055c923873905d21d342238039039e00a4434824713ea0cd46498bbd01621fb448b8889039e1624303864a82af00a41328281007221a45a9873905d2491c3a681cf088e0a4c0ab8c9301be050448c86070e7239c20abc03916a6491c39c82e90e9a111c14082650526009c1238e6702ad0a4e0138029146e21a45c2873905d21d0c123824f056202ac28280b11b9e284c160827d0f62049c19786e084cb0d6c4348b8516a61ce417482470e9a099414985050162373c160832f05550a4e04f80de8503009c4e78b8516a61ce4174874d013e56d40e2cdcf01bf1ce4123803916a60ba43a69247088e055a04fc03916a6491c0e7873905d21d342238029170a0f4c1438dcf013e246205dc4ab1bd61c2c6f690cd0dc900e65c2824705d209a4014886916a61ce4923874d088e02ec140858500721f3448c88191112181c06f409f96a6491c01388690e72091c4448e670c0e324a01ccb85048e0ba41348b530e721d3405d92471a8e000c0138869038a3eb416280e100722e5404f881710ca0ab451f833505250ab65c2824705d22d4c39c874d10d23eb427f832f04ca351c62e82ab849e39344e289c1077656d2149ce6705250a061238b53248e38ec3008b8505d209a44e38b530e720ba43a680bb248e111c434824707e61f343f6881910920ab4a254265939a00a65a9802704ca000c366815f1082204c39c91f1147e0ba49238869170a091c014828104d2012c156888905560b02140cb53248e1ce4174874d088e091c0abc1571111099615f8b53248e18f439c82e90e9a111c7fd8dc710d22e1412391f102be1fb44098841105a0a041568265050e051a156cb530e7247c49238869048e012c444809f01c20ab215fcb530e720ba4001874d248e111c7fd8869170a091c13480bb0f9a1fb440c88490096222415689d305570cec19e8f8505550ab66498bbd055a3e12140c73905d2091c1608c1b03ea070213fc5e52331055e0e7939707c5009e013804081bf0afc16280e11de9031e1518e00804f2d4c0138f7f1389009e013800716a6037cad28b85018e1ebc39685d51399037e0138007170a031c3d791e7138d031e174824704fa) (ReplayFast.packedGroup 6 0xa8e00384e2853f001c5144299800e273a140c41506ca1fc213dc5f1001e135c8cf426f800e4e044e742618f3215c2023c04713a109061418af8841f18a44fc8a2d1482269451a89871702250c51d89272c55083600389f91e4a27d490689f6840f1cf40204205863e280a0fbc5251a410416082833906d907ce3878fc91cb631441e18c9f1542073ca4881411db63b2c3ef849b2c9d07a634288c4831b0bcc1418c570e3a255c282850312762dec31d8b231e622a0c20a833703190776877903a837b014403341b98b162ff20c7c1cf127a2e1449d8efb08da15dc42a418d831a149452d418d927a24ec5a98b230fce1dba0c5ce411cc1061e2bb893d11ea2bb40a083c3030e524400441878aee24f447a8aed028631444a188a116620f0c1fd83f708820f6453b84c4830707e45e5417d8a063cda01bc0370f8505ee281863914b105be31d82eb12ad05965fa90c682bf1e449d4401785061c6c4a387d9127a2e1400b82f11df6014c443824917fa30fc1e183b5016e1f041b988270446051a00dc2830e36250c450893d170a23d411c83c329222ff4680804b00362352099c87d00a6163422f404d8e222e1477d8b3111ea1c3c16c812f009a130c82c804919320bbc765404d897e0132097cd010b26050c46a411989862f242628443077a316c3e382491df5042e25985e30e1503c63d88ddf090103be11e828081db12cc2f1870281d745dc2be81b1222643ac12a40e38c1a18442c0843908d61f92058c7a916820e1c1cd81250161035e11e82950735031e80c87f102bd03061d98bfc816715dc0d88276814708f4248408f92762f3c4a189271ece473c6b4902a81031c7449d873516d60a2c5384073852a4cba037c14d0ba64b0202dcb7b0072016a005c1cb1505001e039800300de002c4e8808b0146271404789c113a6001c4c780b312ea26fc0c88ea31c45001e003806f939a077400589d0800f01cc4e280b312ea001c00589d107a22704086808b0bba03044d380ed011e1e2c4df819113a61cf470b846712d225b44b78bd311ce1f647a48f1922b635ac8aa808106de3c4c16f826100de271a060c007001627441e889c100e627140598975011e04bc4df4073801601ca059c00b13a201cc0ee89c5139a030406389c701ae1cbc26d89c3011639744e4817b00162744039808101664c444d340d7800e0304005892d138627443d189c10f16031c4e381dd139a01cc04789bf13a61cf44e2849b0116385c0fb826f12d625b427e8501124e239c0be837e818f030400589d11f0e0df2060c00b054e01cc14f89a70167000c04789d302ca26fa054ce1d030d025625584b10f6258745608b4d01de04945c981bc810f0d241a5803506ee4334202405584760ea201dc2a11bdd00e64a288e712762c8c1024027a392436457e400b8076015401382990f5e00e44e38027012a00ec02a800b0f5e001c5ac808f2bfe0a640548273010e049402c955681530c5456083171d6610bc0c780a9005e51cc120400b812a002c601803b00160a6404a87430006038c4ad948b05b6272c4e185791751009e013803b00161d0c02a800301c6274c05980c109b20a7c003808f218a26fc0c889c7138602bc4c7863d078634cc0fb80eb0a12141c07887008183000c013809513a6023c4df80c11c76118c96189c08183000c0478191137e001c00580b3004e02543a180e313a6271c4e18975138202bc31e84271a6607dc23392c312c21424283867d0fb245540608c7b06d503062ee930709a60f8a059c9cd012b00ec02a8095000d026631092c90e1100ee02a803b0f5e030404c800309910266005802700aa00ec0c587af000e023c2ea8e81137e09f404c92791c7602d204cced31dc204dc9598ad48077002c02a803b01321eac06380070baa3a043508ee105524e2405940c780aa031c04cc08f00aa009c4d3809909b2000cb0182a701ad02663a18003139a038c04c808f283a271c4ba863d00a207a201dc9a70006274c01d846307a500ee02a803b018f0e9c003403b804e015400189d3000e023c01d89bf134e0aa42638351083102b615a89b4804f002c00385cf01ed002e3a180550006274c26a8119122a0c8400580c70216001c04789bf015a0cec4b38027134d02b633e8463276a02b40c181f2823301540dc874300aa000c26a810b134e1d0c02a800309aa042c0478119104a26fcb018aaf12ea2734123800313a6014476380030e86038c4f6863d01323e6208cc74300aa000c26a810b011e1ebc13d9603000644ac5e6410b96e6042a079c16f041a083c72240558006015205fd40f1b490246080809080ab271404789bf000e274c27f8055040e3f8c0c6808b017d0156045805501e6271424f80070b9e274c3a180e309fe475c70f40f380aa27143a180e309fe001c4e380f3040e04ca079c0f3138e01544e2874301c613fc08c8133938634cc4e64119811e137c4df40f380aa270c4e389c509fe03cc4ad8d2d154103ce3a180e30e9a001c0478825040e224202ac00713a6015407987430216023c21140f380aa081c21d4055811e26fc4e280551efe256c696802711c6231c12785f309fe022c08c8c6c80ab01544e989c515ce001c04580f3040e269a079c97509fe273424289c680ab22f4079818d0266001c02a89a68267093c4e98b2d138903ce45e874313a6)) (q (ReplayFast.packedGroup 6 0x12346e192010cfa00141ef8cd880fb0c7c003823d0532269c42889d100ba271415581270f6202eca6680df137d01764e8804705b60a6429f8719127a2d4cb23402f938e0a64428831f000e09f403e802f024e046c090839306f20e3c4e2808915ae11fc6e18b81094100be03e89c70532214418f8007005e271402e8089069e0cbc18f8007047a0b6c01882990e3224f449d8b531646025c4708b410c52011c3a589d0812f0c7c003823d078e370c4e5867d0d52347c4e940898062270c14c8005139a1c6424d89431142022202ec03113860a640028719127a250c450805d139a126c044c3c307f50176003839105b60a644d387a713a200a411289bf13960f1c9af402f938e0a6418f800700ba08c40178089071100be01780330d4d0226003831f046200bc01982db05321ea41bd89d1083608944e5405d85b60a644e3800701121ea43d8804713a201744e6408980fa001401889c30532271c4d3831f000e025c1c6823d01760cbca668035137e100407e89d3011215c424684b116820f0c4e883fb00522272044c2db09f6143c86689d101121c1204bc299139a0b6c4e38719127a2d4c04b80cd808e362c4e84097812e271a058c6810db1025e0038309283a00c44e18299134e273416d80938126097c23a407d85b6271c18f800704fa067c11e89cd00fa0c24a0e8169033a04ec049c03113860a644d38719127a23d45c283b704d2014c0258f2b0f82079a03ec29900bf011c4e8805d8c7a4202018c29910a20c7c003827d001e00c402e89c90bbe017c1c7819e80f70c7403e405d80620a6403d89cd10a201744e2800313a6269c00386870e3224ec591837d237226fc18489d080630a64428805d0116001c0188121020201ec4e689c50006274c38c893b128a2c8c47392590a96272c27d8e432bf100c614c807b139a214402e800313a6001c1ad805f13921a1c01889c70aee022c268406f82ca272a018c05f00de0a64428831f000e036418f85eb053201ec4e6800313a62724343885100ba2714007808b19aa00c43878ca71a29017e14c885100ba1c6449d8bcf00be0f541af405f80060a64428805d063e01ec4e289d30e3224ec5e785df001e09f4018805f1e9101be14c807b10a201744e2800313a60c7c007827d00de1c6449d8bcf0126177c1af80311e920f5402fc41f00be0eccae88dac8127000c14c885100ba2714003807b139a274c4e38719128a239c49d8b2312862414493893d11ea02ac4d3828906b6272434392a917363bac0458d850eee03940fc818a80df01bc4e4829910a201744e289a70006274c38c893b164618148dc89cb13a214543ff406f8532214418f800f04fa01ba048c6871b9501ee14c8851063e003c003827d047a17c494e82be80d700a44df405d863e003c14c800704fa049c26b805d012e01ec25680b100d6274c3ce8389073a08dc066935f065501ae3b28093053201ac18f800704fa01ec02e84ad0162003c06780fb0122166a07dc5df0b91033e18f800f09ae001c14c8c0f00be0992049c31f05320174254809302d20fba049c31f02d20c7c007800709ae0a6402e827d024e01ac03d84ad0162025c021859b01823b7a02ec851063e001c13e800f09ae303c093805d01f6468a02ec4d7001e049c04b8185019e0172048c5eb029a067203dc4d704fa0c7c0078007024e303c07c91a280d7214418f8007071a31d41618477057d00ee3d3823d22ce19a45c08b41007500c618f88510a7e001c13e929100d600c408d84b909760084229800f00f603ec02e808c80f7214403d93d509f101ee13e807a80d714fc94889cd10a209f4035809308f6064c15c89c3097a114c00184f913a636bc29080910911064e049847b091a14fc948806b063e21440078cbf04fa000c4e985212286153c27d810100f701ec27c40938a7e4a44035831f10a2001c13e84b9097600d40c98453001e08c490084170676024a10ec21d14750e9e4ad8969074d100e08f8ad681df1ec407743f78a1a14441f287b11bd61c34a66949e862f1ec4299811f062d0f8e255852f0ae10f662878bb287a72c8401a43d1896633da168c1250add082e2f284030e0a084410582d08793068c85041f583ea3dea1d4c5d312190e9e93e9112872b09d41ca82728503001c1ba8386829f2c8c5b58280818b03140a78a92874b27cc23489f0872f0bd4541438d90a20eec18f4349863e1e741a48231071309f483c8850870f292414c43858e3224f4598909286ff1b6422086dc8457048c288856c81cf039c2da81fb233905ce0b9822a8273148409c437d8e7a0e5a1bbc2032af905e63168178803f007c54643738e86011c6ea436f8e86011c3a6436d8e86011c61d429388a60a4a024c0491e71063639b818c85f31c3c17c436b840640420bdc73702f505be39b816e84730a0c11c4351863e0e22171c73905c50aae14182aa81b317ac06c434b8d560e1214fd209053d0d0e38c8cc1091224f449d89450a0a140c5a98b2311ce3fec1b290f91f190cee6d784f88017126c087881f10421f84004848f07f63ed421e868b00150ca639e87728643011c5df4007800e55d218fc00706850c6e003843e862f001c1c64315800e4d32178c00729f50b7e00390e88583001ca1142b9800e1372157c007055d0ad600389f48553001c3dd42a7800e28da152c0070f6d) (ReplayFast.packedGroup 6 0x1c6449e88f5015a001c087893b1646250c49389ed143627f450e847d1f7e08a45b5814d8432005c0838a7082571c6449d8b231286249c49e87f3170a23d408d83a5040a327c1e181cf05e2111c090c13311a9046e2c88143118603946288a0081cb32ac8638681239e03a4072410f807a132a019c50f138e080438c893b1646271c18787610c5224f447a858f0b2200f409d827321c6043ca74812b061e1d8402c807f0ada115425b8675006606bc07a410f810a0a8a07ec1f9063501be03780a7268903ee0528b5a81e31c4412282410425039e33e944281cb07d456d40e194760cd44f040df9636165a05dc0bb1765036e4ec83cd19fd03667b08f1b0edd033e51186ed145903363f98623232d02ee3af8b81055102de4fc828d134902d61c38a4b0569027e47b8b7b10ae027c2c8409781d247da049c5a70276221a044c125070617d2043c50d1d662b0411d86570ac60e8a03ec197033217c4009406f814a38c2032c1b32a9e533460a405f829a01760b4955c8077049c9f094cd00620c146444031a32210bc9af9630805f1a3c24340299512187a005c597039a3f02002c041063e001400589cd0bca001c11e8031005214fc01d802f0cfa1c1c02f89c900ba3af202fc0290a7e00c401d831f000a002c4e685e5000e08f4017867d0e0e4b4c348861f1395017601d831f000a002c4e685e5000e08f4017867d0e0e11e49cf402f805200bc023827119a60a6201dc299005e00a45fd86290a7e0c82014c299005e2744023831f000a002c4e68007047a269c428827d138a0aac3d8849101de0cbc9af941d137e00a44b38e070cfa09fc3148651016a076c4e5895b0c12215a017c00500162734003835b1e7e198c60b400b800a00c44e18299134e0a24003835b0d9a002c01789c50e3224ec591800313a6431c4e5803b13a2196402e8cc1065213ec16089be80bb00bc045403b85321c6449d8b23174e2514473893d16a6126c39a805f06e63fec70385270d1e05f47c6402f853221440038127000a269c13e803b13a60d24253804713a21c64230879d127a250c5a98029124e26fc1a3839d07420f7410a802f0cfa55ca01dc00b0062001418f803b13a2017470386872772272202ecbf5053100ee14c80070016001475d806e80170014003803b094e001401d803113860a644d38289063e05c4003835b138a1c6424d89431276251449388a11646239c0458cc1177613ec05b80db021e002c0af88211392274c3f085d3195600244e583fb0cb2469a01dc03113860a644d38289063e05c4003835b008e274402e89c50e32126c4a1893b124e2c8c02f803b0081017e14c83430081017614c89d1065e269c428800704fa049c02e8719127a24ec5a98029164626fc02f839d07321e7410a89d302ea366c4e5405f93a2011c366800705b64d7c3a586292a76000c21789d31952187a02ec2990e32010402389d1134e24f45a98ffb12762c8c01480e9063e05c4003835b00ba405c0b9833f10e6213202ec76d13a2269c49e8029137e250c493851d053221440038127065e1b3413e86d90dba18a4a9d805d073253cc9af405d891a27444d3893d005226fc5a9829910a2001c09380471b3600be16d8391195e1d32002c03113860a644d38851000e09f44e38005005e273400189d300ba049c02f832f073a0e643d48215008e274431e80650e3201f44a1876d20d501f64e8863d008e0a6438c8311127a24ec4a2849711ea2d4c59180cd06ca097412d825105f612542c88c5b01c203943f7906c80bf0a64428800700ba049c01789cd000a0c7c13e805f0f52592c10a82310a1e1d8c3148311091a0f6c95c857080bf0a6400189d3008e2fdc14c8bf50006274c2958299005e273400189d3008e269c01889c3138e2744032831f02e2001c1ad8dc900bd019614c8bfb07e5017e3b8868f16e21fc44268a5b0c7a05cc36f849715060bec840405d853200bc4e6800313a6001401889c3138e269c144831f02e2001c13e89c50e3224f44a1893b16a6249c591805d00be011c4e887730c7a30141f983730a4e0a7462d405d865e017202fc031138600bc4e689a7138a000c4e989c701160a6438c893b1646431c3a18943114224f459888f503e62fda02ec719128a239c49d8b231286249c24d835b007633045dd8101016e036c1cc821506221b74320863f0d1e062a01dc5270a4a1dac3b686dd0396405c6bd8172805f269c4e3829910a20c7c003823d04fa001401793bb008e124438c893d16a627441f98b312bf20eaa017c9c705321c6449e8b3109f600c455089c2800b0a644e389a710a20c7c00382db000a00bc4e685d9139215dc01d89c50556049c02e89d300be011c4e894bf05321ec409380650a3a15c425594cd283a29a2032c3ed0531017e3d88b41063a0c245c08b8b096253f47a9918501e101764288007024e0d2423092df0956021c130403b800e017418489bf00820a6401889c30e3224ec5918207139215dc4d381f7213a06043f887dd030d00be16d89c7000e00bc184941d0532269c0188093138500be14c82db00be271a002c2db0532271c0178005139a017c0038309283a26fc10389c90aee272401889c3063e05c41ef8889169e22ec03289010d12039a002c9c7005e27242bb803113860a64428800706b60c7c13e86cd047a01f479f803b1682)))) (q (q (q (ReplayFast.packedGroup 6 0x14fc3a18719127a24ec4a388f516622e1459187d9019a1c3c3b3876902563d5c14f90910472408c16c812f0fd20ef485440cd8d1e1a34343812b1eae0a7c38c822900fe24f43f881e7170a04ca026c0490c0214fc3a18a1d016e26dc003871d127a24ec59180cd228a04ac513804d0aee2c7c10481dc819b287438e893d0c0214fc3a1804d0e3a24ec5e78f67164624f45c28b31045204ac513869d0aee07743f887eb0fea22241b18809023209240de40b780920166187850f07b20164721861925f501661ec86610235012602489d280a70c4469b82210289012614c804900b2014c38c893b1646403c50d956b218d014e02c83a5009214fc3a18a2f143a038431b8635145e28742bc89e104061c645fb8a69127614ac294824b164633fc02980b681270ef452e40598092016485c89ca80b3012410189f3145e28744f080e10af21c645fb8a69127a24ec2958529049623d4591858f19fe014e1de869914b9012600b853f0e8601640418049146a28ec3158a22809301643a1853f002e020c3e88007074a0fc4049804905321c7449d8b231286249c49e8b851662286c23e873b0c6218bc8a28b6b043229c452d87f1211e014c41488b304d61274758814680930a6438e893d170a24ec314853f0e86190431f8133013e1c4428788d5193a012204fcb2316d609b2049c2990e3a24f45988b85145e287431b863502420eaa041c2b101060a62042c73b127a250c49d88f50fe6249c59186c301c9020e4e989cd010609144f889ed13561bf42bc8143013e243c492896901c9020e4e683f1138e021438c893d128624ec598892716461b6436b91450436424c003808281231cec07240859eaa1c64003893d11ea2cc45c2823900fe1c3c16c809d193211bc2c7407f8e3224f447a8b85047224ec5918b310d1e1a34114802f0fea1fc408c80530096079202cc29907b2016418787431aea01fc51a8a3b1446083c8e5813b21c65064139407f8c520164158801700fe09144f889f313da27bc38c86fd012224f44a1893b038e024a03fc3f1139a55646ba86290a7e01fc1978339066e465c0ec8025086a1c644a189270dae1b641b08083811e070a03fd5590a7e1c6449e894312762cc44938b230dae1b648a290992126086c0e1405987b20a646ba850f0c520c3c00b80cd13f228d451d8a230e32472c49e8943127604ec47a8927179e438c1398e1500b201fc042808307660a6c4d28d37091a15b420e851d1ec503360af8f1b048a27c44f989ed030a1c6419780cd1279057e314801702be27344e5898f0d0245e20c2cf1b13e22fd468f415f9aea057c02c814b21c5057e2ef814d8536003c9e04017802e0a62095c50f02be0534299852f056e00a401a831316ad00de2bb83f4802f274c00b89c080372f3c1eb84cf006e11d200bc0170256006c08381908257273400d833706721c64095893b1286249c49e8b310309053635b86b5121605320c2c9c3138e0f0c8d4887d0fe205960f381a682571c6449d8bcf127a23d4346876d005e1fc44e389c3078611d443e8f8f03ce04aa00dc017003605945fa8cff020e26fa0b2c6590cfa188430f94d7026a3ee200dc0170036059438c8943127624145918cff0ee21ddc4ed870f0a3a057c7e24165802e273400d853f0e861c6449e89431276251c47a8b31124e2c8c3ec8cff0ee20b644df850f02ca42648a2817d015642445328283176626b20bec1a722aa19040bad0030db9059616c870f07862a841708c5082bf143c0a682b70235053635b86b5006a029c27c842f0c2e4d6207dc49d22aa1b7a00dc017139a180400d80fb138d043e4df873d045103ee38c893b164624f443488f5138626fc39e80fa8037271c38c893b164624f459888f50036270c29f8743078608a4260870f05b2327c0878c5080371c644a387d9127a2cc447a868f0d1a14fc01789c3003609f4002830f04ea010c23a401b8786234c3f8874321222fbc23a801b03ce142c4d380431e5610d4435412b9e963142014ca650051046e56e842f26ae58c2087c87d0615041e32c855b232210bc9ab4017802e272a07dc3c316e20864114887d17fa00b452d87f103ce21247958c5103821c4c1638f4a802f274c14c80172172273205bc2a721660bc2049c7f3124e2c8c0724033945e1cec50e85790235005e14c89d319c6272c2878017069a1c644e6893b164632ac863832f00ee1d849ab843505b603a434080331286249c1ab80b7135a27a400381070432296c541887d00a60ecc04940b78e3224ec59189cd0a1e005c1a690c7065e01dc3b09357086a00cc4a1892706ae269c4e08cab218e03a4340814c80ef2d6c3aa80a505a500ce14c8017006628ec16f87191286249c5048a3513f20c3c1ec862916b607a49dc91db016e11c40218057011e2ff403b898a8067005c38c8943120a00ccaac80fb0e1e1cec5008bc3144903ee38c893b16460c3c1d7832f05a602b607d83d8806700cc00b4077876a018c03b4033861e0f645ad80a504664ee48ed827300ae0aba00bc2b10a7e1d0c14c803305321c6449e8b8511ea02b4003810f002e1c4439d8245143628045178efb0035005e14c8007021e005c0af411b8e3224ec5918943124e24f43f988f5023629a41028c9f04b211d200bc719127a23d40568007025615e44f88a01145e005c00d415f8532) (ReplayFast.packedGroup 6 0x19c872409f8ca61dc433e923e813b005c04d80070e3a251c3ec893b164624f4434803300a6194c30086cd0b561a8431081a3013a064415989c1283a3e0c04f8415269607c44df8d09134d027e4ec8b49135d027602980330ca61a8491f409b8066014c04d82b30066014c04d871912762c8c71280172b21026e329806f061e2ecc93482d680ff13f416740538532272c4e9801700fe014c4e0873b011655044b48bd316f61c74a3882812b7d01fe01980530cc6005c7e38cf302760ecc03f809b000e1c7449e893b16462f3c4e08b851662001c39d841501161dbc1b289a70d2e3d2462f81eb1a91026e019866319e60ecc03a8017016a1c7449d8b230e76022c71284a51765014e0298298812f15e431b809680a7014c4e94067877a4712029c9c1138e014c033807e812f04fc2c8406780661b3438c89cb128a239c8ad893d166224ec5e78b2311ea1cec2bc876f06ca105434b8f491112396c01f80ab1a92314408681b50a9d014e00b808a80670a6401980170552274c029865901422c243ad80d100ce27ac4d587c513aa0c8c6da81e102fd019e00b82a90066014c04b867d0142001c38d893b1646019c4e940978cb21d6c58480d10c42187c0eb8354805b1c6449e88f52552250c4828b9b124e2cc429285271f9200b419981ed2bbd024683b816280a727045fa89c7012201fc4e68033002e0aa44e993110e322514473893d170a23d45bd80530eee026c8ad89a706720cdc11c8e4080a71c644a189271dd6001c49e80970ed6014c4d340978a4e149438c89470fb2250c493893d1662269c7e49155214d02464e68719127a25144a388e70fb2271c5c288f513a61a3c346807f0122001c4d3805304721d9c3b482d924d61b4a048c033002e0aa498840839ede2a9203fc0171389019e67f87c5137d00ce14c803300ce2fd44e98f1b1f05019e019801717ea274c06d837724b2080c0ae80d913c1014e47a8b8504722cc410c841521163f24793404b92762c8c4a18927127a1fcc0484033802e0aa43e280170552012c28a851326ae1d7402584fb002e1d0c3148033004a078c9ab82792312010c13e8c3e8097005c15489d30e8601fc5d98763000e0b6c9ab871d086a24ec591809d000e1c7449d8b23012e274c041893d170a251c3ec8bcf166223d40198493020a3d247e48053015628bc11c81e7013e03c4401804b00cd02ae290873b0c6e053c62d407f802e1d0c3148d7500fe00ca04eca0b143a496450d409793a63c6c12282630edd020e1098f5507d62e0a019c9d30562269c00289c10e3a24f44a1893b128a23d4598892711422c8c47389c70066020c4e69259139500ce49086a50066396c7e48d030a420f8203fc017061e02ea03bc097068207f407e4069848e0b741738c5c80a7014499b80cb110d01261e18eee802f005c14c40298cfa03b416a4017805255dc00b4029802e012401489d28093160c00240298052005c6b6820303221c7449e893b170a21a459187731f0652dc63b858300d24122014c0170052198c3d285cd065a33ca014c9d3005200140298d510e3624f402482b31cad01a616e81b680a700a4002871d002e0124a0e80530a1e24f45c287a50ebe0b6c1a840538052001438e893b00922c8c00b8f830cfa176468640499ada005a014c583002d00668499002802f006400b8029000a09bc1ba80b480530a644e98b1300920acc1a980190052005c7c18e250cfa147432c86210c3e156c217843103ae009449880c90186562c09a80ff213e01a420884130455012600c81070053270401489d31626118c7c1402993a6006402480292ab227244e6871b128624ec4828b23228a1e0c09e852919c61c6c49d8b230432272c4d387f521ca4da2014c50f061e02b41ec82d3123600a2024c017003201244e6834d13961c7449d8b23218e0cbc03b40498ab60bfc09640298cda153200cc9d305320064a3689c7138200645fa810f05662734346868f0fe200a412780070e3624f45c2807f0266079a014c10f002e01244e6802f10521a3c346850f0cfa0fc429f8719127a250c47a8927013a014c0558029000d014e3f888b303ce03ec1e2838500a6165a014ca650052008cb12409d939a043c287801707e214fc38c89470fb2250c493893d16621a3c34687f1116600bc41481912122471c07d83c5070a014c06f401980320a6202cc37f02e900b652d87f11506079c1e2929880330ac4024853f0e8600644f989ed0e3224f44a1893b11ea2cc45c2890516462f3c016812b00b227bc00389ab0aee4aa49df9593009a027416c88d5075501363b883f9030500b60958f24803301243008743009a033405b80191362001c38e893d128624ec5988b85124e2414591914502562864016870f013a564c0d380e108da0bbc0e78b4a81c3111422384c0805b1c744a18905027a24ec5919145124e24f45c28b3116d6086452d87f521ca3bec0d387c303d63dac223818e803302dc066804d00921c6449e89431276249c4828bcf16462e1459888f5002e0fc429f91450256006438882d9000e005c1f8853f0e86269c11c8efb0fd205f446a8807226e310c7b5806680332c8c8a28b3116d6086401687f10fea20d44598165003221f424e83bd0dae3ac42c3888902c643945cd89b2819b013402480170d0e02dc066812b14310336346868707e2)) (q (ReplayFast.packedGroup 6 0x5c0944199802e4afa0cbc017077d064e00b81b0831f005c925418b802e0fe20c3c0170411061600b82288307005c10c417f802e4b820bec017050905d600b8c5482db005c1b240af801202ba0b2c0092bf1045600b811482c7005c62b415f802e139a0aec017075d056e0049264829f0024a194149802e386a0a3c01723f9051600b91f0828700245884141802e313a099c009284904be00b8b82825b005ca45412b802e422a090c01714a9046e00b91f28233005c8f04113802e2daa086c0171865042600b9016820f005c87c4105802e3fea07fc017222d03f600b895681f7005c52f40f180124102076c0171f51039600b8bd481c3005c73d40df802e222206dc0171651036600b876e81a3005c3b840cd802e184a065c0091465032600b8772818b002415240c3801227da05dc009137502e60048988816f002451540b580122852059c0170e9102b600b860a8157005c3a540a18012268a04fc00913c90276004859a8137005c324874b039a164204cc7b1268a1c0c38284ab1d89021600b824b07f240ec3fd8a5b115e1f0c21583b08107005ca728e2480e318a471d86a10c42187c03885d725a6367c04c40718c4201c438281ff047d01fe35086210bae12cc03f870702924b2203fc4b30bae1c0a03dc017081d016600b8a5b005e2e24741402b802e00ac80b805880d3005c0594067802e044a031c0170e3a250c493893d166224ec5b580191d12011a028c299000a271c4d3871d127a2cc45a98b85005a2cec031806700a1018e38e893d0e26018a033c57b058a29dc0dc826680cb322c63e911303f240ea031c01711ea2cc45a9888907e647c412490552bce1312030c0170e3224f459891ef12762f3c67a83df128624145c28b53077e0a24a488061076a1f040318c5b05f207ea029c01714d2092438c893d03ba35241b14051802e1c6449e8b5307e60efc534824920aa44148e2404b89f60f8a023c0170e3a24ec5e78b2307f2020200dc307003501163d886a10bae12cc6c383b900e208d40128eb3024a10841f1890a805b00244e8401f814e0c5c8168eb2802f011c004c017183a002200dd4cd073d002614c800313a6014c04d801b002e007c000831900121ffc6098c230eb1007e00f809e80372734029801b1c7a1c7449d8b232a52005c016831900121ffc609815b075900b6029801b1c7a1c7449d8b232a4e007e00d80531fc6005c0048659005a304c28989bf00ca10c400f402d810a26fa00dc00900d2027c029800500121c7449d8b23003601fc04e89be8037196400b85d30752304c5d8807b0ffd00264e689c7002e006c022829700020c64016806d00961c6449e8943127623d44508b2300a2422c4df89c3203242741e1849b14b61fc41fd87dd00120a3c76d923a80a31c3c39e89d7193e490423a404b80a62712022c053005a001438d893d12762c8c5c289c5137e081c4d38efd203242748458f2705ca050c6a3402d939a271c016801b002e01140288001052e012a028ce4f127a23d40284045805a006c00b82a1008a0004025cbc1181604ec02191cb08ea2802022c02d0562001438d89cb0096269a016c9c7003600b40418004805b01fc158801b00a6005c1ad87430e3624f447a8b85138a020c4c789a70282011403389c901721a1c0168cd48107005c18481df178204d406282d680cf299400b82c11bca144c0328024808b005c1849628803727344e3805300ce011471e871b127a24ec4a288f516462f3c47389bf138a25d41039019213a422c3f887f514b6225c04590230212335400d918703ce020a022c9cd014201140338e3d002e271c4e5871b127a2fd43f9873b218e1a0419783c915b502864e680671c9e24f447a8045138e01464e5894f134d011605089cd00ce1c6449e8b31138e269c4ba898f00a20a1c2618713008a41da050c01706124c4404285150a2600940d98dd905ae0e04239409b964a1c62033c0670136027e02980052a69012e49e88f50c561b0c025409b80a6001438e893b1646026c1f8807f138a27344df90190e7a0df484e908b0d0e1fd444b808b000a1c7449d8bcf164624f459889a712ea317c8a991868137019c04d409d8e7a0df4129876d253d026e38c893d1662271c4d3833112e901fe03f8085802e0c241c5407f802e0c245c74053802e129c0294069802e0c64858406787d2005a029c0171cde273402989d3138e001438e893d13961f2c4d38579157e0212029c50f0782005e001801680670abc1ca40178066014c329806700d201fc00b89bf1fc617946ac4091826a071203fc65301423c4c2f18ac3085e535cb1287591539019e033829880d300cc029865329e6014c019806f26ae3692033c9d300a6180400b809b013a019c0c889c1000e2714159871d12762c8c49e8869170a3e0c20a8b7113921a7452d89bf108601a44d340679382027400b809b000e1c744a288e7127a2e1459888f500a6180401986cd0e86019c3878711138a027c3b4876b13920cdc4d389c71f924cfc03f93bf15063b2c4188090813f005c4e280530066194c04e809b000e1c744a387d9127a2e1459888f50c021b343a189c9138e269c72d80271f923b2c94c8afd086e3fd40b6406780a600cc04e80170136001c38e893b164624f459889c5082a027c4e48337134e492c3fa89c71f9215dc79388890286) (ReplayFast.packedGroup 6 0x55944ef805113e1008601689d3137e008438d893d12762d4c025cb2300d6044c06389cc805327344e48179139500860028031137e1c6c49e893b16a62c8c03080290056044c02580650ca200840314065800a19cc97694d70796114422b861f013e0c52025c28b00d6272c032816f0d320202014c9bf0e3624ec03087b1164624f45a9803107e20264259802b0516044c032867d0052042c3148673046a066c09285110842012c48540659c0e3a140b789ca80c3001438d893b164600c44df837d0cfa272434880611396194430f842f00c70f2c9764061800a272401889bf0bc63dcc38d893b1646060449e8b53138a3ffc84e818f14b605ec4e540538d0e0132028c0db0e360b8c49e893b128e01445a98b230fb2475488991c9088e2462028c335028d00c6018802c807723d406f8b23179e15dc48295930496062c164818100ca024c0424031938e274c4e485770e3624f44a1893b11ea2d4c4828b230136064c4df806b04ee00ae28482ed06dd008e00287b11c760a5411e8095010e075400fc6291c764d14384401b927a24ec5918943120a271c4e48b53032a007c4e24017849e00160028298800f046c0c18046800b269c0168003000a001c38d893d16a6005c082802b05e605d407d844716f624ec00d89d2802f005c002802b05e6001c0ba871b127a2d4c07d8447170a251c3ec893b16462dec51d91b902263cc403d85092c0e0cdc011402b800a2702011c19f039e1fc40bb881c801b060c4e040058532000c0168005134e274c00680530076005c38d893d16a6041449d8bcf1646250c4938b31098e00ac4e189bf131e47bc0c58091032e011c0178c5b0212381c0b080b1065e18a4b108031014e008c22d403b80a60184006853f07e21c6c49e8b53020a263c0cb8062801b269c4e9803b005601442e993b700c2014c0b8853f06b60fc438e893d127625145a98b23101e04140488115028a207c006806700f225d201dc9a713a6014c028806102e20d6c00b82ad0e3a24f44a1893b16a6249c59189bf020a024401d884f02e602c6a9d80b1139502d605a89c4816f04ac52d94c7150500ae01680050055013632286d9039202aa015c9a71392000c4e980530e36013403080db056214fc1ad893d16a6051449d8b23127a2d4c0828943120a249c048868701b203a443a833f03f2573c0154091820a04540a28a8280770a8401d9043060e58a2035c52b067a0ca2030c003005a27141ad89d3000a02ea029c9cd002f001400b401f96a63ffc84e8068802f000c14c8051002e0244035806100a601540538051003e1c7449e8b3116a602dc27d8eb302b60dbc16d822e816f029c29985cd09f2122c0aa865100be01fa030c5cd00a603dc08e85330b9a12cc26b822b0ada19cc0a88eb280a7014c02ac5cd01ed014e1a58052803f01540308345003d01863d885cd15ae018409280b680ab1ec42e6812701de0184061850d00aa3aca061c0a70a660c5427c840704ad01863d885cd15ae018405bc6730e061c1425883e480c31ec4288830707c60f4a029c5cd03a5006e0899606802f0a644e989a701c20ac404880510036014c00b80b7144a27bc179828b0e3a03f449e893b16f618ec5a9811324fa0b3200bc0170186032c38e857d128624ec0908905164609240c28064802f14fc2c286cd002e1c6c179893d128624ec4a38b53170a241459187d9028a03ec1b6818700f6111c098891900c2044c0cf806d1f61005e4f8828b0e3a15f434880e5127a250c49d812116a624145918bcf04920514180801718b61b542dc4061930624640e7817680a7006c070806f00a602dc4f7871d16f6069a029c09100a2038400d802d0ca24f8483f80350a6618042c286cd03561c7449e893b128e2d4c3ec814500a60a8c0c6806102c603ec27d8507123243f4080819e80c327a44bc811300c106ae2c286cd0bc61c6c0c680538e361804036893d1276251c5a98b8516461f640a289c105e603ec1b6818700f6111c48c811305f2014a0c6c06f127a2dec598818d034f0b341978df6831b25e40d68c5e826712cc13d401b9392014404880e10932006c075c2b106b603aa077c7b118ea049c1fe852f0a6608b2075c71d12762c8c4a1890501d5006e07785e500364d7c288867307ed0386035829881331ec42f184b30ca202641e8811f0a6608ec0d5406b934e01ac016409f8a664d1200dc23d01de1ec49af820b0ce604941f1801a8133194404c40918532271401689d300a2027c04880e1134e272c0c689c081c3271405a802c817704e438e40b5816a274a048c0911de5013638e804d134d02d638e835b0271027e14c89d3138a027c016871d128a239c49d8b23127a2d4c59880510b0a1b3427f925700720dbc07081d1016a26ac08d817d1232111426040b5927a2d4c86b8138813f271438e893b1646027c1ad80b50272069a05ac71d127a2d4c016806f09fe0dbc16d8da4813f0d6c05a871d013e04cc09c80ba82671c7449d8bcf1646091c15680b70266133406c85ad0241027e09c809e816b26bc05a82ad13b103ae4e580eb131d06be0458782834f02dc0998255019505ee0b7817b150501ae38e804d80d624f200bc0170099068e00b8bf6801300241064039802e00e202dc01700b5038e00b80e281d7005c075419f802e12d20cec017089105ce00b81728253))) (q (q (ReplayFast.packedGroup 6 0x3c4e9800114961c7449e893b16a6002400589c700022704af480539646272c025c113030a05f2022ca4b0e3a24f45a98009008a002c0ce4045802e292c38e893d11ea24ec5918943120a2d4c5bd80090562002c4e38e3b1aa244cc02d809b0a1242944e489cb03260e9a011c13913d5003e016800f13a600240058e3b02e2000402d8719127a24ec47a8b5316462f3c0ce802313da286c4fe818505ea43240be4023802e141c02d80bd00a5003e004801f0046274c71d80871aa217c400784d7096610941d982c307aa1c6449e88f50b1e28649108b1e804700142f8829b001e0684b1f8025010e01bc0258132803f07bc00ac0090017228c0024001800a00041938008800300b44e38005002a000438c893d1386008c2848017166223d48f783c306b6002415889cd0c7a016c7958067001500560168005001201841818045002a007c0284061805a00140048303052e028c028c71900a224f200fc01f02ad01465a9805100570014004830300de3692004c0030011004e16d805a801300240158013149500764f9828d133d004e002800904fa0184206802b005a004c4e689c70c7a0072030c02b13a6004c4e68f2f1391012e286852f085a13e2015c02b001238f40028013137e274c01680010e3227344e1893d127646a45a98b2300d6031a00dc01b18820a44165402b86b6004c0b880610a7e00ac4e9802d137e273402589c70e3201cc31e810d128624ec1f8805b0a12141c4938b2305d640645408a830db20c4445a868d093901ce00b89cd005a271c38c863d021a24f402d85090a0e23d4029cc25001500ae0b8835b002600b44e989c90e3224f44a1893b16a6249c5918143137e00ac0c089cd0d0e014c08a80d115062a0477b86dc80b71c645aa80aa804704344e640138012008c0098a4b04de021c0424023800a002402d8e3d0002018409387b1002a274c016827d004501861ad871900c200b202dc013001209f401dc00502d20f3a00dc0a1052202e2009c0050012004c525826f13a6006c01ac5e50dd5006e38c89bf1392271c49e8943127615dc01d4013805a0014009801b0f62002413e8e3d13a6000409380150047007c24883a105b62b041978293096231640d1401f800a08d411d93e31d6600d415e831480270014205823d00361ec4004827d00e6274c00f8013096617c402d87188027001400d840b00e6007c00489d3047a1ec413e80130e32025449e894311ea2d4c48280ab05b64c2406b811f29fa0d645c9821100fa022409d8d510b22511200fc005047a1ec43148409002602540118533003d01ce002840b047a006c3d8800904fa00041dd80a3065e0b6c560850d09620c5428e8533003e16fa02dc93d12762d4c59180ab05b6016a038c9a50522262a02dc70b23ea0e6a00dc01b001238f438c89c513a601b41ad852112762c8c27f805a803700144df840b0e32006c4e9404b800a174c03940418d320342004c02d0006012c0028041001201c42e6916e806b00143d8829702ae049c11a823b07c60e7401a80f90a66023418a8057252500f601e8e1880e301c438d893d11ea010480d89c280e3000c02580050006180402080090d9a020c049871b127a2d4c03880910c523774055851105b602644e982af0546022ca4a851d0ded026600285110246015c069827909ee04d456a40718006031403881288127002402080858bb2090a041c0030c02021404886291bba020c38f893d16a602cc27d89d300820a8c38f835b0d9a022c28e80610f620b42048c04100121a8430f86212052588a045c0410e3e24ec4df8b231286228400485ab019204bc0b689c3131e25d419e80ed123d0216002804100120a542ec823d078e2b041f380050e3a08f41ad800302ae0182041d28d00090106001804100971c7449e893b16a626fc02589d280ff040c002404580020012020c003008a022c002804100120114042807f00ca38ec38e80fd127a35845a980b30106089a045c629011502160428629008a022e05780fc810b0014022800900ea021471d871d01fa24f46b08b53236e011404189d2810f00142eb814c810b00242eb86a10c4204dc769408381fa02f438e893d12762c8c3f98b5301060bac035808102da1a640d280e281072c8c4ea89db021e57a4089817c80f700142eb8811091600942888082808b0014004804100021c7449e8b53008a01ec31480b309f6020e00285d71022122c01281250f620c5c1f18ad7006a08d4085407b800a01960a98eec808b0014004804100021c7449e8b53008a38ec0ce80fd09f60b6c0328011062e01e62eb8ad707fe361c07882350476009401a845902d5019e09f90a480cb001415d84032611010600180090bae02d438e893d12762cc45a98b23025218a40208cf3076650bc045893680831c7449e8b53025218a449d8b2300ca251c3ec8191018a00240d486a10e0a010410a89371c8e098a032c08313cd01864e9813913890146a0b819c8013000c00440318e362d54096402185d22842004c02d13a62724030802103220024018858501b601444f0406193a6272403080210062039c00286510c3e054c97685a30bc6535a031c7eb26ba067a030c71b12762c8c4a18905127a1fcc5a98b31004200c42c2806106d603fc348857d18fa444c295813d03f21fec17e8199115e04c421480ac80c3) (ReplayFast.packedGroup 6 0x1c02d82db017e019a003c00d000e002404880a70c52464421780851b49005e0048007002701940dd8da51b3613dc22e94cc8017004c00589d300322702009c009000e018402e4011943611f43a28a1c801f1c6449e8b53025a073447a844e801b005471d800100b61c6449e8b53033a02f447a893b1646250c45087f300261b3400482b1001e02a400f853f0a0e003417a8a8318b622d442088a7002200f400e8001002e006c70a90ab049a1a5c0974011802a38ec00080070e3224f447a8b53033a016c00f8507017a00241588013001e003417a8c5b0152004400c8a23146a38640bf83b3010644e401f8264803b012c50d401b8002002415880170af203346258ad2802f260c4ce80491401003e00a8719127a2d4c0ce8e3b00b605c428380bd002e0bd400c8a23146a15e400740199c76016c38c893d16a60bd4029893a801b264c4f6800d13e1005e4e08013800200ac0098011000e38ec02d8719127a2d4c0ce80bd09f623d44a187d506b600241588051062e141c04581c9039a01e42f4897f133238e44fe4013800e00d401d400d812e022a003c00300260024158800d1c76354400b8007003200c40cd871b017a24f44a1893b11ea2d4c3f989271646026c2c791331506022c62d88a7003655640a0815d049a0ce419b8ad300b228ba00dc9a5145a28ecb158a348033000400d8070802f00346a88e3b0026000400c80a9002e1c7c0cd805b05ea250c49d8945017a24145e7880f003a2694516898b019e28d42839177097e2c1c541913114b5007600c80130089005e00980010152005c4f64019801a004c000835b1c7a271c00bc71f127a23d45a98d511c760024158819b00b6026c89980bd0115004e0018012801f003c5114013801a354471d800b02e200041379471033624f447a8b3116a602ac4e380bd058a026c007c0171931003600a809c8017000401a807e800f287450c8a2302f2286a000c02d0006274c00480210002002c0078a4b001a066c27d84e1127a2d4c05582db002600e44a18927022a02f400389470fb224ec591801905ea2a0c4c78cb104461a3400e802e80330ac44c9808b037e3f44012804f1e35004e05280570246034a006c039000e00840058001001e138449e89470fb22d4c52580090006004c29f806d0c52190c322800d13f211c4a61811b0446013cb1087cd010a0354053882305a6044468c400d8002003c52584e10072191449e8b3112762c8c5a98199001a011a003c0030072001c00c89d2800f002c000800f09c224f449d8b2316a6292c0018bd10c7a191400389ec80330064007871900b624f449d8b3116a62c8c5e78113211e04540c5806900021c6449d8bcf1646062c49e8b53022a016c598908f0226250c49388f5004214fc00482b113da264c045828f043e3f44188868f0385007693e810706e100660078021000614fc000800b00da28ec4f9899f003a1c640cd828b00b624f449d89470a120bd45a98b2302261f6402387cd24fa061410b8022801f000c007803913a61c6402d893d12762cc45a98b23179e044c8478115031601a4035400f8026003c049851b0071004e00189d30016000400984e10072263c5258943124e010c08c8f251fa1004e00c8033002500660018063004205c4019853f00021c6402d893d128623d4598892711422414847802700de120c4fc8325006e062417a836700321b7a037c00100161c6449e8b53022a00cc02d8b31211e24ec5e78b2306d2044c0c5806983061bca013c00100061c6449e8b53022a00cc02d8b31211e251c3ec893b179e23d400482b1011e01a424189f9064a01dc5b78027002d01a601980010016016c38c893d1662423c49d8bcf16460da40c5818305ea0202031c0330002002c51d89f3144e1c6402d893d128624ec16d82f505ee24145918095030a01a450e4033800200cc2708a4b000600e432289d3008724f4598893b16462d4c000800b02860664295800d010100e600589cc806700cc31480630112169c02180c08047208c08b401380260252010c06f00020084a0b80230166256c5bd84e1001e024a011c06f0042000400189d30c5201d401c40218042505c5fd80b28043002c00189d300421c64000835d0045024631496210f9501be000800313a600e4001809913a600240078063012a024416d805b0e3218a449d85a700de112c8c84099801600044e9814f06ba0da201cca4b0e3624ec591893d16a6000400589c1138a27340b280390232060c08d80b68067002c001809c800b00cc002409581ba0012049c40d00090246368800480eb01d40024017802e3f02046c7c90009022e00b90a4811349240024087a4da0012042d18d0009020e00b87f880e73664002405780ae0012033c27500090196181800480c7056400240618296001201ac2950009003e14d80048017000c01689d3000a0024007800b00ca0014339830d00c1002e0338009001e00d4000806d00e614fc38c893b1646270400589cb00c6444c4e4407d831601f2031c719127a250c4828b5312760ce403e84a3051a018a03ecb23144a044c0be863b05ea02aa031c339066e1c6449e89470fb22d4c49d811b00c501ce00487191276002c037cb23035d00d601a800480c7044c031804680d700044e04067801e002400285e3091620448c6802500c3015c8ed400f805a)) (q (ReplayFast.packedGroup 3 0x3e00580130011002e005800f0052003c005871b12862414493893d0fe62d4c00482b1145a530c51a8a3b043a066c0558a7d02be05240268fb6801f0014004808d037603cc0b3800f00e6021407a400f8cb658ca005c00b002a274c38d893d12762f3c5918b53138201f44e5871b12762c8c003893d16a6046c4a189050afa444c0c98339001b1fc452d8433033603f42838396801700544e989c90012001403980ea800f0cdc0204005805a000c0008719127a2d4c003800d025a0b6c0058009000a0d6c0068719127a250c493800716a6067409680bd00120ac4283808b0392003c0084007801600040048017055e) (q (ReplayFast.packedGroup 2 0xb40038005001200041374009801200040398e3c800f274c005800f0e3624ec591893d16a627044e58007030a046c089800c8017274c004835b001e1c6c4a18927127a2d4c59882b10016273408a81991396371c340804d0115002e0058005000202d403d8054801f0014005800f0002002402f82af010d) (ReplayFast.packedGroup 0 0x2990006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h64 h91 h105 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have u106 := (R u121 (R u109 (R u105 Z2096 105) 109) 121)
  have u107 := (R u121 (R u109 (R u105 Z2102 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2107 105) 109) 121)
  have u73 := (R u121 (R u109 (R u105 Z2109 105) 109) 121)
  have u42 := (R (R (R Z4066 u27 27) u91 91) u106 106)
  have u43 := (R (R (R Z4067 u27 27) u91 91) u107 107)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1142 71),Z4108,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2700⟩,⟨⟨Z566,Z3616,Z566,Z566⟩,Z1387,(R u71 Z1999 71),Z2808⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,Z1506,(R u42 Z2342 42),Z2904⟩,⟨⟨(R Z977 u52 52),Z4026,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1620,(R u57 Z2505 57),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3471,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1178,Z4151,Z1178,Z1178⟩,Z1849,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3656,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1418,(R Z2035 u8 8),Z2833⟩,⟨⟨Z777,Z3826,Z777,Z777⟩,Z1526,(R u43 Z2388 43),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z1003,Z4045,Z1003,Z1003⟩,Z1638,(R (R Z2588 u113 113) u122 122),Z3302⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3517,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R Z1212 u72 72),Z4167,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u6 Z1921 6),Z2766⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1451,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z2853⟩,⟨⟨Z860,Z3861,Z860,Z860⟩,(R Z1560 u27 27),Z2437,(R Z3129 u45 45)⟩,⟨⟨(R u6 Z1063 6),(R (R Z4064 u27 27) u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,Z2639,Z3318⟩⟩,⟨⟨⟨(R u43 Z478 43),Z3569,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1286,(R u7 Z1962 7),Z2788⟩,⟨⟨(R u7 Z700 7),Z3758,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1484,(R (R Z2272 u106 106) u107 107),Z2886⟩,⟨⟨Z905,Z3879,Z905,Z905⟩,Z1592,Z2474,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u43 Z1757 43),Z2684,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3427,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z1150 71),Z4112,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,Z2713⟩,⟨⟨Z571,Z3620,Z571,Z571⟩,Z1391,(R u71 Z2004 71),Z2812⟩,⟨⟨Z752,Z3792,Z752,Z752⟩,Z1511,(R u42 Z2348 42),Z2909⟩,⟨⟨Z987,Z4030,Z987,Z987⟩,Z1624,Z2548,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3489,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1187 u8 8),Z4155,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R Z1874 u5 5) u45 45),Z2753⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3663,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R Z1422 u91 91),Z2042,Z2837⟩,⟨⟨(R Z786 u72 72),Z3830,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1531,(R u43 Z2399 43),Z3098⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z4049,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R u1 Z1650 1),(R Z2593 u122 122),Z3306⟩⟩,⟨⟨⟨(R u42 Z428 42),Z3524,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u57 Z1226 57),(R u70 Z1935 70),Z2771⟩,⟨⟨(R u70 Z673 70),Z3719,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,(R (R (R u42 Z2143 42) u44 44) u58 58),Z2857⟩,⟨⟨(R u81 Z872 81),Z3865,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1569,(R (R Z2456 u44 44) u64 64),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z1071 6),(R (R Z4071 u27 27) u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,(R (R Z2644 u113 113) u123 123),Z3323⟩⟩,⟨⟨⟨(R (R (R (R Z524 u67 67) u73 73) u91 91) u107 107),Z3591,(R (R (R (R Z524 u67 67) u73 73) u91 91) u107 107),(R (R (R (R Z524 u67 67) u73 73) u91 91) u107 107)⟩,(R Z1294 u58 58),(R u7 Z1971 7),Z2793⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,(R u109 Z2306 109),Z2890⟩,⟨⟨(R u81 Z928 81),Z3883,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1599,Z2481,Z3226⟩,⟨⟨Z1110,Z4090,Z1110,Z1110⟩,Z1778,Z2688,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3439,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z1156 71),Z4143,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1837,Z2724⟩,⟨⟨Z576,Z3635,Z576,Z576⟩,Z1395,Z2017,Z2817⟩,⟨⟨(R Z761 u8 8),Z3806,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1516,(R u109 Z2359 109),(R u57 Z2925 57)⟩,⟨⟨Z992,Z4034,Z992,Z992⟩,Z1628,(R (R Z2563 u52 52) u58 58),Z3294⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3500,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,(R u109 Z1892 109),Z2757⟩,⟨⟨(R u6 Z642 6),Z3683,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,Z2051,Z2841⟩,⟨⟨(R Z791 u72 72),Z3837,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1536,(R u109 Z2411 109),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u81 Z1037 81),Z4056,(R u81 Z1037 81),(R u81 Z1037 81)⟩,(R Z1661 u41 41),(R (R Z2615 u52 52) u59 59),Z3310⟩⟩,⟨⟨⟨(R u42 Z437 42),Z3550,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1270,(R u70 Z1944 70),Z2780⟩,⟨⟨(R u70 Z679 70),Z3742,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z2863⟩,⟨⟨(R u81 Z878 81),Z3870,(R u81 Z878 81),(R u81 Z878 81)⟩,(R Z1581 u91 91),(R (R Z2461 u44 44) u64 64),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z1077 6),(R (R Z4075 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R (R Z1744 u66 66) u97 97) u106 106),Z2676,Z3331⟩⟩,⟨⟨⟨Z529,Z3603,Z529,Z529⟩,Z1312,(R u7 Z1977 7),Z2800⟩,⟨⟨(R u71 Z721 71),Z3773,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1493,(R u109 (R u105 Z2313 105) 109),Z2896⟩,⟨⟨Z951,Z4015,Z951,Z951⟩,(R Z1612 u64 64),Z2485,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z1120 7),Z4097,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,Z2692,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3446,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1170,Z4147,Z1170,Z1170⟩,Z1844,Z2730⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,Z1414,Z2025,Z2821⟩,⟨⟨Z769,Z3817,Z769,Z769⟩,Z1520,Z2371,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z999,Z4041,Z999,Z999⟩,Z1634,Z2579,Z3298⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3509,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1202,Z4163,Z1202,Z1202⟩,(R u6 Z1914 6),Z2761⟩,⟨⟨(R u6 Z650 6),Z3707,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1439,(R Z2061 u72 72),Z2846⟩,⟨⟨(R (R (R u81 Z840 81) u89 89) u113 113),Z3854,(R (R (R u81 Z840 81) u89 89) u113 113),(R (R (R u81 Z840 81) u89 89) u113 113)⟩,Z1544,(R u109 Z2422 109),(R u57 Z3112 57)⟩,⟨⟨Z1045,Z4060,Z1045,Z1045⟩,(R u42 Z1698 42),(R Z2620 u59 59),Z3314⟩⟩,⟨⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),Z3563,(R (R (R Z469 u66 66) u73 73) u106 106),(R (R (R Z469 u66 66) u73 73) u106 106)⟩,Z1277,(R u70 Z1950 70),Z2784⟩,⟨⟨(R u7 Z691 7),Z3750,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1480 u89 89) u125 125),Z2268,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z886,Z3875,Z886,Z886⟩,(R Z1586 u91 91),Z2468,Z3204⟩,⟨⟨(R u70 Z1093 70),Z4082,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1749,Z2680,Z3339⟩⟩,⟨⟨⟨(R Z553 u44 44),Z3611,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1991 71),Z2804⟩,⟨⟨(R u71 Z729 71),Z3780,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,(R (R u109 Z2326 109) u125 125),Z2900⟩,⟨⟨Z956,Z4019,Z956,Z956⟩,Z1616,(R u57 Z2493 57),(R Z3237 u59 59)⟩,⟨⟨(R u7 Z1127 7),Z4101,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1824 u44 44) u52 52),Z2696,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z3422,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,⟨(R u71 Z1144 71),Z4109,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,Z2701⟩,⟨⟨Z567,Z3617,Z567,Z567⟩,Z1388,(R u71 Z2000 71),Z2809⟩,⟨⟨Z746,Z3787,Z746,Z746⟩,Z1508,Z2343,Z2906⟩,⟨⟨Z979,Z4027,Z979,Z979⟩,Z1621,(R Z2511 u17 17),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1181,Z4152,Z1181,Z1181⟩,Z1850,(R Z2750 u125 125)⟩,⟨⟨(R u109 Z610 109),Z3658,(R u109 Z610 109),(R u109 Z610 109)⟩,Z1419,Z2038,Z2834⟩,⟨⟨Z778,Z3827,Z778,Z778⟩,Z1528,(R u43 Z2389 43),Z3095⟩,⟨⟨Z1004,Z4046,Z1004,Z1004⟩,Z1639,(R (R Z2589 u113 113) u122 122),Z3303⟩⟩,⟨⟨⟨Z421,Z3519,Z421,Z421⟩,(R Z1213 u72 72),(R u6 Z1923 6),Z2767⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1452,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z2854⟩,⟨⟨Z863,Z3862,Z863,Z863⟩,Z1562,Z2439,Z3158⟩,⟨⟨(R u6 Z1065 6),(R (R Z4065 u27 27) u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1707 42),(R (R Z2641 u113 113) u123 123),Z3319⟩⟩,⟨⟨⟨(R u43 Z481 43),Z3570,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1291 u58 58),(R u7 Z1965 7),Z2790⟩,⟨⟨(R u7 Z701 7),Z3759,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1485,(R (R Z2273 u106 106) u107 107),Z2887⟩,⟨⟨(R (R (R Z919 u3 3) u17 17) u27 27),Z3880,(R (R (R Z919 u3 3) u17 17) u27 27),(R (R (R Z919 u3 3) u17 17) u27 27)⟩,Z1593,Z2476,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u43 Z1760 43),Z2685,Z3359⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3432,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z1152 71),Z4140,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1834,Z2721⟩,⟨⟨Z572,Z3623,Z572,Z572⟩,Z1392,Z2005,Z2813⟩,⟨⟨Z755,Z3801,Z755,Z755⟩,Z1512,(R Z2353 u45 45),Z2910⟩,⟨⟨Z988,Z4031,Z988,Z988⟩,Z1625,Z2551,Z3291⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3491,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1189 u8 8),Z4156,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R (R Z1876 u5 5) u45 45),Z2754⟩,⟨⟨Z633,Z3665,Z633,Z633⟩,(R Z1423 u91 91),Z2045,Z2838⟩,⟨⟨(R Z787 u72 72),Z3831,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1532,(R u43 Z2401 43),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z1032,Z4050,Z1032,Z1032⟩,(R u1 Z1653 1),Z2594,Z3307⟩⟩,⟨⟨⟨(R u42 Z431 42),Z3525,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2776⟩,⟨⟨(R u70 Z674 70),Z3721,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,(R u43 Z2188 43),Z2858⟩,⟨⟨(R u81 Z873 81),Z3866,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1570,(R (R Z2458 u44 44) u64 64),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z1073 6),(R (R Z4072 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R (R Z1741 u66 66) u97 97) u106 106),(R (R Z2646 u113 113) u123 123),Z3325⟩⟩,⟨⟨⟨(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107),Z3593,(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107),(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107)⟩,(R Z1295 u58 58),(R u7 Z1973 7),Z2794⟩,⟨⟨Z709,Z3764,Z709,Z709⟩,Z1490,(R u109 (R u105 Z2307 105) 109),Z2891⟩,⟨⟨Z931,Z3884,Z931,Z931⟩,(R Z1609 u64 64),Z2482,Z3227⟩,⟨⟨(R u7 Z1113 7),Z4094,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R (R Z1794 u67 67) u97 97) u107 107),Z2689,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3441,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1158,Z4144,Z1158,Z1158⟩,Z1839,Z2725⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,(R Z1400 u27 27),Z2019,Z2818⟩,⟨⟨(R Z763 u8 8),Z3810,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1517,(R u109 Z2363 109),(R u57 Z2927 57)⟩,⟨⟨Z994,Z4035,Z994,Z994⟩,Z1629,(R (R Z2565 u52 52) u58 58),Z3295⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1196,Z4160,Z1196,Z1196⟩,(R (R Z1901 u69 69) u97 97),Z2758⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1429,Z2054,Z2843⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3839,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1537,(R u109 Z2412 109),(R Z3104 u122 122)⟩,⟨⟨Z1039,Z4057,Z1039,Z1039⟩,Z1693,(R (R Z2616 u52 52) u59 59),Z3311⟩⟩,⟨⟨⟨(R u42 Z440 42),Z3553,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1271,(R u70 Z1946 70),Z2781⟩,⟨⟨Z682,Z3743,Z682,Z682⟩,(R (R Z1477 u89 89) u125 125),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z2869⟩,⟨⟨(R u81 Z880 81),Z3872,(R u81 Z880 81),(R u81 Z880 81)⟩,(R Z1582 u91 91),Z2465,Z3198⟩,⟨⟨(R u70 Z1086 70),(R (R Z4076 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1745 u66 66) u106 106),Z2677,Z3333⟩⟩,⟨⟨⟨Z530,Z3606,Z530,Z530⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1978 7),Z2801⟩,⟨⟨(R u71 Z723 71),Z3775,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1494,(R u109 (R u105 Z2315 105) 109),Z2897⟩,⟨⟨Z952,Z4016,Z952,Z952⟩,(R Z1613 u64 64),Z2486,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z1122 7),Z4098,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,Z2693,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3460,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1172,Z4148,Z1172,Z1172⟩,Z1846,Z2736⟩,⟨⟨Z583,Z3652,Z583,Z583⟩,Z1415,Z2028,Z2823⟩,⟨⟨Z771,Z3818,Z771,Z771⟩,Z1522,(R Z2381 u106 106),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z1000,Z4042,Z1000,Z1000⟩,Z1635,Z2580,Z3299⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3510,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1204,Z4164,Z1204,Z1204⟩,(R u6 Z1915 6),Z2762⟩,⟨⟨(R u6 Z651 6),Z3708,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1444,(R Z2062 u72 72),Z2847⟩,⟨⟨Z845,Z3858,Z845,Z845⟩,Z1549,(R u109 Z2424 109),(R u57 Z3116 57)⟩,⟨⟨(R u81 Z1048 81),Z4061,(R u81 Z1048 81),(R u81 Z1048 81)⟩,Z1699,Z2626,Z3315⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u73 73) u106 106),Z3564,(R (R (R Z471 u66 66) u73 73) u106 106),(R (R (R Z471 u66 66) u73 73) u106 106)⟩,Z1280,(R u70 Z1951 70),Z2785⟩,⟨⟨(R u7 Z694 7),Z3752,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,Z2269,(R Z2883 u64 64)⟩,⟨⟨Z889,Z3876,Z889,Z889⟩,Z1587,Z2469,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1751 43),Z2681,Z3341⟩⟩,⟨⟨⟨Z556,Z3613,Z556,Z556⟩,(R Z1321 u122 122),(R u71 Z1993 71),Z2805⟩,⟨⟨(R u71 Z730 71),Z3782,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,Z2329,Z2901⟩,⟨⟨Z962,Z4020,Z962,Z962⟩,Z1617,(R u57 Z2496 57),Z3245⟩,⟨⟨(R u7 Z1129 7),Z4105,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1825 u44 44) u52 52),Z2697,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨(R u71 Z1146 71),Z4110,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,Z2704⟩,⟨⟨Z569,Z3618,Z569,Z569⟩,Z1389,(R u71 Z2002 71),Z2810⟩,⟨⟨Z749,Z3789,Z749,Z749⟩,Z1509,Z2345,Z2907⟩,⟨⟨Z982,Z4028,Z982,Z982⟩,Z1622,Z2541,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3475,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1184 u8 8),Z4153,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1851,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u109 Z616 109),Z3660,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1420,Z2039,Z2835⟩,⟨⟨Z781,Z3828,Z781,Z781⟩,Z1529,Z2390,Z3096⟩,⟨⟨Z1019,Z4047,Z1019,Z1019⟩,(R u1 Z1644 1),(R (R Z2591 u113 113) u122 122),Z3304⟩⟩,⟨⟨⟨Z424,Z3521,Z424,Z424⟩,(R Z1215 u72 72),(R u6 Z1924 6),Z2768⟩,⟨⟨(R u70 Z668 70),Z3716,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1453,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z2855⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z3863,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,Z1563,Z2444,Z3166⟩,⟨⟨(R u6 Z1067 6),(R (R Z4069 u27 27) u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u42 Z1710 42),(R (R Z2642 u113 113) u123 123),Z3320⟩⟩,⟨⟨⟨(R u43 Z487 43),Z3583,(R u43 Z487 43),(R u43 Z487 43)⟩,(R Z1292 u58 58),(R u7 Z1967 7),Z2791⟩,⟨⟨(R u7 Z703 7),Z3760,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,(R u109 (R u105 Z2303 105) 109),Z2888⟩,⟨⟨(R (R (R Z924 u3 3) u17 17) u27 27),Z3881,(R (R (R Z924 u3 3) u17 17) u27 27),(R (R (R Z924 u3 3) u17 17) u27 27)⟩,Z1595,Z2479,Z3211⟩,⟨⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u43 Z1763 43),Z2686,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3434,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u71 Z1153 71),Z4141,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1835,Z2722⟩,⟨⟨Z574,Z3627,Z574,Z574⟩,Z1393,Z2011,Z2814⟩,⟨⟨Z758,Z3803,Z758,Z758⟩,Z1513,(R u109 Z2357 109),Z2911⟩,⟨⟨Z990,Z4032,Z990,Z990⟩,Z1626,Z2560,Z3292⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3495,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1191,Z4157,Z1191,Z1191⟩,(R u109 Z1880 109),Z2755⟩,⟨⟨(R u6 Z635 6),Z3668,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1425 u91 91),Z2048,Z2839⟩,⟨⟨(R Z789 u72 72),Z3833,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1533,(R Z2406 u45 45),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z1034,Z4051,Z1034,Z1034⟩,(R u1 Z1656 1),Z2606,Z3308⟩⟩,⟨⟨⟨Z433,Z3545,Z433,Z433⟩,(R (R Z1237 u17 17) u27 27),(R u70 Z1940 70),Z2777⟩,⟨⟨(R u70 Z676 70),Z3722,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z2859⟩,⟨⟨(R u81 Z875 81),Z3867,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1575,(R Z2459 u64 64),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z1074 6),(R (R Z4073 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1742 u66 66) u97 97),Z2674,Z3327⟩⟩,⟨⟨⟨Z527,Z3596,Z527,Z527⟩,Z1306,(R u7 Z1974 7),Z2796⟩,⟨⟨(R u71 Z714 71),Z3765,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,(R u109 (R u105 Z2309 105) 109),Z2892⟩,⟨⟨(R u81 Z937 81),Z3885,(R u81 Z937 81),(R u81 Z937 81)⟩,(R Z1610 u64 64),Z2483,Z3231⟩,⟨⟨(R u7 Z1116 7),Z4095,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R (R Z1796 u67 67) u97 97) u107 107),Z2690,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3443,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1163,Z4145,Z1163,Z1163⟩,Z1841,Z2726⟩,⟨⟨Z578,Z3644,Z578,Z578⟩,Z1412,Z2022,Z2819⟩,⟨⟨Z766,Z3811,Z766,Z766⟩,Z1518,(R u109 Z2365 109),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z995,Z4036,Z995,Z995⟩,Z1630,(R Z2566 u58 58),Z3296⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3505,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1198,Z4161,Z1198,Z1198⟩,Z1905,Z2759⟩,⟨⟨(R u6 Z647 6),Z3690,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1430,(R Z2059 u72 72),Z2844⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3840,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1538,Z2416,(R u57 Z3106 57)⟩,⟨⟨(R u81 Z1041 81),Z4058,(R u81 Z1041 81),(R u81 Z1041 81)⟩,(R u42 Z1695 42),(R (R Z2618 u52 52) u59 59),Z3312⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3555,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1274,(R u70 Z1947 70),Z2782⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,(R Z1478 u125 125),Z2266,Z2875⟩,⟨⟨Z882,Z3873,Z882,Z882⟩,(R Z1583 u91 91),Z2466,Z3199⟩,⟨⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2678,Z3335⟩⟩,⟨⟨⟨(R Z550 u44 44),Z3608,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1318 u89 89) u122 122),Z1979,Z2802⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1496,(R u109 Z2317 109),Z2898⟩,⟨⟨Z953,(R (R Z4017 u27 27) u91 91),Z953,Z953⟩,Z1614,Z2487,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z1124 7),Z4099,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1820 u44 44) u52 52),Z2694,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3469,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1174,Z4149,Z1174,Z1174⟩,Z1847,Z2742⟩,⟨⟨Z592,Z3653,Z592,Z592⟩,Z1416,(R Z2033 u8 8),Z2824⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,Z1523,Z2382,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1001,Z4043,Z1001,Z1001⟩,Z1636,Z2583,Z3300⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3512,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1207,Z4165,Z1207,Z1207⟩,(R u6 Z1918 6),Z2764⟩,⟨⟨(R u6 Z653 6),Z3710,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1449,(R Z2063 u72 72),Z2849⟩,⟨⟨Z856,Z3859,Z856,Z856⟩,Z1550,(R Z2433 u107 107),(R u57 Z3118 57)⟩,⟨⟨(R Z1054 u69 69),Z4062,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u42 Z1701 42),Z2627,Z3316⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),Z3566,(R (R (R Z472 u66 66) u73 73) u106 106),(R (R (R Z472 u66 66) u73 73) u106 106)⟩,Z1281,Z1952,Z2786⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1482,(R (R Z2270 u106 106) u107 107),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z897 u66 66),Z3877,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1588,Z2471,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1752,Z2682,Z3351⟩⟩,⟨⟨⟨Z557,Z3614,Z557,Z557⟩,Z1375,(R u71 Z1994 71),Z2806⟩,⟨⟨(R u71 Z732 71),Z3783,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1502,(R u42 Z2340 42),Z2902⟩,⟨⟨(R Z973 u52 52),Z4024,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1618,(R u57 Z2499 57),Z3246⟩,⟨⟨(R u7 Z1130 7),Z4106,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1826,Z2698,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3425,Z161,Z161⟩,⟨(R u71 Z1148 71),Z4111,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,Z2707⟩,⟨⟨Z570,Z3619,Z570,Z570⟩,Z1390,(R u71 Z2003 71),Z2811⟩,⟨⟨Z751,Z3791,Z751,Z751⟩,Z1510,(R u42 Z2346 42),Z2908⟩,⟨⟨Z986,Z4029,Z986,Z986⟩,Z1623,Z2547,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3488,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1186 u8 8),Z4154,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1852,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u109 Z622 109),Z3661,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1421,Z2040,Z2836⟩,⟨⟨Z784,Z3829,Z784,Z784⟩,Z1530,Z2392,Z3097⟩,⟨⟨(R (R Z1025 u5 5) u17 17),(R (R Z4048 u27 27) u91 91),(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R u1 Z1647 1),(R (R Z2592 u113 113) u122 122),Z3305⟩⟩,⟨⟨⟨(R u42 Z425 42),Z3522,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u57 Z1223 57),(R u6 Z1925 6),Z2770⟩,⟨⟨(R u70 Z670 70),Z3718,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1454,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z2856⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z3864,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1564,Z2450,Z3178⟩,⟨⟨(R u6 Z1069 6),(R (R Z4070 u27 27) u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1716 u2 2),(R Z2643 u113 113),Z3321⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z3589,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1293 u58 58),(R u7 Z1968 7),Z2792⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,(R u109 Z2304 109),Z2889⟩,⟨⟨(R u81 Z925 81),Z3882,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1598,Z2480,Z3225⟩,⟨⟨Z1105,Z4089,Z1105,Z1105⟩,(R Z1769 u3 3),Z2687,Z3373⟩⟩⟩,⟨⟨⟨⟨Z187,Z3437,Z187,Z187⟩,⟨(R u71 Z1155 71),Z4142,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1836,Z2723⟩,⟨⟨Z575,Z3632,Z575,Z575⟩,Z1394,Z2016,Z2815⟩,⟨⟨(R Z760 u8 8),Z3805,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1514,(R u109 Z2358 109),(R u57 Z2923 57)⟩,⟨⟨Z991,(R (R Z4033 u27 27) u91 91),Z991,Z991⟩,Z1627,(R (R Z2562 u52 52) u58 58),Z3293⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1193,Z4158,Z1193,Z1193⟩,(R u109 Z1886 109),Z2756⟩,⟨⟨(R u6 Z638 6),Z3670,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1426 u91 91),Z2049,Z2840⟩,⟨⟨(R Z790 u72 72),Z3835,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1534,(R u109 Z2410 109),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u81 Z1035 81),Z4055,(R u81 Z1035 81),(R u81 Z1035 81)⟩,(R u1 Z1659 1),Z2613,Z3309⟩⟩,⟨⟨⟨(R u42 Z434 42),Z3546,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1269,(R u70 Z1941 70),Z2778⟩,⟨⟨(R u70 Z677 70),Z3724,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z2862⟩,⟨⟨(R u81 Z876 81),Z3868,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1576,(R (R Z2460 u44 44) u64 64),(R Z3183 u58 58)⟩,⟨⟨(R u6 Z1076 6),(R (R Z4074 u27 27) u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R (R Z1743 u66 66) u97 97) u106 106),Z2675,Z3328⟩⟩,⟨⟨⟨Z528,Z3602,Z528,Z528⟩,Z1307,(R u7 Z1976 7),Z2797⟩,⟨⟨(R u71 Z720 71),Z3767,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1492,(R u109 Z2311 109),Z2895⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3886,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1611 u64 64),Z2484,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u7 Z1118 7),Z4096,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R (R Z1798 u67 67) u97 97) u107 107),Z2691,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1168,Z4146,Z1168,Z1168⟩,Z1842,Z2729⟩,⟨⟨Z579,Z3645,Z579,Z579⟩,Z1413,Z2023,Z2820⟩,⟨⟨Z768,Z3816,Z768,Z768⟩,Z1519,Z2369,Z3052⟩,⟨⟨Z998,Z4040,Z998,Z998⟩,Z1632,(R (R Z2567 u52 52) u58 58),Z3297⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3508,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1200,Z4162,Z1200,Z1200⟩,(R u6 Z1912 6),Z2760⟩,⟨⟨(R u6 Z648 6),Z3696,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1433,(R Z2060 u72 72),Z2845⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3841,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1543,Z2418,(R u57 Z3110 57)⟩,⟨⟨(R u81 Z1043 81),Z4059,(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1696,(R (R Z2619 u52 52) u59 59),Z3313⟩⟩,⟨⟨⟨Z459,Z3557,Z459,Z459⟩,Z1275,(R u70 Z1949 70),Z2783⟩,⟨⟨(R u7 Z688 7),Z3749,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1479 u89 89) u125 125),Z2267,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z884,Z3874,Z884,Z884⟩,(R Z1585 u91 91),Z2467,Z3200⟩,⟨⟨(R u70 Z1091 70),Z4078,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u43 Z1748 43),Z2679,Z3337⟩⟩,⟨⟨⟨(R Z551 u44 44),Z3610,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1988 71),Z2803⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1497,(R u109 (R u105 Z2320 105) 109),Z2899⟩,⟨⟨Z954,Z4018,Z954,Z954⟩,Z1615,(R u57 Z2490 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z1126 7),Z4100,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1823 u44 44) u52 52),Z2695,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3470,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1176,Z4150,Z1176,Z1176⟩,Z1848,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3654,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1417,(R Z2034 u8 8),Z2829⟩,⟨⟨Z775,Z3824,Z775,Z775⟩,Z1525,(R u43 Z2387 43),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z1002,Z4044,Z1002,Z1002⟩,Z1637,Z2586,Z3301⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3515,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1210 u72 72),Z4166,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u6 Z1920 6),Z2765⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1450,(R u42 Z2135 42),Z2850⟩,⟨⟨Z858,Z3860,Z858,Z858⟩,(R Z1555 u27 27),Z2435,(R u57 Z3123 57)⟩,⟨⟨Z1057,(R (R Z4063 u27 27) u91 91),Z1057,Z1057⟩,(R u42 Z1704 42),Z2630,Z3317⟩⟩,⟨⟨⟨Z474,Z3568,Z474,Z474⟩,Z1283,Z1958,Z2787⟩,⟨⟨(R u7 Z697 7),Z3757,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1483,(R (R Z2271 u106 106) u107 107),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z898,Z3878,Z898,Z898⟩,Z1590,Z2472,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u43 Z1754 43),Z2683,Z3352⟩⟩,⟨⟨⟨Z565,Z3615,Z565,Z565⟩,Z1386,(R u71 Z1997 71),Z2807⟩,⟨⟨Z735,Z3784,Z735,Z735⟩,Z1505,(R u42 Z2341 42),Z2903⟩,⟨⟨(R Z976 u52 52),Z4025,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1619,(R u57 Z2502 57),Z3247⟩,⟨⟨(R u71 Z1139 71),Z4107,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1827,Z2699,Z3410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
