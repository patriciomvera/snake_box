import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2464939 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 62129722662989) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 10200743941) (lf 3422904355) (lf 3422904355)) (lf 104466222637210) (lf 50583239688212)) (node (node (lf 647199) (lf 62129722499121) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 16912539772) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 53332555816989)) (node (node (lf 30238650343447) (lf 17114800369) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 100067638165556) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 9371954918371161194654)) (node (node (lf 2214830101) (lf 3244331) (lf 2214830101) (lf 2214830101)) (node (lf 279253966913945638) (lf 125358956118106) (lf 279253966913945638) (lf 279253966913945638)) (lf 14832738501) (lf 8121032805))) (node (node (node (lf 873787397950718084) (lf 130307900350637) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 14630469637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8389107765) (lf 123709622509781)) (node (node (lf 401425) (lf 811091) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 14228267092) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570617411) (lf 105181121531399715324264476)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288719401) (lf 14362787894) (lf 3288719401) (lf 3288719401)) (lf 128107668906181) (lf 15101321377)) (node (node (lf 14832607389) (lf 3350935) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813337) (lf 139653278580836) (lf 31339772813337) (lf 31339772813337)) (lf 14966989007) (lf 66528037642281))) (node (node (node (lf 1237127) (lf 7584211051) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 1187847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1135011022429847708) (lf 9150593986187843240136)) (node (node (lf 10134659219) (lf 16712016057) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 16912621692) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 139103053717661)) (node (node (lf 6789122479188201341064) (lf 3326221) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (lf 12175328519692063703115) (lf 7181459491)) (node (node (lf 14966595743) (lf 3178833) (lf 14966595743) (lf 14966595743)) (lf 8120639513) (lf 62128917192781) (lf 1117024664621220008))) (node (node (node (lf 368645) (lf 110621361578709332567638062) (lf 368645) (lf 368645)) (node (lf 819747502366670982) (lf 14228185172) (lf 819747502366670982) (lf 819747502366670982)) (lf 69823216705567) (lf 414381199000682522)) (node (node (lf 86321931657363) (lf 8523726942) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 138548666662936) (lf 15906218155) (lf 15906218155)) (lf 8412670170696942895236) (lf 123710025195735)) (node (node (lf 120407060603027) (lf 3162395) (lf 120407060603027) (lf 120407060603027)) (node (lf 270246767524986900) (lf 123159530176596) (lf 270246767524986900) (lf 270246767524986900)) (lf 5167996997) (lf 129757943210180)) (node (node (lf 87046200935750735069642768) (lf 3244397) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638710399027) (lf 8855446076609772716176) (lf 130857723322570)))) (node (node (node (node (lf 548883) (lf 68726792429645) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 12080021509) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 121510330671253)) (node (node (lf 1433745) (lf 508966138500743216) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 10201735192) (lf 128105521160357) (lf 128105521160357)) (lf 4094042145) (lf 68725718605901)) (node (node (lf 100615582834835) (lf 16980582625) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 14362771508) (lf 11879702695) (lf 11879702695)) (lf 44535120437257) (lf 53332690051153)) (node (node (lf 6241361941) (lf 3178801) (lf 6241361941) (lf 6241361941)) (node (lf 279253416822489110) (lf 138553095848026) (lf 279253416822489110) (lf 279253416822489110)) (lf 1695823) (lf 7584161865))) (node (node (node (lf 303109) (lf 132507057823949) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 15301640197) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 123709622509769)) (node (node (lf 1450129) (lf 2089209) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 14630920282) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 123709890977949)) (node (node (lf 252215324504653832) (lf 3293443) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 7583703085) (lf 128655075131446) (lf 7583703085) (lf 7583703085)) (lf 8560262142083443769540) (lf 15101272273)) (node (node (lf 2214846487) (lf 3293509) (lf 2214846487) (lf 2214846487)) (node (lf 8120639543) (lf 139653681234026) (lf 8120639543) (lf 8120639543)) (lf 16040714443) (lf 132506789388489))) (node (node (node (lf 40134926082057) (lf 8523751535) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 10201653272) (lf 3154452519) (lf 3154452519)) (lf 4228341807) (lf 9150593986187708924056)) (node (node (lf 1220629) (lf 68726792364093) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 98966247473176) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 9298167940976408625308)) (node (node (lf 7969822190145161576584) (lf 3260687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405347) (lf 116561655005256) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 55531981545509)) (node (node (lf 12819095703) (lf 3195219) (lf 12819095703) (lf 12819095703)) (lf 136901614297269) (lf 101553901350691461298487312) (lf 59930565173323))) (node (node (node (lf 630829) (lf 140203907735759) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 14630838362) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 121510733373595)) (node (node (lf 117108525670547) (lf 2089199) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 102265856147496) (lf 12684992677) (lf 12684992677)) (lf 4899528771) (lf 123710025162959)) (node (node (lf 120409073901723) (lf 3178785) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 136353669906516) (lf 103916265447589) (lf 103916265447589)) (lf 6241787981) (lf 1062977070777794724)) (node (node (lf 725166411895472272) (lf 3309935) (lf 725166411895472272) (lf 725166411895472272)) (lf 34638576050203) (lf 6107586627) (lf 130857655943338)))) (node (node (node (node (lf 1335429) (lf 110016824868412175078228012) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 12482723845) (lf 29139809902627) (lf 29139809902627)) (lf 8389107771) (lf 118761551593620)) (node (node (lf 1695879) (lf 16175194321) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 12080783412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 34088618950688) (lf 53332555767837)) (node (node (lf 118209782161559) (lf 139654890193136) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 128654940913716) (lf 12819226795) (lf 12819226795)) (lf 468418346611163144) (lf 53332622934096)) (node (node (lf 10537361557) (lf 3162419) (lf 10537361557) (lf 10537361557)) (node (lf 12416639127) (lf 131956428636256) (lf 12416639127) (lf 12416639127)) (lf 7449747535) (lf 7047028777))) (node (node (node (lf 1351813) (lf 139104127590605) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 16107044869) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 136904298930389)) (node (node (lf 1812111379) (lf 2089143) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 15302008932) (lf 102816082649251) (lf 102816082649251)) (lf 46734143692867) (lf 139103053766861)) (node (node (lf 101715094462613) (lf 3211529) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 139650191573046) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443769480) (lf 827491)) (node (node (lf 4228112411) (lf 3227975) (lf 4228112411) (lf 4228112411)) (node (lf 3825639465) (lf 138555109113976) (lf 3825639465) (lf 3825639465)) (lf 8781650092566125297862) (lf 128108474212521))) (node (node (node (lf 110512261243017) (lf 69826572574767) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691372583) (lf 12080701492) (lf 3691372583) (lf 3691372583)) (lf 4228309023) (lf 52233044189211)) (node (node (lf 46732801122323) (lf 68726725247036) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 116558433779736) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 53332690034719)) (node (node (lf 50031738740763) (lf 3195157) (lf 50031738740763) (lf 50031738740763)) (node (lf 92484965266054652776169490) (lf 125357748158536) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129206509461699) (lf 486445941139456068)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (lf 136901614280873) (lf 132506252353743) (lf 495455339820105770))) (node (node (node (lf 1679505) (lf 1144046262788374734) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 15301927012) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866527) (lf 122060556427418)) (node (node (lf 117110136316053) (lf 17114718399) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 981886983952629915) (lf 3227941) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366442524836) (lf 15034138720) (lf 103366442524836) (lf 103366442524836)) (lf 7315628109) (lf 7449665575)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 279256166205571098) (lf 51132995625029) (lf 62129722712141)))) (node (node (node (node (lf 1597575) (lf 132507057873101) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 122610110881943)) (node (node (lf 927837191354318982) (lf 16175145137) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 12483436602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 7896026202252887867526) (lf 138555110064352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 53332488618016)) (node (node (lf 12684894365) (lf 3195197) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 128658162139236) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 66527500738633))) (node (node (node (lf 188423) (lf 8855504637150434525356) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 16912449541) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 136903762026649)) (node (node (lf 3422740499) (lf 2040041) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 16107315312) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042021443) (lf 123709890928797)) (node (node (lf 101715631349909) (lf 3195149) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080961229026328720) (lf 119859250413626) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 58829979639883) (lf 876643)) (node (node (lf 6375858207) (lf 3195211) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 62127843434569) (lf 136904835670185))) (node (node (node (lf 237585) (lf 69826438324303) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 12483354682) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 52232909905947)) (node (node (lf 46732801187861) (lf 16980353213) (lf 46732801187861) (lf 46732801187861)) (node (lf 3984766962290204688420) (lf 125354526933016) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 87421711769747) (lf 3162391) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834773) (lf 138551887888456) (lf 33538661834773) (lf 33538661834773)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 2214830105) (lf 3318163) (lf 2214830105) (lf 2214830105)) (lf 1116994424628740248) (lf 132506252353737) (lf 131407546245323))) (node (node (node (lf 918828892453732484) (lf 1974385) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750308872) (lf 16107233392) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1144019321196298414) (lf 1810525)) (node (node (lf 7822230220957683957892) (lf 140203773386943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 131952670539816) (lf 7449485359) (lf 7449485359)) (lf 927851487757353094) (lf 140202699612367)) (node (node (lf 2214830107) (lf 3309863) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 16644751480) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 60480119423014)) (node (node (lf 6644080675) (lf 139269) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 50583239802948) (lf 59930565189677))))) (node (node (node (node (node (lf 548869) (lf 62129722662957) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 10201636888) (lf 6644129827) (lf 6644129827)) (lf 855787295844155546) (lf 121510599237829)) (node (node (lf 647215) (lf 508967238281003088) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 17046683655) (lf 128104447402121) (lf 128104447402121)) (lf 4228358193) (lf 51133398294605)) (node (node (lf 10256524826167014998022) (lf 17114800353) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 9371954918370892693662)) (node (node (lf 4093911069) (lf 3260715) (lf 4093911069) (lf 4093911069)) (node (lf 279253966913945622) (lf 128657491050586) (lf 279253966913945622) (lf 279253966913945622)) (lf 15906480325) (lf 7047258185))) (node (node (node (lf 1089541) (lf 139104127639757) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 14630821978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8389107757) (lf 119311441764553)) (node (node (lf 663569) (lf 811059) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 1753105) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644359235) (lf 123709890978005)) (node (node (lf 18143619768329) (lf 3227907) (lf 18143619768329) (lf 18143619768329)) (node (lf 7583703087) (lf 119858981978166) (lf 7583703087) (lf 7583703087)) (lf 119310502109321) (lf 15101305049)) (node (node (lf 8117414157133615939732) (lf 3178821) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136309) (lf 131957099724906) (lf 66524279136309) (lf 66524279136309)) (lf 16040730831) (lf 62129453998121))) (node (node (node (lf 1368199) (lf 69826572574827) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 1135011022027194524) (lf 9150593986187843240088)) (node (node (lf 10403094675) (lf 16712016089) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 17046683665) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 8265136760400524181660)) (node (node (lf 7969714099905612644488) (lf 3162383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 1876069)) (node (node (lf 10671579287) (lf 3211601) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 62128917192777) (lf 1925227))) (node (node (node (lf 630789) (lf 140203907735787) (lf 630789) (lf 630789)) (node (lf 819750800968704134) (lf 1753095) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216672815) (lf 423388398255423514)) (node (node (lf 99516071190675) (lf 8523726910) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 139648178307096) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 123710025195727)) (node (node (lf 120409073885339) (lf 3195163) (lf 120409073885339) (lf 120409073885339)) (node (lf 252230719546621972) (lf 125358553464916) (lf 252230719546621972) (lf 252230719546621972)) (lf 6241755211) (lf 129757943210148)) (node (node (lf 123705863954589) (lf 3309933) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399019) (lf 6107603027) (lf 130857723322538)))) (node (node (node (node (lf 548899) (lf 68726792429613) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 12080685108) (lf 11476983971) (lf 11476983971)) (lf 4094124085) (lf 120960776315076)) (node (node (lf 1695889) (lf 16175194349) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 11274616849) (lf 128105521225897) (lf 128105521225897)) (lf 34088887451696) (lf 68725718605853)) (node (node (lf 118207768879251) (lf 16980517089) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 468418346611163204) (lf 53332690051105)) (node (node (lf 6241624093) (lf 3211569) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091751) (lf 139652607492186) (lf 105015777091751) (lf 105015777091751)) (lf 5436465227) (lf 7584161833))) (node (node (node (lf 565253) (lf 132507057823917) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 95509714816837451367415836) (lf 123709622509721)) (node (node (lf 1712273) (lf 2040023) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 15033171985) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 252219172996694024) (lf 3326211) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 7583703081) (lf 131953610063926) (lf 7583703081) (lf 7583703081)) (lf 7969930299079227113608) (lf 15101272225)) (node (node (lf 4228128799) (lf 3342661) (lf 4228128799) (lf 4228128799)) (node (lf 31339772715033) (lf 136355548954736) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 132506789388457))) (node (node (node (lf 79790579942186610048679940) (lf 7584211023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3691323431) (lf 11274616839) (lf 3691323431) (lf 3691323431)) (lf 4228341791) (lf 1794139)) (node (node (lf 29138736029715) (lf 8389492828) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 100065759117336) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 1826911)) (node (node (lf 7969822190145161560200) (lf 3293455) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691405331) (lf 14362935368) (lf 3691405331) (lf 3691405331)) (lf 129206375243971) (lf 59930430971973)) (node (node (lf 14966579351) (lf 3277139) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 123709085573325) (lf 59930565173291))) (node (node (node (lf 9887797121271134814212) (lf 140203907735727) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 15033171975) (lf 26940786663433) (lf 26940786663433)) (lf 105015911309471) (lf 122610245001371)) (node (node (lf 117110136283283) (lf 2089183) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (lf 5302198343) (lf 140202833862871)) (node (node (lf 120409073868947) (lf 3211553) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 7449944103)) (node (node (lf 1008894837821505680) (lf 3342703) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 2287666513556575436826) (lf 6107586579) (lf 1941613)))) (node (node (node (node (lf 1597573) (lf 110016824881924623227781164) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 12483338298) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 120960574849172)) (node (node (lf 1433759) (lf 16175177961) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 12214255633) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 32989107322912) (lf 68725987057741)) (node (node (lf 100615985488019) (lf 139654890193120) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 131953475846196) (lf 16040452267) (lf 16040452267)) (lf 468418346611146760) (lf 53332622934048)) (node (node (lf 12684861595) (lf 3195187) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 136354475212896) (lf 105015642742935) (lf 105015642742935)) (lf 5302214727) (lf 66528037642341))) (node (node (node (lf 1613957) (lf 139104127590573) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 16107217008) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 123709622493337)) (node (node (lf 3422724115) (lf 1761463) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 15704342545) (lf 129204361715875) (lf 129204361715875)) (lf 55530236715075) (lf 139103053766813)) (node (node (lf 119307280507029) (lf 3227913) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 109963645616186) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 7181475939)) (node (node (lf 6375596059) (lf 3293511) (lf 6375596059) (lf 6375596059)) (node (lf 3825639449) (lf 139654620758136) (lf 3825639449) (lf 3825639449)) (lf 1712209) (lf 136905372803273))) (node (node (node (lf 6198790635083801870468) (lf 8523735147) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88858040197222780681601030) (lf 12214255623) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8523341879) (lf 51133398278219)) (node (node (lf 29139004497941) (lf 68726725247036) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 14362542104) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 50031738707987) (lf 3227925) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 128656283091016) (lf 1482805) (lf 1482805)) (lf 129207314800843) (lf 486445941139456036)) (node (node (lf 2214846489) (lf 3162463) (lf 2214846489) (lf 2214846489)) (lf 136901614280857) (lf 123709085556937) (lf 495455339819909162))) (node (node (node (lf 1417373) (lf 1144046262788374702) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325284) (lf 15704342535) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 117110136348821) (lf 17114587327) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 981886983818403986) (lf 3309861) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366442524820) (lf 15302574180) (lf 103366442524820) (lf 103366442524820)) (lf 14027432139) (lf 60480119652422)) (node (node (lf 2617548835) (lf 57349) (lf 2617548835) (lf 2617548835)) (lf 270248416591036442) (lf 51132995624981) (lf 62129722712109)))) (node (node (node (node (lf 1335443) (lf 132507057873069) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860061) (lf 14967038103)) (node (node (lf 1187857) (lf 132506789224625) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 13422362641) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 105180088500219139439820828)) (node (node (lf 7896026205551489900678) (lf 3162371) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 15101321437)) (node (node (lf 14832378013) (lf 3277117) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 131956697071716) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 66527500738601))) (node (node (node (lf 319495) (lf 9298240007368015970476) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 16912523388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 851282596235411612) (lf 136904298930377)) (node (node (lf 5570224147) (lf 2040025) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412161093) (lf 139103322218701)) (node (node (lf 101715094446217) (lf 3244301) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080961229026295952) (lf 123157785346106) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 58829979607107) (lf 811075)) (node (node (lf 10805829787) (lf 3244363) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 62128917192783) (lf 1117024664621449416))) (node (node (node (lf 368657) (lf 69826438324271) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 13422362631) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 423388948615282762)) (node (node (lf 83417800140907063963435012) (lf 139104060407996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 128653061865496) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 12913153249393756454942)) (node (node (lf 102815008792731) (lf 3211543) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140480991253) (lf 139651399532616) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398221003) (lf 130307766132901)) (node (node (lf 53328528777241) (lf 3342687) (lf 53328528777241) (lf 53328528777241)) (lf 1116994424628641944) (lf 8265082710607389065360) (lf 131407546245291))) (node (node (node (lf 253969) (lf 62129856946257) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 16643981319) (lf 92919941079177) (lf 92919941079177)) (lf 1144019321196298398) (lf 53332555817045)) (node (node (lf 7822230220957885309060) (lf 17114833145) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3154468903) (lf 136350717116456) (lf 3154468903) (lf 3154468903)) (lf 963880284776317062) (lf 140202699612319)) (node (node (lf 1946378261) (lf 3326247) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 16913186940) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 60479716769830)) (node (node (lf 2886000675) (lf 1187845) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 50583239802900) (lf 68726792478797))))) (node (node (node (node (node (lf 286727) (lf 68727060930637) (lf 286727) (lf 286727)) (node (lf 3615787041520735256611) (lf 11274616837) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103366643761306) (lf 121510599237781)) (node (node (lf 9961593105864873607174) (lf 508967238281003056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 17046757502) (lf 97318121808009) (lf 97318121808009)) (lf 4228358177) (lf 68725718605909)) (node (node (lf 10256632915856606773254) (lf 17114734817) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 40136939708425) (lf 9371950412022486253726)) (node (node (lf 6241394717) (lf 3309867) (lf 6241394717) (lf 6241394717)) (node (lf 252231819058266134) (lf 131956025983066) (lf 252231819058266134) (lf 252231819058266134)) (lf 15906611405) (lf 7047258153))) (node (node (node (lf 73733) (lf 139104127639725) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 15033171973) (lf 95119098552483) (lf 95119098552483)) (lf 8389107741) (lf 136903762043093)) (node (node (lf 1187977) (lf 679987) (lf 1187977) (lf 1187977)) (node (lf 10994736881380318609451) (lf 1753233) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 3615931174303144902723) (lf 123709890977997)) (node (node (lf 18143619751945) (lf 3260675) (lf 18143619751945) (lf 18143619751945)) (node (lf 3288703017) (lf 123157516910646) (lf 3288703017) (lf 3288703017)) (lf 128106595131529) (lf 15101305041)) (node (node (lf 1302559) (lf 3195205) (lf 1302559) (lf 1302559)) (node (lf 3825655849) (lf 136355146301546) (lf 3825655849) (lf 3825655849)) (lf 13893198023) (lf 66527500509225))) (node (node (node (lf 1630343) (lf 62129856929871) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 1187975) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 9150562459341049888920)) (node (node (lf 10403111059) (lf 16711884985) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 17046839422) (lf 3288703019) (lf 3288703019)) (lf 97926681079912863791333380) (lf 9298167940976811278492)) (node (node (lf 7969822190145161576596) (lf 3211535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 138550948364346) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 59930162520133)) (node (node (lf 12819095707) (lf 3244369) (lf 12819095707) (lf 12819095707)) (lf 101717107974313) (lf 101553310987325458780586000) (lf 61030211084363))) (node (node (node (lf 368669) (lf 132507192090831) (lf 368669) (lf 368669)) (node (lf 819750800901554310) (lf 1753223) (lf 819750800901554310) (lf 819750800901554310)) (lf 69823216672799) (lf 122610379350219)) (node (node (lf 117108257235091) (lf 8523595838) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 98967321215016) (lf 12685025453) (lf 12685025453)) (lf 8412670172896167501956) (lf 140202833862875)) (node (node (lf 102815008776339) (lf 3244315) (lf 102815008776339) (lf 102815008776339)) (node (lf 270245118056103956) (lf 128657088397396) (lf 270245118056103956) (lf 270245118056103956)) (lf 7315497035) (lf 127558718357668)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399003) (lf 5704933443) (lf 1071986469458493610)))) (node (node (node (node (lf 9518817198302440767492) (lf 110016382146554406048989228) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 12214255621) (lf 93469629776035) (lf 93469629776035)) (lf 4094124077) (lf 990910679573102740)) (node (node (lf 1302663) (lf 16175194345) (lf 1302663) (lf 1302663)) (node (lf 128105521160329) (lf 11275477032) (lf 128105521160329) (lf 128105521160329)) (lf 34088887451680) (lf 53332555767885)) (node (node (lf 100615985504407) (lf 16712081633) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 360328107062231048) (lf 53332689952801)) (node (node (lf 3394471143134332141588) (lf 3244337) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 105015777091735) (lf 125359358771296) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 8121032777))) (node (node (node (lf 1122437) (lf 139104396091597) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 15704342533) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 119311441666201)) (node (node (lf 1204243) (lf 2039991) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 15033573472) (lf 129204227498147) (lf 129204227498147)) (lf 111063963566275) (lf 139103053766869)) (node (node (lf 252219172996677640) (lf 3350935) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 91882494582086001678942224) (lf 136351656640566) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560226109437932765320) (lf 15101206689)) (node (node (lf 6375612447) (lf 3162439) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136297) (lf 138554572243056) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 136904835899593))) (node (node (node (lf 79791760533807327459983364) (lf 7584210991) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 11275395112) (lf 3154436131) (lf 3154436131)) (lf 8523341883) (lf 52233044189267)) (node (node (lf 46730922074131) (lf 8389492796) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 102264782405656) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 53332690034767)) (node (node (lf 1269787) (lf 3326223) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 119860189937736) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 59930430971941)) (node (node (lf 14966841503) (lf 3178845) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 123709085573321) (lf 61030076801067))) (node (node (node (lf 1286289) (lf 140203773485263) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 15033491552) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866551) (lf 122060556427466)) (node (node (lf 99516339658901) (lf 2089151) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (lf 5302181955) (lf 123710025162911)) (node (node (lf 837756402579759250) (lf 3277089) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 139652204838996) (lf 101716973625493) (lf 101716973625493)) (lf 6241755205) (lf 7449894951)) (node (node (lf 1008894837821472912) (lf 3252619) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 279256166205636650) (lf 12470404363979179180050) (lf 62129722712165)))) (node (node (node (node (lf 1204359) (lf 132507057873125) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 13422362629) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504349) (lf 990910679573102740)) (node (node (lf 1695903) (lf 16175177937) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 12215001142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 68725987057693)) (node (node (lf 6715326495144419672198) (lf 139654890127584) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 136351522422836) (lf 12819226791) (lf 12819226791)) (lf 128106595147973) (lf 436900847076114464)) (node (node (lf 14832345243) (lf 3309875) (lf 14832345243) (lf 14832345243)) (node (lf 12819292327) (lf 138553498501216) (lf 12819292327) (lf 12819292327)) (lf 6375989323) (lf 62129454227529))) (node (node (node (lf 1105927) (lf 9298240007368016167116) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 16643981317) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021021) (lf 136903762026697)) (node (node (lf 5570207763) (lf 139654621479094) (lf 5570207763) (lf 5570207763)) (node (lf 129205167055019) (lf 15704662122) (lf 129205167055019) (lf 129205167055019)) (lf 46734412128323) (lf 123709890928845)) (node (node (lf 101715094462601) (lf 3326217) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030833321) (lf 116560715481146) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 6778806339)) (node (node (lf 4228112407) (lf 3342663) (lf 4228112407) (lf 4228112407)) (node (lf 8120639541) (lf 139654889193596) (lf 8120639541) (lf 8120639541)) (lf 62127843434573) (lf 136905372803241))) (node (node (node (lf 7379382255801213173892) (lf 7449960527) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 12214919222) (lf 96218610196643) (lf 96218610196643)) (lf 8523341871) (lf 51133398278171)) (node (node (lf 46731190542357) (lf 16980484317) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 119856968712216) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 69825498701855)) (node (node (lf 10404224882845128286226) (lf 3277077) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638579237) (lf 131954818023496) (lf 31339638579237) (lf 31339638579237)) (lf 129207314768067) (lf 468429893160960036)) (node (node (lf 53328528793625) (lf 3211615) (lf 53328528793625) (lf 53328528793625)) (lf 136901614182553) (lf 132505178579145) (lf 486447590205374506))) (node (node (node (lf 1679517) (lf 1144046262788145326) (lf 1679517) (lf 1679517)) (node (lf 3837174991453258285064) (lf 15704580202) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551833759) (lf 120960977551514)) (node (node (lf 6641530511650192507012) (lf 17114718431) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 118211393167559) (lf 140202699612375)) (node (node (lf 981886983952621714) (lf 3211559) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101167217803412) (lf 15705227370) (lf 101167217803412) (lf 101167217803412)) (lf 13758980293) (lf 60480119652390)) (node (node (lf 2885984291) (lf 1105925) (lf 2885984291) (lf 2885984291)) (lf 279255615845777434) (lf 46734814781461) (lf 68726792478821)))) (node (node (node (node (lf 1597587) (lf 139104127639781) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 1753093) (lf 55528894308389) (lf 55528894308389)) (lf 4094074925) (lf 14430036119)) (node (node (lf 139273) (lf 16174948529) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 13422960712) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 105181121531399715726917660)) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 15101321433)) (node (node (lf 12684861589) (lf 3309885) (lf 12684861589) (lf 12684861589)) (node (lf 3825655861) (lf 136354743648356) (lf 3825655861) (lf 3825655861)) (lf 7449862223) (lf 57731139051561))) (node (node (node (lf 581639) (lf 9298240007367613317292) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 17046683653) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1135011022429913260) (lf 123709622395033)) (node (node (lf 3422773267) (lf 2039993) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505183301) (lf 139103322218653)) (node (node (lf 119307280490633) (lf 3260685) (lf 119307280490633) (lf 119307280490633)) (node (lf 1080961228892078224) (lf 125356808634426) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 12175256455500821782594) (lf 811043)) (node (node (lf 10805829783) (lf 3293515) (lf 10805829783) (lf 10805829783)) (lf 3825541145) (lf 53331750395977) (lf 1117024664621449384))) (node (node (node (lf 630801) (lf 8523735119) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 13422878792) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705591) (lf 423388948615282714)) (node (node (lf 83418980732527781374738436) (lf 2089087) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11611234469) (lf 131951596797976) (lf 11611234469) (lf 11611234469)) (lf 7822338331541218279556) (lf 12913288357932668928030)) (node (node (lf 120407194837147) (lf 3227927) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661720085) (lf 14363033684) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398212802) (lf 128108474179749)) (node (node (lf 6509830173) (lf 3178861) (lf 6509830173) (lf 6509830173)) (lf 1116994424494424216) (lf 8855378520966094717072) (lf 130307900137643))) (node (node (node (lf 385031) (lf 62129856946225) (lf 385031) (lf 385031)) (node (lf 128104447402149) (lf 16644104312) (lf 128104447402149) (lf 128104447402149)) (lf 1144019321196232862) (lf 53332555817037)) (node (node (lf 1237015) (lf 17114833137) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 963883583378350214) (lf 9371954918371161194702)) (node (node (lf 4093878299) (lf 3162411) (lf 4093878299) (lf 4093878299)) (node (lf 30239992635415) (lf 17047404670) (lf 30239992635415) (lf 30239992635415)) (lf 14832771277) (lf 1908841)) (node (node (lf 3422871587) (lf 1089553) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 46734747664404) (lf 68726792478765))))) (node (node (node (node (node (lf 286739) (lf 68727060930605) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 11275378728) (lf 11208532131) (lf 11208532131)) (lf 104466155389082) (lf 119311307415701)) (node (node (lf 1302673) (lf 508967238012370992) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 10200743953) (lf 128104984289445) (lf 128104984289445)) (lf 4228259873) (lf 51133398294557)) (node (node (lf 87421443301523) (lf 16980582641) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 44535120453641) (lf 1843297)) (node (node (lf 4093878293) (lf 3326251) (lf 4093878293) (lf 4093878293)) (node (lf 279253966913847318) (lf 136354072559706) (lf 279253966913847318) (lf 279253966913847318)) (lf 8707854109071898132676) (lf 8121098345))) (node (node (node (lf 172037) (lf 139104396091621) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 15033475168) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 119311441764505)) (node (node (lf 1319057) (lf 6577340466) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 14630469649) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 139103322218715)) (node (node (lf 252219172996694036) (lf 3285391) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 62125695672361) (lf 125356540198966) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013001) (lf 15101304993)) (node (node (lf 2214846491) (lf 3227973) (lf 2214846491) (lf 2214846491)) (node (lf 3825655833) (lf 138554169589866) (lf 3825655833) (lf 3825655833)) (lf 14966972619) (lf 136905372803301))) (node (node (node (lf 1122313) (lf 62129856929839) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 10200743943) (lf 2751782947) (lf 2751782947)) (lf 4228341815) (lf 9150593986187843141784)) (node (node (lf 84672462880915) (lf 2072701) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 92369177608216) (lf 3020251173) (lf 3020251173)) (lf 97926681115943859833552900) (lf 9298154428528259072156)) (node (node (lf 7969822186296669536392) (lf 3244303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959873587) (lf 139650460008506) (lf 3959873587) (lf 3959873587)) (lf 129206509478091) (lf 59930162520101)) (node (node (lf 14966579355) (lf 3342673) (lf 14966579355) (lf 14966579355)) (lf 101717107974297) (lf 101553901283135817486237712) (lf 61030211084331))) (node (node (node (lf 630813) (lf 132507192090799) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 14630469639) (lf 1384489) (lf 1384489)) (lf 96114251522628260181950494) (lf 122610379350171)) (node (node (lf 99516339626131) (lf 69826371108926) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 100066832859176) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 123710025195679)) (node (node (lf 120407194820755) (lf 3277083) (lf 120407194820755) (lf 120407194820755)) (node (lf 270246767524872212) (lf 131955623329876) (lf 270246767524872212) (lf 270246767524872212)) (lf 5436448837) (lf 129757741613220)) (node (node (lf 123705863938201) (lf 3285391) (lf 123705863938201) (lf 123705863938201)) (lf 33539064487963) (lf 5704933395) (lf 129758144315562)))) (node (node (node (node (lf 1204357) (lf 110016824881924623630434348) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 12214902838) (lf 1351717) (lf 1351717)) (lf 4094124061) (lf 120960776315028)) (node (node (lf 1433735) (lf 132507192074417) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 12080021521) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 34088887386144) (lf 68725987057749)) (node (node (lf 118208171548823) (lf 1144052860462170336) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 468414498119122952) (lf 53332555735073)) (node (node (lf 10805813403) (lf 3309873) (lf 10805813403) (lf 10805813403)) (node (lf 12819308727) (lf 128657893703776) (lf 12819308727) (lf 12819308727)) (lf 6376005711) (lf 8121032745))) (node (node (node (lf 1220741) (lf 139104396091565) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 15704563818) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 123709622493385)) (node (node (lf 1543675923) (lf 2089175) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 15301640209) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 121510733455517)) (node (node (lf 88520954929301) (lf 3178761) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 138550679928886) (lf 97318524526761) (lf 97318524526761)) (lf 8560262138234951729288) (lf 8302034753247350751392)) (node (node (lf 2080595991) (lf 3211591) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136281) (lf 139654083887216) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 136904835899561))) (node (node (node (lf 79791760605864921497911300) (lf 69826572574799) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691307043) (lf 12080021511) (lf 3691307043) (lf 3691307043)) (lf 4228309039) (lf 52233044189259)) (node (node (lf 46731190509587) (lf 8389361724) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 109961363914776) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 69825498701915)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 123158724870216) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101716973658265) (lf 132505178595529) (lf 495455339820105802))) (node (node (node (lf 1417361) (lf 140203773485231) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 15301640199) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 17114718431) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 14362673192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027628456416746422278) (lf 140202833862863)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 14631485530) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 6644359207)) (node (node (lf 1008894837687255184) (lf 3187075) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 279256166205636634) (lf 1744981) (lf 68727060930667)))) (node (node (node (node (lf 1335431) (lf 139104396091627) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860085) (lf 14967054551)) (node (node (lf 1695919) (lf 16175145169) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 12482723857) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 7895918115861830975622) (lf 139654621692128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (lf 110514274869385) (lf 53332622835744)) (node (node (lf 10805813397) (lf 3178813) (lf 10805813397) (lf 10805813397)) (node (lf 12819292311) (lf 139653010145376) (lf 12819292311) (lf 12819292311)) (lf 7449731147) (lf 62129454227497))) (node (node (node (lf 73735) (lf 9298240007368016167084) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 16644087928) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 119311307448473)) (node (node (lf 1812127763) (lf 2039929) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 16107044881) (lf 129205167022243) (lf 129205167022243)) (lf 55530505150531) (lf 139103322218709)) (node (node (lf 88520954912905) (lf 3178765) (lf 88520954912905) (lf 88520954912905)) (node (lf 797232803100295312) (lf 14362820666) (lf 797232803100295312) (lf 797232803100295312)) (lf 58829979623499) (lf 6778806307)) (node (node (lf 6375596055) (lf 3162443) (lf 6375596055) (lf 6375596055)) (lf 31339638497305) (lf 53331750412361) (lf 132506789159081))) (node (node (node (lf 7379454313395251101828) (lf 7449960495) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100616656707747) (lf 12482723847) (lf 100616656707747) (lf 100616656707747)) (lf 8523341855) (lf 52232909905995)) (node (node (lf 46732801155093) (lf 16980484285) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 123155503644696) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 69825364451407)) (node (node (lf 10404368998033204142098) (lf 3326229) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 136352864600136) (lf 33538661834789) (lf 33538661834789)) (lf 981897982156300482) (lf 486445941139210276)) (node (node (lf 6509830175) (lf 3277151) (lf 6509830175) (lf 6509830175)) (lf 1116994424628740264) (lf 132506252353741) (lf 495454789460115498))) (node (node (node (lf 1679533) (lf 1144045712696787118) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325256) (lf 16107044871) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 860289795624386718) (lf 122060489179290)) (node (node (lf 7822122132367603810436) (lf 17114587327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228259887) (lf 128654135607336) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 1286173) (lf 3227943) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 16107880560) (lf 103366241058964) (lf 103366241058964)) (lf 14832738507) (lf 57181181886502)) (node (node (lf 3422855203) (lf 1089543) (lf 3422855203) (lf 3422855203)) (lf 105016045559979) (lf 51132995510293) (lf 59930565189709)))) (node (node (node (node (lf 1597603) (lf 130307900350669) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1753221) (lf 55528894341157) (lf 55528894341157)) (lf 4094074909) (lf 999917878962077846)) (node (node (lf 270353) (lf 8892402629997261095088) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 105181121517887267174711324)) (node (node (lf 1253401) (lf 3195139) (lf 1253401) (lf 1253401)) (node (lf 62125695688749) (lf 116560447045686) (lf 62125695688749) (lf 62125695688749)) (lf 128107132035269) (lf 15101321425)) (node (node (lf 14832345237) (lf 3309887) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813353) (lf 138553766936676) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 66528037642313))) (node (node (node (lf 1122439) (lf 1957999) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 17046741118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1135011022429913244) (lf 136903761928345)) (node (node (lf 5570256915) (lf 16712016089) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 16912449553) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042054213) (lf 139103053717709)) (node (node (lf 119309428007061) (lf 3293453) (lf 119309428007061) (lf 119309428007061)) (node (lf 3691421747) (lf 128655343566906) (lf 3691421747) (lf 3691421747)) (lf 12175328513094859710530) (lf 7181459523)) (node (node (lf 12819112095) (lf 3342667) (lf 12819112095) (lf 12819112095)) (lf 8120639529) (lf 62127843418185) (lf 1117020815994978472))) (node (node (node (lf 237573) (lf 8523735087) (lf 237573) (lf 237573)) (node (lf 783718705347707014) (lf 14227767303) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216705583) (lf 423388948615217178)) (node (node (lf 83418980840616371454885892) (lf 69826438225983) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992683) (lf 136349643374616) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 12913288357382577569822)) (node (node (lf 102814874558611) (lf 3277079) (lf 102814874558611) (lf 102814874558611)) (node (lf 270246767524986916) (lf 119860995244116) (lf 270246767524986916) (lf 270246767524986916)) (lf 1679437) (lf 130307497435301)) (node (node (lf 6509830169) (lf 3195245) (lf 6509830169) (lf 6509830169)) (lf 1531963) (lf 8855446076609906966672) (lf 131407411765419))) (node (node (node (lf 385055) (lf 62129856716849) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 16912449543) (lf 101716168335497) (lf 101716168335497)) (lf 1144019320927797406) (lf 68725987057755)) (node (node (lf 30238247673875) (lf 17114833121) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468971) (lf 139649252048936) (lf 7449468971) (lf 7449468971)) (lf 963883583311200390) (lf 8265145767599913156766)) (node (node (lf 6241361947) (lf 3195179) (lf 6241361947) (lf 6241361947)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (lf 15906513101) (lf 7584161893)) (node (node (lf 6644097059) (lf 1187973) (lf 6644097059) (lf 6644097059)) (lf 104466222637226) (lf 414377900465750036) (lf 68727060930661))))))
set_option maxRecDepth 524288 in
private def p2464939 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23f455c8d6f8b8635b60ef87189ad7021c52280f101d60452686c01d02d634326b4c7ef1195359e3f58d658cf2232a6b1c23507b5357e2048d5e9ac31fac3b14d5f8cf2233a6acc417119d23d647a87e08e0b23ac3824d438812233a382cd591a86022c04387030d461c126aec7ff119533ae3988cea9ab322cc45786cb1ab1356e43a87e09ab32a5464c8ac49aaf233c20484111a81355645b89129aa7029c052839b07460ebc5488a890c4e03c40a54d5190821ce43b94d4f867e0d7a690c4e71a41351e0648d469a9b03ac1bb4d4b846a1f026a4c3d701e20f6a6a3c4af0c21351610e8c1e9a8701c40368aa51a861bac37a86c29a872a9469e8cbc9a83100454c4d3f907e238269ecca3158934ee3f58750985f13bc61780849a7321244704d3791562af269ac0d706c534ce12587749a63170c3884d2f907e1f8455a4d2d88160fba695c1df0e2534a610e83669a4f092c19582769a4b23fc3614d2386562212690c83f0ee5347e42188e09a3b11144724d1b83be04b268cc4bf0bf9345e3cc8c209a2b12bc2fe4d138812236a688c6cf1a1f214c4704d0d8ab219da685c44d1899342647e8ac49a0f214c3b94d05868e0e0a681c5c311113406429877499ff111c1c08269091533f6078837699f712f43a84cf98d9619b267bc447070533d61a788a699e72ab4678c68f119533be3f588da99db1fd44664ceb84961dda674c69119cf17942f38be699cb1ccc3fb84c10ea1338e52089fb0136033406a8be699c30d1c4534cdf915a2a5266ec7330fda1e4c3a84cdb83b2034c093491f93e2247a66cc1dd127324e40424cd785a63356166848a930f2334560492d930e14f449689be99a70b4c166849299a3170c4414ccf867e0e0a666c7d70fa2159429e4ccb90a6326a664c1d708a21242663cac5198b22bc5524cc387a20a62660c0d306c132fe205848c997b22cc54a4cbb876a0d04205835e997324dc0354cb781ae17ea65ac799195d2fb61a2891d923a2fb2659c421119d32c606b8360995f12fc3a849b793de26da21fc4a90aea138a21ec43f00e610f2656c57f0af61d82655c58109b932a62c084e2994f0124096462596fa18945b64bf78d662fda652c22f0041328e3658c989943095414a4c9f89b2185264eca2d0fea28a264dc45311c5326622988e4991b00a4012824b0f2209d2639cc3f1451310e11a87ab0ec526664f88998985b10e421b8c428a1b28742868c2d191a28d41dd8c6f8052009c6444c53846a1eac627c8150ec5143650e850d185931262c78c72988720b403c49d393de274a286c50d141127e6015802718a514366468a35020203f42868a39075e009c012812d03be289447f890b147a28c44f9c4531881143651a83af143a00ac0138025025a077c512850d0c4228642fe8c29114a313c4fc89f308a6238c47283810b3a1b6c181894d93b6249e042892d129914360128027146a0ebc09681df144a07444638a1d00c601844fc802b115e28f4488845310f2310c47286cb0b3a187c2738c4910a6250c4a4891d124e27044ee89d70b921b6c2868c29142a28642ec8c6f0e5e30fc33c880d1195325e20b83ee992b170c38b4c9382d619da648c8a50bf9323e25384f8991b22ac50e4c8b90ba2382644c33f06c5321e0b58406990b20a403c4c838fd62332640c4d90ec131c64168c7098ff212463ec7310ee531ee398877698f31cc4424877f0ee931de18a809898eb1b4c38b8c738b222382638c82f00f131be3be87810f1e28a45e38a048ef7214c3bd4c6d89aa182a4b0c9ef12c131ae0e6847e98d323942ce88e2928b02140ab894512c727c44b14c678ffe1dfc60f4c6588621002631c36f0ecd3186210836698bf08d43d8876298bb136c03c4c5b8822233a62cc6f30aa619da62bc4cf0c153156419807898a71a3c3004c518d962382627c8af147930a601580271851313636788e4989722cc50e4c4993f227cc47288e30b3a3112623c6a30ce1311642f8084988724144718a3c988321244714c3f8e6200ac0148754987b19fc4674c3b89d61dca61cc7310ea925de4f68976986f0d0461ac029004e0d8a619c4d90a6530c62ce8772985f251c4d8c9ed136130b64598a0c9857139c3b94c298bc617f2613c9671307279c4c14c258682105c1af4c23867e0e7c1b14c21897e1d5260fc7310ea530762f188a698370bcc1504c198eca1d8c2c1882b00f1305e15b87e8982b1ccc3f687d09827083c1bb4c118e661fd43e74c0f8fea2f52606c7330fad302e2bc82e100f130262bc8674980f0a9c2014c05819217ea601c20f0ecd3006064836297ff10040e6867097fb05ac3384bfb897e17e25fcc24b07012f96006821f17c92fde358807897eb10d45ef4bf38fc61fa4176857900f12fc618a820c92732514490c06b124224e25f7c8410ee92fb648d800c97d715543f34be981b22f9e0068be580d6246c4f7893697c71e4c3a94be1928627bc4e04bdf904a208c03c4bdd8aa62f6e37c866c97b311744714bd78ffe2f5621088cc97a713c42a784ac97a3093c1288bcf801a021448f89f112892f364a28084979712a43f04bc981e218425e3c4d9178b08d43b24bc397762ef41d4823517830efc5734bbf8f0e2d9a5dec39b06e22eee1d483b516012ee65dc8b9d0efe2eaa5dcc7810f0e2e6a5dbc02f018606440b6808700f1) (ReplayFast.packedGroup 6 0x26e24bfc9f112fd25464f88950929327bc4a4497d93de25f24acc9ef12b117b64e585ec929727242f6435193260d424a4c99106a125064ca8350810b252c042493d92920212035c94100d524ee49d806a925724f4035400d92560032494c92900192496492800c9247248c0064dc18f0637025e8c03b17a1246e014891a9b8f1cc46e34c2d904e30b266dc3b319b51dee39c877a9bdb0f546f64d458f0a3512637c3a318dd040e01c8102865b028419641e1813e078206ec02701b9037e01380de844300a411042238052088a082c0390209094e01d825289df00f427744c580561312261c02b0985131e01584c68b8b028c2e2404d804a0132025c0250095172605185c88b8f028c2e3404f804a013a06dc02701b537ce16e8df29c7b02a471e4c8f808a323a655c033195532a60198ca889ff011427f44fb808a13ea27ec04509f913e602284f889c300cc2704057807e015a2f0c0ab0bc1176e05585da8bbf02ac2ef45dd8156177207ac02f01e903de01780f681f300bc07c433781520cda19dc0a906750cf6054833c83d3029c0f441ed814e07b2029c03f00a507be05381ee80ab00fc02a4c1b858a306a08ac0410229045e02081168237010408d411980820462131c04304c50976021825c823b010408e44dd8066137207dc02f01f50ce60548338848300c412041eb814e07aa130c04304c10996021826484bf010c12f44e38066138a26fc03309bd139601984e4847f00c411f423b806208ea11ec031047908e601882389beb00bc6fa4dab8aea36aa21fc033087d246e398873b0e7a0034111891b13de25ba71fc8a3069208843a94e3d85b60ce271dc81f0ec538e60ef83b3091938de0d086c91c6b01dc2214e338aa619b2718c5530fc138be02885309c5b154c2d84e2b88c6238a714c0510295389e3ee86749c4b0a9c18d4e2389ae1da2710c81f0fc215d43b04e1f838e100270ec819103601e270dc2af07fd38660c488ce9287250c0424e1785c20aea70ac5110a26125c2634e138d2a384621488ce9c1f0c1418183809c1b1194705c6d511c93826069842906c1381e0c48360927f01ac4ec893e9c0b22843a84e038fde2332700c67f16bd37fe34988ca9bfb1cc45b1491f923e00324d4c9d91351269e4f689a69bf70bdc17a83809bf310241ff49a593e226926fbc7ed16c937d6061819101f137ce104823e9be301440a04def84160ffa6f6c0510c7e05226f5c67f119537a616e83fe9bcf093c39e87749bcb171c5f0cbe10109378e15b83fe9bc3083c1af4ddf899a1d826eec5b30a55376e20488cc9bb315442564dd789ae1d82642c40707fe064c5f948379056321241ac83500ee20da4d6c9ef135937563cb8d229ba70d1c22e83ee88f701d4039883888f311ec04984789b231a546c888ce9ba32bcc5c88b9716760cac226848a8d7b1b0435f80788d771aec35e80789b9f01d403b843a9b9b073423e4dcb8b8621043c48dc98fde220a6e3c7810eed37161ba8371033a03da6e1c411167d37063988cae9b7f0d1c6dec447070136ee114876298ef010c63b4db9805e00cc3084db78bc62fea6dac2e5087536ce1a0833f163536c653e80989b5f22a46d6c8af16f1250e4f789429b5712a42ac4c2d945630b45874da9805e00cc3094da791ba244a6d2c34106bd368e25f850a9b431fd44654d9f865622226cec67918b5366e3bf87509b2f10244684d8d8c6a3632697caa51a5e34da6c5c8a50bf534be5528d8b116634ba6c8c1830e25355e39c88531a6534be54a88af158a2b0449b8089010e19e423f8d2f0cd2355a6c5caa5115e2b146c48ab9126e022404386ad154222cc54a83a908fe114c6658ab5102e23646c5838311c60cfc1a3883f15222a643f0866918c9362e49b8a41013627ec471883f10ba1f843f186690536100454c834707ea23941c081b3016e1db45e885e5114d36264598a95115e27cc5624d87907e1f8a6c2c4bf0c01360e22288e29b03210455a493780da01c449b86c30d8e35c648588ff194b361455c4937954a24dc55486b7155a329455c8d811aa722bc5624ca5926e1adc5568aa911fa362263fcd8311c931163bf8c7e926f2a9403680710d8a32945588ac10cf22aa4520809b13f6357455c8905158a232c467880b10121094035893713de360c4a188e311ca167436c8c44994b35c46c3806d00e21b1c5608aa50cf222ac6528cb31521329655e86791b162b0405580a513fe29144598a951aa6232c46787eb0812364454e84d90a5618443b384f301d632926c8c7051b22365c30480f10ece2a241078235151a092c6ccc04904e9365e308875d06ed36464ff8a451b221d843b1861f09a6083c11a822f151a0084125810b04ea01245444d8b8efa1e346c54d2f88a6232c66588e30fd634ba6cac0490a1d364e41f88e29b2329140458c33191e1d826c7cc5b153136363d68c329b1730cc54e4d41888a11346a04d879552361c55c890b11fa2ab46c4cac50d9e23946c18aa49b0f33146c2cac5154a21244718d8388a632f2619c0ab014a30ca6c0c8491af135fe4558aa49afb170c2854d7b8a1209e26bcc6cf11c135c63918d709aef11344714d758fda35ce3998752928f251c0424d71955201b403886c30d8a35c43138aa49ae335cc5628a89155a19e455286231ae22a726b9c679155a2a243678d2a9ae3)) (q (ReplayFast.packedGroup 6 0x17e426084b91972033c48f4f619eaa17e27afc943179a3bf47af8f550bf53d7e06a80cd096b32e425a891e9ebb1cdc39a891e9eb7214c5c74f59836e0e0a7abcefd196e3d562f285e7123d3d4e25787649ea3250c5e68947124632e477e84b49e9f082c15c4f4d91562dea7a5cf3d19753d262058e389e8f111c5984f45813a028413c4f43829a19c23cec4bf0f3a17e44508c209e830be418182729e7b239436986d511c63c84108802906823cf410c80291dfa217c5e64f3d9e6a3cf42f285f91e7f12744534f3d924a248c4b3894702ae3cee17f83f49e73250c5e68cb91dfa13043004f379286251c5e68cb91dfa12d44918f358bce03442fd44b58bca12d42fc4f3386820d840688a7b15763ac61c18e0f1d62040a798c8b316f13cbe25787669e5b31243884f2b897e1d5a613c157184e0a8a794c73316e93c9e15687e29e4b102c791c1d709193c861a084151e3f03641b04f1d803200540214f1395fa3c4c5d84f1b809209da78cc7d10aca1f5a78bc8210ecd3c5602485129e270ee455f8a7f089a238c472859d0daa05e2788c8010b82220a787c7330fee1f42776c21d0e62351442f8eec82f30d04226840b02f13c3610e8da49e1708743ab4f0990922eb24a2c2ff128905e61b083ef091638e424680b102f20c8406e8953128d3c1e2d38daa9e0b1b6436b8ee50e82247c5e6845f1e07216c4714f018772178c5558a2514d60d0410e88a71df60d8c39a873701b2034448e8cb91dff1a0c7564efd8d221a344904efb87723b461a08ed09df30d8c2fac8a10bea1d5277bc84917b13bd6108821919cd3bce2f285e712393bc63468ed89ddf17ac4914eed8eaa2f342b789209dd7203c03589e49dd308746a34ee78f4a2d426a3c7551a8e0d8a772c73f1dc717a44534ee18492091c5e74edf88160d8276ec6270c153b6e33e8ed98b7a1c4276bc20f0ed13b563b2876105d608e2656ccad0bb53b4e195848a9da3104c767c21906bd3b362f585e902a22f3a765c32112713b263d387629d8f0cac1d8848a9d8b254c4b24ec388ba0e0a760c739114d3afe230845f12713af606e892512a90b6610d840d064a0a7416c4ebb82a62f9a75cc95312753ade051809f0e2d2aa65548019002a005c4e44eb5898a00344d54eb38682229a754cea902a90b663fc82d89d6325744a34eaf8d1a3ab626085f89d571cc44534ea992c62f32753c3bf076a2b92752cea5075a0ee45804ea595ca0e8c5734a79881629e2751cb7d16e23a863678b6e9d3f0d1c1c04e9d85521f9274dcb930cfe2e1a2d5c5a10b5614c274cc2b719093a5e2e085bb12713a5659f8e93888e0fba748cb7516ee21043e8451d8a3a148444f4e8f93be33b44f84e8d9d1a2b9c1e18aca9d1b0ebc1d68ac69d172ca43fa8b269d132e843cd8afe9d0f20dc03c84db0ecd3a16189831704193a0e15b8e1d0fc53a0670e87e09cff025c2d387e914da0ae273ec5ab0b4e12b273dc1cb023539e62d584fe9a031ce46804e77971e19fc5c14e659cca39d622688e49cdb39b4739cba90fea2e82738c8410f9d39be0e3816c9cdb2ea47308ba09cd71cc4734c7f50ea1399e2088cec9ccb326458d4e6393e2277c730c7330ea139367268ba30fea2e6a72fc45d11c933ae5d08aff19d62cc272ec0930e051c06018802f06e91bf638080950df9396e048808d0e05396644688930fc1395e26a852a9cab132c2954e5383960472728c7970f422e7202bc0a500ad393e7278ae7074e2b1a727c3bd074a2b2a726c7ef0ffe2e62725cb8d0cfe2e02724cb271c7a2c02723cdf30d8a182a6f9c611033e182a382c7050d5637ca722c4a9099e3902542c01b1509390e03a816c9c831f84536883c9c7f1d9c532c20914c938f610e8c249be719943578a6d00f12a160758a8186ea0dcc174823a94fb06a44a14a7986820ec410e835e94eb111c1d2848a94e315542564a6d8fc20b843f44a6983be0ef42494a6585ba08e2530c347088e0e945fc4a5d9796136c2ab87e094ab086c60f4a51867e38fa526c781187d008651980209493287c52a4a4594362942521ca0f149928ee51d8a48945f289c5224a23946e290a4faca3f13e927c651789f093df285c4f749ed941627b24f3ca0313cd277e51589de93b3281c4ec49cb9426272a4e4ca23139126f64ff89bc937327f44dc403f805a00fa01ac9f70069268601189a094b300c46f94099860e38f202bc02d00ad014e016805280ab00b402a404d813a0132025c09d0095013e04e804e809b00dc026404b806e012a027c037009d006600c8098802f005c04c4015802a0262010ca7900412956532802094a329840104a4d94aa0082524ca81004129165368020948729f401049f5950a00824f8ca75004127be52e802093db294401049e7949200824efca710041276652680209397296401049c994d200824deca45004126e65218020811f023c010408d811a0082022c0450041010e0218020807f00fc0104035806a00824d0c9f500410246048802080830104010406b934201aa006c9a1001925ee4d0897a926b268449a49579342255a042c9d9010924a64ec8928936727644de499593b226ca49ec9e7127924ae4f3892a924b279c492492393da248a4b8c9ed12e125764f6895c92a727b44a9493393da24ca4a5c9f112950d464f88350932727c44ef499193e2) (ReplayFast.packedGroup 6 0xcac7fa8afe9fef077c06e4ff594ea22b45984ff38e2206b438c4ff191662cc27f7cb311fdb22cc5be4feb8b8215bc4414fe98e82229a7f3c5e30bf133fe03e8aff17660ee41a0840b19762df44598cff16613f966258fe381920d827f0c1dd03121c4a7efc4d91ef93f7606486129efb188c3054ec9815e040a600c20f18013746313860e98971ab4307407d80fa312c5798dd1172a3df41d88417119a1fac53c8c25171a083c7644f7d989601f46e889148407080c7be4fdb8682194632883ee9fab20144414dd195e60f7c483840b07623742625cc4b1faa01f27ecc7630ece1eb426e4fd3876e32c2625cfd300fa11341d88c4a9faf13643084327864e201c4424e9781463a5a7e9c07d1fa63f564558aee9fa701f47a689071f9e3f462268ec69f9f22ac5bb4fcd8fc223543364ec788163b1a7e5c40906c13f262d285589e273c4c336407d80fa231c4894fc789b21ea47e2c8150ec13f064a980dc9f670b7c3f14faf8d1e356279ec76714ca1f9a79dc97d05453cce3408f3282f32e943998b9c80fb01f40bc8af317260ee473a8f3b0d962e543568f3c84e305341a082709e9716fc3f888829e773a8c4598f3b16493cce0a7865c82f305e473a4f13838e19d2780c7170ad21c4a1f2c191018603d20bcc07d06820f7c0bc8afb176211347a486cf170e2de43658f6915be0e7c3138f0082f301f42f78f130d9e1b2c03e834102f22bc43568f3282f30f941dd86d30daa1b3c03e85ef089a3d2c5338aa702f13d2e36583410d5a19c40a68d2c9e031ab46d4860b0c1e19c433680c90322030c0b684a90aea0d8404a8087081215645ef88da87cb01f41a083e515fa2dec1dc88b3165e2ede22e8bf887cb3c0436986d50d9e17bc1f28a67154e3d2a1f2c6790d960d041ef86710cda05347d783b907ca2a1c55188b30c4e2a4c305860f1ba615d40648bb708120d8c46d821d10662aba7d7c6cb0ce205343368da907be2a345778ac71166189c573860b0c1e374c254857501de0394204816d11b602545ef85589f5b0d047e04f018da61b5436785ef13063c045338f4b9f5e2bc2780cf0115fa2dec1dc88b3165e3cee22e8f0584963a7a780c9830d961ab4338814d07ca2bbc4598ae70816374a1f2c34107720f9401c803b14c60e144598a5287cb0ee436986d50bde05e203ec07d172a2e4c73a8b6115e62aac5128a6b06823d2c5bf86d70db23c045c68fad1df60f94341865112423ea45e68f3b11c50f962f18af307722aac5128a6b06823cd445385f91e0a12bc5c7881d0ece083c5328da50fce1f8c29a883f0cc20f944714f4b95e60ee45b08aab14d6192c7d6844d11c631a4205894586820d841f783ed01a206cc4a2407d80fa39d43678a67154e2bc45af8b87089a3d2a03ec07d1f6639d27e1c81d11b53f0620a8e069f7f0fd41f782c905fe3bf45e64fbd8ae224827ddcbcd12fe0a8a7d9c6cb0cf23cf27d8c8b315453cf61a08f338ce20534138c44d1a5901f61388e7506821b54369807d151628145258afb15da2b9c752845d17b23cd47588e9f1c1e035c65b8bcd06c607cc7aa407d8da61b5479983b71e7a192c4c1807d165a11747a4407d8da61b547d9845f00f93cce36986d51f62260c36986d50c963eec596845d073e2f642058f329f770d042268f4b007200ec1c48a529e970ee47a54fb984220d8a7dbc3bb01ae3b7a7dac81d0ecd3cf654f8a5f02f133061a08415198101f606b83b70da61b541a08fb300fa3cf41b14fb381ae0edc1a08efb186e0d8c1088f5f007200dc094427184e22bec5768e751496281454583410daa1b4c22688e31d4e102c79a8cbb1e420fb40fa82c705fe12d2138ce750daa1b4c1388fb1953e297c5b48faf877205e2138c44d04e2260e051809f0e3109c61388fad1e6109c636986d50682102c1d8848b07da0fbc19083250c963cd40ab8967130624f46d28005007609c468082a29f5b0ee47904fab8832233416583ec9f53118422f8bcc9f4f202c52a4ec3868e3b0a7d2c56b12713e8e1f683f1069e055a7d0c5730bb53e7e2088f9d83be12327cdca91002a006400b89ec9c031a3c7004f998336052a7cbc67f1ab13e560d780b702ad3dbe6ac841706820d840648ed116da3c345d08e13158628f433c86930c2624ec26c895307de2d6c7b780b1035e069c06e804902553e4e39887850ea93e4620b8d591c26233433c8693082e2db47868ba106822b0c5418a3d1b4a3b441b08211127624fc0648953130a184c25784d916b61e947c880dd1eea012428784a30942229a7c8c0b1016a0fcc45382fd1ef93e3e1a084171ab223342b88ed11f1a05fc1f74f8d8d3624ac4e74f8b802e27627c4c0b101b93e1e00b8a229ed33cc45964c4b91ca0d046258c351f12384c1a08f6900720e0c5294c4b98963e1c7c4c8ab15453e1e7098f691f0b22cc5314c6f98de28327b4c6d30daa35643498ed112422f347b488e29d733ae406e4ed98d263b627c1c8b315dd3e0600380dc9eff16dc38b4f7d8f960a8a286c027004a14340944f7b89b21da27bcc60f16d13dde26c860a9eeb36947688f7384222f9a7b8c4d30c153dbe1a08ed106c224ac0588f6d92ce055a7b5c007001617b27b4c341082e0bfc1f647cd8f9a0a8a796c6d31e5912d64a184b517993d9e4248b129ecb03540964f6392862f3477e8f550bf6))) (q (q (ReplayFast.packedGroup 6 0x18ac507833f073a00bc0168453070603f40a181d1091944de50788ff147e114c00780130022242c89acc41004144ce45388e30eda0e02898c2b50fd144be18c847ea25b0ad42378406a2571a1465951298842122a893c2bb08093dce10c8f729e3f107c78f5125920a28ca65fc39d088e32fa891c84311c544860de811ca23b27f44fb911b91ca31a44a65101923e418a6d4cda9144e003c0088013141e0e7419f91011436447451d8a49115e242c51f89f3004144066d48a27002600440078a490c4236e2704ccb3147536a60098011001e446c5078353023e0f6419f839d005a00c40ef8e091476447c1c0849104860c7414789d9065609ac519812d01ae29148808da9139219e469586cf11fa28fa88fc00f0022004c5078453147e3e964578a489c13283c0ef8707067e0e742108e0906be38e4669844f08a243540ef89fd13ee008c69588d30e32163c7d2511d884232c286ad0d5144d446e0078013002222ac5245119843a0d8a88bcf551799445642c8942a22700cc018877d0ec944462328383221f06dc472510d90123c2c885c56d119544260588154a20f109c808510588ca04041c15103806600c43d58768a20300cc01790ff8d5a184a4cdc92b133543f640490fb8d2e232a87cc9451f1943de2cb90f5893214f2879c68f1ab943c637d866ca1df0e6c1474f2588963c92705c4611c1543b60098011001e19e435389c921d7178c2fd50e98922060c24550e7909e1b4c47050e5842e3d52871c3231c1e2212870c4111199437e20b88cca1bb170c38c50ab806600c485550db843e10741af50d988c6383c47150d7856a1f8a86ac0130022003c33c868f1b522912869c4530701434686688caa19f1d242fe50cd914e1d142fc50cb8f3608743a950c9839a071c20150c79de643164b78220a1871cd439b891ca1830cac85fc24b04e542f64248884a17722842fe50b988420d8285bc90d146529d61958a74a16b052c0a381bd03d542ce40b87e0a1630c1449c50af898212e45f350ad996627b2855c7eb0ffe42a63b38a2aa14f169c33a50a5838207aa851c80b0846234a850c6210c1d35ce10f8d72a13f208440f8078a13b03c41b9509b88120dda84cc437087201e284bc1630ce9425606b85fca127129c27f509185c21012847c40105be101a846c1bb0e5d0bee17d81fb0541385e20084050622385a845c2350ec5422619587a1110d421e21281d9092542161c1905f08a2250a841c8cd119610942118569205542063a9907f91460d7a83ec46d07fd41ee2b084c2a0f32ab400b8015145d2f9610b8be4a0ef109c83ac80b119941be39b8343114d41a6398877f109241a43b9506b807a41ba834c84911c21664835803d11c641a40dc877f0e621ffc81a8927136a1d442cc9073892e13ba838c8ab157541be4909062a0db1884305506b90921dfc39887ff1106140c3a85069860231e2833c8a707060e0439d80ff02022f42832c1c30229418e2cc906183722f3282fc38306020e1282ec0cb068a0d8262ec60f0c22068462e4bef8e722fba82dc75b0eba161a82cc4d51ef9415e00b80190081415636b8c8a9e1b0ee47865053805e00cc30a5051895e182a827c0a3013a144c54d504d8dae2382825c5e30cb9412606080f4a08f242c5c44fbb8d6e1a8c5c446518c4a3eec7688af9089a1942819d02107d9194632888e51496281454584170682356480986970d3224841f7903318d206cc5e6504587660372810c1f5058e0a8a328ca0515161c1c32888e49fb71e4c57a4fd183f2088a768cfbb0c4a3f447684651882e0d046ac88cd202619441f7880502fe3e326b0c20f1ac13e3e06889229da339d42268ab714623e3c1d884171ab2233434b86991da224fc4f18fdb1c7a20327edc34120413e3e1d88707156e28c420b8d591fb63e3a328c417068219446ac50438ffe220a810c3ed0f8e238a7ddc6251f7640844848afca0830c8c245503f876632c281ec515094e137a81dc6a30c1d25364a686daa0433eec31289091fa22eb27ddc34120422bf45458a4b15f62be4226840b11ca40cc4718c69107e210c57b8fbb15ea207481cc7e305360fb27ddc40b068232ec1f683ef042e087c0d98fbaa06f27042e2503581460284443503388be40c642888e298ab20c462a502f9e8a0874557502d8d6e183a815c5c500d6271a814c4c110023c2a811c7ed0ea140861d88e752042408a813c93d179a275c36d85e31242409625d86830bf1408e1d88341175629dc5188ab7089a102c7688cbb06c20fbc1f68c6911c608440d980b102f60bfc042893d179a247c4c2896705463b940ab5021889a407e2058ed2a03b1adc7bb501b8c5e1a8c7bb50198d2a405e20d88cea02b364476c8cb8a0271064808c8071199403e259891ea01b0be41818276a0071ff446646258c4a400c805c8ab161140264568b00a00f0ef40ef8490a00b22cc5804fbf868e0e0c75885e7015e02dc7df85faa007189458a8ea70c4a2b9458c844d161222cc7828b00a0031cf412387749fff182c7fec4a91feb15d426f4f6f8ce20f943094cff889a3e72312c07d15fe33fc1d88b970c4a3ebc5b6462595fe3dbc5d9841706820d842f78625019235647c8c6790c1d3dbe6ac8b9707723ebc33f8f911edd33fe03e8bb51fea33fa7fdc8ab16f93fe6499893a9feb2bfc2058907175e) (ReplayFast.packedGroup 6 0x440e47d800f115a290c4de8bdf0872205c010808d011e27d423f845322060dcc0c88c651dee272a881c02107a60f444f389d9065624248038a2e91a710844694be5898212e45f2510186024402855c731217642ac7a09102a157307c52a90aaa2073b845e6827305a224827a0c2491e821dd2876c1ad024d42ee10d90ab84262f9a854c21706860d8a84dc80b20a7108c46641178386045a6d4c41d043e0d9a616c325043609ca462c049118928ce2128a2b8d16233a513c6d911c9287e2268a0a943741a40104a0f8d0a17e2505c85311c5281e2d98a03863a227a4ffc4b30e6a1d524fecc490b9127de48e804b118b13a4287470f88ae24e2007ca1f1166003a380c73b0e7a248a1e4c66d024716bc3f04033835606b447240319082348a017c3c906e900b61a288a680470f141ba401186020042009c1fd03e60d7a008c2f50915003e4ff802f0026004400780311b52282c0168a33006628ac1bb84090046281c88187eb185a233451d40239b52282c0178031006628ac1bb8409223e283c38089fd13ee008c889848b091a0c94190824b0702228c1c387770eea06a4854870f0b3606142b889388067004c008800f223e1c04829848d024627bc50f803300260044007862d0c52279c0ef8a268beb0d2c25ec5e7114d048e0098011001e231451187990246280c2fa84bd0e621d42501c0130022003c4628a2320a6048c3cc8701223e122c1668c1e8beb1c0488f80130022003c4628a2320a6122c091870f05ea1e64246802d13fa008c2fa81851242262c501832d143609a4795470f941e004c008800f0e02447c6d48a0b1d3e272c466909a8247004c008800f118a288c3cc8701223e283c829848d091636a44fe89f700460b4409181850ae224ec65c89710e1e0e1c1c081a911460d2c1a4892309661d54110826f0642144c287858d12851c3e4fe81230ae2008c380911f0026004400788c51446414c24582d1091a061449089c313161e6401682f514060cb450d826b097e144c287870f142716342e441238e02447c50780130022003c4628a2320a6122c1688799091a36a4505802f006242a42fa84bd0ad620242898a3b04d64514503837514260f3c1a389e702460e0a2fac0130022003c82990a90e02447c246848b0bea280c52250a9941e004c008800f0e02447c6d48a0b1d3e272c467909ba28a28ea501ca0305ea426a501c03303ba076451386331405426e01780311b52282c1ba802d118a27f4011892113160cb413383db227a287a2fac0130022003c4628a230f321c0488f8a0f20a612344fe89f7004612fc30085f9030222942f385e50bea24ec1c081f31245414e6d48a0b005e00c484d4a3f8e32163c2e3402d80260044007802d215628ea50bc7ff146d00b6019870100260044007802d144e283c6d48a0b228a284c1a3911f070600bc018837506ee1024245832b140e0f3c4f38a490c42286c246812121da18a450b80ff03b20ca474f824f20a6178c62083ef139228fc0a686e50ce1414e4fe89f7004617ec2fe856d09622f9a51bc4bf217632d2016d11f141e1c046d48a0b005e00b401891550812122c246831d065607440ef8a0714060f3c0a0828f01fa090c1c348819102124a462c0331b52282c0178031118a0dd2019cda9141600bc01883770812283c0078011002628dc1a389cb228a28ec4678da9141600bc01883770812003c00880131b52282c5078a37068e272c8a28a3b0cf2414c50d86970d3200cc51f84530e0227f44fb8023119a238c63488e5091a122c17c81ad05a224e2019ca37001e00440098da91416283c1a389cb228a28ec88e867920a6286c3478a2722aa10240078011002636a45058a0f068e272c8a28a3b119a1fac0198031224a42a28aacda9141600bc0188376a24b003c00880131b52282c50783471396451451d88cd0ffe44928a2c02f006244ce2188376a23b36a4505802f0062426c46750d5897217e251bcda91416283c01780130022003c0188a37088e272c88e8377081210c451d90d5119d44765078a3708a628fc0078013002223fc4828a3b004242ae8558da9141600bc01890b79bb60dda51bca370e0336a4505839b0e0136e634288ce946f36a4505802f0026004400780311b7228dc85b837506ee289c1e984091f3a279a6dcc8b7141e0e0c1c0824301fa36a4505802f005a004c008800f00620dd41bb8409091a122c0e881a9063a37ec0a189e707b604840ef82931492289c6dc8a1b223a28ec8768db91436004c008800f22aa27242f191332289455601980310dc2187c397890b11ae14643b387baa23b003c00980111492454c457911d147d454e2f186850bf542de6d48a0b005e004c008800f00620dd41bb83d108122764245832b216d36a66d48a1ea2a3170c4434ecf883a3b3a8a7c44f04a20e028a6c46f07fd335620e8cd506bd452e19f824b0709452620f914783ba12328a2c8af147d44de31386109b5336a450180130022003c89b913d1489450e3478cb2a26f283c4578a3f08a644dc5138da9067e0e744fe89f70046450c70688e511c631a43858e0f091a2f3420e8efca2870cfc4fe89f71e6a38344718c691d61450615a8406a27f3fe4025513d8c4e36e289dc971044544e62cc8772a26f44dc51f800f002600447d25137801e00440099137147610846d48a031492)) (q (ReplayFast.packedGroup 6 0x1cdc67185fc863f12fc3cc8cb5146e233446587570e6a1cdc34b82d319c507fe6b88ac1120a2ae43ff8a17196a233446587350e6e108c34b8ce280e32a246978aa51ae22b0452080ab014e026c044808713f6022c03886290e5e1b2c37586e1158a2aa434285e30bf603542fc8db91196412c32d88e111ca15844c34071953a2a242f7807113aa021c044808b063e2a946a581ff1552331445b8d2f1ae22b04036891121622a4433888b318860f6c1b980c301ed42c6520809b13f610846488cb317aa12ec34c919683ff35c456085e30d0a17ec06b8a910bf236e446584af097612c416b87610ece338c3be820f046a2a34024827503fe358e0fe88a69a9735c45608a410136022404389fb01161b2c37586e1158a2aa434285e30bf603542fc8db91196412c32d88e111ca12ec4c3c2d70362165c858407188120c7c54488b71a5e2a946b88ac10bde02ac0538089010e01bc036808b1ac6261c6dc88cf15521a6434b86e10e5e18a454e9203152201c455c84410ce222cc621816b152a2a341ed8dc50f1a0124125820f04e901c6697807110f21fbc55a866d0aaa13743b08d4b0ecd480e520809b13f6465c64849878812261a18fc31f08121fac4c3cd71130d358e1e08a88863f17bc3f588b7154a35c45608089010e01b40458071063e2ae440a88cd0822108454c8a9111961a1455486e11a1a03dc1b983771166358a18fca890fd60c7c5529201915e34e45625087915e24424eaca8907360eec1e18a91151a08d41b8431f954a029c69780ab0d961cbc3148a9d0f3e35c456087071482026c4fd91fd063e0f044ea86dd13b6249c1919087111222142df830500d647fe211848a93ab06dc0d681270256032406b804915222a3411a8376863f2a940538d2f01561b2c3978629153a1e7c8fe8d7115821c1c46586990d0a1a5c4ea831ea3fb163c2ce888293ab06e4620431f9482026c4fd86db13aa276c4908927063e214444251fb841e307a8fcc731196947de2aa866ca3eb0cac24951f399362a528f8c5350cd947be4218c9aa3db27cc54a51eb889a31028f4c62b1549479605580a723ca1cba8f3c0d7151147963708aa499df10c467751e391021c5a648c3bb1962035c64851e185a2122a8efc7eb10fa236c204848aa3bb1ab449b51db83a612328ecc16b0809475e3fa8752a3ab202446551d38d12232a70cc4291c320d9a8e8c9c30b8d473e3ff8750a39b05ac54c51cb8d0a232a8e4c40906cd46563ca9194a38f05ac33a51c584ca0a4a12ecdef04b9470e35389109f730d0c7dc51c18692091486951bf82960524060811c82530f0c0248128a37b171c38b51bb81e2183a8dcc531212614ca8dbc4ff09561f828dac81f09a21f842d684aca36710c41ff51b18fda1f3a7facbcb1fe946be58d8b471aae2cfa8d6c19f195646ae00e80f6a3530adc3f351a186ea0dc40ce91a0a34f0dc48d2c42d085e01e28d1c37506e21d8c3b2819d0b064686176807897e31f641758bf11909467e15a886f0fc5467615a83ff06321f8a818c2f72061466e46588cf100a106c65c51998802101c0d082df00f1465e25885f706ce0d8416a81f7068a2f9a8cac7ed195d464e2c281a100f13bbe2f48eeea323196c82588e50b2e06c4058817b060a24f44a38bcd12ce248c7ae8155231f0d34453518d8d9e35e42fc84c1097e412c4728f2d0e2206c41828de49d53198c32d81b102fe3aa28c5c6130ebe0dda8c4c80919f53b6676c87110e2616dc0c18938a30f2a5400b80150032290a8c2c6a32141460e46791818e1612328bfc8e318d200cc17c8bcca2fb2d146de8b2ea2f700ac0148756950f2804543893ea2f301ac4f2880ca2ef1d1c83f517581d603cc0b750a7a14e19c28b9ca89002e006400a89e6a2e30cfc1ce8380a2df07743488712a2db067407a516b95ca2c045308b02a2d33c1459b51678a4232aa8b2c3291271458e46d8409092542663168aa4801f003c84c5057801e415a62ac00f18a9427e007909e98bb003c62e4f1d801e3c72743c00f1d0d3a0e0078e829d33003c74c408f801e023a72dc00f1cb53a060078e808e0b003c382408d801e0232020c00f0081024600780908087003c0214045801e011235ec00f0d7920de00788368d77003c35d4c85801e321270ec00f1c3937160078dc498e3003c6384bf7801e2fda605c00f181530660078c1880f3003c03c4bf3801e2fca5efc00f17bd2fd60078bf4a2c30cfc4534f5781ae077c8548da9025a3d5c498804ea2bf06840ca8402a2bb160c26f515b8e66229a8acc63701e9455e31b8142a2ab15d42ab514585ca0ce289ec31d0525447e1e08f9ca23b064c0b6511385ba0ae2881c3a31a9d41862c7906094a3447c0079103144626f45ef8439227a003c40e89df102e00848818a230f2626f45ef81770fd600d44dc89a111fe28bc4588a43223a220c4428dd51e2216ec1918329197224fc889897314a2421289ec39b07820dcc07689e6a23f447c892ca431166292288fc9f51936447600791031446205c010881d13be26f45ef87eb223a0ea421c879302ee00d44dc89a111fe28bc60f884b041e0ddc06480ed01e6279c52281df19a6213409381011e71447640b8021109227d2889c00f0f2605dc020803f006a268444188851baa170c19489d913de3a5c08089e714920f3c076862d028d) (ReplayFast.packedGroup 6 0x1be52e8ab100de1d849208ab91afe2af43cf8071155a170c65e8ab50fd6354e420888299e701241de827880df01bc5524cbd94ba2ac43f5881d19e52a461df8a8c80df29745588d8915721e9c3d58abd151a01bc1d68cbc80df362455c924114ba2ac43d58a8d1a5e1df46a98a910ece083c92288b3152a092c13a88af158a01bc45190d280df340455a8a5d15621d9c1178071155a022403787750eee20fc28387e30fc20ae49038711245a2b042188fc2a48b297455892410ece083c544804904ea092c65e4d539b12354c65e5243803603d2600cc010c25490652e8ab10fd6209c6794d5394ba2ac455c87ab151a092c19f90d31aa533ce6638ac099bf0e9466f4cc7998e33cc550523f91d619b291ec41706c10e8606b83a106c1331e66392279afe2af2661ca5d15621ebc05480a5198534f63698c8a998f022c0448087244e331c52e8ab1046a34f46c6c0f11ad70f3c1ba4d3d9b1a34f46b2860a9a7b29745588cc7046a363491e808b09b2323c466840906e20f1454a8d6b154a187c4578d3ca47b183c1bb90b78cf2365a6c6ca5d1562331c11a8d8d0c0e42da6c6c071155a29745588cc7046a22dc3b2877d0f561ec455c8a9d0c8e170c44188491aa5330e11a8cc2998f2a346c68cc6a477114c8b84d8d94ba2ac43c78791157a363454e4cc7951a01c4556809b13f635fc55e9209152a092c1d6923d0eee1de446688cb114648e43498695070a0e0449081b52476331a91ec071155a482454a83ad0496290404d89fb154a22bc56288cb1c1a233434986952472248491d88e111c6118c831523b9482026c42f885d179948e616982cf04e548de104823aa46b10c446d499b933610aa615cc2b0a5548ce2768772a46321e448c522f8c6e183a916c071155a19e43478aa101e2184a915c2b70fc534162238d04a453123424982f70659489e5ea8f9a99e701c4679522591522462911c96f244326b42774a5d954a29746a94e059c0a17e290fc33f0709487639b81f30ea535d63c98d74a437217c4718301240941d620c9074a433083c3a95217803a03d2903c071155a0224043808b0d961b3c55492070ce1485616882d70925484e2b8856b0e314846167832c9eff1b4c7bf520f8daa483622b88e4a41724c40264a5d94ba48264598aa4a40f15544de52058e621dd2901c7f50e6633b48f9c7530812083c1b851ed8cfe368252eca5d23e547a64018cb89d971cc43c28d3294bb021c044808b00e22ab454a917515523b2c41f8a5d151a0e9422988dd08fe2124429824b15722ad440b87e10fc615544de91711d3e2a446328a98a3cb210c6ea4ecb95823b2c8348ab89d9701c454a8ecb08a6237405580a91b26227c45c89129d972b0454a8a5d151a0e942298071155a290404d89fb0fd6232c4668e0d193231a40c586930e16108c7658490917f22fc3054a5d815602a4052808923da2ae48f9883f14ba2af43da889f120e1fac5608bd515220f448e6c29704ca02a40528299040e0a5a52ec071155a2a548f68ab923e620fc1d488b708a62374520809b13f634bc398878110ba217c4298ab514ba1edc54e91cd158246247068c991286460c2118425197147360438089011601c45568a9522ea2aa440b87e10fc615544de8ca30ce126f6043806d137a006c15b816c937b022403789bd02d60ae28bac6cf193131fe25584f894bb01c405580a9113e205c489493784ca0a3a038c0a7126e02ac0388aa114ba2a743178c7e9feb06142464a5da39a2b1452e8a99126e01c455080ab014e2a9431088b30e5e2a543658e5e94bb29748e68ac494bb297449b8071154202ac0538aa50c4231443974e45884235c619f83609a6f329c1964c7f8e5e1b2c5528d3718fe2b1252eca5d156a35c4562890510822ae26b8ca5d10a62ad252ece451ae22b044828071154224dc044808714ba1fac5ea88cd1522102455288b30c42428423f91e522ea100252ec83f14ba01c455085010fc23fd48f48621154947a649b80710c162a8252ece4500e22a8441f893701162054552862123ca29743054e459c8a331a8e6c07115422a943108d369c8b212455c4d4189a6391249bc07115421a8c49b407180e247a46a05197884a464634c88cea2cb108c46682d10925352e34b84bb0bf135066a58ac51ae22b0403885ef0156029c0528089010e01bc036808b154a34bc8f2872f15521b2c34285e322ca32644728a9502220f1c0a184431bea35028b2c0a7014a30140a550b1814e0294036814b0292030407c501187520e1a715c32322c9363e40383291109352e0388aa50c5634de05580a7154a34bc375872e99c711146c94a1790a238aa4eac4232021261e1178376863f11540ffc85f11c501c65528d37151201c455883c1154a35c45608a410136022404389fb011607fc36586eb0dc22b1455486850bc617ec2fc88e1097246420ffcd2f154a35c456080ab014e0224043808b0e5e18a454e8799097e07fc562831f1012202c85889871a2e275455489fd8d0a3f9a4eacd7115822a940538d2f01561cbc3148a9d097e202440589870fea2ad43ff8a41013627ec338866d029a15544ea8d850bfa1a6446488a50bca179c49d892303e207d44de83f3239927566b88ac10e0e026c4fd80d500d624fc4e3897313fa3c5411081f103ee26f4453816b0be6363a4c3c8a10e6a)))) (q (q (q (ReplayFast.packedGroup 6 0x1af603686bc906f01b441b46bb80da1aea642c06d190938760368e1c98e301b46384bf780da2fda605c06d181530660368c1880a701b4029405580da015203cc06d00f12fce0368bf297bf01b45ef4bf580da2fd294bc5e50bce2f4294ac781043e307c16b835ea5271cc43c08750a523205c3f2528f80da1abc3558078a4ff0f1c078927ea3af1ccc8eb528d85d208fa945c3b320b94a2617583769f0f01b400c8f869b6301b437c86fb1b614a1e48f892106862a52942c06d046a422c3b2858323414a0e2298baea503092c5924f3b87523cea8d2c06d234949fe84e837524fb0ba493dc1a1088149e64a8896aa4ef27044e189c51286248412680cf124549d63478da0a4e7111c79d527180da2f7c3f1526f80da01e45fb85490cd93e2e03680191f15045606081149c3f073470f526d89d616dc288526b8f0a1cc4934c21d0ea9499e30786130c5e137a932c06d0d6a1ae403c52638d5619d2930c45311cd497e03680150032294292ec7e70fc20c4c15c525b80da005c00a80191395496618882b8a4af01b426c8f770ec21d946f9858505d601e292ac24b0f221dda929c01f0aa20aea928c06d0a9a01e4354924f82ba19c28c6cd790cf6178c424918c9b03070c6c04895912a1cba924c19703d1491e0e692409b471e646d15245830e2482920c1c50ce1489e0b18404a4130abc3f1520190a62c42619c7b71865479e58a83a9160147762088db8a39b092c1278220a36b0ca42454f3b88220d1c62d90e120263a7c1f783ed0ae205fc3f78cb9002207ec79d51b180a2190a884c6610cb606cc884519581d2031a889c29b05dd42ee0e480c69f43167c7d050b1820e023284cd0691625424e05e8154a0f7075c74b506585d20ffa831c2010545418665c897d0541415e03685550a9a058c0b5807917e2023a814c8531d953e9e73a8b029f3f129c6544f4f96060d1c5804f1d8aee156277ac39d19ed3b8659e821d15d139267248ae69da30e741d88ae69d9f072423b4e7f8cee19b40ca816c9c0301cc3644d8996821ffc59e4d81818a05b26bfcb0115922c0c6bec3a7088e3e7a6b9c7ff1a6b32cc5874d2f8f2a12fc6be47838f061dfc5aa4d0780da005482b4cc78e62331a66fc7311b35331e3b987850efe2be2661ce0116c21a145bf4be98bca085c5f445738b3e15cc2ef4cbd887e19dc33681950b021b22658c19d088531fe03680170032005451d4c778a5e14c42bd84e29867014414b4c01862e021e036808697cb1ffc6a24ab984ce2ae2562c3bb1961194646e865080fb0d4c03e4ac18ff235ca439c06d032201e2438c871012e21ca55ec79519a12ae646e8ed0956b00a485d4ab180522f92556c78f1a6519461a9865080fb237403e4aa180763b822a1c54323692a7639991b0952b0ec476747978f2e40a252ac78514a92a462d78e7e951b1ce46834a898f0a3e9a53ac733232929760519060948300f4831461d8c4240b2101c49920f5045e165820281570c3c7a740a98b4a31fa053c2092225029606290648137031408b408b81ca031a044c06d18ed021e00b8f1c80df1a3c467406d94ea01bc54e8a5d156201b43be87ad0f621ea455e8a8d1d4e2ae41958d8124122a541258273041e1d9c25784d90a422902038c2390ecd01b6904806f153a01b40388aa12132026a038c08b0112021c53a8f9b152a0e7419f8071158201bc54e8a5d156213648ee8c010ec9026e53a8d7f07b22a240458089010e3e6c54a839d067e297455880a9014a035c69a820f0eca0a64257809b151901b66bf8a5d156201bc54e8c330156029429984af14822a540458089010e29d47cd839d0a620cfc05480a700da424c54883d90c3a050c06480f906c6006c10791c49483022c044808714ea3e6c54a839d15422a341eb809b2162479a038ccc70fd629045508071155a1a3c0458089010e29d49234a9194ba2ac40378a9d0f6202a40528089239929060378a9d14ba320455849fb89b2184a04dc08b0112021c53a8f9b00e22ab4520809b13f617f430088a50d1a1a4477a836294eb29d455a8abd152229d41cd806f153a297455880a9014a08d43d88298956b330c5468cdf14e92a961a38ec09533117474f4a7594ba2ac40378a9d24122a546978d8915822a643be87b10f522a3455c832b1b0229d254cd209152a2a9452e8ab1115e2b146658ab5197a422c5468d89158234bc5529209152a22bc46d8ac50862114c1258e9f153136265529209152a01c45568a5d156201bc54e8cc70fd636248458761151a12bc26c8aa10d1e17e445788a5158a092c8694d89998e1fac6978aa514ba2ac40378a9d0f522ae49228ab5115e36249004a7591b610242188a75153136063f58cbd1b0222126e2c01b045e37126aac4211a9f0e746a7406f80de489a684c0c90c0101be55288af00dd329633f8c5a80df01c40378d54937b264c5e6406f994a34240388aad194a49040378089010e022c9248d2f11b610c454c8e751aee1b2c367883f155219b43388dab095226f43f1524994ba2ac46528089010e022c7cd92490f562a3455288b3152a4936229924b849645c2924ca5d156232944838abd24821d8c1078aa51a5e22cc46d8a95198b10248814ca5998a3292923ccb31f3533660eb8cd8a48b1fbc663522da0323afa903c0331db13626044808b158a21d43f192070fc1) (ReplayFast.packedGroup 6 0xc443f153a1a7424ec40e693aea76b2bfc5d98b1907724ece57f8bf916614ec6337815d275f005c044831104194eb600f84e3087e4eae03a93a0a753104470152dba6ca4b6a9d3d37117654b6e3aa92db17414e96479866ea7434e849d1c1cd038a19ba9d0c01b02da19d29cfc47508e6005a9cec0952737025c23e5399832205b29cbc7af272b189459b5393844e08329c8c5210c1d4e3e1a08c96a71b0834458826287170e2c04b809511da11f2977c32b10824bba9c5c1470292065c07c53898e721dd29c3cb711f5e2c229c2c73916c94e0e5d88bad174e2bf4597935f90824d5639c8aac872b4d7c5b1438b812e4d5485383fd07161d743d583948717429c1fc88db26aa007c22284af0efa0e2c3d984df0aea46a45ed866d27031b2c9bfc8e526c54df63aa8b72a5a34d941c9c7551cd62c4410e8af687170e2c85383f911b64b442d391a90efa12bc9aa839326c61b2c68e52d1a6aa0e2c85383f911b60e4c0b183fd003e006c22284af0efa19b42a2855309be01e43db92d1041e08ac9b292db26dd4dee9b88ea726f6282c5d3537b91c64b6c6a480291cd62acc5398fbd16214dc65058ba4a6c739b45da534d9a92238a96dd36511c61d546a44f9d90a62e926a4c85317310e4e8538163012a007c5ed854509be148429287b7115e2414236807903d6183c6a491bf07ca08ac8d3438ba6aa007c1c587b30f4e13821c5d355012e025400f801b088a4dc43d4875d0f56137403a937b269a1b2c37986e3122648d446d80f908fe10241fb820d07260e2c96d88e517662e5c5718ea71f394d369aa93710f524d8c446934ca6f71ea437c886926c64d329b8c43f26e14de691a8912a6ef34045d25269a4d22c629b7d36f17694dc633a866d07f21b8c37c9370a6eb1d545cf53738eaa2e82934caff24d22e829b8c8db12254dbe5d98aff174239cc8658b18a6db0f4495d535591724d525f2caff17422f9458c536b975e4da66808ba2a6cf098c1065023975a2e9c8118b9ea6cb1cc439c8b98872b08341ca8262a6c71d7404b801f116619b4338854507fa137410687b104c54d865d18af917362eac589873321954d56476936111da4d5448853618dc6245a9afc68f17194d761b88377079e03da9adc7330ea94d2e5d6934b17614d665bc935796e62ddc66e8b74a6ab4d542a292aea6ab19cc1fc88daa6a72c745958b291b962c929a8c3b5269f0cfc5fc534d803e13742ba857b09f616c29a4d34916294d2e5d38cdd173d4d265898b1119ba2c3a9a3c43500f14d161678f8ca6873144336534182c60674202533f8d4618bc2ec903b24921cba99cc8dd002a006441f885313e2321499c82af00f24a3c99ec163116622ac33886f70c36185c8c380151f0e4cf423f8400a67b005401f8409234a06640ce8f9b0c1e050c19f8a45158a45ca99cc2af056a0adc03a854d26724cdc3f0881f0b0a2f7c33a816902d64bec00c8c7f1437286c4ef53398a9a0abc3799339258e4cee2c287e0a673153415782b718b21bcc2d6816b258e02442c084aca66f01e42a68e80a66b1f8c40c8e1d244f46949135333862a11fa998c1c3018a0472997c78124094cb63d48c80a657116422d8bcc83ab075438981b702554ca6124932790ae1dd2992c6ed0dd24bee00b92faa64712fc6728be998423cd43008be90bf14c861a3837708622d1a98fd0a71b5619d298ecfe30c254c6e2f18b6ea6331eac94253178c4e46ea98ac627262603c430785810d7a003c89fc23106f1267e0ee81df227d119e4cf8466a0f741ec2484ebb829e3aea769c3bf1da54c4e0789136a62310fc296530f8cf632da986c4171c054c2e4c79228a613077c2108bd724514c1e3088df301e94c1612c83988267184c099860aa6071c7438d860aa60315543f052ff8842123297ec1df172d4bee00a801913e93d960ec8f64a5f325c449d52f791fa2dda97ac55524b94bce0cc81e8a5e3006400a801714914bbe3f78884a5db19fc6954f4398b60fbc33c8f429427143c5098512a5d70a5c14a82e306714ba603c84db0c154b9e1e18d98a5cb1c7430752e38ea64b863f68b76a5bf18cc932860ea5bb13d430f52db80ae051c0a0872b0c8149463739250a5b3219c199889ea22b216c88a52d781da0dca96ac431246a0dcc0768c70a5a71a1433052d1812e025403c816f0aa64b3c19d883505dd4b3e44c889305dd4b362f1867b0bf54b2e12592c991662c9a963c6710cda058c894c54d00f13ef62109129091a2f5465982d122fe06147de4e1b8866386a962c3c523414b0e1e083a915954b061e08ada821b079423a810d039d4afe1148764a57b21245bb52bb844e0dc295cc411089a316c870848d09161a2434591e1124245fa95bc84f20993cee2238f3a85670acc00b52b598aa236a959c405038a05ba958c1e90e5d4abe46d92ad886a4aae2198078a55314dc49c52a788a62c82952c3711a920dda951c3bf15dd478616b91e0a3830e948e052a182de01e40e28433253f0aac1ff529d90ca219c00a529b81ca48ba94cc7810f1e2bd25f8cb9f0f362bf2036c06d17e1464e0369192a33301b48cc51a180da46828d3c06d234d468e03691a2801f01b40074c5580da315284fc06d213d31760368c5c9d0f01b47434e8380da3a0a74cc06d1d313a060368e80802f01b400b401580da005200cc06d0031)) (q (ReplayFast.packedGroup 6 0x50ec26586090a3e160481e84af071a4a3c356847311e24a3c7938ece88eb0724a2744738efa11d4239945310da4e7ca2854539c5a3c9ca28cc7f002a00844ef8731239d0e360448e3311f2147c29285210b0240f433c88631796138c35186af0c121ab49478e2d1e4e24043db838d1d9f4ec423b8ecf289f0714063808ca89b2d145978f0515f9512e62d8b42a893316c59e438d888a11d4239939f03d631fc00a925b20f23e1c7c5838d13ce10441df91831a5523e62c084e51ffa137c3578677003a23e2a23d3c111964d2a719ce3311da511645684789c6723b40448e3328871ab435189128903025c240543d8c3e360433b4e6398fe006400b80151cc54f7600e84a927454e069c08b9d174a39ac5d85381919e2e5488f8ae0a26b02540e28dab0ced38ce044843f195200747199135270219da9cdd39b0e054e0647981cd08fa073435393dca26b0224654843f088a12bc3be9135270250f2a20d365287f4904811543d811250ee654843f003a4e8e7198676a4834f044655135803a38cc47986769c67065447cc1c502d902262228089248238cc47c875d276244d4269924711ee4e8ca16809124b14e8e47b93b117fa4b1c3388091055e0fe43f182ef111e21d247bc8f7274550e62ba87e6a26b490447c93b11c660224222943b226a0734a169439099a4feaa1cd135039a49049d8943b01121114a0c87e10b5e006492c5135a876490447c8e33011211148fb8bfd0cda27d4a0c87a9226950be8d2837691f350ec47c92471c6650e4a17942d24820224222943d09964feaa1ecffd0cea0ff43f3543b91e650e25f2cbe5175d50e67199241011247dc5fe92c7055e50e43f18ce313e950e69208e3327474b1c15788f10fc523e671992410112111421f93a3238e19b4a1c87e111f216bc00c93faa8730c645e5808e9c67491c92093b11c6611f292cc01527f538ce9239241011223cc9d886711c6605b403992590fc623c423e5433839a50caa1bc015003250d637a8a489c6738cc00a5425a832509426e543391e611f2a18c66d0ce23ff49ed9390a85f4ec4920542b968e2c641a08360a84b01dc92e53ff86321f829fdd3d313e94fd652189f100424fa44ec5241811249043ae93f527f650949ff942b08fd4fee04b8311061636ac8e38675011e0fe40b184d127f550aea129423088a50aaa16c0150b4e471aa15c8b3280f1b2ca035429a38e2922a13c4d1071e469aa12d3ff08de508c37c86f525e1508e5fe93f90cd950869ed931ea61b2d0c5d2930d17615026a048b76a83f2e9c5978d5715f950765b28e0316cd506e5d48bb516b62ebc6e58b96a81f23945a3940f176946be8d78ae8a83315d425484dca82f2ed46208baca61b2eac9868b14a82b21245a0541396862ecc3288b14a823238c5a3940f97522ebc9868b18a2d32c848b48aeea81b2d0c58a834107dd4fee1778078a7eb4fd436593fb08f211144599406a8172cdc3288b08a8131fbc5ba540791ca2df29fad3ff27f64fd423e54058a1a2802a01cba90fde2eba9fdc8f327f5500620883eea7ff02546d593a29a5b0d04696438d82860e340a553fd8c4a2d1a61bcc3714214fee45886710cda07149d7cdab012e11da9d2c14307b949069d28089263e05ac9fc866d07f2236c22284af24824eba9fccdab095202429eec479012e4f72770cee116054fde59883a316314ef69ed860ea74b4e9492393bd08fa4fd423c809727ba1c7498f93db20754fd604b93f39b5619b29f8c853174d230e4618912a77b23cc9de53ef967e2cf45a18cdd16814f2e1e78372a77b4e9498f81c527b619b42ba84a92722137a9d2d3a5087e4ef49e553eb97422ea43999268a7bf005401053cb81124f7c9f5843f27954fb64ef8cdd00414fae21f93a3095e1df45ed8019002a31fc731c9f113be1fd473153e984962fba9efd3a5087e111423786750cda0fe446d93dea7cf4d9482788e500722e845b68ba9172e1d54560916f042e32e4779891d015e17f29f2c3b5073a2cb29f1c8e5199e2cc29efc4af275f1b2c9d753c987522c7a9d2c43f27464f2423e843f27462f6c9d28e438032005472184e2a79310fc33688f308f222b49e453d9a23a236a9e4c093087e4f6433688f308f21b2c04b8445095e4f7c9e453e1832636029efc90b27bb22cc38153d9887e4f6433653db81864e629ecc4af0efa11144799380a7af393446653d58a3e15ec27253d38d9623929e6c07500ee11021c5c515094e1382044c38b248e005c04493d327624f329e9c75d27894f462108b0ea79f08ac17753cd81120e2c923801708de4c7c1fc88db1b564f2e33684af278d4f2647293bea78f1b2c22293af8efa4dfa044c38b248e005c044875d275d02269d88088a7571b8448940898126022400d93ab0a42183c9cc931ea7570e2c6d5801f2756137a9e0ce4d27822e7a920c8f30cd902261c5801f248202243ae93a1278a005c0b481cd0cde36ac2a682b709ba1f8c3d48874a78b0c549e1c2b104194e862378471002d0226920838b088a12bc21f91a90cda073400b808908de4e829e0cba70fda2eb29dfd3bb17654ef646d83f90ce94eee5d08ba919ba2eba9d6c39b06e14e8615886cb0efa083410788e517424d6c5d4524187164eb43ae93a11b564ec400b81cd2762490400b53b9a57a238a9dbcb43166a2b1456653b18632) (ReplayFast.packedGroup 6 0x2db41a3824b075a229c3aa85e519d648141c08213123e166c9955493a9123fb2a48ce751685523e98f8c4b291b071c9ed54898d96522aa39d37f27fe51a436593bd005e3ff426f867500ea236c0a68e6f1b0210246e780c328e639945a38b31068e3a4aa39c7bf078a008c13e8398a6ff4ef43be9473095e4d8c365948926fd522e472948991c2214ca3a548787524f945805485968a1174597512182962a148908146a9072d145d38b2f2903214c5ec547f964e2ca47458e60a8e751cca1394698cda51a421f547d84c20afc18d545d889a2cf299fd1bb0cda517499f547b9ffa137c2c0866ca8f311345a25477968611349d35475889a2cfaa39d3bd122551c610e8b16a77b23f49de53ff8d5a32a29ded3ff0a42241445888af0f6e4ef2731c6f90df6398aa37c01502d9509e3518ca8a77b1df4a3886fb28d6509ca3793bca84f51ac2579426a77b4ef498f5471a8d632f4a34946f8cf244d2a35cb4517622bf459783ad088e5132a34c66d2862517604a8daaa88f226418d5427a84e39ac5b954279b8601be5b2806f171d4ffe7fe84df0b0248fa734cb7b1cd235fc9ff8b369cd335fc9c78b3d1cd22cfa9ffd0df088e3a2a89ad449119e36846e14d7f9afe2c322d0c84910a62e8a1cbc8a91229022637185b0805f22e401780890b024ffc25484a708e644d41cb875d099a16845fb86a7086651c400c94270bc2245ca3588f8a84f4ffc0178473226a0e5c3ae80890b422fdc2199471003212a422288fd288e1bcca308b7c8b434ffc1cb84d3099a1d740178473226a12a404485810b425174354807911da509ca3486a900f251bc23f947186220c2c177546f888a0fe4a038676a8d31b8433b83fd07f20bbc185847ea84f19e422288b3284e2c246599416a8bb19e422286c902c619dc365946b28b916861cb875d005e4ffc25480890b02168435480790e36511e33b83fd07f24b3a2d0c3970112160401793ff0952129c239913509a61684489512788d2449a2d0c46f28d200642d085d1278f19dc0ca86c8872f00bc9ff8473011219e42578397278e1ab4a23447389521f9c9d88bcb07fa19dc0e68472a78f02249ea839727fe129c254802f226a4f1c353891708de006437c88f8a78f00bc9ff913527aa0e5c25384a9095e4f1c488846f11f200629e3d3c728d711bc37c8018872f02241cb86ad005e4ffc25484a70d46244c44b9468a6eb4dd43aa8d34872f4ffc254802f011251ac5fb839725b70abc3f34397a8d600bc0448bf70d661a9c2c084e50f6e149429093d527fe129c25484af226a10cca34877d25b611fc00e846b03d60064222877d111a0e3c1cb85b102921b2c07b837311ca4faa96dc44506220c2c96d82eea8d702242c0802f27fe12a425393d528d21114257877d28d632f433b86a907fa0fe403c8beb259e4b6e10792daa8db16c400c546b805e4ffc25484a727aa51a425781cd278e4ec45e58865003151a6237847100321be443485b0a8cf1eac3db84dea26b073489a54659e522dcaa31caf7269e2ca29dacb3116320cfc9da546194162dd2a2fc75513bd5166052861ea7ff0224476944327fd51563f387e30aa620fc47192faa88b1be44368e2ca86f0abca19c8630fc54ffe0448ca919561ea447693fea3874ec415787e30fce154c43a447d87fa19da23bcb290fde2caa1c6ccb328b100be044802f276223b423b9445071911de00f84771522073400c438d81120e34351847c871b0224476838d19561ea48e19432a817502c5be51678cca1f842d788749d9f180c8b3447d91da00bc1c6875d011250cc30486ad251e11e49d8943728aa1eac767847ca8ab11143128a1114ae2a5c5a28b4315d22d1c58183b91f7950de1c78374a86732ac3d48916a7472d0c6ac8b14a7370b7c1bb4481875a2fe223bc01d0aaa4e8a017c08908ee50dc01788ab0e36073438188ad090100bea1b838d005e134c23b81cd01121d74a2a94330d4e4e6aa19c445286651469dc8b7ca867007422287ab08f2514438d9432a8a319e4a1d9450a8ab0e340178477039a02243ae86f300320c44185945517ee2364177545d91ca2d6c5cb8d31175d515623b94372755503e3548078805f11dc0e68089071a1d74a0786a30c1250dca2a88ab0e064e5c0178480a8ab50dc0449443281d50de4798476a81f11dc044838d0eba16046558fd90f5223cc9d786cb088a503c33c9437116a0e3ca2a54378dc250ec36453dd811e50da23bc08927ba11daa2dcb6514162db2a2ccb131ad22c42a2bc37706e20f1c07b5451a8a203dc1e3945586e2514e6a18b7aa8a30ddc6a1944f974e282c5da543b833e06841bb4477811211dc35186ad11da50ec48a4481812a1202a1dc8ed011211dc1c687a7288550ce3128b3f14162d1a23bc38d0eba02242c08cab22ce3f6429287b10f5211dc9ffc911275f1a9c48b539f841a023a23bc5811fb24e7c5fb86a70d6622c49d79135088a07ac23b809706220c2c6d582ef0cee1024007814d1b0245ac0a18db307de4eda9cfc5811fb24e7a9d7d13527b64ebc33b539f8b02246435480790cf222c489a938308ee0c441858d4305dd38ce1e3837491f323c42d844738b5e00621c6ce3301120e3433293ff28650e3604488f928761a8c356838d08e62452767c095012611d443a8f2688e71ab435187b312250e360448e3311f2))) (q (q (ReplayFast.packedGroup 6 0x2cdaa8acb47176a500c87054a9a9ae238292cc8c32a2a35fc749875d2a36244c1e4951d0fc63924a9095230ce21c7430794a924b6113492c5523a9c63a1c154946eaa430f2472487e325f627d4a5482a90c1e1c74743951f82c219c2a8ec83f10ce496c6bb92faaa37230ca8a84db1afe3a4ca8b8912aa3335dc59b55178dce19c4446949aaa2b230c74987a928323962a88c6512a21544e20b951197b22c02a87c0ef0c1d543607792de8793154c1e44bb7868e0eb45db41238aa6048aa85c44d166d54261da8b18aa0f0f141b855059f5a3e32a12c6e10c424f82339d41909ba50943f087e7062601d400d8673012a21d2a81c6e127c1540696f83daa9ff3cec59853e18ce24f8430f54c5a9ee1b9ca628670a9ef154c371866ca73f1f8c600939f10e93a4e4888d7f9afe236ca7b88b129fa22bc475866d0aea003c6d9814d08122c847498b36a9fb19c433a86f91b5553de47594f6a9f70fcca7cc3ed0362055aa7bcd7f11b619c433681930aea01e416f88e924e153d64be9386a9e701541ec828e87d72cec1f58b24a803221c1688882a70f0fcc1f782fd054543c60ae80789aff35fc37d938721e219c42ba93f391d2526a9c3c6fb012a4fca6bfc8c30eba35fc26d93870dca19c49ed9185120a50045ee88b1299e53c600a816129df530403c5401920a4f6c0a688b129de2deca008421161153be1bb840916f6500659088cd28021fbc59f83471d2950065a0834727fe5002a67d4cf29db3e1c00b925b18fe461c01089a113723cea9c3d3871231539661a8a08a70f35fc9c38bdd11861d74a7294eb91d619c2a72c8630fc63924a7194e51d0d4e1e9c389189b97372c5a05387918635fc4759386a9d30f5c0a0538789b21eac02b931f27b6183c3ae866d1b5622c445780972662098c323938703d605041cd949d966e2c8422391689aff35fc37288c30eba22bc336867128324f6c29085250a3e1ec43d4872f031e07a46c08147116252749c183d706ee1024a0488cca9cf2fbc5c7549d97ba527426b867111d239243f194e300f25396a60946ea9c701cc0b0808f05713ade75b8aaaa9b3298459654b996e21a3c5ae549da83250941898016a7bb1be49ee4d7f9afe24629c3cdab012e01cc0b082bd041a4fe26bfc8c30f52506491f4c979b662cdc6bf8c97270e42329dbd3b71605524e97c8220a7ff111c595508d888e2c7a727c5fd031217e2721c32b15e9230ea5c93ff1186390c7898ffd0a42147c72789170dce42343384e4fa9724ffc7218f13087e3ff42908c4b012a36ac2a686fb11d25272721d4b927fe230c721949329b2393c46d943108121c7436586e320760324a52819d0a9a3ff403c800f0a4a0b9417482df0f7a49c441f8c01051e0e6c470942a9c9f390ca5c93ff09c610fc03a80770cea393c0b654df966e537673a8b7ca927390ca5c93ff1186524ca6e9430818303040205493a7fe524a8f1c1df23c5390ea5c93ff118600bca3494df0dca1b8c3708dab0cea523c2718e4300ea01dc3de8d8111b622d421d83c52609523e38e948ea9c30f6c54054dfa9724ffca3488c329bb23ac48b467382da0acc2d78672a9530c4c2a68e490fc60aa4a5443138fc20c4c3f354b9918652e4a6c8910a9b72cf45ec8b26a9b3509c372947b0cda19c4290851f087e1cbc0dd9430a9af21245958e5f1681286e00a8c7f002e286c97d54d590de3a72a69c255041953465938b0f07460d82a65c0152995533e43794cd9c92023aa65cc7f002e277c01087ff25255326112820ca98f07ac8ab54c5812621d4a4d54c3812621d2a60c86f297f0aa43f154bda8de52ee0b3808ca973230c48c5023a782408aa5bc4af26b152d61188370a9672c9c8348b2aa04750fc81187510729529e2d48daaa6ff1b9c371801691874dfc46193ff294e519c3db80750aea51ec33a8f131cde4a743f043eb868e111c1f554a7a6fe1efc29088c327fe236c44694a709aa312c007819d08760b7c93854b188a62c6aa57c41707e5392615987e29187392446194271225527e15687e691873924a4f94670f6e15d4270947b294a183c38e88c2a9573c4c2a6949b295619c2a4dc15d02ce526c03c54ad8c3e22d2a55c6e71225529e21f87e0a93f39249bf87bf0a42524c26a860f29562234257949d0d961b9ca538625293d52ae9bf87bf0a423924a49860f294a154c26a94310d9652ac43392fb1cea496aa55c7e3294e0acca5482a92947528c63f54a980f20ae4074808ea94f03cc07580791e4e27d473a89caa94b19b4a468674a927138c21f807500ee19b433a8e6f1c9f006c92e4e49a9261604a3388b128d64dfc2c0903d09be147ca2288af10c632a49478f2728ce18242578e590fc619a415482dd05be0ddca51808d018e03f40838e491c9e45a45a184471659528e00a8f8b24b63e1c7cd89df294310447864e499b663a94724949f967a2ba47708f929c9333dc7245493a92614849bf88630fc2153421f860f11d65276338943110e6030ca4dcf270119525e1d49496a9334f6c1bb5497888e2fe2a49d37f10c63ff43f04f4f888e2cba6d9cdb31e9d51ce7fe8e58a88f117458f53bd843a2b9a9bfd37f27fe51a4a398521291e138c03b843f0cea01d4737801b057e4ef43db802f2926098445a81c70de651bc4469446a92b2b0c51e8a8317422d1c5d98aff1662) (ReplayFast.packedGroup 6 0x95419983ff06d60a3aab5c60f26f203ac07984d5120a469403c83ff055e0aac4f8942313ea4fd63658d0ea6f33b3c07580f30f7613548d2807907fe0abc15595650dca508a767c0eb01e6136c8d2807907fe0abc15589f128461b2c3728cab9a1e27d2018c0ab005e00c42c08ecf195232ac8d2875d0a2a0ffc200837706e250ec0b5866710e603dc09882ab0c3e2922811c6170cd913861bb813f06e10e2e12a93c2806302ac017956b238e48d4257877d27ea138c27093d5071601dc9bc87b30f7200c48118fa52ac9408e8d49365204555b63478b648063471c91a89032afa55948d4936510e2022450d82b100620cf42d0831b04861dd2794cf2920454de6055956d2b0e4de2ac5cd4911c1562600b825b2785561e01780ab2ad648faab7ca23011e024404694caaadb4fd4055802f2ad6471c257877d2a9a55bcab693652b07083c9be556d895e02ac017956b246a471c9fa954d2ada13843db956f120a55f4aa691c70efa2dcc9b1866d0dc6560cac2c9f11cd628eaac1c0172786096c8145581a43624e2814caef16ea40a4590557f95da2d948148b1eaaf7114c596556d815600bcab5957d27ea48d41c593d5238e1ef4ab695652352089c43880892af555f60b486e70cdd55ee9e1825514354fd6055802f2ad6471c91a875d2af61e9c3d78fd900ea230c1cb91c7246a240caa69573115a19d41fd877d2afa090c10693f4aafb1df401885a116ea326c5f78b2a80632ed45d78aff1752500c01853c3a786005aabdc0ab005e55ac91a923f122602ac017956b238e1d7491f954d0cda1b8c3738a492af3005c158820d04b622d2abbcb2d08a64e9aabac863266d55ce8d480912ae31f841898874aadf46a4524556d8dca19b2ab5c575087e46943ae83ff080250bc0b58873055e0aac9fc5569967a49ac5744e5d812e3972ab3d4a50c1d55960478091011a286aab1cb9f175a2bf459788491d9555862d08d76aabf2b946998b00aabb529498f8dab2ab702549ed55599652298457b4d5b86260f246ad40ab917202aaaabcb4715fe298459854b98ffe438293fd4b916f535fe5d6868f1721230e1bb837107a603da055c8c3015635fc3568cab0f524ebc46180ab1afe1ab465587b10eba12bc457927f168654ee57d8a61299f22c4596527f97ee1ab433c8b37299e10dc4588377019218045768a61163d35fe6bf80ab11861d74a9d87a90f5632ac304927eaaa32d0c62d8bb0a4ff1a8c33c927f0c4a5516aa18b44a4ff19e41bb837508120e6c4678b45176a2e54a35927f19fe2b82a9dcd7f1221496662d8b369aff02ac4618d7f24b2182433c875d2a761eacaa29547916251aaaa2cd4306ee550e467841119662c0aa9dcd7f123154ce208842116055486a228b7aa4b316043ae86c9115e19e459b8b7b1ab250ec5844d7f8156230c3ae802f0d4632ac45785150a3e1ec43d48d7f176236745a14d7f8b021aa403c8d7f0cf21b943939259116251aca22c8cf1196370c3f78c5b16814966a60944506760bbc1569259299f3a9c458949ca4b322c447487e10cd20ddc1b880c107b6073c07194ce9aff1604354807905be102433c84591162233c9c1445991d21f8a055cd7f01561164aa3467391662cb222ccd7f0156230c22c88db0efa19cc92c84db001e245c3d5948faab21894990c8b3166d496692c875d2832137448b87ab1b9e4c84aa1866d0d9650964599550a6432bfc1df8b7d116652945988f4726422fe2339cd7f0156230c22c88db24b212bc3be864b0e0e242c3e08673291e19b46d585a5284a2df42d0904f11c62384a9d94748ce71d74a0c84dd1b9e55345be951b294a008a30cd5250ce6186457446738ca22b942268ed28c332c6c2298ed28157230c6bf845911b6496405587ab0ce6136c30c5421a3d62eaa30cc8db122e0f2427c942516fa2cdc46d8917298a0f2473a86cb0ce2064ca378079055249c41eec83f1aed02ae46d925908121d7401787c1111a242c72c87e30aea506416f800f1d0e02ac0c9819d0ce2312c3128b3b168e2c0c59b86270c320f745668399296238e292cc5210a2a1ec426b87a9001e245ca81940a9d272124a8c44599afe230c257877d24b2548474987a90f565514a9988b528421164aab954aaab318948d75557895e22d4a1084592aab553c4298d77235d11665618a3d15062d1c5d98bb515fe2d6c5988b970c4a4c5c1d6824b068e2b8c5fc804925ce116c22c926d04ee144c5e69019059a16f4490553391863a4c3d48d7f2a665064aa9d54d12255546687954f967e2bdc5db8b28aa9b1b84336554b974a2bec6ab8b2caa8b22ccaa25549943e2ceaaa2cd7f24b25512aa3d477176555165be954396ea55064299518aa7f06e44a6553d889a2ccaa9dc589151a3404505803d03720c044a655398c6646eaa9bc185092554d6429806f80de2e9aa99c8c31d261ea46bf925916fa5064a44866caa63021c6838398aa5f1b2ca96c8e126a7214c5ba4dcb8b42520c471935308ba2cfc5998dcb16755086a109184aa57380c59555298ad23c52a7fcac3147a2d1c5d794ff1769549e5d78bb317522bfc9af8b30aa0b5014a8255259682194458953458fde380c6b48843110a220c0c585692689548e59f8651162103160628040aa43496404a8dab1e253d1e7a38b46aa3b2d1459d868f1669546e2d08b2117b2)) (q (ReplayFast.packedGroup 6 0x1dc2ba91c71e26023c0488d3faaea4cdc69f92fa9d9f396c143814b015600c401784af1d9e3ca68528caa9cb70a1c0a580ab005e1d741e48e5b0f563ca49bd857526f619ac4f3933d224b4dec33589e70d96101c15782b500f206749cf912528594e7e0108d3913e94cf637a90a51491396e3ae8287029602ac0178e5b267a4e7c15b8def04194e7e1e4939f1d9f1b2c91f8ecea73f218c37d86f5214a3924524533d8296396c1e4875d050e02ac0178f299e5255c491fc66b0801396e143814b015600bc91f87a911d64dec2ba866b2832279c9bd866b080e396c15781cb011a01e40ce80c69cb74dec33583c9080e0abc15a8079285a4cf40ce92e51cb54dee33a926b87f61f9a91fc75d050e052c055802f0f82135c95683c91e522442892c1cb018d3ca637d90a51e524f72852c6fb02d644b4a164287829602ac01784af0cda19c496395930aea154c1578287214a519c1ff82af02d22ff4174939f02d2467ca658f86a14b0a1c018814b01564b1c157867102d219b42a9802f095e0ffc5fe82e919563ca674c8e85002d32ae4f689df24d62762143c14b01561d7414387ab0cda154c3388169258e0abc3f18c0117fa53247d2939e850f052c055866d0aa619c40b492c7055e1f8c600875d17fa55ac14387a911d24e7a143c08f0fc61f0443189f528aa114c892414b850e21e48528cab029602ac01784af0efa3ca43658f070cea3c4c91f88c726f61edca33855f11b60fec4468899296e005ca7ec5890de62df49b288e5209e2dcc3aa875105aa23844dec30510a629cc4078457137952de12a831aa6f73ca4852814b00621df436584af26f64faaa1acd0f17494dee9b288e12b1648043aa821d26f3214c57b523f81563ca47838f131956052c01784af0efa48fc1ff82b1002e1bcc5bd8b7326df39ac5ba523f850e48fca338077006202ac7948f072b4619d29a5cb730fea2dd291fd0a5029600c4794877d26ca4dbc36584af247d3ca614390a5015632ac0a59365006200bc257877d28f656643db82ab07fe10cc174936f247e3ca4121956aa47f4d94ac5839327da1d52794d36526de4dec46f8774850f052c3dd90a5015632ac017877d247e3c1c33a8f1302c63ca446d802f0156052c65590a5247e3c1c789867510e21ef41fd89170dc61b8400b88b504aa0a1cac44f29895e4d2c9eb840907fe0aac1588079002e135437986e31e514dde2d088e0a47f5614acc50a59956052c055802f29fa05a4852923f0f6e3ff45ed801710d60ac412a8333063548fe65588eb015600bcacc82ab20ca55e2852c14b1cc722bca5b4cab8156508c3658f07238e27c465580ab0296508c78391c7214a023c257877d11fa398a852d4231e0e471c9bc414b815600c4257877d0eba50d400d923f0f561ea402b95792aa6242c46d8409086610d47439599214a506407c86751e260fec106824302961bccace414bab121c0c1eb90230296563c9bb8d0116222d946488adaab1f56845d955538eba50d491f87ab2af202ac3be959f1e0e3c4caa988b52b1e5622ad3c6cb0de65696a968b7cab47058c2215535aa6a2382ad0cb1916622db4571833f1589567e33695991b5655ac04b824304c622ccacecb7d2b3734045ba5579815623ac33695991b560aac04b938ca47f02aca1a875d247e244448b88db0866566437186e10dce55e2accc66d0ce215d40b18078ab2f114c594523f815650d4018802f247e53f40b188af116207c43ae8743095e1df42ba8dab00f2025c2c482c3055655ac9c683ff0486099c3d8840908662c84acb94871612487c19f910300720e0411181b512de413c2278942ab2f2e945d58e03176150d605594230d963c1c8e389f1286a32aaacad59100f1564e05592c72b2310cc46d4ecfa38e3b3c3f0558f8dc6244aac6d35b1cc21fd49f65587974a2e645888af716520874881558585560ffc2198910a6f312bc9bc556b85560832a38cba115fe49ac58c545f84fa0c6a9f6d47115f90a1e143831a9e533ca45b9534d91be3ef299cd283165549b66658b1c9aff35fc5b351f58842380a6f4cba323ea2bda4f3c2b7080d00c6055802f0062279c2c08609251e37268d28de9285d29f659384532699279e45c80ab246a00c425789e70a42181c53e8ffd09be51ec93191c71b921b2c3be87bf24da4d9499c820f044e517a99cc7bf1ad6191c94fc6f5122549b68d489df0e621d5410783771ad60fec32387e5115e3b3e41f88e113e9372601889e70a4202ac3038a7d0e3a51ea53ec75d09b650ba4f3cecf0062183c07580f3019246ec0559235005e12bc3be8dc913ce29f403b85751e2619b4365926d011e277c51d80911cd627c4aba8e5b25f64ce4470526d815600c43be84af005e48d48dd860f01e603ac76780c913ce29f42ba84d500aa1efc7898dc92b0e2f6c4894a7da34a01e41ff82ab055e56144ef49e79b921df43ae84d909b61eac74391a7234a0b0c1cd83ff05560abc51189ef006a26844dc8a3b145e508c4f389d913e21b2c39c804902524054936932914fa04b26e4c4af1b921eec26a956f234a4a7c03c4dc98efa136426d91a500f20ffc15782ab13de28ec517802113e2170c4208dc89d9f00c40559235005e3b3a9bcc9f127da288a767c60f1d9e03ac8dd93792ad63ff43df805528f63c4caa686e31492561e11380170562) (q (ReplayFast.packedGroup 6 0x162400c546d919e473c39c93891e321dcc3eb853d137626dc4d8944109de27048278a130c0200940c38cb8a8832bb41258b1ea39f32cc58845d18cee05a48e785d11c4a0062a12c1490cf24dd6ab68b7a8ba3174404451cf91360cc4a364cab995622a4655806f0292509445593750d5a1abc257877d288202ac00e84a90cee05b404a957126ca2dec5bb91cf16e551060a4942526ea1ab433c802f095e1df4a4c9440a84b32ac0a486a326ea1ab4947806f0b0219e401787ad09a617840559495211e19a40b488ab16f6509415394539a860ffaa12c871270313ec2d892f0a6eb32ac0a487a711561ed435684af0efa4dd44569363205340a453e537599561e9c3d994729957052435186ad123250940a495350d5a1a8c94786090d5e01bc33c84af0efa22c4655801d003e12a426586770f7e514c0b680932b0a0b049ba82311ad60ddc2049381226a3d3e7a78b44a6eb4d943df8335095e1df421e82ef041e4dd2ac2c8631795514e017806f284a05242c09535207a32ac254941b251e132c3df8335115e19dc356867902d2006443594531e51506e43488970b6132aea12802f116205242c09535115e1ab494784af0efa02ac0189467233205ac33492db19560aac1ff84092836561aab7c6ad123154d60a486ad09a600bca1288af01564a3c2c08679233205ac52482ab28a60ffaa55c7390eed52669479495a53e4b6aa21c2a728d95096a218148a7bb0114020861ea53f19a48474ed98f4e1ecc2724d3185be1f9a603caff17524fa4598406f917201ba38dcb9518b62cea037c06f0dea301a037c71b293212bc9ac871b029201bc35395350d9619e42668d309d9f0c3c9ee4d3196ee2dc46988b4a980f052403786a7122e1c6ea4c8ecf005e0524333806f17ee54d438d94c9180e52ac2c086790efa3b6427287b726ca1b2c257948b16da17e42f388b329293b66a4c8ecf005e0524333806f17ee54d438d94c9180e1b2c76c948b17653b6603787ab2a6a526401781490cce2fdc38d94c9180e1b2ca128ecf00de1eac01781490cce2fdca9a871b2992301c57f8b4714c23fc2603c433180d1c6e767814900de2fdca4c8667005e1c6a767c8fd00dd1c6e365908f1d9d01bea4c81490cf21c6c0378ed90dea243a76ccb7b16ee35a45ba406f8e364a7c0374e5383563b62037c1490b0252ac38d86c90342066c0cf94992a6a199c33c802f095e1df47298b7b16e610040374e538d96569400e875d099a1eac320805716f655bcaa188b106f2394cabcc14307b555be5bd942f2adb32cc584471b8e360522a55d49902921ab4ab6953511d6134ca55556d8292199c2c0802f2331554e4678b7aa93354d40a4866502460c4ca4c80190df6396448b55358292199c2c0802f233202aaa7ec2ab080d532637986f70031526637186e700314f66592868f163d3e3eab68b8e8297052c7308b109e2b0b941ff414b9cc23c2c57b41499172052c25481490cd939be88e94989cd32bd45a88f1515b1132644b872e85073404a3a4149829612a400e84c9029219d478993d884fb15c446641499f1e1b9448c8f8f0dca1be40a584a91e26006437a801f050e132400e86751cde01cc15f818f223a529401784af0efa052413e84cb16e62dec037ce6b1b8601ba13ec86b029a12bc3be87bf06664d9418d827d05020a0c12c8379266205047344e9591921fd474a4c97888e2cf20a4c75d099a134c3d580570c8205344588377266251ac1eb8149192d3e3e0a584c909520a1c7c794ab8d9612bc3be948b26c53e3e26984a90d963e3caa6948b168e2ed45b693e7172d51565a18bb116d22e4c9f3c68f18b53e3e3658ecfa9162df2264c14b095219d40b18ecf28aa3c4c0178f8f0df2006447e87bb0f7a132403c8433065e23bc7944f8f9d9e052c25494ab0cea058ca2a84c91f1e1eea9f1cb07043a2bb2955c8db099e4aaa7c7c879029612a433a81631d9e515491a88c7050e3c4c3658495095e1df4a55855f0992133ca64840929fa242c3818f8f174a343c5d94f8f91664d94365948727c62b0c51e8a8317522db45d08b19172e4dcc598916f1582085c19f893b1f1e0d829f1d4871a1e2c445168b2908a64f9c9f154fd8d9653f2a64c8db1d9d52ae0a584a90cea058caca8ecea8ab1344aca4ecf91d63b3aa0dd58d16e54f7618482eea73f0a9c1ff537b91ca23d468f93389d9f3b3c0a584a9050e1b2c257937b26ee4efa9bdc14b09520a1c76788710cea058c78986cb005e133426984d10f82569c03c8019065e3ca4153831b0812096445a954d2a6a506a767c14b09520a1c7898ecf0ce9449664c8b269d9f058c0178ecf07f6449291fc2590635449644c888d0efa569c00c891306361b84121959c9d9f12bc3be8ecf26c61b2c48986e12a593ca6153945f05dd3b3e3ae84d12b4e01e400c82a7259d2f061d48bc09cb7238442988f599322ca2143cf1307920c4c00c414b9172052c055802f050e396c76788f5095e4dec2ba92ad273e4494852956e91eb3b3c0a5828707923ca447a95709e5300bc055923f050d3b3e055814b1d9e3ca4a3385750cea0fec44687e49e533b3c01780ab02960a1c9cf8e5b00623ca29cfd1a90cd6279a99ed10314853ca6257937b0aea4ab4794937b0cd6101c15a87df195652aca164ecf850e1b2c0a580ab005e378c767946700ea) (ReplayFast.packedGroup 6 0x2994098823884bf4b4407c90d70f5600bca298767046e08bc12f8d3f039a072c37b8e1f06d20e6445a4d3f8d96435ca1e8019002a4fec2228d3f02c610bc20054539c7e1f8c41f8c50a87f0724a1f544f802a3e1a968c0f9005e4b443b38237289d50fe0cf80c6a5a303e486b943d0f5600bc9688766a75720fc79352d194ca1f8c3f3883f11c611142a68a65287e05a49d5867125a2457c36450d790ce435aa27d2c71226503e352940ea87f299400b9065047150f62a988650fc14eae0b4813124a103e6a1e80f927562df2729c679251e233c38982c31ca550f6a1e952f01f1400e351860a884f109c801543da75603e2903c8e511c20c1433c928f119e1c4c1619206a84b182c30980f10c8d4f5642f8942a74f08dca175371a11e4a3a9a8cb291622114ca3152d18ce2100c174928ea07b15b4a944f299e6a13a45504ed98a9e0242767c54f0031380603b8e00997b50eca2b40f981f2244a655cea719550e36200840506220aea07cc0f90f5600bc1c68bfd0ece19b43388163197a08dc11780790a92292265eca6502920ffc22293a71d4e2df4655c8e32402282c3aecab314e628b47de8ba6871b03e45fe87a90f5600bc3be954d0ce2058c0b4838d11661d9c1078237045e01e42a28549011e288c9ee8a4313de2764315824b25ce45ca1c6c0f90ce2058c3d5802f11661d9c532814907fe11141c645d195fa2ec45979351162d0e369da9371276a521c160c8e32402282ca31414985d2110a07cc02f0f561a9435480f900f104c6174840281f319e43b3823714ca0ba41ff8445289e11148e78a0b19662c62055c01902d219da037d47911c500c68e78ba6805f22e465580310292160427180ab095e00bc45788fd284a4d62017ccab006210fc0a4858109c601bc05586770d6600742728521207a12bc017943d02da025407c957126b103e66558031087e05242c084e300de02ac33b801d0d6600bc0b680930d4e40f42728521287a2fdc72c84e50f6e138c00f84af0efa4d941609395001e560c967402f995600c421f81490b02138c03780ab0cee2fdc9ea903d005e10cc96d816901f21ef443885b100320cbc79440f9995600c421f81490b02138c03780ab0cee05a45fb843327aa40f4017888d071902ae0a48581195600c40378cbd0d5210fc2728521207a19e4055943d04b902ae0a48581195600c40378cbd0d5201e421f8679095e1df496d9365287e32ac0a48581006213943db80f9087e138c0378cbd0d5201e496d801f207a19e401784af0efa04c48d283ff05ba3b3c055413182622dea19dc421162904c69688d3481f305242c08cab006210fc271806f197a1aa403c92db26ca139481e8679005e12bc3be88b3287e007c3db8261015722342e8403181f204c447d814902621a9c6558031015601bc07c86b3095219dc45585811db21ebc00e816d01260cec00f809517ee1d74ab882c105de003c9fe9443aac22cda767cecf04bd50964748bca81f303e44588031015613340a4806f195604c435984a90cee007445788fd0f8205343ae88d926ba506e5908b37088e4e966968b0881f3052409886a7122e32ac0a481310d4e00c405584cd283619042c0875d003e12a400e86b300de19dc0b680930376360401787ab00ae097c45a8399284a03e49d25425801e515aa0dc1490b021d7401880ab09521334098801d0d6601bc33b816d0376360435384a7195650f445986490a3e03e42f087ab122d4f1e71283ef253f11347a34e25967e2d1c6658b1a8bc3015ca74451f801e138226ecaef16ea2c841259388826300c405584a900de052465584a70cee19e4098825da4b22dea098c581032a1b246c087230c3d00c6655806f0292160409880310f5a240ca0c88fb278d00c60a4802f00622fdc70d802f029200c45fb908f0cd204c426e80310a3e14540a48bf7086601bc2c0802f11d20ffc2d882a704b91376018814917ee04c43538e25195601bc2c0802f283213742f084a70cee05a421988e9071b510c1ff40318262389465581490b0200bca0d84cd115e00c41c69425253e1b22a12c6a9292a01e21c6c6790719506e0988e250eba32ac03781490b0219e4a0c84dd0f82007433b819500f24b6c457838d234a4d72098c8b902614e0e8d288c2826338940a493af026109762668d0d28361ec426685210eba22cc9ee825d2ad504c60a48581005e04c403c929f82c64662098ce2500de052401781310a2a147ca4a887127064a7c2d85383805e05247128131099a5254018806f0b0219e468693830719506e978816929fa02329c1c7b1099a148445993dd27060aaca294131995605242c080731c4a01bc33c941909ba4b6c00e84a70262506c1c6c38d16f5506e0a4806f19561604039941909ba389496d801d094e04c433c88b3071a2ed45d689f3165d3896655806f0292160401787a70f561ea4a12941909ba007c25388b12332506c130819502d2006403c886b06623892a12c75d195601bc0a485810f52506426e801d094e19dc0ca816900f204c4a128433112e2234a2192ce82631d748d2942f28ae469c07b813f026252b2a12ccab029216043d4941900de137433b81950d921c1c03c92db02d2129c00f87ab10f21d7433c802f095e1df43259425116609842e8883f111e51b4a0f8bb4a8db233c20482ef0586125414d82a728da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15342aa807907222bec5a18a2302c2039c0638f3101fa2cb445a83470496042c56f83ab07090e46a988e3f21f220543b38237267a08bc3d487ab13b222cc59b8237102a08bc92e854d00f2155422688e311ca20fc36587e3014e538c047867101ce0684063839106e527663be89d911693c161a3848093b3083c92e85550a9a01e4abd8f0515ce27641a3845d02c2039c06380fd02163a341c14f05877e49742a680790aaa083cabd844d1ebe3c1458e544d81e651b27afd25d0a9a01e42aa820f289a238c4728c691e8a20fc42f86cb0fc6029ca71808f198a19c40738679281e031c46780fd021610647618acb280a294c58f8b2525ce382c1238f5eaaf72ccc57489cb163652040b080e70496031c45a810b04ea01245664e3fa67a43e440a8e3f2af62ec2a4bc927138e525aabdcb1516860d0420b844d1b0f0fb4471829b1b0d38fe99e90f9102a1eaca98877d1c7d54d60db95349c7f55ec71f8b36ab07105c1a083ecaa0b15c4a82557b916655ec71fce3f1aed55ee6d98ea529ca295c54b8ae916062c6c1258bf9070a118cabd8e3f907e38fc3f1557b91c21dd4800877914821cec48f80af2adb300c1b15535835a04aaa4bc50f0a22159c2e450f9a67a1eac87c8b471fda2bfc5d98b31068e525a87cc7ab0efa43e4a0f88b316f546be3519538a1f343e499e87a90f5654c43be9535235d553e20c841b07c63c6475f55358f563e0c3be9534aa97157c03c5535a64254d44598b74aa6b192c4298739151a282c99488e1007a16644599535119e23342b887fd08c22a8c50e89271d7e276c34a86daaa6b166401e873910a60f841f18ec10fae3c64250853d154626447d451afa35e552aa40cae9075a2c6a8d7d1af2902553c6ab8a8d1a02282c5068a93163a13ac274846116422a841a78ec10bce02d405d944102524c4c56555318eb200baa40caf729022b9a87cc77d267a1eac32590f9158628f45d98b4727fa2ed45d48aff16320d0420b870707720d847608d5921be3bec2f98fad0ae23e3287cd53128ee43e458192011aed43e6aaa864b264218946ac90df0e0e15c487c8a1f15ed43e620b8341089a3bec1dc8a0b11c623946348c351f5a2acc53990f8aa632d1450f8ba6aa4f19e4aa154eb9c4e1012a4ac8e511c2212499c54638cce50b630b860aa7a7168447153b585c20ffa99ec911112603e282dd57b17653316947867091372d645a4868f169d04c609880f9005e1d9c662822f113611bc238905b219350b45fe505b9db24cf244dc02f0ece3314117823702621ea407c90c9234a225c2c394eb234a1514117816b02d20fec45887ab04c24cf4435808f0636152444d905aa67b00647d250c9871a0ffc0b5816305763b6403c808f0a9212b445784fc998b00bc3b387ab01f22994662814902c623b42034ed99db22f6a098c7a901f200bc3b38131046e08bc86484090cf222bcaa950c9871a05ac33488af11da0ffc15d8097011e13f42564131920a1eac5328131251e38dc662c8ed07fd04c63d582e911da53f207cc02f01f204c43b394e9058252646628bf71f8610d403c854d238e55ca662c2e9238652547e142c18f56223453287e282630b045d980f9005e1d9c10794e9163204c41198b7d17ee22cc46d8cc5166104c616081311fda549a160c13101f200bc3b3933d058208a41198bf7122e236c21a80792192288c5fe86e116f14ebe2358469002d4cf607c802f0ece53a410781310b420b04114823305122fdc48b88db081210d403c90c9267a0fe49a8cc510ce14cf699e8c5117f94cf6048808d011e27b4a98933ca19350fc2a4871f20b50b0607c802f0ece53a409885a110e21f0453290c9045a081c5fb891711b610d419e80790ba6161c2a28d83058143263b394e904720ba4794d3af11b539f67538d0f26a104c607c87ab005e1d9c10794e914ca04c458c8bb31cfa08b41038bf711b6225c4468899081210d488180791662161c2a290c9058139f607c87ab005e1d9ca748a6504720ba48ec8897111a27d49da8e7d1e514ed6a948445276a4326235846925f53ca62a785b109ee2df2098c7ab0efa04c45d28afb1aae3da2098c7ab005e03e43b394e914ca04c4116820717ee236c44b888d113210d403c85870a8a0b0422283f927a619c2160c407063605a400b41318f5603e4017876729d23a9c532890b0f521df411c82e911b619e435691d905823ca436590c90cce39f400c813108d211146879462a9d348d411b8bf6858300bc07c876712161ea43d5877d04720ba446d86790d5a225c44682c11e5327c44f789b91342276451789ed148a2a346808a0b08ae3cb479442c184720ba453294e92a520b04a97c66908090b062228ea7015611a41605463a8c62c42a94c23905d253f653283fea9d3153c2d884e709ee2a345ba54ada7620734a2754998aaa12b43f085ad2ae151ce8d482b7041a154c3f1831710e951b69478612a8a713cc256543f8ce219b40b1854900f14fee3f78d690fa64b4633c91f0a2b305ac5fe908f080219dc947940f034234fe2bb86c897a74a3c1b4c61322b2182a12fcbd3012103e6488802f0f5603e4a1e90d704be4bec1b486f716f90da6a1e90d725f605a41b48767046e08bc33886770a9a155403c9199287e27d21b4d43d21ae4bec0b48d3f13ce0da269fc44508d64ed21b4c7670263) (ReplayFast.packedGroup 6 0x166473eca410eaa1fdc4bf8991092e0bec29e8c0c925b1df407c8ea726ca1efc73e892d17322c4457b91cf0726108410e8679095e0d9c064860d0c462dd2496c64b0efa03e4496885311c222cc3658b731ebf36849688c109cfb1df407c8ea71ebe192c4968cab116639f45b9927516b939f64598e7c9ebf4d945cc8b1115ee2d948e78393084208742fb83669cfb192c4298d01151a2384180859903723d7a5f0c893005d24b6655936514fa39f42269597283e0e4c90d91d711be1fd46808a8d1b4233b424b856d05a607cc60887d10b3224b41504bc98a92023a22dd2c5279a541a193c3bf07822b1a141c853167d03e61418bb3064e54c422d881d01f21d9c5a3820f281632ec58c445b85062f245d783272a622ea4420873917c2116c11a87670fd631543598b7d122e51dcaa64f2981d6184a22dc28317c21ec45ad826717521ce45e48baf10822ecc5418a3d15861df458c950916fa35445f784e909d63ca45a38cbb1d660d0420581f306c2004405a891f12ea2f34129845b28213ca614183270efa03e43f58c5511061acc0b185c30ce21b845cb4be185062f245d78ba910821df457f832b203e49dc1418bc9175e210457f832b28422d1c3e085010e722ecc5418ac3064e1df47948409001e157c48b870721124ca46a88ed30b1a17142258be0a8430a0c5e48baf0efa03e493bc7eb1109407e1418bc9175e2bfc1958bb3077e1f042808ba90e7221045418a3d15860c9c3be8b19211222146a88bef0ad616343f587f301f23ca45a393fd08123acc1a0901f0e0e406c25083610896171493b8b6c97930a0c193882701f22f22a05d40b28412f263d58aff168e0e465308fee858308dc3b3428385820e441418bc8a6a3212430ccd7716850a0ea988327050620743b3820f05820e4430c8235045208cc92e8bf70a9a3f0c03c8917032652049a88f67116632ec59b54818a9a01e40c98bf70ce21b8445a4619aa620c9c141881d0ece0b041c88618a84308dc5fb8fc28c33207479484092816299430c87e3107e22cca8c540b85d22074117800f0a9a4972141c28307222d0c16095608507502c19395310506508411a9507087231543b3542185060b042d08391064e522c9e986cb28ea1ce4a1087eb18aa1d6c359843906ee064433794778a6a1f3aa10c39105824f4ca3a948b0f820a0ca0585a1064e54c4794800f0d62245c38385d30b0e14d4a10546d9aee2cd2a10c77d0e7206e432587d711662a3417e85991ebd0a0e141839105824f4ca3a87390f6254f4a4585a10efa245c325870703721dcc3ba803d09d60c044a69035156d0a0e1608391064e1df43e082830fd61684a9288851aee0cac57442838a0216847538f292a4654944708409206a4f4c6bb81b905060c0452b8ae90e721dcc19590890b322214249856b12861c3481b5411868e34b477a81af016e2f42a05c2c107224d129fdcd771c494d169e9844d1c494cf6373867087230c9c07c8c55086a058c160881d0b42360c20042c1864e54c441380f905820e443b38237045e2fdc92e8fc30a9a003a1c8c391064e209c07c947687230c9c41380f90f561df4aaa93211166287c5ba42c1864e242c41380f90f5654c43be948f104e0b043b3432787220c9c7f6439187220c9c99e94ff176543e634c869719713c2637086290c3d0c9e1938391267a2f26a108b4288cb18dc5e4432788ca0c9c1c88f08821304240204f5f9546298c4a6406f975a21240374f099166285e6bb8e7513b3237c9dc4465a67a4c8419343abaa3e01e2193c3ab267a0e44a98877d08ca14043d889d9142e0c9c5d68ef7165d0c9e19394d711be3c244248b2a9e130d1c424848115f10c9e5ec88e311c22b9c5298a0d15262cac22f832720023c2446688cb110647f420d85691d7d3c265958a93141a294c3f5880529321d9c11b822f24ba290c2a680ad00f205dc49d906b12461cec3b949d996822ba458d948110922ab445189d8942f1684a0f8a170b424ddc9e98bd91652294c5068a93165611dc39c8e0323fa553a50bcae9167e4d5458d446587564cf41c895310efa192c3e08235142e3c5c3b387eb213e51342328e3f175a52146204e3f846a1d9c6e5c7eb21c1119652b8a97168a2ccc5a08b1b166a2124678888311c611944704a178c96285c6e594830b422f6423b4dcba906546c3258a170b42372c37088cd27a62f641f18b2927f62caa50bcb3f168a2d043f78b1b16662a5c50885a11b961c1c6b48e031e964d144428a8d26ee4f4c50b8699059e41aa617c6511ece54424ecca57152e2ba458d8849155a092c50b911111c21cec3bc8599185d0eae99e839107562764990844d11c638fc1a08f669807437c61287eb180527661c883ab267a27646d9844d1c7f238c7b38f091bc3105c86f87eb1b0d276699e83910b732d044f98b1a87574cf41c883ab0efa1ec42dc9561264116e632585b90b42520ca898bd92a562ca22dcc5a114ae2a5c5a28b3316822cfc58d87ef11062384a0885c308cb16e4232846312990eae3be95551166502a1c8d33d2a621eac87c881507222d1c57f83ab0ece08dc117925d0a9a155403c89f502c2039c0638fed01fa2ecc598834704960eb41c243ab976a2d1c3d588152a622c641a084170ece2ecc57f8b19077237821c8d0f9102a1eac99e95311c7e1d9c11b822f24ba)) (q (ReplayFast.packedGroup 6 0x233a016c0f90f7e17641c487310d96016c3be8d3b005a0d4c9f1951b1ac656241df957aab1b092442f9204ab131114a3c91a507fe378c20082af047621cc1bb557b8e621b2c5bd8629116653fc59752458ae21d426b1c77d1ac64912a8dc3bf269b028404f934d0921358e885877d24361cc480287070c9649dc634894d00660efc544877d0e62401461f864b1ac6546aaaac2af00f1546e544877d0e62401461f8501232e12442468921197210444d791c91de6229c4a480b3001213bc3bb82690ea623242fd5457855e3c9c5f58a48a7c720642a686a50b0d4d36050809f088a11342498a9708120ffc6f18401055e05aca0791f71371491690d87070e62192c92283bf269a2d727fac4251fea233a9a6c6cb0c5253fc964c8b3163d491654f8731200a237c0dc910da8ae1dca885c80922164a4a016c77d0e62401461f87c310f249140168b1729ae2daa016c77d0e624014016910ca00b00f401d8776805b192c3838a8924ee31a490d8c3f0a0200b45848ea71ac64012016c731203e2a2461f821d23221d544908cb9127612e44d791c91de600b44915005987e3ef480252778e62486c46f81b9240a1dcc01d9456a48b2a3c1dc902ea21b1df490d8c3f0e6214045838a5f27c62a7c1dc910d0eaa4d3493b43898d9603e402d87bf15ea0e245b98f61167a29849644f61902e24b4157843317d647644ef8de3287a435c20281c5002d24b65fb92c687132e7c5b18a6f155e28a43be8f6111420c7c1c48b8d072a1b4c36a8cf1119e17e42fd8bcd05ae15bc9224389863e192c1c4892d2a35548e22a88e2925b16744964389914606e40db88e316e61db41c492c8aa371c1c5378aaf12993d865b18a6f155e28a43e1850110f21df4a8d8b8d072a2dcc36986d519e2233c16b952310be02144a38bcd13c626c440691c90ade3d82a91d2cb0ee9546e1df864b0efa2abc53787072a36548aa95c54d0b0d47fe19291feaa471b2c5b9862929fe4b22a8dc8df03721dd43b9824928af16644a6519188524642496c59916e64b2c3bc43ad9362472202dc0f90f7e21e43be9365125a016c5cc8af7075a515ca8d86ad112639d491a8b3eaa372e9c470885f191628b45398ab30a022a2469d9003171e3644a8891d58d264752a88c06b1242271c5e685c700661c5a801c62f200534ee3be84af1a7600baa2bcaf717324d94a888e75167e515c4724f239242266c7918bcca8af10c42229597236631940b1816b28ae544e16e9236aa232d945d388e511c2217c6458a2d14e62acc544901f17c3465c38743ad80b62bdc07c8b99145a29cc55993650f7e14043be83ad12162e3c5ba8be12a222d925f0c6ad17c23df2a88c3bf0daa1b4c65588e310be251c4d891c91ec64cfe8f08a54985b0efc1258c2d1ac532ae1df86d50da6237c22a90011e1e251c52a821b05a20b5c499827914d201321d6cba715ee1df46558b75267e0eb47a2533f8d962dd457b933f15ee1df43118f4529ff092c3bb83872903139c07e861ea67f1df446f8d33239d32ae65583ad239d3c3e36a8f629ac72fe412583491ac532ae5b2921b151228b45398ab30c9632ac6348f0f239f3d145ba51c98016091c2778776a03f130440487509e8b22cc5944f0f849647046b1c387036e407a655cb65145a29cc55988df239d2a1e77e899d83ba1c621f0c59521e9016e49680f926ca1efc280877d10a632ac02d88e11516292c04ec853265e2a345058ccb0b3211540dc8085128e25e44d882530942358a02ed1d71cd636846768a8d2436282c169856d031641aa02dd3650a020efc42983530c964cbc470824b151a0f844638f0f00b6016404f805d013a02845498f45092635dc107840908562a5c8998371133a03241e3812d150d3c3e50581b90b32091c12582490076214c520894712fe26c46bb84a11e1e229a1f0ca0b151a214c99782470496092447083530d96192c1f08f5f157d0f860dc8599007629044a3897f1362128445383e11e1f472403482a11e1d12862cc84a109dd0f861ef83e119da51e28e4c99112fe5202655c0f910a64d943be92c5195539f631786a3267e182a496c0f926ca21e43be892d118e39f45598a73145a2e645888af7219608741dc87eb005e4724a6b8b6497db0ee440789dd13c624fc06c8fb917da0d8aa6bc21d07721d5425c90cb0ade3d04a6b885d2a22115ca7f55118772250c4ee880f00ca4a541a290aaa9ff478440789dd13c6250c49f8033083e1232a6bc21d07721d5425c8f4120021dcc3ba88e111c616640dc8a4115423d5401651c98d5a184c46d80c92391526606c841f06cd523e0dd9483831e07a273ec853125a03e43df877d11c21b2c73e86ad0ce2224c01794218c16184c31b83e49cfb3404505830110a62384546859900763a9c9b2864b284230fc73e8a8f15ca2c1c5208d5720021134672897f13223d54453948186a2002429e87cf0fae1fe417d4e7d860206e42cc803b158239f45458aed128602142298ce5197225e406c90a904a539f656083010b3240bc22690cb043a39f2a3bc2fb0fad508653e92c591662dca93bc8e10ee6238c5208497134a130a8e7c8e10ee6400447185990372407e7b1894c9ddb21747764cab95ea34cc593492d81f24d943be864b195624b455f8b9f174e51e457e8d0f27e22c5c6808a8d27da0f7c22a8ac12196) (ReplayFast.packedGroup 6 0x3da457d43ad805a03e43df83ad0ce6524407c87bf005a0eb401794d728962c5423e924b268e0734234943d289d11f601683ad01f21efc01794d728962c54925847d268d492e57d8b2d20b6492aa25c00f2b4a2fdc44682af1e4e2faca2546738d962de4017805b15f656ec5a18a610ce556f64d884eeab7724b421982af23b2288c6f18f2708fa10140b4912e875b00b41d68afb01f22e745d288531ed33b2c7b4530188fa4564798886510ce513c0b4908f19893cc674c9301144511f62358469289e154c432847d0fc90eb601683ad01f23cc27c3c16b22b2316420386f7056a0052798cafb173a2c5410e8bb106763cc47c355b99f7a418e22a8be09f0f353c59643ad805a03e40178b9d15f61efc7c383ad168639d43658b790c46016c7be8611251e03ac9ee82ad04563c9c10688671166098a1d6d4572b5e111447294572b5e0eb441f886510ce3b2ca27846b16593e1e01680f9173a1efc57d906329223e1c48954ad88d611a4a274715979a171c0eb87149f0f17647c195af1f0e1b8ca56544ba3b2288a831cbb1005e1b2c831854d0baa161c33c8b7900b619dca2595ada35205ac51150638d962ec45448b69005e1cc43be906317262de434786d30daa016c80f944b28a756bc6c18abb14f628d441f885f179a24840bb80790d923c9c5fe8a22a0c71b2c7c38b4328961a6434b8411089a1f0c55d8a7b146a31a4471885f151224fc4908985179a06cc1f8906307dd3e1e8d2945317fa47dc3368a230aa60adc86b840502d23e1aa29d40f055e2fac8ec8405144619a48d45395a51e4b1a02dc55528a500b607c87bf00b600b4a2b95ad0d5a205c01788db2b4a3df4309890b033a01e42199394ab5b224cad65391a51e51340799390ab5b00b4ad68912ab6f513403c55b59c2624e2ad9ca6901b956c633c928f119e0abc6fc55afa34a5622ad6c02f01f2400c3df5457903215342ea84d50d56161a9ccd10b2136486cabd4c2d813e02842484a4b8ce247dc794861329364e621d6c6cb234a0eb45fe92c71efa515a1d6d28f055e54bc3f2402d805a03e402d87bf075a205c01794d7149630b2ad5d2ad102e236a616c8e5088a4d1ca2e4a4b902e00bca6b850110f21df44858c2d14962bb27c5c0151f15292e5798a8b1496281439888e11916217c7b186790d1a1a44ad295110c4a0b0c5748079086a236a616c90b102e00bc3be8c2cab4f16343b94c2da9ae30b473a8b3511ca11149a34c2d8e62238442f8c3f200a3adc61654d7902e15342ea86b10b0d3d8e38987110066250c4e085c7098215ac3a84c2d91ca11146458731102e231c3e1850110f239d422b94d7185a3d8cad395a98a9a17542c355a7ab4a2c0c9a3d5891c364d1aad2c00f11b53d8e4a1892f077e19e45fb87131a560b0c243804d1ec6084c13c43ad805a03e402d87bf0a0221e41d68a29155e29bc5b18b9f2b4a2e341ca8d9119e2233c4708c8b0e220b5c42f856b2a21569657a88790e0e17647c18a6f155e1f0c1df8e7511c22cf442e885f232e23942228457179a250c4c989692b1210248d288cd119e2c3c34b880d04324854a7fc36701ae07821d6c02d075a2bf45768a8b14962814470885d10be426c1c488e4a69b322c75f88e4a2c7225c29550179d7e1a6480b43ad92260efc02d80f90f7e17647c1802d0efa4d343708aa310f22d743989005187e1f0c472916315120eb29a6c0f900b61efc016934d29fd562620083ff02c65552a7fc77d1cea56343989005187e17647c194ff16d62cd48858a8911c2322c472883f088a115c5e6892102ee387403c8f27211e0abc0b58beb148953fe3be8731200a30fc2ec8f830f8621e4a7f8a89075a4cfaa7fc77d0bb23e0c43c9163ab1a1cc48028c3f0f86322c4728389075b5624a6b8b168713442c5f0402d81f2016c3df8389005a1b2c48588790efa0eb45028a4b15162bb45798aef29fe2ba403e91631aee217cad283a911662b9aad2c7311e1e335c8f087529e1f1b543698bcd12a226947878efd00ce001c65580db1e7153fe40b892d055e10cc8ec943d233a10140b48f8aa2c7111422694ff15d12696471885f179a250c4908989065a43a21d6c3bf0efa242c1d68b61153e205c46386cb0f86140443c95a3267e458c4d255a3888a113459a94ff9c3624b28b1c0670abe2d845ae86d5153e1cc48028c3f0d96238c7768b07001e236c33c8cab2b2a2b4431694fe9957077c90987190ace4a4a4d2c6d52b1a1cc480286d3179a264c4d28c3f101e24849498c1f03ba130c24b87730eee237c1348490875b242c40b83ad0146027c0508aab0e3219e48b143ad8efa242c40b850110f20eb452a8731200a30fc46387c329ae47846558c2dab462c321d6c90b102e21e43be8501075a1cc48028c3f118e1f0ca6b8b0d0efa14041d695a318d230b2ad1c445089a2cec91a8e1b17ed30b63be8501075a56343989005187e192c6168b252b4322cc5b84f83903200bc9f1402d87121df40168a0514962a2c5768afd1f062bcc8858cf12436202cabd4f8395da56841d48f8315cd56863838a8b1496281443c877d0c96567e90d910b232e426c93b893f124231a44c78bcd065a06b4248402d805a244aacacb1f2b2722cc5ae558f8b8e1c621d6d58d0e62401461f86d30daa3c3c1d68946aaf71b4c36a8bcd1242546e34a8d63884a))) (q (q (ReplayFast.packedGroup 6 0x1df48948a3914fe2afc5d38b5916d647e46808a8d1416345c25f8ce50ff2579a894d5e122524e66a7595c70d1e2d4c5888cb520ee575a894d5e1225251bc93a89f9156629cc9cc546f971e2894555805ca2531c1c1a9864b22521a64a3795c78fea45ec65a8a9b00b951be80f86cb281e2ff45598a2d16a6345c65a82d5127625c411081f1287e27c2894cda1119e2d4c2048d17041e44a20f1d36510f20b0ca3781e3147229fc55f8ba716b22dac5a28d17097e33946808a8d1416567e18081f30b3241acaf28fa883c70b0c9b2864b2b8e078caf18b8f1556567a0f1c2c3040257a489a90190d1e078aae3c2c326ca099c43c864b0e0e571c38382c30c9657a61a9936504ce44d493b95e196ca2a7c50c805ca4ef49dc8bd8cb5153601745a952778d32407c3fa88c9156628b45a98b3f197224ec93b921b184225f44b8902104420d341f6546f85864d94365946f0e0e3804af095e3147229fc55f8ba716b22dac6808a8d1416339461084bf2bcf0c040f9906b148257967aa8e4eabc753ac347869503c728640f155e197fa01cc21695df84624d72a37c64b28de29fc55f8ba71a022a34a9fca0b06021664a9f546f85864d94133864b28de571ea7595c72bae23343a9917b0ea2062c1ab856d114e17c454f8f8cabaf1fd440488c9156628b45a98b65097e1a6464889211262270c0258a12ab8f2c44547959fa4ee282aa75cda1119e2d4c5b28b11184212fc1ae8600a8df01cc36582670c9610b411891290cf22ff49ae544b81221562894cda1156629cc5168b5316ca12fc30080c906f20e6cacf40439126010a0f1c6d30daa1a3c3498a5f153e5602021d4eb0d9603e402182a303c644a4947944b198944a60f194eb00861b2c894544b8cda153403c815d02c24bd44ef512981f22e7c1519129072a5122894c02f27c6503c03c924f2a3e277a0f1c043005e53ac3e186cb005a1edc13388790efa28bc0f18a3914fe2d645b58b450e62345c8fc82d522520d4c9d5c341042e27844538ef30ae22774407512996d62d643988d1723f20b5425f8b45157e29fc51c87c310f2192c8948b950da61b547b68eaf1c9e3baa7b6c8a50bce431c0f981f5240a237c42f83f507da24f40be8f6ca2532dac5ac87311a2e0b5455f8a390f8621e4325870727c6575c03c857102ee3baa517d28f198a19b42a688730c25078ea75804305461b2c01687b704ce1df40f193ab289619e4a8e91292b8a4bd40d28a2f0da64064347869314be2a7c50c8b072436250c6f0d077197128be3258aab145e0d0493b8de0a897233c46582d728dd4eae151802f0d964f8ca0780792a3e1b2c32593ab249f493c97a53ab8e0e21e43be944aa25319c4336816122514bd6a1e95c7002d28be5a78a2516c22aac5358a2f0e62442c25f81f1196a30844058221218e25cc1f8ce4f127d0a260cf943b05120dca151c01f25e9078ea75802d0086078c48942019676284452b8a972731078e1a9802f0d961edc133877d27c6503c03c91f72756547c365940f23ee00bc9f1807904022924446943d044e1edc72481e3099219140768d6a840305dca0791f70f865534a7b867124a2053422690e10822426c6bb880907e20fbc41f82ff04020a8c72489851372268449f55c790ce39229d5c1770d962ccc59a8a11152e12fc398910b0eaa4a4c16a893f12e608840f8951f1395010ea7586cb01f2010c5cf8913167a571c8fb929d1aee4eac4ef55c78cf25122021d4eb0d9603e402195bfa1de244aa8bc555095a3484740546f919e232c40495170da61b54a378d5908362a3c5048a4f2b0151be508946eaa2f2cec6ac8b0ca8df2c0c52b8a972b8d43be03b86a3188e47dca8b93db24cd010e48994eb0d9656fc0218b4523ee4a746bb93ab1475010eadf94eb005a010c03986cb2bbe19c4a7b816721de51baaefc6cb23ee1c1c19a88790efa192c133843d2896577611282ad05dd010e36591f70e0e0cd443c877d0c9608c494e80432bab2234793529d8ce253dc0b3801521df4a74a5f404384ce00fc52280351372268402190ef2b3d56fe16194eb0f8600b43db826710f21df433c95d52a4e278651c8a7f16b22dac58b8731097e345c2fc82170bce17944918ef31c0a27844978601101e035cadf55db8096144aaecc55514d95756325877d005a099c3db94eb05861c1c1a995d72baa155472c55d7947229fc55f8b5916d62d1439884bf1a2e17e445290c703e607d490288df0b3a217c1fa81b3129957561188707066a1b2c3258d4305de0ab415495cf2ba219dc2a98015034a575462d8b34abab574c3989005243612fc827894d24ee31a2ae9cc5b166557460618376ab9f316c4e554eb912653aaae6c7eb119619e496351f996b247e45b555cb8a9a46a2ae4c19f00f1492e01793e31132492aae3ce132b0144363988bd5076a32cc4048f8d1fea237c0dc845522195716522868f145d382670489eca177456485d8014ab87489c2a687e6ab831554a1e90d7015553aea758912a44f489c03c55bf809615ac28955bb85de476410782251a2e27ba9f1c5d727c519ce21683350ce553ae365888d24123da2a25c9ed006a26844dc8a3b148a0ed4acf524ba34a19cc7b4d40f258d19ce157823105dd00b6449802c88fb4694a7543ada2de1c44490858d13861c52016c0f9005a0eb45d28853173a) (ReplayFast.packedGroup 6 0x489c03c83fd289a11f4017405d808603e4016805d13c22e725f0c4e9094927865b48bb10efa1edc5ab8731191612fc610901f0ea20b5455d8a7b146a2384472885f17c1017602180f9005a1edc13388790efa350c02e91290f861cc44f08a3914fe2d645b591f9168a2c5c68b82d5275527863e189e11916352c52f8a9f14322cd45838f838682105c8858d5920ea23947d48ebf12fe06240bf8365042e4e1a6a5c731191612fc68b8029221632d4827900511ca202c93b90171605278650a8a5b15362ccc5a48b05221641d48c8934c87e3166c2c88da2871346244508d4a80bb01745cf88e111ca20fc2228e9916e63e1c4ef855514da1f843f482b52992573202ec7c30f6e099c43c877d0e62017451c8a7f157e2d645b591f9162e12fc68b821f042e27842b8880f13ba278c77983f080bb1cc43db88790efa0e248858c3f2436401464588e51d6e01747c18b61160e364483b870e9f072394645924a80bb01745a443898e621edc13388790efa192c383910b2436322c4728f83187e40141c48a9f160e4e8e83b939988420ed494eccb308ae3e34042818526150e2661f8731097e345c65a904f05aa0e2293bd191042e32e477988a724eb0d6c2fe4f8396922c1454d8a5b142a41dc1c44d438086350c7c1947911c93e0e6a1804301f23e0c894ce7516793e0e6a180430efa1cc47c18c8b2252442c61f921b200a239475b927516c22cd4916d075245949d6472924b8e62226e44d8cb4a2533e0c6a18043005a1edc3be8e25249601e40bb8c8b11c2239442f9129249f39d459a51298e6212fc68b8029221632d4827900510163afc894524b8586322c47088e510be39d4894cb351422295c54b83889f07350c021802d1ec71edc73a8b329c4b175c7c14d43805a19cc02188e111ca20fc22295af00ea4cda44dc80b0711017644d8f63169d010e07c8043173a2ec402e9275174901760218bb10d9601746a18b151c4a2d0c894928f198a47dc336854d00f205740b08a2325ea1fac86f512981f21b2c161881b21de2e4c5a18abb14f628d49d186932251389658a8bb1157629ec51a86cb272a206c980905b27ca3ef26a1c05d0d9600b43db80f91a864a3c8fb866d28f61534adb4d43805a1b2c02e82c701f2206cadf42c78ce64e5202ec043176203e45ce802d0f6e2d5c3be8b6900ba350c58a90771686105c25f8731119e1a5c3aa8abb146a1f0c53d864b058d350e44980430efa00b407c8a3514f62aec5ce87b716ae2ec45b4805d1686492c5c986cb1a860a8c712524b8e62407c6e0880b22513896017940f1c49350e021805d16d22ec4365802d0f6e01cc118924b17262de4700868f0ce219b46c080a90c3e19246a184e0a4971b2c5a18d9d23ee4a7451183dd1e4d01760218b69176200b43db8b5701f22e7455d8a7b146a1b2c3be805d162a493c5c9889324963da2927c731203e1a3c398907717d312fc5f4524b962a492c6594ce78c0217e406c8ce6a497570433c8bfd2baa288a02ec893005a1edc0218b5701f22e745b48bb10e621df480f8dc110160172339c81b0ce544a636986d5203248b465c93d511c543b615791d92bba288a712d3e300f2493ca8f8a22858f12fc3989191042e32e477989b7114e0d1448e84e9094a16542a0405d8d9657049258b930da61b54a29854d2b5a19da021c0f9005a1edc133877d0c96010c9b2805d155e29bc6a48b5117322e7c6808a8d14160c042cc8a4109d206e44a3897f132225dc66681fb04a6117417d87fd0592233202ec04301f24d9401687b704ce1df4325805d14fe2afc5d38b5927e2078e6808a8d14160c042cc8a4109d206e44a3897f132225dc66681fb04a6117417d87f9058e1d4a02ec1e3008603e402e802c93f307949ed4201885a52d202ed365112634ec3db877d0c9608044fc8e250fea45ec676885300ba282c3e883e3152d389659f907521d927e63be89f90fea475c676820f1c4927e659f90750efa27e2886c8970b0d43b63be8ab314e628b4588910b243644a43be90ec9c4b1024a8390e11c4927e65598a73145a2cfc885921b13f251bc36986d5203224e24fcc6a30c1618845ba42018d9621e43259275156629cc516910b243627e49478cc517fa19b4a1f816302d227c403c8545002e0ccc12a8201162241dc89490ed945a29cc55985ef21d9080613382270c2603240788055051e0e6c1e2909b040127e693a8879066a27e488652758d96214c7af510d85862acc5398a2d1622442c90d910d225351bc36986d52b6944365888a2d14e62acc16185ef0c9643b6383910c93f301dc16186cb04ce10b41189507285e469c17780c901e20e6c14d82010fea368496887d484032acc5398a2d2b2e2b6c8858c69134a06dc87641e3808603e49b2802d0f6e1df432581e314522abc5378d4916a22e645cf8b631a022a3450583010b3213a40dc8a41129a25fc4c8868f19e2233c3fe87fb2a9e14f4a3b41e381f2010c9b2802d0f6e1df432581e32252080451c8a7f157e2e9c5ac8b6b168a47e46808a8d1416345c25f8ce50ff2567a100d36504ce21e4af0939926ca578480f9277040251bc36986d5203249d467889f9156629cc4059580a4ef0d4caf0936504ce1c1ca7591d719da36841699276a9d71c1caf0936516a6345c65a82d52bd144a602180f926ca00b43db826710f2)) (q (ReplayFast.packedGroup 6 0x30fc73a8b33196a345c16a870e80bb1cc402e498392a2264c712470f9d6e2cec59a8ef122de1c3a163c2c716f203e41638b9d00861b2c40b802d130647dc338866d0a9a154c446949b25ea513c5118161297e01e24c1c6cb17ee226c5a18d770d962fdc3538b930daa1b4c3588731157629ec40b883f11be217c793893d179a259c44d8b430f6e2d5c2f68b69097e29ec51a877d13062c541a08c59914e43943aa498391362d0c325800f0462541c9678b2d05360aa41a383f507da05342078c590cee055ca278555015a023244dc335102e570421990ec858f03e402186cb0bda00b41638b631216260c3658f61167a205c336854d2b4a2c3ca2e889a93071b2c7b08b3d13063976a2e88e293072fdc1618b8d0daa1b4c5378aaf04ce21e446f885f010a263c1968983161e394e20583b50915260e5fb86b114de2abc514800f0462541c1b88b2707360d1c869929720ce3efa163c6cb058e17b640b802f0d5a19c433688db23ee184c2a6888d10e6526c21993da858f1df43db8817005e260c485877d0f6e17b41634d43966e0d0458449a596760d0458642c7987e1cc436588170f86231c43c866d134a0b1c2a688e30ee6481455195a52b460c045848b711a2e290410f89511326350a2f6c90b102e00bc3db877d0bd9260e365881713061ab4338866d0c16184c2a686272b4a0f924c1c6cb0e62401461f864b12160b1c2f689a511c61dcc90281b90602568c2cc8983097e345c65a904f03e60b545e68f551dfa17e24d2c6cb0cda153440b95a50ce20534163873100ba401461f87c3118e21e446f859d10be269436a8e53097e345c65a904f05aa24f44938bcd1dfa25544f28e249ca719c40a68b351a5a2c1a6a1cefd1c49269659d8d2d161917b616386cb0e6201748028c3f0cf21acca8b85ed11c61dcc90281b906021664ad184bf1a2e413c2fc81f3222d260e555894c8bdb2fdc19a86790e62401440b87c30c9620fc46f859d10be3c9c6a186d513062fdc16186790e62401461f88c710f2192c49e8927179a25544f28e25166a291405689a5160e0d0445385ed096613a43a8850b0b7a203a4d2cbf705861ac433c826710f2003c118837107360f3c4d28cab15a138963989005187e12fc68b8cb50bf2180440785e71eaa019c2de9213042e144c09280da9a872cec5558b61129a12fc68b81b30bf2083c45283ef07ea102488942c78d961cc402e9005102e1f0c54d8b4f16922ccc36986d5058e19b42a695a5160a0d04453889b11be117c3b98927136a128244dc671029a34b2163cb330d622fdc163953d11c50b1e16186d50da62a6c3989005187e231c43c885f124e2f344da89e5058e2c141a088a709423d5463d81f3243a1d542b7880e858f217c46f82c31536099c43c8353001e08c4a838b1d07523c3a02ec8172b8224b42198335055e5774add91d91489010e021805d286a010c02e82c72a591c6e0c2922887fb343c5a942c780ba010c01687b701f20b1cac5877d01f227841fe936511c22394645885310be2acc5398a2d16a62e3c7b1847d90161d4c16988cc858f562c16383fda7e22382163d36511c22394645885310be2acc5398a2d16a6226c5b2405d92260b1c0219491005a1edc16380f900ba1a8c71280431a860ff458a86a311ca182c82d8bb117aa1fac38e9300858f010c07c82c711ca517407c82c7173e010c01687b716a2017423e8b8d11ca1114470883f14de2abc514920716e63a647c38e5313bd11f64f08b72858f0b1c23e805d0f86010c01687b70efa3974811871b1d6e23943be87311a765094a3c8c8b0e62401461f88e522163e0c9168b368e371cc461f90050e35408e1638043202d3e0e59d8f831619405e4598e648e372394a3c8eb70cf2481c38d4e5d858e010c472805d01f200b43db89e128f2389438388e1107e17bc13388790efa192c3988c3f200a2a8c69d8d4b2216322c47088e5060a4e8c7d34d4b8d46182c30980f31c3a1c7452549e18d4655347fe9016858f352c163805d00861df44f087311a76408c47088e5107e111474c8a3b02d645647c3908f0802397494790c90396465422150238aaa545c0b186af0ce927866a582c708fa017402180f9005a1edc133877d11ca1114ad88d4313c223844728eb7060a17bc43c864b0e6230fc8028c8b22162c2483b8f632731394e2aa91f7226253224f0c8e5088a3e1c470883f2b623adc74c830510f21df43988c3f200a322c8858e5320ee278430550158a9a44324f0c5ef04ce192c31389e11ec7405422b894293c3278456b4e53a00a3adc58689ed1ca6155484b9516858f017401687b701f219cc16383fd251e15349318d4328c650926a5c05d008603e40168e2507fa1edc3518d431a963d8a80bc6a320d93d8e351860b0c422dea6a5c7b70d46350c305862111c2239441f877d221630fc5518b0920ee111471287070bde192cac48409119a233c3f58f8d02ee482403c4d43805e3ff484b8e1c87fb19cc1fe447d808600b47b1802d0f6e2d6402e804310f211f45828d43169e442c83b8e13142a2a6c5a78a5b1916238442f95109a871edc5828b590e62442c69d90770d461c1c5828b591536296c50a85ef04ce21e43258c8b11c2239442f860b0c662b3c4f0c3bb08424a7223ec7b70ce64a3c1fe88190a9a389401794252046182a1fed28f2b5e) (ReplayFast.packedGroup 6 0x3e45d08ce505860f7c4638353111e1c542008405088a0b74a1791a701920e6c2fd8601091a229425f81df16b62b8c3db83c727651c5601680f917420f7c5b682c317661df46728353111e1cc40a6816b0e2a577c3df471586a61df416183df150628f456188790a021edc57f83bf26520eb438a81dd031a123406484451b911c5665c89211e46250c4e181b90e290eb642a87730b320eb2447c731150628f456188790efa266c8b7818703ba17ec3008719097e163c2e38b5b13821edc4d68ef323922bfa2f6c8171df22fdc4468eb6872300b407c8ba117662ed4447840919da2ea42f693cd072210f446788cd0cf21fac8fb866d005e292c3098f29107e1f7c1b789f5041a090c99745ed945e224c5da840919da2ea48fb8bfd13ea0adc2f64a2f9abe2ed2447c02d176a03e45d08731176628f45618c93195e2d1c20890e119da1fac739880910160e442f78671029a28bc5cb9019197224ec490897d12a6262c4478b192a123c341a0836126123e049c3488f8cda153433891f7005e292c44787df0c263ca443993cf13e928be01790ef145d0e4607c802d17422ed45a390e110162024208873117662a0c51e8ac30c962db48cb8cb9127625844b883910f7e2d6c13384bf1a2e39f493b82209cfb001c1a681f529f534fe1f9844b02ad0e463db839115fd32be07c802d17421cc46498ef901f200b469f8bb51ce623340c5842317aa2c645d483df17421cc451e8ac30efa32bc3368e7d0a6a2e5c60887d50ea61a4c42b8f0f83ea418273ec5ef01f200b45d08731147a2b0c3be864b0e0e39f47c6918916b532be69f8bb507be2e843988a3d15861df43258b6d0d2e32e44be89b7195e2ea45d0873115fe4ca47874caf96da2ed47398ba10efa1edc6578b5a9e1f2ed434b8ba91ce62e843989363097217c4760875303ee0a843e887d510aa14f277ccbfd23ee27d415b8de3080a07140b18e1d25e9324e5da8ba10efa19e469f8c5b19262d1a69fcbb51ce6232a649c679176a324c3f58e1d033e32cc3a98c131631324e77c95c11a7e4bd478789f50aa6324a69fc1691a7e33147b0c2af080934fe0b48401080a072415b89f5018e19dc0cf8d3e9e1f4bd497d89f5056a476277cc6a9281e387475b82af10ca219c97d816908093ade15795c11e4e47644fa4e9d86221002674c2df17e52fa600c9078937b38744338e9c93073be445343fd803603da02ec6ad112600bca16402d80ba00b402141e392fa0bea021cba516f2282c459905a805b03e402e8043005a078c365958b29121b2c9b288c70f6e21e43be89830d5a242c449802f246a236c3098409255a03242af83fd1d6e343c61f900516220ed498e90a91b520d1447288e11916115c22a89bd179a403c9494983a6ca099c4c188790d960ff44638d0f187e40145598b6516ea345c65a86e10fd60b545c792351de23c3c58849838c9619e43588bf70d4e0b0c7c141e380ba010c01687b701f21df44c181e31a9239743be83df17322d446a48aaf26ca192c6808a8d1a1e282c180859909d229044bf89910cda333429a82fb05961f3a163c341042e2fa467488a683c70174163877d01f200b43db804313064d94133864b1ec63db44298f610ce251a4309889303224f6c46d8d81248e10248028d011a1e4fec12181e30732027c050839b09253d863258853200a3d846874f6d80ba0b1c3be80f9005a1edc0218983167e19c40a6889311b610246e991ce9ec700b43db805d16a60b1ca9e8a0a858f010c3be80f9005a1edc02e898317fa0b1c338866d02d2224c446889911b610cc95683fb07f250fc2a28d0f13e252dc00b4f0f901e2fa44f18691127d0b1e021877d01f200b43db805d13062ff49b282670c960b1c338866d02c63ff4449860b0c2648d407a86271696518446f8aa3200a078c5ba42c78f6e099c43c877d0c960b1c48590051e1e214c7b0c1e3153e12fc8274f0f987e231c5598b8f16ca345c65a82d51ec21a443468eea858f285452d8b5310a6242c33685350f9e1fe41634983a6ca099c32586790d622fdc35386ad05863e0c4c18a9b9a9239724c1c8c704ce21e4325900515363adc68788e519162d4c5c78b65167e260c7d44a9b987e40141638f63200a12fc68b904f0bf23c3c4529005187e2e3c59f8a9b0da61b541a98f6c9f074d941ef8f83155e35245a88b99171a238c9c487731a1e1b4c18084e9148225fc4c882fb19993e0e61f90051ec23adc6878b53171e2d9477884bf1a2e2fa4300820f16220324a174f61987e40141638f611ec72d9454f8f0e9ec3401461f84bf1a2e413c30085f9041e0324452913315363c3e42981e2953712fc3008b8f16222fa406b8c59113716f4387c9312bb50b1e54d8b53169e2d245058a8d1a021b4c36a8ce50602249c4a18cb9136a13bc25084b91c9d017602182c700ba226c3874e25902e00bc80a95a491373894a48470f805a017416380432922226c496405d858e010c01680f900ba1c3c8948e25902e00bc71290152b5538965fb866525b51c3e7128817005e1c3c46d8613112e22340ce952b1f6601e2387c7b71e1e1df4485870f249d3c3e7128817005e23942229015268d38965fb866511c220fc536405d858e010c01680f900ba3d8489445ed911a1f8a02ec77d0f6e17b448588e500ba568c387c8e511c2217c6458731200a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b845bb4f8797be236a77cc82501320cbc93887e70b5221d26c3c44d08160d046c34c13805a304c5d58ef92aee1c544248f8701f200b43de9507005a2eac5d287ed0efa47ea77ccc13005a2eac424871501f21eec48b8ef91eda18627c3c4310c313e0638a86a71c49389e0b18e27244d304e01689170e2a03e401687bb182618bc81d900301e63be49b28d3a98271c5435380f9005a1eec28087bd04ce1df460993650b4202747c0843111c6522ca3a8f838d9647c454e4f818b424d9446d87eb08f61d4c107950727f64d7400d816b1c2d304e07c877d182600b43de87bb0e2a1a9c77c80752b4a1fac7b691fb0503537c36591f700ea569421c837106ee0a04073819114a219bc3ee820c9edb1a9c03a95a500e64d1c91392c706220adc37186e724bd3d8e2a2854909fd3c8e90c83709df31a9c5ef802f1df2236a784c63d079e03b40f38e289df31a9c00788d71d6f174ca954c138e2a03e401687bb0f7a304c48b409d8b422adc53b8ba3013a2382712c02d122d304e3be86a72a9a1b843388e25087e304c6f293649c4b46bc801851518b33c2445980a498271b8435386712a9a1404133843f182637944598c589bcb18a437086a70ce2553402d854d001e56944128bdf10e605841bb822727b9304e55b8a7718262e8c657c09d1a1d304e2a6800f2b4a1fac412875310e6304a649c23100f131662d08535153a565c9e94bed919a465c4538423127607dc5f0c97104412f4e1ad8754945f41a45c849d180d61a764e8869c93ef0e8c667488f856e083238ac02d12210e465668c5b15c10b665b3906916d50b1e5bb906916f50176610821f058d00b60168bd307220b6402e8b7c85b300b416c87b716b6099c5e983910d9603e45d0873117662a0c51e8ac30efa2db425f890b172e345c65a916f1de20b5465c893b12661c5458c82171de617f406880d713ed1c5607c802d17421cc416c87b716b62ecc5b6839117a6242c5cb8cb50d963bc468b82d5147a2b0c8b7893b12e232e44b082670c960d4c38a8221168e28bc73e8409195d0b6601680f917a61efc5d087311a760b643568f7d16f90b6607c802d17421cc45d98aff0efa2f4c3df890b1a762db44478b4727fa29e45178e25195e2ea4204800f19ca0b6441685d50a6a161a517cbd301f200b45d0873117c23162447c02d01f22ecc1c88bd30f7e242c5cb8aff077e1df43658b6d22de2e843988d3b118e2a0c51e8ac310f21c5458c9269043a432c2b784b9111e1f0c5178bed088a4cfa447cbb317422bfc3988b1921961df4934856f077e28f45618ba9111e2b04649893a945f535c9a3471597a60e442188a2f17ee199438a882f25b5357e05a80dc97a72f4c4894cf58bce036a5e9c02d17a60e4265eccb30cf218325e9c6e116f9226e31b91ba8c933bcc67a891c8bdb2064ae543ad84760824ae14391805a03e45d08731072217b45e98be1168e10245d983ad163254241a08f0d06c22bfc0648d3b252a184c5a38b190efa32ec3db8b5b150628f45618b6d12162e5c44d868d058d0eb601680f917421cc41c885ed17a62f842048bb31216003c5cb882d005e0eb430980f115c60f040ef848d1fda3d1a1d6c5ed0722003c01680f917421cc45e98be1105a00bc44b85870a6a157c7128ba912160d4c5a3840917662db416c87bf16b602a425f8d1716fa083c9f086710c9205346b580c9116617f445293c685b32e5c3be8b6d17421cc45418a3d15861edc57f83bf05b24ca41d686911dfa32e449d8953197a4dcc1098ef30bfa229c1a78ab501b612940ef84ed091a112c5e64cbd897217c4453834f069a24725f0cbb30cf21ab43588bf70d4e003c161889a97a717b41c8802d01f22f841c885ed086a10cc937802d17ee2ff44fa92ad105a00bc21880f90ce22f4c33683fb07f205a43df8545111a2264a5b92fa97c34ab44168435086649bc5fb8bfd13ea572c5d984312a122f844858b968bdb0e4448585ed195e31660168b47172e03e45d0873117662a0c51e877d0cf21ab45fb8b6d0586226c1a98cbd19ca37941d6c77d150628f456188790a021edc57f83bf26520eb462c81dd081e1c646af848c98b332e449089431386075cac7489b972e1df45b68b47150628f45618b192a124ff420583411e6a29e465d8f210f6e2b14558821716b6316444d8ce6997b2ecc5b682c30cf22d1c4638ba10e622a0c51e8353197a37963df8b5b04ce08c425f8d172a0e17e45988f47218e0ea40f98e9e997b2e5c3be8b6d0cf22e843988a83147a2b0c43c85010f6e2bfc1df8a61166232f42608cab26e61804571820f019238ca65ec679197a45bc0ee840f0e3212342c784491abf112c6f24cbd8cf224fc4f1880f1c0a1d4c25c820f156a02b465e45ed872200b42f68715195f224c46d4be196321df45d08ba917662b043988a83147a2b0c5b68ce5111e1a4465c893b19261edc5ad84bf1a2e085c77985fd01a219b448e853517c1324e58c8ba1150628f457f93eb043a12e42fb8fb906c60d14491488f97521df45d08ce516322b043988a83147a2b0c43c888e945f224c91a4715805a2ea407c8ba10e622ecc5418a3d158621e43be86790d5a1ac45fb86b30d4e2db41618b9719ca1c5458c9509111f3cd49918b5b0f6e2bfc9f5821d265212e41d694990e6232e44d691c912391c563be802d16da) (ReplayFast.packedGroup 6 0x31fa704c8631d3219e471b83ff056a3adc37c86fb003200547044eb790c63a64ae091591c113896ae290ac98b322c4609d54328d50a264498289005e304c62c8d4b80e6513262cc7b7005e00b46a580770d5631626a5c86300f219cc6a58e25284a1bd45254e258ce6218c47e867919d208c479387e106ee15540758c9098270a243df945718264e4403c4c13805a0a244318fb318253246ae78a3a982722c43f182dd25490a264498288897b03b49e54289851212f401688fd10c6304c648807500e60a8c3f18e2529c619c437a8d3b9a762dea712d2f50df6526c3384d3ba4fe4962648cc13051212f40168d3b2aea23f44318f27046250f43f187e129820b7c6484de591622c7a69dc02d10c600bc14487bf2b5201e47938c13097a23f4a1e87e30fc2530416f82dd192315546488a3b2b8a573a648d5d1002a1bec3384c13851200b44318c1300ea01cc0b195af244e44b423887e1056e43242aa8fa498270a2462c867318253166017901500f1304e144802f0f7e56a403c802d10c60abc99a4289805a23f425e802d18260a243df4715aba62d62144c71503420a22628c10b0081190e321852a98271edc25e802d1c02218c38a819f03421f8c91b83768e2b3804aba44bd920a00b2140c0ef245d03e6426920505ea221202dc84d10f63fcc5e6402d805a3892021c0d1156100b638380f900862e840168baf17661eec280877d00b62ea43f6884119ba220c2b38f811aa1016e02180f917421cc40168bb315062b0c38a87bb0efa016c3f58bdf02ee0a0458c8d3b20062db404e834509790a0638a80f9005a1eec0218bb300b62f7c3f586a717421cc45d787bd1eda2f8c10782811a76379202dc6a7005e400c75b8b6d2b4a2c64a848c1315c6016c06b8c2b968e102ca154c13975e1a9c0178eb72b4a2c64a84900316da1c1c5d08a83147a2b0c3be811f00b62d1c1a0840b1e424a54a1580d1013a2004490896b16fa22cc5988cbf1dea24d60d481e08a3352943094043808603e401687bb0e2a245c5cd884914de2abc3be864b0e0e14645cc88e1151a54fc5f745198d4e2e6c4248d77167a016c4128c51258d016e353802f1d6e4aba021c02d122e010c38a86a7005a016c5d58ba50a32347a34ec3b31c0a307c65b8f35156214964528f1e8a332e944248f82813b1cc460f8ab10ea1016e7128043005a2eac38a805b104a2de4370892d26a1016e38a86a7008600b45d580f90f7600bc75b88db255a4d42021c77d01f200b43de87bb0a021c54609804300b631643f582670c9614942d0904f1f7e027428c85ef0d3a3244615806715b64a4c62283bb03b6034c24b812d0986013c49a89aa8a331684398869d1922220c28c86910e12343c5b2409d8efa0272815c3e50c1d3efe3be802d01f21eec38a8c1300861ef4280805b18b214942d0904f0fd6099c383809d192332440339293110631147c0c58d195f171424b922113810276398809c8d3b21246488c3f183e4a4c81a88831fd6311410f85bb00d6125c4da84ee8a4b389401680f90f761ef413387151826016c3f58bdf02ee1494280877d0e0e1a74648c849187e307c94990351106311410f856719211a763838731118e1df43258ab7146229dc69d8c1f2526400c10f8b6709822ac4035869d1e691496398877d16263d9c5478a090a4a2c343a988851e2231e4166921d292514965048a8f0a021df43838caf160e18bc80185251f7d32be3988753252622144418c4509820b34648c58d205531663f5864b0cf21ab45fb86a7104a4d9428cc26718b216845898a8f161a2c445838e0519ca2a744428c4526ee282c87390f520622644520405b8086304c38a80f9005a1ef413387bb0efa00bc02d93651f02146448b409d8a02027228cc5a10a02400c82788db081202742d08c3f206a40146228c790a320eec009905d195e324425c8d3922024f4a827cb1318562c4262cc5a1013a30fc81a9005188a146462c8caf995e2d9262cc3bb01ae32dc8548f551a7226bc2504519995e2b6a02dc0f9005a1eec38a8c13005e3e0402d85191d6e245a28cc91711b64ab474990611625016e07c802d0f763e040218917005e016c75b86e10c52531433894830e5e146462c4cf98ae6177c2d187e0861f0abc8ec420b861e082c1324c2b953a347c29a8cf88c3305ac0484043985618640214c2b805a30ac48b50238c6e182a615c0f9005a1eec31e904f0efa1ef413385010c324d9404e85a100a21c5481187ed185635dc2e992ad167d413e0168917209e1fac07c802d0f761df43de82670a0218649b2902301393ea612b828e8c331c5407c802d0f763ea45d59067122e235c3538849005e3adc9568618a0cf00b47d48917005a2eac42487150d4e413c5ef88250c32058c96386e30dce513c15a8404a09f1c5435388da9f5300b448b9067209e03e401687bb0c7a419c7d48f810e2a00bc75b92ad1092311427395032a31419e7d48f8118261c5407c802d0f762c4c3988d3b122e235c830ceb7255a361c5a04fa9805a245c7c08c130e2a00b47d488db209f1fac811c0f9005a1eec31e87bd00a23efa807c0ef20753efe424877d110616cc615c77d0e62212469d8c2a9f7335dc64d8b1a9f53192c55b8a7716260ed47c381771f522d04226840b068235dc73a8c6907de2514365814d188e2d9a7d4c073258e)) (q (ReplayFast.packedGroup 6 0x4c602e877d02621c1c1c98bed0f82140484b8bad147229fc55f8b4515fa2e9c4208739077e0cac84488851aa24ca42b587f30b1a17144e089c31286248422590e8a12f00b402e839317da425c45888af16ee4ea4aac50978efa2d0457492ef167d38fe2d685a9095a02425f6c02d1c122fb4a98802d116222bc59b8b211c7e2c241d18c02872700b4474802d02622fb484b839321ca551a1c9d53101260e4c873c82121494396016813117da4394a9890e70fd61d6c84f86a90ce24f6c0c983770511439e3b387e10fc60e4c2a6855505ba3e0ca078670a1cb21b42a98f6d281e19b2864c677293e52ea718c86d1c614296a0792510cd9425e016813117da54c4827940f23ee0174a7b866d0ce21534928807902c222c4a76808f04520acca6950618cf25112827c2331e2d40560a683f49f073924a78808e9ce31ce47384f6d8aa629b25f6d015005a04c4383805d0f7a099c3be864b116222bc5f64d8997e60b7c2204bed97da30fe5148aaf17362cf479d8b2697db30fc6c48c9116822f5c5f64d89a9722dda5f6c73116822a5c6c48c67119a2fb49494c919196233c2088d889127153499d443da86223ca098c91900bb00b421e805d0dea2de202ec05d192210f401688fd112622347b68131233e57043f1944f056e3a927b6c893005a23f4a1e81309e6322c40164c91805a10f402e8b430f5654ea21ec05d005a324447e8f310df21bec37a8f6d087a4bc27b6c02d11fa04c2798c02d00ba32447988131912604c2798c863102a467cae087e3287a0adc45792f11d4b11c48ac808c9c4b20ac41b81631989324601688fd005a22bc4828d3b00ba00b445887ab28d600b402e95310f5222bc48288930ece32446d8c237251e5092648c02d11620174a9888930ece083c3d595431b663a9433c861301920d8c8b54a798aee19da479cf6d0ce10e4e3f180a70ecd017601688fd0726017221ec89321ad017602e843d17622e743988abb0efa192c7129159112622347988c0f174910f601688fd0879225e70e943c887b00b4482805d28aa10f402e8bb1173a399c5a1443d805a01745ce8ba5112600bc44b886316862ec462d8679050e54ac4578f830df623cc6d892f5144610f457d8a791e522c5221ec897112600bca9587b7284a10f46484f83850e00bc4318f8297db15b4169818b1f1a17c45f649df802e00644ef4f0f867e4c7202ec02d11d60172735c7f914a9303e6d08e6b19da1fd48eb802b0ada10240c582d307fe32e414d89b70fa243dc3ea439391d600b211ec66726e10176016805d047a4d948308393181e22bc5ba8b73005a23f45bd802d116224143be8e6b1b4200ac2b693d90752368433c8ced0efa475c169818b08121fd41ef8f5f0cda14d43ea829b03ea0bfc15083ff130a1114616893e981f1edc4588893005e23f43be846507b622bc5ba8b7b24062dca1c9d0610f6e00b402e88fd047a1df4458909707be22bc5b9904f16f619e4336853526ca0e4c67687f523ae3d7c607802b0ada062c3ea82d310ae2a3c7875097974e2c4483cc4212b0d418601688fd112600bc482823d20f2429486488af212e2dcc93f906086fb1ddc1be88a6a19300b445794249f1f3e3c5d350a5805a23f411e88af16ea2dcc5848c0f16f5425e4578b74a0f319e401688fd047a3fcc833cb7516f636845b940318062413e82790619b422dea827cd35173d3efe43592f080bb00b4475802d11fa241402e8ff31a7501767df805d005a224c01789050c26182c07888af0c8e1edc45890359d1a527280acb7b1fe722bc0164fbf8cf208f40168fa591fa3e0689a8e09915e2dea44cd5350e2b0124196405d805a23f4449802f1132241411e93650efa1c547048f81147229fc55f8b9f168a2c5c5ca8ba716d629e4672805d15fa1edc5ac4f81a26a54741ca90e10fea2c445c78faf16c938267048eb7968a2c5c74ac40b076a0d0498e4e098ce2053489a8613019222c41448db311923a2c74a94d08e2b10f43be8679226a28e453f8abf173e2d1458b8ba7081629e465d834115822bf410787b70e2a4c8c5b5928f05de0a6c1f6844718b322c4597423d912608f2332c46f1d32023a144d0e117aa2c0a11ece09005e0a24016886311fa225c75b843d047a1efc62c86f90df61bd447992f50cca0a1ca9592f11923023c648807901d2184a648c8991f4a0aa4a2f46658df61be433c928f0cca53547d94c599d6e225c704802f005a218c62c91f70ce254ac7c04c598efa3adc11e8289005a1efc47e88991c1200bc43186790d5e4a3c3558f2718b23efc80a8b9f168a2c5c398840b076a0d0465d951706c2083c648949b01923fca80ac2891d6e549a7f9c8b1018e099408394f29f7f50f47d9c0150032324262cce09251e00b41549432847b00b447e82891d6e10f44828e09005e218c3db8c590df21bec97a823d0e0a0a1ca519457011e3e9403c816101d218340d1863703d93e9615492ce98b33824a2b8eb7005e00b44318c5923ee3e0e3388f81a9363db69ed861298b30a243db8eb7005a23f433c8c589d6f00b470488631d6e1bec37a92f51eda42941438a489edb48249474eb790c648249ca4e099c1200b447e89051c6d0a1e2aa82869c6f22bc69d4e2591da00b2704c02d11fa0a240168863120a50dc4768e991c121f8c15a92c70df21bec85280191c4a) (ReplayFast.packedGroup 6 0x6450d499f804a267a9e7c79f1a05415e3ee905680db0adc03653cd8f02486a462c79111892ae61a98ab8849b1cf412653c78f0a56326e4c0771b914ece304955ca6531ce49944ef5867e3bd2807c633201d0a063578280937b01cc4de466590de19929d6c341295d0436378810ca61f178c987529f87be4a7a9d5c6ad0c150f862b083e0a64b1bac9925253812e494a8d6c609235945562549154a3270bb48c953a9924232e45e6824d12394e9665d820f076a3c941a0878708160d8406c80d114c62a8c50e937324662dcc9cc8b751d6635445f785e50be6004c48f89af179a12842dd8710a4671e1c94a809d042e200479b8cb9109648cc48e53a3813e02842495399903a1d8a9c9c06f16f14e460eb8712849b21341268774a6e721340088774a6e3212c5e6536388aa217c473535d90ae09449c45353902a50f29a8c0b1270d01be455806ea67720743b092cfa59e1d8a77ccef9166d4c8e2058d4e9df34a7c9dc4df1903a502c3b1406f9be201bc90c4937926e20743b0876309ae08cc5fb8458926f0f5431f88ad00a2498c35886b317ee236446a8ef92bba33e449b8533087e1f9a980d365114d498e31f866d0ae6498a603cc070f162bfa92ec8d71c46003a925d44316f948f68d188db032610ea8d1c5791071397611b87629beb08cc3b1406f920e01ba6f8c8fb00dd2ade4b0815680df22ac0374a9f965e298457e4a97964a29845794a57846a541a50bc22f234501be50b8d3b2602240c0378bb4942f22b469d8903121a285c2dc8b46942f04c472e8d3b14ae240c4868a97142e555a54bc23507a2468a52bc8ad26024c8c69d8e5d152e295c54f8b1323d62c6254fca9f089a47ac5188a77156e492c5954a9f826236cc54f923d225222f4aab8ae321c21fac3b08763045208cca07807924ba19c40f394191bea4cc46f84a9f94322a7c52f8b6d160e2c7c846924a952f4c8c99d8a5794222a5c52b8b4716062c6c9a6c45324954cee980932326754cfe8868d76a6774cec8db8d772a294cee5d7928396564a0c5058ba2a647240c69d5301921a34ea91ec0d7076648f2977c2351ad54b3ea0c929d8626029c3f3527796ba4f9c5b85269aa3a550a0dfc1a3037e07b292fc447159539764558e5ca4970e747de4e5da4d2497c92589031742296472e52518e4a4944299526f8cda19c421f93310c7601446f6872d0a6549a6925925f058e240c5be5263887e14a425585a509fd497e486924aa4a314c42539426945f2e545c68a2f172d0b6616c8b62a49f05346e9524b915634ea07bc0c3032203da923c8a5180a0dca922cb0f0fda2c4291bcb0f1baa2b92916c01d057e19da90ccb771d262df28f2c7ed23c948262239410a40f54945d75131a2622e828fccbad10922ed252ccb9b10922e8249bca590552026449b51f1812a530a8e7c58510794726a6d8ba0a36f16844208ba8a32b1a8c318860aa313005c9ef516b897e2d6a898cb6d16b612fc9b151298a9a1a9433649df802a277a890c0f107a618e48904131917204c288bd447166944369a98b7ca1ef480458c4ff396a6214c5ad4f319a922e826d6cb6510a62db23add1f7297619c2021c0d90085190e22394ce826304c46d6802c8bef43845a1439397ee23541604131805a23a409842bf8b521562098c131005a01741c985f72a62190c338866d1fe63cc488688ed0eb6235c0c98437001e1d9c19e926f0a8a08bc13082bf063652f23adc8db18aa1d6c87b4c638c26352c62a8c6311b5444e5958a6115f1443633686712a6223b4880807500e6064c0ae8161067a236c3ad910d0ab2025c76c82bd2719443600f947d1d9d440662a88db0ece0ba421d4ff3805a190c0988671029a17dc7f995311162506c11a876718aa235c87bc19106ed43d65c781df15b5008e11a80228c8704c42fb953117ee20cc1608642a1df1ab4479443d886e10f22fbc05d072600b42fb866d115e14d487250ed87522ca2872cb75202b2dcc5bb8a9d19d321045bb45f78bee01743de813117ee10dc118950705861ab433c8267072600b44579359275a0d4c9b28b3716ea2ddc674802b14fe229c5ae8b2116e6298c1c08d75049e431a2fbc05d07261eec016877d0c8651a4338814d284222c445785f7166e102c58445f7a90e36cc80a8b3516064fbc87285f706c140566d990148c8704c446a8642a1cb2cf452b8b41152e2cd459f8b030fda3cd478f809c8c8704c45fb802d1e6222bc46c8643166d425e04a801d0a9e05b433b44599f8619c4174819300f10e4e098805d07261ef4016881d2a621d9ca058a6508b10e4e09883932a622074827876717ee08d47e1843b032619c21c9c131005a23fc1c9501594fe0fba674c8a5068e0ddc6028b1e984f0a6c80a4bed8916123417981a7184d0e4e01688e90725190e53f8642957f15b4922458d8e622c3a1c9c02d02620e4c02e87bb0b1a00b40988f31115e2cdc53f8abf0ce205349d24abf97ee1acc4128ce90c8529fe59b84471641190e58483411976102c729820f07da0c74889458d915e163433891f717ba19b42a695a517be1f740ae816114a2005c2efc255272516360168bf70d621acc46a88d9046200bc793858d012a177c8db8a71011a0ddc1b880e3051a190a2c6c23129823db400a935c887b08c4a8343938d5a19c421e91f70cda05742a68bdf2935))) (q (q (ReplayFast.packedGroup 6 0x27b451d8a43134200d44dc934d13e938fe2aa91f7281e464c96d44e5aaca15548fb86a509ca39045388e3f09f9533e019848ca483070448481690ce219dc33c86a5281e4664a0c88b929922dec92094cba3860abc8c98404a9931d941758760a26344c43c18ba0a98f168464d54c582d24cf2a61c1690ce13ebe7d78b30a97f0cfc1ce8360815702ac0b4915913ce0232055c093012a02aaa5ed08f281e4cf2a59cbaf0ffe2e8284ccb19162e42645874a73945a29cc5598938a90f28a45378aaf12710a5e1998259052d2a5e54b8b3a953f2a7c5a24e9d9d3a1012a41c7f5162151f646788cd1f1e1fd41ca5113a2262d02a37c96f04450a763f68c15183e0a7486388a69e3b19dc78e86709bab1fb46ea5469873a0e94572545391b6161c9565245a48a2c4a667c39d199d511e5938b290fda2caa07dc19d01f537d63598bf718aa37d20e0c8ab0381292617482408f4f0bb4221469d89a21d82239c163213d0eb6a29944725e107064548b7d03822dd44568ccb16410db6222829b236507065be81c1116e49841d68b7b06da22b45908b7316ba2dc45318aa3143a33c4404880b08a6238c64c885f2af50db65be88b724c207041d688ad1642114c9dc87a726a61a7440a85ed28fa498c3b192f102d211cc524946f29060db4a43447389a211ccad743ad920e2af4a348abd120e0eb2a57cb9729472e3ca4ccccb164937a687a8de8a9230d2c491533594fa2e822f6c2b728fa4cd4432801702d210142f691a4a8df05ac04a9483290e0dbc8ec8e1f28dd521e0b580c71cf642eaa41c0e3020e031aa3ec867056a4cd2a29c665002e4e84a2951cfaac62ed21d6c2b7003610c48d9936d080a058c5ef88c323860eb2449c89300f1302641e91cf181151be0b592c722b219dc1fb854d2b920dcaa34c43128d251ae45e8370a8d351a411d82eb2386386aa34c23117ee48d44118e26a8c720a46eb542980ea01cc41d5421845e223a931c073046e30628b3d1a500f2058c1c64c07980e2eba1e9c3d322a1150e40f854d062655c46ad91670a8619dc0b59572a2a346948d38373046e03b403c4f9f903e489a55ec81d29d218fe3b3802f0ec507064548b09038249fc6598b7a83832df40e088b724c2241ca10845328c2207431f88d917ee0abc96d91c30cd2100a31fc81d1f860a1c31f92ac950f1e248a8499da11e0aea480c44f0646124247dc5c31c56221a440c8ad15951a763d38fc4872f058c20341c1961207045b941db83b61c4a0e0cb5d120223ec50e8aa314c62dc45be8b770efe21240e085c3157a2004401888706460e5c36a86d3179a2a1c7154397933a1c5a0e0c90116ee23ec5be884916ba0e5c0e08aef1d96508231fc54d2b9650a20e0cb7116fa2d2ca3186cb16ee21245318aa303820774348841f0e3216cc31f8ad30766220434e463f8f72014431f8f9f24c507065b88b7d0da61b545bb877f10923c445318aa3143a38ac44388850e1a1fb44018b751d2e070422a8ad307661242a31cb771a722df24cec8e7090e221a49bc99d12411a763bf88830e121a720e0c7b9038224da47dc8fb072d517e1918884872f24041cb545585f61dd2896c47128a51996332816b2259514e0b489e7288f024c37d8ea501571554055466590de0ad433285550fd124064838b0912022deaa10c8ad164124065ae8901288e5082a26c3951965511e8a18a2514d62aac9a688ad164950f647288e1088a20fc74c543780860d7aa10cb6d22862e5a804c555056e0232163c2c716e53ebea598b2e85b30b645b6406f80de1b948048b47121a1b2c7d75009a012508403786cb1cea01bc37288ad2aae1ebe1e887af25095086484806f0dca1b2c48688ad284250dc72f8b2f20d22c9aa1bcbb529722e82804c06f0dca2c643658e5f201137c640e940b1be250d6a988766a8632fdc338430985320a541848264a4c349845bc527783be077406d5261a4ee22b403786cb163650c45a088a9168e2124930543180de1b2c4808e65168d49de4569277115201bca16c6cb285752545be542799322c92a10d495175d3e9e7d38b18a837253c06d53eb94c22bba93bc90724ee2dea9c9ca9d19ca14f2982c3cb260937b69c986cb1bda1b949f586cb0dca5372a08c16103454fae5a3890d1f5f34e45a04deda7261b2c7d793eb1bda2d04a088b47115a21249308b1aa82323ec5a24deda7261b2c45494dc838318fc02887b90b561c0c0e581c11bd927be00a8019002e27ba75ec39d1a9e0d8410b8ebca7f721045b253eba7263ebc9f5890716894fae9c98faf0d9624044838e75176949a679a809c9f5f3ebc46383969f5f231c1a992690d9624049f58faf1cea2e5a9f5c6cb1cea2db2717c63d0bb238ba9f4ccb9127624744b880d106c20d941d882229f3f14c47cf8532a7cf112c69653e381b21a442fd53e181b217ea9efc803043e307a776c7851dd9466e809919aa4a30144a634e3182ce38c2631c01b24a10e4e1c98c62933f027c4cf52e78f4a4b9a9eec70700f94c563c593e8a6130f3c98a52d38bc64b4a8dbc879236d42ae3c290aa9eaf0ecc7ab49458b3a2512841c3b32611028e0519082a6f70064a654e279c4e01e2950c8dd26f542ee0b590baa2ff02848bf50c997d64322718ce3129e1494695081728e471c8c92853d58d5a508207cc77f01f1431e01490c69437) (ReplayFast.packedGroup 6 0x36fc5924ed58fda220a768cd2d16893a969e88e3f9c7e36845884e8f919e2cbc5cf8b1727da440a71fcda120f138d62ed889e9c5b2e945ce87f5176137be5cf93d129a1378e3cc879b15d5348e63f8f9b08423a3a686d25f1599321ea17842d05ba1012642c1df15b1320e00e816b1d4a046c5fe8605018d150e23881690a85301e0cd91be847b4eac3059307047a45625f2c1df15992a7621094be94f3005400c803e833707ac0cb819b0c1d286e662928f20550cbe154832f063527d67fe87e8933b0f4410048c38aaa39fa41dcb411d3e2caa3d7c6770cda065484b472d88a62cba393c99d080d0e5e1cb8b668e4b114c22b8a5301091c8e157881b0fc513968eb84e48cd305ac3348bfc8e4301d471a471f85561012334ca791a1918ee4218a9c8a8704640f781ce89cb3cac5a943d3812e0254767866c87432c3c19f8b26872f210c5b243118ce2058c62a876111b6070626b92ac80df01bc48181c0861f1694294406f915601b60e088b700da01ba12fc66915c101b60e0890d00d902269e98c0680db022412f88ad00da0c3c603844527a50c3e0e0890907420e5c18891a5107a01cc187938286231a942a6957d225e11fc18887e88743150c1cb8821281e489c15a87dd2afa11fa036c8ad04be02240e0806d1186102421891a5239e4f5c35291cf190615348e395cb050e5592036c8ad04be02240e0806d0c761eb448483a109ca1c7c2e984d70a66014c1e98c068e3f46949da883a89cb1d8c3b0822f046e135c8b343d38b421eb40e083d300ea1a9426b89ed268511ce39c87d08743150cad7425f8112070403687b9115a0f443d7890904be11141d084e527a611ca272d3d317690e861cb83a106320c2c18a831105221fa4118854d10790e8623f86e702d2530ca6590a4872f4ec48e1847f281e1b9c963425f811207043d783d1115a0e5c1d0825f08e72ebc5d08ba90efe480a12fc9090f5e097a1d0c1c10f5e24247d795af00ee1a9496386cb19322df21cbc7af12123ebc5da845327a624245da95af00ee1a9496386cb2929022604481c112120b1e1638b7c81f72cbc58b8afd28d24d3a044c089088a03ec12ad3d316f903ee0e08089088a03ec9d88821213e503c0b194070ce103ee0e08089115a11fc37390e72386503ca6240ab8f16348a044c0fb115a02240e0890905b23ebc0558bb516322b8c21083a08157070448480fb058d02260448093012e22b407d806d038227d47d780ab239e2f9422994950d964f4c15a83ff056a095435284e484ab45648fb808f072e3a1474c40ab8c761ee402883d523721cb48df4089838201b412a8909115a03ec31d80ab10e21c9c50d86e30b9a4564044956508e610041ff948f0556503c3974473a7824bcc397867904be232c5da425fa98e3eba044c5cd09e23b3c04440ab8382242407d80ab14361b8c2a9915904be55946f189e728e646a212fc1c10dc647dc71f86a52b11095645680fb00da07044848faf04aa098c8e78be508a64f4c0558a1b0dc6456412f8de3056e0e5c106425f8b9a1b8cab284f11b2638b212ac1c10f7201441ea872325d649bc9bf826481f70704036863b0f5a242439080fb00a6095404b91b90e4a1c7c5fe8c8684ab03ec39081c1121201b43d68255115a098c39392f10dc64564a5e42558382242423940fb8e42070403687ad115a097c049811b04aa05ac06380fb1d3909560498097190a023c12a82292785321626694c9281e50b4a1f425f80da0704456872112121eb4239872725e21b8c8ac825f1da208a4a148c850eca37bc26b956b00f13b466dd825e990b50a43d3425f84be1334048472792121b9c0b491590232073c393933c88e702ac97886e308e502ae37380aa8e430704484806d0f5a1c849c58ed1012e3214643801d02d63a748478407088601d4a07855929a9321e76a82b107fe101c1cb81630f4e1d8a642c097056a321418b94db190e3b52a6dd4db1bc53b5676a84cd011d536e1cb93c29da322b413187ad12124e2c76886e322b252f4239c55308e61aa451d940ea97b536ca6e94df099a135c3af94bd0121537ea7e8764a9bb53f43b154dba9b61d943b094290291536e26684d701220e5c3b194bdaad620ea1cbca65072e0522768cf9b25f6461c7c58ed108a64d3a9c5c16929791c8645687ad038218ec02883d51212536c04991bf0e42456408e938aa9b74bac13282291bde451414c406d8382243403654d785360c6aa6ac3fb0ce9230e20083ff02c605aca8988c2990b0ad4642547382c61e9a9c1c2eb270550ae2298e8a9e2b0cdc16d8f14847f0bac11f5241a33219c2898c81521ad3f665fe82b1054e50fc047406d838222dc036806e9bdb2cf45a38b4120d22d12037cded00dd28ee157909f0fcd27d648481c080db01b436588ad285527b6a6487610af201e21d0c33f074119a656e906915b111ce8fb8bfd2ae611cc337406d8382242492088ad13da3ebc03694c7226101b603686a5281e0abc272912f08fe470ca6590571c811396ac49199232619a43f3406d97fa19b4a7b92c709ca005c036919d05d251ca4f6c1c11212490445689ed13ea19b45be853516f64f4c2d093392b2e1ce43f787ce93eb19e45be8b7b27a64ce46b4959693db07044f6847f276220847b449ed8a8607048ac95892b5e38fc4f689e702c6427c0a48fd893db)) (q (ReplayFast.packedGroup 6 0x2c5c8818b2e995b23ac454803117fa19c40b18e6306d1288ead287af107127868d282b08f5f569400792888acf15b42b387108c1b2e9c3998b9e88db1f545ba44598c6e1832172cb251a362b2a0b3c84117de221416691cc80630b9448284590d4623ac3d7813108da00c44548a2302ce2782511c459006223ac3d791290d462f74454846d11fe2ec462391f71686513c4378dcb1f052786454846d08b223fc5d88bab0f5e2d0ca5c8b9c82cf47dc33686710a9a05740b38079213e1c8451148f7a25a513a236c2e5120a00c447582e50d4647dc623846d13c223dc0988cad0d4623dc01888b111d619b42a691f717ba311c47990a510de3562852c0310d462f7447591f711fe22a400a94ec9ab33e0c84f875f02c239ba47bc03111d619b42a693952b5e208447b49e188da00c447582e50d4647dc62387af02622784656d0a502ce2084390808c93c323ac3d78131006211b417286a30cda2f7447f8c4727b640ec31989e110de1f6463f925b1f3645cc3b183bb041e30924f0c2e511d61a8c33687af188e4f6c81d8633230a23fc0188bdd0a9a47dc38385ef0c962dec55189e1002a005c92d8f9b22e600848098d5921be0eeca8249e19f061fac8708b368f5f23ac17280310d462f74623866502d2176e45792f088db00c417286a317ba23ac336854d0bba47dc47f8c47115227845dc846d0126069489690a502ce06ec161808d0e5e07c415686331546176c1a9822b116223a4106938d25861f8c12182670fd62dec61f87310ea6481463d90050442166c4b78943109a0c1441d45db91d60b9401886a317ba19b42a685dd188e11b40dd872f0c6647dca3d8f6e88db23ac17286a308da43fc018446d85ca278401886a317ba199497842e591d600c4454845910c60174856846d05ca1ebc40a93531f8a498c71087630fc656146628f83014d0b9604a91d90d5e4a3c3558e1d1e4e176c44f82db05ca0b8c5f58d4d01191ebe2368459215a00c443188eb21fe1abc9478e1d238e3c9c04b85530f5e02443f280eb014e4e6a236c8af0062116443188a900ba42b465688eb21de02548ec86af251e1aac70e85db08da1f8a8ecd1f70cda19c42a6815d1c3a526a656c81526a632b43b187e3113e029c1998a64a1df43bc0188459215a471ca938bdca38f1164856803111d623f443190ff0cf21abc9478e1d1e4e3ecca608030a1ff47dca3d88f2a1df116447e8b7aa15b00c4475906790c63efe39193949da308dc78b4eb792e247326d8c5c328022a1c398932f1e221dcc17a8cb909d6250a22ccdb1244a23ac09880310d5a19c48fb866d08b2153474ac15d17be4fca6d8c03111d64e54912851f8d5a2094ac844598d5a43bc8fb947b09b611649cc44838fca11b616d889e806322bc01842bd8f0e1e345aa403180622dd2144c8b1164100c6475803111fe24145bd86a30cda14d414482bd119239c45bb42bd9ad22dda144ce0316ed00c66d788af006103d624190be80630a244758031026203d435682bd0a3e11b26b0c33504620a6228fd28f0cf2498c89a446d81ea1ab45bd42bd8cf25482144c0f50d5a00c433c954316f500c607a86ab251e1abc45482bd0c06182401891a51b92321ca17837308e211b4998823103d6015cabc403181ea0af445486ad0d564a3c33c88eb051201740188e2509a61c845bd90ad02d619a491686770b3e227c16d82e523b10af645480f50d5a4a3c33c88eb0512017415e90671c4a36c43b442bd91520174a648030851322a4ab780f5915e147c45482bd00ba03d447586710cda0a249d98ffd294e36ac2ba80950b3e183c3238d6124c6473c03c833702c2227c3af8e6e9ac322a428f828911d619b47fe82bd11fa0174338814d1ac137e67688b169ac322c46fc8b0917762cdc8708d61184937e65978b17168a111c768428991520af447e942500ba147c937861301923adc4588db3226a0a2446492268a3f22a415e805d11d619c433681630a3e3ff4a119599106e1c8611687628a3f23ac336867102c622a415e805d13da22a415e942511d603d433881690e4223b428f4d238f021e345a84a49802e348a390c8691f7d147e45488fd11d619b433881691d9e058c5fe805d0c96184c30583e5027e04f428f85450b3e3b6403c82ab24060ffc524938c8a3f4d944f7801713be31fc3c68aa3181e27c215ec8af1152246445480f511d619c43368721026237e493793b31896191c2ba88b1266238d40398161031e0af49fc8e95045e147a74acbbb1b661784114820d04862c846de8b369c6b315403c88db05d21d8a6fccffd1d291c8647580f50ce219b40b181690e4223b41ff92ad0a8a4bc2390c3fb1816236a07ac8af01ea22a402e88fd11d619b404b8dab012619c4a1288f310d6025c23781631fb20ffc3d384430e420cc471a40f59152246404b88eb0cda36ac0498671115243fc9d588f301920644061846f1fb246cc07a862708de22c46fc91c6a58f075c715526f8c26182ca52864701de27b292fc3b52171489e5dd8def06c2520a901c33505320bac44f42b1802e0ac49d083fea39f0f3c9424e95a84a2de459b8e951611471e5bc8b21177635c458451c3973e2c5c8658afc9e3b059c78e51bf915255ba2fbc5f7176145663cf8b508f2b1e545ce50e7975a1e4c5cf50979d4e0d8283cc66d012e024c6d588f2a057) (q (ReplayFast.packedGroup 6 0xb8c44f430f8cf218142998053066a227c3f588cb16f509fe4f0801918fe277c6d089f082db052447588a9006207b402e866d0ce2226c187827f2766183c29193b31b56025401884d509b207b445488b102da0f6c1b98a85223905b66d58097012a05b40b093f9044e39ba0b6c07902da08c419a801b238909fe4548149006223ac336830f1b5616940f685cf09aa0174a11959911624694115837706e24a94303853104fe55aa187c149006223ac338866d115207b402e88fd1a963df4187886b10d242b4199430f829200c47be8d4b11d619b445481ed00ba23f4187833393da292a187c1491a9623ac33688a903da01744f688eb02920f7c0188f7d1a963ca444d866d0a6a0d4c45481ed00ba23f49b2830f0b9e0f4c2a285a5012214b403c91a503e208ac155805305860cd417782670fd62de45bd8b7516e63d7c3ea878110ae0a848eb8be113010c3e338816900623df4187846f25e10c3e338816900623df4794889b0cda07b49788cad061e469402985d51ec614b2187cfd9195a0ccca5b8bc923490526018814909b212bc45481ed11fa22bc5bc8b7316f61e049b74149915207b402e8e31251e5324718867902923e940f642a7867650320a4c8eb029222a40f6803100ba38946404149829223ac45481ed00ba23f41538e310d5e22c4457823d06d221a42a1830e86d322a401881ed00ba23ac71888b1047a0a9c355814911fa0f5c1b4423d83da23f40188c8304790da61ec928f0d5e19e402e830f0b9e146c1b493068a37014c29684f1008a0aac6ac8e8f08123a941ff84450ba10da62e783352406227c28d87a705c254bc2d842a7829223ac454803103da017431b82a70d5608f41eb8368847b19a40b5823d0ced0da647581ed006222a402e81490c6e0a9c45886af0cf223f41b443d782d211c48cc43698c6e07ac18785cf0a6601441b488af07ae032408e814486d3234c2fb8e3f162e4fb457e8c23165d0c3e00c8a48854f19b43388bfd02d23b3c11e80170ab2011453c85d51cad08f62e7830e829322a40f688fd00ba38c433c86af251e052445888af047a20dc3b48233182508f689a8b7a829307b4718928f06621abc33c886b115200c402e88fd0c9611bc45882a70636090ca648e630812464c0a4889f0b660da41ec823d0a4e0a647478b931ada2b7a1b4c6370c2203241b488d3962a2ec471688d286d30da4028852f0bee139c6e34e3191d61f4c0184d599c5a35626f7c0510525356658a8b9d1a8a2bea545c2370ed1294641b932c94972dcc5ba8b7b1cce2cda3adc3cb00a20a5a1b4d29926ca2eecac385f706d2303c9f68d588bef0e846f74369951e40bc5454281866648fa0f6c1ed0dca00c4623862f0502030c81d428186d207b437286a30cda15344548031203623fc62391f717ba400c2578281225a22c4474949b0fd617dc321d2931c610a06140937b289d0a06049886f0c8641e20f6c031149613541408a5106d223ac912801b0d5a1d6c0f64e31987e2e7a528ca4b05020da401884cb09aa489401888a90d5a5694007889b17be294407988b10deb0ddc1b9822707b507b607580310d5a5694007929b03da50445ef4281a44a1bd41408031149613541b486ad0ce205845ef8e308df701448dc46f98f362be237ac8a912320da437c82810df6005433286f50d96006c525803111521ab494d88b11e9236cc26c86ad095e2eec85287eb11b600bc2048e9521e2148c7f250f196262c348f18ac89d2b0f6474a8f4997262c545a18adf165a111c7a44e95977642943f588db251a0c24a4e4a1ba1e23312140d2250062292c47584d509960da435686711d2a23ac3568671149600c426a84d9095e0da4454912900e60a040c98a1b11b61fac31190a521fd44a603c851f02d943fe5d58cdf173943968c992889edf31f45cf4f17841e50ba525d1bf149539fe04a85531cfd292e4758369006222a45ee91f70cda19c42a685731ede352c7948f7d00f241e485688f3011a08ac156813109fe3c5c9c6820d0a5a090c13f91a1149620fc5b9932f16f142b60b492f0a0f3024c332816ca04713fc2944a23a7ca479a321c07500e6390441e855529990e4e3d892be86d300c41b486a30dca18bc623901b11fe19b441a83931b5600bc04a85cd0b4a1cbc298818f03d204dc81d439386d2400c018436987260da432188a90062136426a891927661ab45114393a44a00c432188eb0d5a3df4336853507264392321c8a9123222a41b4902316862c5447586ad0ce2053420586432819408e45489190062408c26c8369276612bc47588a90d5a19c4625866d20f248bc31185230a4236ac91e809500e605b400d88b107b209949f78b7325d6444c66e9558a04746fc7b7c03111d619c445493d512311f4e8118f6e86d31f4c1b4803109b2352c8569224a1df08bc3b350ad8d5a315491a47d39b5e48941b487d3095e1ab491a87eb115e42969498b729cc711bc9cf47d38fa64892656cfd922991f4e45488eb06d22ee4018936506a60f7c3568671086248d47be88b10cda05a43f591a305c20bac29a82c307fe4a9423782671d9e2dcc5ba8cad0ea607c4110896f12fa2ddc42080f905421f4a656c6ad246a19b479485792895320e01886230c6e006c6414369806223ac65684d9237e19c45fe816306d1372e2388169211d32b68df8cac9ab3) (ReplayFast.packedGroup 6 0x41e1e2928480bb22c4018810700ba34ea3cac2350ed11c269ec8c5b1635017601881070e122ddc02e814911ba192c50e8aa314c62d745b8927f16f62c845ba83a90e7217d446791971196102421187eb0ff624ec0358cb912ba276c3ca92f10b1221a43f989430dbe113c1288d2b02060e1a3f9c1d71992281c38c479582d211c42004709a462041e45881068deb43a483d430b85ba0aea083c10716f10a7611a823d879e0dc2083c10725ed059e47e8b90820f2dd443c803111d6041c0988a1d14c62d745b88b37164233a41858347088e0ea43c387391612120426e8ec10bca379c6a88bef053a3d541218b73135e08d411e831d150e221c2dd84ee820f21e4018814911d628745518a6316ba2dc45908ce907521e1c39c8aad15de35445f7824304a21be437a8589020e2c242188167046a44cc1b880c9079e2b4c0ef812702022f3494b8efd0bf5059e3c38d5110f22dcc9ac87ed1aea29d425c922302cd07b64ca8972820f21e4674878716e200c45ae86f91bce1ce45568aef0752298c5518a1d029223ac19f8f1f020e3cdc0f68b728deb1bd497841ed80622d741d48a63154628740d281d708a2332497889f7063a04040db8ad303da1c4c5a586790f6237bc5fe82291db11be619487f311091bd60b4847124821ac4338457384a24812296c34722b5148e59f84471651146e64b8b2689430a843ea448397362d543998369897e345c2fe820f06630324899432f865e2eac37c8b9a865f39447ed8afa861b0c345d58b9b0f322d52186c30d0f2a2d5a0a4c8a9029236ba158c347054710447a1414980620ac471b88af11d60ac447e814910de00c409882a317722d745b88b77166e22c45908b730752111c1a3838307020cc41b4824309022bbc476832e875710fc2b9851b236214a2197c86f1f9a0cbc2a68bf707550da604988c3011d0cc6223834709022bbc39883a914c62a8c50e82f10126025c1598e4924e21fac0bb8cdf0ea632d42608cd706d23adc49d43119676111c5924149915e0522186c79322b1052615888eb16e22cdc09888b102910c2e3c38d510e72298c5518a1d274a0d041da8f251e3e13ac291414996ea2ddc3c3803116ba2fbc1218d510e7233a45318a1d0c962c8426e83471bce17d44538f550bca26bc49189bb0622111c1d48331161208d411e831d061a0c2c54390e90942052211eca1d14c63d544d78aa305220a4c1e7804700aa2b4c2808f65094208f2198c347114e17945518a1d274a13ac904431196ee1e1c6748b73202a3b542c593928563024c04b88eb0062192c332846f0622120c02e88af15462dd493f8b7b0e7232cc1988b09119e232c5b9926308121fac3b0852d056216048b3448392320c4645888af11d6120c5dd86f511fa1e9c33282f1143a2a8c5318b7516122ddc590873919d21e1c19f877309ba3c7c0838b7306222d2c2e181ed1e9613aca00906b1eb2148a083c7870fda29d476a809d020e1c2479a47a7915e2dc237ac031115e2d72334c9e910c117465c68b250a871cc4670452d812e19c433681631b5627b2293cc19046601e2151c093012e21bc40e8e2129820a8c7c19430890710c424145239e9623ea28dc5732621120e6568e6317ed0c463d88df5062111966168e2b1242103424543d7881a24821e9c81d286a4e621b4cb4b068e0ea450e840b1a9e0d8479293a5015e48cc3d88b728677438459a43338846521a198c781181d0b8e3c68b4e854f2d945b18ced16d505265a5878716ea1ce45318aa3143a2c8426e8de7046a08f43d8925d1ea617e433c88db0fd605220f6d16f0b863bc454384eb03d908f62f385e51de63d5449189af047a13bc2dd871128021a3449d423d8b863bc4a008cb883db4b1c38b416da0562cea0a4c8850fa20c74a6b41078fda33745608ce522f612e45b88ce91aa23b548b785bb244232e2045cb55196a2e6a018c1ed120a0b8c94781ed0292218c3578e1d1e4e57640b688fd00620a9c198808d1b121f8c0538d4c80630b8c94781ed0292218c3578e1d1e4e576433c816d11d622a4018805d28ae23f411e8331011a526c45887e304ca029c16d808b07b20a44609408b820e022a198c149115200c40f6805d11d605b4171823d11fa218c94786af1c3a0cc479386791f650cc62e7855309050b8e0a488eb03da218c8ec816d17ba176a153c14911d608f683381ec82db00c40f6814928ae08f4357816c847b23ac0f6814910c622c433280930062515c45491f70ce24f6c153889b11e6183c11e816103261bd404742a78292199404988eb0ce24f6c01882a705c60c3e311860e854f23ac338814d029207b4458866511fa22a45a18bb1165a111c15342e380620b8c0f688eb0ce205248fb88630cca1364257809327b6515c307823d02c2023c5b992f50fd64a4a171c1490cca024c47588f284ff0c74249423d9c3a01e4198851c82db3874a774149829205b4357928f0d5600c411e84cb0c120b8c0f688fd09b209fa171c03111524694458942f190e372c1b98231045605ac0f583db007e01048ab423d82da4a3c3578149115207b402e823d106e2a2a11ec1ed11fa08f40b6827f8cf23e0211ec031029211940b686ab251e19e447588a903da017447e91a51162372c731823d115e0c3c13f886905c50c3e7128a8a85c74694731867904fe173c187942f21ca))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x247c7aa84970bf937de3d891ce8a334a3c28c4da78f623202683c87d092531fe9fd8b6697d3025c23f4aa9915a22ac5b88b6f164245d45be4aa18b06182a522c0f317bd27be45d93aa8f071e0c3ba49b98c16183c2c1887293431ab403745db88624acc8d9404596a21fb45a9403f9bee2d8a010c69700331fec46540178ace17e200ac019002a005c010803e806b0124a4b40219c02513c0108f8b077e1e3c2ed92fb002e006400a80451372268401a8d070496114c8e0838721a6228c452834b1932290c47187770d9606dc42f92f1179a24f430f891f12be13a424b810313de188c3148a4517d217e480383251df9290e645885d0b321de24efc8a306860d144918aa1128e217c3ba49cb914a22843c78d3311be12024e4c8410155265640e8f3c913b085c77788a6804300842ed92fa86730b9c19c402d8d1219842b288ca8043006400b801513be005c00c801511c600b44248020805b2374016889d08fd021e1da8fbc805b3804a2789c918fe238c42f8c6911ca00b400c8017002a26e44d08035010e461c1d4899513960d1c95c911112992656700944f0032005c00a89b9134200d44e48c7f010e461c1d48fbd1f36290c4ca8673139231fc700944f230e0ea47fa88e310be23943658c69148626540168be911ba005c00c8015008a26e44d080351a0e22d47b48e310c3e2aa44f786210db229148e58db905ae409a043c9c918fe006400b80151372268401a8d07010e0e641cd83c51f7a3e6a521ca0b0032005c00a89df88a600fa4e4c019002e005401f802d17d227cc48589de805b00b400c8017002a326401fc89d148500b671b8da7107e380446e8019002e005401f80870d9e272444e802d230e11fc6658849132a277c40b87e10fc615349a382b9014e0b6c1494da78e0e38046d34e37a5e222cc64d91869c63005c00c8015008a00fc68386290c3e1b2c9928e251a720082712c5d90f6e14c2704c15127cd380645592f08a5717642954df58c5e40726f8c073055e49c244ec8b325e1081e31c805107aa301c04a8093237222746198207053104763198f70821718b402883cf021e042c08e80449bdf2db43478bb49b9745f45a28347165d36f606a85fa9b6310246dc4da1914a0eec1b04d6981e6462a698c58106ee50ec30486c2954f14e442a87ce93c3464c0d087670b0212a4698807891ef2a9c0188ac28f93178c6dc88cb0bf20b5c0c3856f197224ac0358955135627943e48d6901b60d6447b89e1114d35a600480b321a213123e4c5e30bf215bc25f84b1101a23dc06d80b30162229c3e492d291ef17e42b78f3511ee24726acc00901624b4c8258d538b2a14fa6a6c1dd02fa124a6a5d531232934ee318903a87af103c1eb4d2f96e22dec33f8b6e99ef4f645974ce186421242658cc991641323e5be8031191d32b620283ff038a44ba64bc44507fe320a647d31b16b9320e7a3929f296131de7458b2e984f39cc5da4c2397022e243fa8b829827454c2fe8c0f96b212fc5cf4bf788a62c8a5f3cad31a562dc25f0d29f1d3d2f768478cb1080107ae0cc81bb03d52f6e58c8b311c8a2ed25e7d2ad08012f265868b2508a6333a5ddd4b500f12a2e40091e8950b452c5984a79904e4cb2525c4e909d62f3a0edc68103b50b3660f8885243a0b3413494929493330c5c48b950cf62daa503c6e925b927c6453906f06ce0d1448e841f19712786861873f101923de83783431fd220320e5c1cb0dfd1c0e03c8c551bad1bfe37f80310e0523c6018802c91df4c6c47785fa823b007c1138a171942005c08e84f518ed23be661867b17110476020811d1187089c12b82948f5b475c10b8ac10e6636846768abf06ae10a4453893b1dde3e32372c0b3030e2f9a30cc7ad0c6a495a2c5c8ef11e2073a27fc1ab03520e0a158c58b0f9d0a8e5b6916b174100c6018890300621b9446184ff056200c447f8bb10c322d0c4588b2d088e0d1c1514665874e2b7a30cc2b11186199447b42b1918600c437282b109ff025c43684ff0aa621b401886e5182e3da433b95d90c310ac645882b093bf00648c442b1806223fc48288c313be27841588bac93c300c447f89df0c9622bc3e18b7b164227841a38b3693c30ea459b8411088e404c6de8cf71fea0fb41f781fb016e2fb24efc665225a176a151c0310dca0a8a4edc7fb0ffa24ea461c8af1185265600c8015002e27c2461c8c316e9234e40290fa9187234c018890511862dda479c7871aa523ae0518d9e91a700c447f8e0891871fbc01886e51ad24b4473842b196824ffc01886e516820ac45954031915200c2449cec501b500c6457803090d720ac44f43ad848644f4248405d991e1d82018c031075a01749304573a86e17e227fc5531eda1fa473f801b0571052680990f92335017601883ad00ba34ea098c84d0ae5017602e813110da23ac2a98fcc826322c41d68b3700ba23ac5908149026237c49cc8b090757083c991414996e623ac02e83ad16e205249788b21006223f45bb8131166e0d1c0d28b5d14c62a8c50e83a9088e36f48b4886b09fe224c5a583ab11d23f32449c7931a5e12fc2758771252e393c6d8486ba3ee15545fb8677104a309c86443ad80ba0524475803110d60eb4436855317b619dc7008163112521ae475805d125a215e4768e1a840f081c13247f382ae0fca02ec05d16f1) (ReplayFast.packedGroup 6 0x3a9411b822f1e51478e0e984908f471e8c6cf51d997f2228c69951cf91562cda3b7c8a30ede0e128c3c217230e41ba8e6cabf1d59471e2ce82f9128502062f1865d0cb635640aa80810a7d471611986baa37f1e6473051bd8d3236f28d8c0c9018d00868cb80211972418c88a88e28257061409551a3a2164f3449c519b9006107410f907f17c546664289522a327077c63a518b8daa00cc38947c98f92454a8c4c34501a20d8a8c3c8a1114a260a25bcf5d0ea61d4410b84b6a30b2c9c3c98b2aa2fb427c75251738c46495a8b6c84108e505660208159018d425e319860f1ee20392281c5030bf13c8680293a8928b3c844a242cd80d20b32807c8c7201d23be2f788ee9f032374a4a4ed58e623e02372c0270dc9356e1a9909697c300c46ad47838e621e0a553c37b17c11dfe3c98ed482e71ce455341318efe4f7a075c77f026101b6018806c811b03ac046415f82be02320acc159011905960b2808c81c3038404640e581ca0232071c0e3011905ae0b5808c8187030c04640ad815a023200ec01d02e505be00e816e82eb00740ba4119803a046200dc01b02e545ae00d816ea2d3006c08c516795fa4b9c5ac515983a21cba896c67b272140962f19024a10f4564896881d102a421a8acc81d16f5327e07786b9193d455e5a58d6f15a545364708e752829063e0cc818f1dc5452e06491528e5b1cb45da5141a1922c0289ec0af243d1e2e3c58aeea26b2e540ef8ae09e531ae4794513196424fac59b512d915222b440a88ab214f51449538b7ca01f4384a8e4def9bde2e5a091c81d0062048c40a89149f3f0ea4595416182c20232713ca1701ce0dca70fc22929a5048e40e8815006201bc48840e98aaa134c28c406f81d2208440f88731a7601ba074c821281e19c436588ad01d200c440a94a91ff503a6410909f02c6048c70f806f251e389c8078d3b1e5203a48b68ee29c3f387c01890a70dc23e7c5be5129841e440a7cfce1f214e427c0b18821281e19d43658f9ea14f00c440e8815121d3e7e3ee8d1d080d389e70f909f02c620849478675214e1f7420384052682073462e86170dfd387e84f81630062207440a8821198a01bc4884123a13e058c4108e270fba19dc410909f02c6207c8d28e9d1c3e048c00a4e279f3e570a091c0310246207c84f91a52b5e389c0cf8373071e2fa2503c629140d176e0cf86bd0d5a03ac16e85da8be3228446585f10ea1449e78091bca23b20c426d86bf0b0d445e4598b76a1ff03bc357860ea1f710247c34e3381e238ca87ccffd1a8245743f0439f867e1cc41cf87851dd143c64548bae9837268c4d5897d128624740358c1b0da217ac79950b9a51e182c307931f09aa21ca7adc0f121690f3648683cc9b373d6c5cb4ca183ba1c5a1e6c9ef00de00c4650839b07a20f3484c8faf067e42f469d9195019212bc85c8d9a844b089414c4ca1806227bc48a8ca100de34ec8ca86a327664c7c06190f1296a4db48b384cf011943c6037919513de00c425793c121322f546cdd3c126ca2e7c6cd8bac994327bc41a806f217a46540178d3b0d464ecc98f8169018643c48d783d106de08048d2959909aa133c3718055011a328400a50f180de42f44f78d3b0062102406488ad1f5e52fc84c50c988a62c6278ecf1d0cee4fe498350bd93de00c448a4f1d803a025478e50ad80ea11ecad249ef80de42b44f750bb833a0ba41b7843aa15b42b49d988bb189542b64558b75115642b44838b76a15b22ec35680310c1612bc98f8163215a22b499a87ed19bd42b626d8c55255d0c5618a8262a0f72c647b38c9a84bf097c5715079900e42f2833c86d10de005280dcb1320362c3a81dc15b1c3e10040e4861ea05f14e4954502ba22e2db2813c44d1671031e063808c82272d1c1a08b188083044c020501d91662c2280dcb0514ea2c1a4d9c595054226144d980850db20f82809c7a928c5402657b87f515e9400e39e88a703fa1dda1e9c81d1f6a0f4c7d94fe5a5b637c42d491549f3303b47cc4fdb839a1bfa7ecc337113d3f3607683c706e53ece69888da9a4b00c469240e781ce0232378c8331cb91bbe37786f09f4b16bc37f46f18de200527cdc9430257262491440df825604b405780de9f17219443380149f0736a41b190a906ce0d1420f90ae93e30ec410e87850e6235143aa8da906c615bc25c88a513e13e063bf884b2b4e220a5f4c09517d112de48f84b712413db63f185a90fcd3d8e23491409eb334ac571435583fa1dfc39886830d0e0b3449d90af12ee1d54a49835706a90b363bf93df10060b321aac1fd29260cfc1aa937304a53d2689384009e8f10141ff81c508fd3d0e238846f00293cf6357806e9e5318c475b860f1ee23bc6074808c9dc70adc2024bfda6a6205489887230fc21f8c00a933720122ff4496819f21753b6642f845f11c53b3e39d8ee29d8b13641c94eb9899614a275bd26525d106f60de872e9d4b1d8c3b0823709b601e274ac0f30d72183a747c2eb04753a2e3678e5e9cff2d3c3678b5a812345ec514408f90862eaa046c08d0122023c00a44bd80ea003c25e4e738d0a2db2737cb690d0a2e1a733cb0115ca092c6e34e63979a442c4904e57966e0d1c5904e5181e601e2722c62f1eed389631e80511c4938fe0788e378c6640b2085c4f3021538c610b800721520d7c0c38eb89c03)) (q (ReplayFast.packedGroup 6 0x584662486790ce1f8c1549336a017174c26b8532a013145c0a140a7a732207494e876122aa135c2668097014e3e42802c60f0c1603bc5ef92aa9f6703c45a84f9b8ece134c0464f918fc61f9c2d485569d0b3a1443a4f5b87fe11ac23480149e073a7400a478b99362c7a26ec78b09b93ae607180c69c9b178c7604e2f88ae074c97f4e2d973221045cd4ce199c222a48db4d6990822d4a670c5a121e132765958d51165131762088c5b0caa0fca619c4b90ea92ffe07380c68b4f2ffc74e86710cea169c00a4bff82d22ffa1c5c0970715308e22a8f0297fb47a44a1911520992d461ba823718ba0dca547c0dd000e4d42527c6bd086e1af411b83770d7a08dc3608c550c121d9a501ca030d7a1ab446a82371f661d9a501d2351ad23152496c80317c501c603b883100e112d658084b5162e24b45858c7716322d448ba8c231ecd24b625a8b1720162c54572803116322d44900803116322d4441f9141160212046d98c990d9637c449644b595ca402c58a878f1602092c5649469151e28245278a61160612d45858031163245045a88a0314860c7c9008ff523fe0e1c41f8c9902021b2c7318bfd161d12d658484b50d9630cc64c8b18896b2c54716810101fe03f43c7824b151e28245278c9d1fea0e0445183490eee34cc273859b0c3e12d45838621161a22bc6268b18896b47fc3429153096a04846704e2d84960e1c64ec8af219131de4578b0898671b2c37592ed1619308e4858b0c96a323748a088e2940723745014aaf8c9e1f3a501d07b1601230e345893a916f194c7384899909a4dc23aec751119612bc33c860a825722ac59040f5918e03d49428e2c81eb231c02c9261184d01ee1e78f5a80b322dc03d8b5126ca393446380590efa23c43db870f184640248f48a3324dd016603d8b511c9a03d491785d926ca1fac46380592012489494c812b0e1e49bc22b803311c6124441f8a028257016494c88c7244a01ec5a88e4d01ea48bc2ec93650fd610948cb88cf244e19e434581850c5e308c249831d113e20fc47087730d96139c33694a70a51016607a922f00b20f0444c8f9081eb0c7c9208d3d241e546c9184059863e4d9464e924100b21e045cc8aaf1a921ff45058d0f1aee115c07a8cb9246241ac4be859528ee1dea07ac07b16a239349208c9d00b21e045cc87fd14de2abc18f8d0f2af648bc2ec86cb118e10948cb88cf244e19e4345862f0e5e308c62380f5291d0166133831f26ca49047268879200a1c3c3ae8457025648c47c8806500b210940ec8f9a8ebb0c7c64e92411c9a21e46168ff523c22484918898b079700cc92d412b8796099c095922326ca1c3c18f807b16a24904726942b08ae1d6c918951b245d04ae9b2870f200a0c7c64e92411c9a21e42108cb32746021c22b92311286019409543cb918e0f2c1e78c772856488c665875c913301ec5a88e4d118e0e6c1d483b518ee488c3adc0511186176431e8e2f0a66129c0718109028d1a562798eb881eb01ec5a88e4d0bb22e6402885330996135407a875b07961a5407780e500f2095c19a8c328eb7488c5578a6f193a231c9a68c768d2b393403d8b511c5e01442ec88dd1c52079c50580792856480c3ad85ad10ed03d607883cf1ac24b7a03dd34b24c2231c61380f50a024a147168d2326ca3274802869500f6115c01988e3010e282c4728f3124461b6436a8c23245e22647c888b3235e43b4913848d097e23242fc4899a4c2231c61392851c5a1a5422b88e31e62202c50583c11fea226234ac8c7250a38b49308c27063e14046919365243e40149a592412462016421288cf0d161a544a692899166396a930c8af269548b63bb83030ee503d607a934aa13b115ca6740f5918e393407a88b3213a231c9428e2d0a02348c63b83a9114a4d94920942b243e332c88890d91fea4784539509d984e00c4611867f24c103d646380f5116631da559c3c72139226628088c7250a38b469193650782487c8028c9d2482393443c8ab3173224848d193cd1316115c0e988e51132124207ac8a50a02231c9428e2d1a464d9464e83a9119e109480280f5184600c46138ccb0e1e44449168b9881eb231c9428e2d0a02348c46788a526ca32742f1922701ea3e4494488af184d03d621092230812231c9428e2d0a02348c1d4909d01e20f3c1bb9009041e03d424052898bd617a41d488a51996434c387910515662f42942c8ab269500be0179194a4ff1ff46878a0b20d62a32937d365200a32749209231245a4ca45cc4e118d163842930c905245d496e1968490941f178c25f8a0ea48320243fd8b98a47f1a143e4523d8c4a473a919c3491fd148be9178b8ca46348c45cc880b14e548c63fe87f5290d48be3fa8b8ea45b1fd44058ab32345489e5b287f516c52d465a987f516a14896913922515f9489e8049225877e0e9471688ad18ed488ea418b0e9f232b6c3fa8ad8818b03140e1916a818b03140e1816e99b32d145ea8b0301e23e4446549378e221c4c2b58cd880b7212c43d893700b544e605a8ff68e1f322c42e91388ad301a42b88569096e3c2c3875221897e1e644508755196a087410f82171de624bc65c85710ad6180428980d700950e8e1d1833f2221487e42e8c3aa41b0cfc1d18e078852381c46751f788a6021a8f4c6d924190d5e39888a718ce0d5c46651e78ec6) (ReplayFast.packedGroup 6 0x441c701886c8a1f0f7c1a988c7014200f443c90df0fd61ffc20b88cf0cf205242f78571220e380c04f8341146a2e1c9868b9d28260a1c6d388f10ec61d8471e820f09b63de41b2904d031224ac49f8f8d12aa26143838a8f023e185c3234149813e02843f98a35007a21e45b4814912fa25848c88bb30a1e105c46790df06822ae438083650be603441ce88a7022e0fba3f9c50f007a21e486f87ff220e105c70188cf08be1fcc5b68ab910db1c040bf93ad098e07d489d89808e0300a486f87ff082e233c2b891071c06027c1a0892b127e22044b38973130a229c11184c7017e1c023f9c45f0052437c3ff8417119e15c48838e03013e0d048c88149127e25844be8973098e0e741b083b90446001c380c1f529f10e768c88417119e437c1a085f301a2229c0ab81b10739117e20b803d119e437c2b891071c06027c1a08da506ca0eec0138189125624fc49d896712aa261454785f301a2229c1ce811715061c0208bc45f08c2045c3f9439dab064e3c1ce81168a1f105c050803d10f2233c86f8571220e380c04f83410c9636e43458e6f16da286452f892b127e24ec4aa8985157204346d2836507762a3a086c417119e1a2c86f8571013e0d04462886c807b027c20b83410062240c86f88cf0ae204341da8c35184a0d847d682d5125624fc4b38973130a00f42878e03098e02c444e81571b72195452f88a714b61cec7ba489d80fe112c437d0212b05143e5c28db916cd00f61a0850f120604341da8c35082e233c7d6809f21be15c461282d500d6279449d87070bde3e3401e8a770e822274406403d882e233c08683b51f5a027c1a08c3521be15c461282d5127e2614701803d098f105c1a083ef275a0bf4810403da1be143c08683b5184a0b5420b88cf1f5a0d0461a8571013e24ac4aa893f130a0d842f78e03151e1ffc3838f8d12e601ac4d58655114e296c0fc873b1d76131c01b803c821b043420b80a1119e00c4287834106c203241d8caab16f10436050810d088e2cb420b8903119e00c45c3868b21be15c404f8a351756441c49f8985125625548fa8db906820ec41d98a8f11660d94535886d9102229a086c903118e028401890df17561ffc5ce835307be4c343f5850f2b064e3c14d814d0fc61f9c436886f22aa005460183b327ca043456f4aab8cf242847374a4796ce1ffc5b14741813e105c86f88cf0d161d044ed48f7a1be17bc3fe841719da233c33c85710e0e027c1a08c35184a0d847d6931d1f1a03244ed84af1dca183c4b886330e82001401b8a47007a088a3a0c571013e105c1a08741118a229a3a0c7410ffa23da535c50f0e0e02845bc8417119e437c2b8809f06820ed465d8c351f5a0b547c6893b14c62312533c73116e5240e482850e91ef3b943e58902918b195477781f52759143e20b88cf11ee437c2b8809f0682231461e868b14d628945338c2505aa24ec28791791d82317414f8eee8a1f105c4628c3d144a233c86f85710d16027c5338c2505aa24ec4a9893f130a0d041b08a6b118e00c452488f71c9617bc0508e9b0fd6380c73b8a8f20ba300c25784db09a613647c88b4f05360fcc32a88a711023dd402484a30a1d299e20b88cf006202841da8e9a918b00c420b88cf01423a6c1da803111ee2dfc7098a21082e233c86f8571013e309416a8cb912c224ec4a9893f12e60d041b08a6701423a6c4638a491c9617bc33c89191cfa21e411191790f1e3b0405a931d01ba13644628b4c91ef00c4050809f082e0d0447b8b8714422dfca508e1321be233c83b8ced0ae21a3c490893f1276262c4c28953076a0d848418a8e92073aec1f948f78062028404f841721be233c83b8c3d0ae23a6c3458a6b144a24ec44ec41706820ed465d91771139220616a92f914b5028605088a91ff50e7603f815681432f54050874301ea1fac6c340a1814221e4659844d271e05fc5ea857106823eac04f839d186a24fc4f18a0b101918e6659844d271e05fc5ea8571068201f445387070caa1a6a1ceccb317aa1fac05088f707660e7433c8341082e220448688ad163e2c9c59286391f2e2c8c71e860e91ef0e7446385ef121a22b467b40a1996611349c7817f17aa15c4ac183411f56027c20b80a1004e02c449f893b197225cc4c2895312c23f3c5eb88f71b4a0ecc06e91dd0be6055c03f8117114d23de0fa8ab90445123e3ff8b7681430d841b283b1005207d47e7893f17ae489204fcf3f1576027c56188f712063e5c555409f8142027c20b844d091d3cfe050809f082e0ed42494e3d81920d94107863e94b71d1c7e848d189b218bc308403d876e105c1a0836101923f4c82e8e3d1982099c1a98f7514be29bc4688a6b007a143c52d84d90c5e32f2468c7070c4a30f40188a668a1f1e94287449b89363cfa462cec111a2248c24d88c491a324ec4ed903d11a14afe88485fea5733cd42fc93e3215d4ace0b58404a55321546994d09895e342294dc78f15fd4a167fd8aff07722eca93fc3a9166149be0078d0906ed49862dd86cd0e214136826863ea4b73c4c37f866ca48303cc62a512d8da244b2918c4ef0b26166432d522f8e6e463a913c5bb0eff21143bf522592e6088a911c92b1276259c49184992211480e35194c48307060c0c3812ca35f007c7c850f18d5a236a864c7fb24fd41ee174819d00f14136114823300f2))) (q (q (ReplayFast.packedGroup 6 0x3fec3ef893902d227366c184069273146441f812b11523fec5ec91ce9173287c4d085191f1622ac036812b11523fec9478f130a9a1f7c4e6807914364d043658e5f239d14664d08a1f115601b438288b9251e296c92d866d0fc2146449c8a9094b7268450f88b9266e22ac0368ffd117637ca45cc81b14da1f8c7d082db1172227a382c8ab00da3efc3918705266e058c33a85a7033a27324d0c9a1115622a45ba8b7316f6443452d86cb1ebd296e45588a916ea343c7fd4a5387ca169a51fc0f521c1287e4d088a911560b1a4d0c8ab00da241c4f786ad11764eac7fe8be10cea20944dc40bf886a268405f451f8a3e01e2445c7e711161fa24e6c6130c1e18d47fe4939803e4572494c8bb0c1d08a682682330452072c33580791de2031a481c08d276623de45488ad1e8e4f141ff412b915a04aa478c6a300d923a680788ca91a3378c7738af4918b4994728926691874994850489da5ae01e2437c0e318a205123e6c22500720d1c5ec8e5f08ba3b0c86c91110b3a3ac404280bb016e26144538dd307ea0b243e6486d81c60dca3d0caef0f422dda0bec3ed07ea05f47ca46e98dd21bb400a47418cf248d201dc8291c4500e63a08a7b14c600ec01c8f8514a6404422988af15051fce3118fd68f972fcc15b8d888e8322ac531473f9ef608cc35e470186925242378c161018d1a6e23883ff0802056c30d8bdf11d21f8231cc77d0ec22ee230dc2b7055e05940ad854b00f1143e04980951eb63d1a263cbd91641128e6b988ca88bf1a5c7564025844a00947fc804e806f0894012803712710896551822520e10e76527861309b6003c1bb4225844a0e7461644178f62495a1eac15f00f108961128ac3115e2a8a112cfb104490ede31992df01de3ada1d8c2e113710e767d883a915250d960788d8d04624b7a165c4cb0c1508962298a92814f4e6411286f1103a1d8494e80a70aea506435e95a4844b2af4a0541b1976a4fc47b7417fa002091c63d859b09dd052651f8712822f048c7b08c08821b04343458689127d043646788cb084a202449f40e980f2499463640bf82c6169a05ac7610ec6136c11482331e5201e2050c7b907aa43fc02880e5044a01e204fcfe30c1d00f641b882b2a1900160508353007a03a45d980050c4a1c1c20b8341250a0d8405a8aff04223beca508a830052052404f90df119e15c40c4892b22f2273c3a081170d361cfc9f44005807a02840748bb306a6099c08680bf2a12001205fc10d04ce00f407480b50052027c20b8341172e30f486f88cf05aa15c4495888112ce229c0d880bf000e07d469f410d807a03a40508bb3082e0d4c46795091f5903a6165817f082e233c1a993dd1d4e01f4074810c859705fc20b88cf04ce0b2c1da8fac8597437c20b88cf0ae202d4014809f06822204453844d0363105c46780b52b064e3c0fa8655017d05fe05090df082e233c2b880b505aa00a40a4809f068229ec2269583271e07d40bf893f125632e44f189cf0362229c32a8ef3017e099c31c41b185aa1d1c3e5880c822f02d401490df082e233c2b882d5013e32e401e834106a61d0445386251de61fca05fc0b521be0b5420b88cf0ae2027c014893f130a24ec4b8892b12ce0d041118ced270e02fc0ab807f036221ba086cfad000b0d0404f80b50052105c46790df0ae2220445382d5127e261438383610be63e340868655000a297c47b938681d302d486f82d5082e233c2b880290292027c1a094a1089a0ee49c783611f5a45e416585f301d1043605a90df05aa105c46785710052027c08688c281d319547c640b58682105c1b280271b4a052404f90df119e15c40c481170e8602d4074892b22f2259c4aa839d0776229c3e583ed07e606c405883b102ad0e7601e80a11766027c0a48417119e437c2b8834106ca009c08b8743031203a450f91788597437c1a088a7089a1f2cac140e999760d047d5803d014211345d940b5822e0d0420b8365119e062433c90df0ae21fac0648da50142027c1ef85f3016a0e7416187fd05963eac1f981b1029a19540ab896512c2254c4e680dd0d36047c1dd83b70e0e2e945b48b8715f603a44788f790c7e320433882290c8e186c063439d816a17cc0c48571004e24ac4aa9044822f0d0420b8365119e06240138da5022e17cc05a9045082e233c86f8571007a027c1a0894f12aa2584495907705963eac5d083f308c219540ab41178682105c1b288cf0312437c2b880271b4a028404f88a7022e0eec0658a7b173a430c6f041178682229c86f80f50f86105c1b288cf031215c40138149007a027c1ce8a6f174245e41658fab07e602c439e873b124a24a44b38955130a045c1d8cdb901b90e7620b88cf0312437c2b88027013e0d0483b906f125624fc4b38955130a2a3c9c3868507390526050809f082e0d0486f88cf1c06441c2b881490bde117c325868b094636941b28027019224ac49f8955130a2a3c1dd83b11d35128e22f8417014200f443c8e03220e233c86f8571013e1a2c014893f130a131c0a9865512e624ac4aa81490bde1ffc1a0835307be229c52d82671572504c3128a83250a2e843d08f7506c2128c24d80c9151e23446ca8b5a88bf05242f78417007a233c86f8571220e027c1a9850f08be00a43808267077218947d687f38e0e3e32380c50f08be437c3ff8417119e) (ReplayFast.packedGroup 6 0xe411290ae8f5b089401c87ac806b00e41128034928f0894a494465807211924a2c039044a3d422b9c225007215ca37ac0390de9250e11289da8e4b089439248fb8072089447d493f80723af249ec2251e4124ee01c8eb492730894775492b844a00e49a6492980720894715464980721922021c2250072010a493c22513a1027611280390139249601c82251ead248e1129208924300e411295b8923f00e4863491d844a00e44a6491b807208948314915844a00e4abd4909844a00e46734907844a00e499549038072089475d48f7844a00e47de48f18072430a460c039044a445245fc2251e7522f611292729177089494b48b9844a266a456c22500724a1a455c2250072463244bc039044a3aa2448c0391ddd219e01c917e907b00e41128ab48fbf00e41128ab08fb3089401c90aa8f7300e452e47b5844a00e484247b3844a2902382c22520d51bc601c8f548c7f00e47794635844a3bf2318c0391eb9186611280391289180e11280391dd917b601c82251e6d169e11280391e71147e11280391d7d14661128f8c89fb00e474b44c780720894758400d807200321e8c03912490f3601c891e879300e41128ecc863300e449142dd80722472143c039044a2f3211cc039044a251a114c2250072250a103c039044a249a091c039044a24f2042c039044a021208dc2251255045e112893e80d7089403540bf844a24ea05ac225124102861128cb880df00e448d406d844a2f42017c8ab00da22a445680bf11e234ec8ca863100de4c7c9d98169005e26e417682eb05c20ffc0508f7101864ccc10640a1a32a3fec1e683152ad6508c3658e5a805f22ac03680bf232a23c4037931f0c6234ec01780b5121a028205ac1911ee23adc39080c2814322ac05f890911520b1a037c0bf121222a47fd890d00de045c08d9099014202d46c391ce814301bc05f890d115623c4a7b806d0c62465448488a90b0620f417680a110ea1f6418c95892acd028605f890d121201bc455806d232a160c41e82e705da22a408b811b1a7618c44788ffb115a43e46a080a107ca311c2d386cb2951046e455806d0c62465474a83d10236160c64991a082370f44455806d0c623a5448688f129ee34ec48488a9050e2f84046854d044e4db48d38e851b11045e05f890d115623c4a7b806d0c62465469d88a9022e3a5408d828717c202342a6807904563a14793411b8b0601e417682eb28d5045e03780bf121a22ac47894f700da465469d890911523fec84c8651239e480c00a82b5268202d42c1807905da045cac490570632390205ac8ab11e253dc0369203002a0ad44868d3b121222a41438be1276246743f1854d17ba41ec74280c280df02fc48688ab11e253dc03691951a7622a47fd88ad00de352c26d80b50c7e479c532907b0fc621d48ce8c2f239d02fe455806d115222b408d86190c6a048c10380bf045208e416382dd0cf2182c30784cb01e6023403c8e1d055a08ac433936685bb22ac08d80bf115204ac03686190c6a048c1038229058e08e45bd8b7315de3b2c62d883f0e0a473a11cc8ab00da046c31a8123040e02fc11488a90f720f4448a82391e7a4a3c44b8e1d133a52d41188d8905be0dd44488beb0c12408a11cc8ab00da046c31a80bf1152048c1038229122a3fec456860b0c1e132c079808d00f238742f68f27239e20fc26342298d5a56945228c4a817f22ac036811b0c6a081c09188a91ff622b41148907017d08a64558b0916f6089401c812b11523fec4558a1d269902fe77c88ab00da02fc28f42078d5631b2091c11b040e22ac0368619024603d431a90b911523fec45682290cf240a41e88d97296908a6455806d0c6a42e403b860b0c1e4c7c26593b301864694155822b11ed081e455806d0236186409180f5217a1ecc31a90b913de22a44568229040e189466c823905b619e41e4860a85b703d446542398f6622ac0368635115222b404b85cf17d2098c78a908f047214a4265816b05564194ab542398b9e13c42d6816b113e0bacab54229915601b408d8619024603d431a88cb119a19e4204953314a6183a091c9ef1e99046e455806d05b6048c4f7823902361fac17682e105d62dec114837106ee2304a6484d3120508a64558b090452437c8e7422987fe11144548ffb1156518208dc23902460b6c45588a91ff618fc11b82dd05d2046c3b0939707fe1114a30411b845208e416d863f0466015c1168237024622ac03688ad09a6180c30484fd018e22f428c8e7b1e3a046a28cc8ab115a42c460344fd915601b416d84d3047218fc119822d046e22a40b5923c845308e416d863f045a048c455806d04524c7c26980c3125108e609182db115601b4947823904524c7c26d8873125108e609188ab00da4a3c11c931f117626e21e4cdab24b508e6455806d251e22ec3054229917e1d82091c2db115601b4091863f09fa4a3c14383c924b6153403c822901e608bc378816103963312114c8ab00da0b6c09184fd251e0f2492d854d050e18fc1148079115208e491e939502c63f6c4f344fd85b6048c31f88a9046608dc16e822d05d22fac959923c85b722ac03688a9115a287c4d0851910ca13f445c881b0fbe496c96d87e7293e473c94e820b05be0b6c3da80570c4a44841bb91ad14e202323dac7b5117a0a423efca1f134214647c5883f1152)) (q (ReplayFast.packedGroup 6 0x542a3925307a93eb6017878f170d3e6640480b49f131ad403b82252872182a62bcc5718693e160178b871e3a0ea45914ec78e621c3c520407b8c6e01ec44d4971920a2e2a3facb8b0eff22bc5b7474f820208a23a6c451050d16d690e834907010bce55f8aaa834f0f7c0d390271716111c7c241a7881600bc5c383b5091a0d041b081810e9a3b1c2458cd5197628841f68d2d03ea069c05882f317da055c4b2896712e2046c09182230b6a1dfa3a6c40b06820f7c0178b87076a1d345c590271aee39d4634848d091600cc52282f9129e048c4eb86db06c2186469681dd03be3e223a6cb85000a23f45c44747910e221416a856b016915064c4832c894b288416a80a1136e1d3c3a687470fea17bc5c289470c7e17e42fe88a7198602cc16e84a509da24146c144a5894a31f42cb85409f2f07dc7f44f958e7a0c627c6c6971f1a00bc5c38697115e2e2c87e88cb11a62e043f5856f170a17e462188a515e222cc5918bf709013e366598b0a8e9312e43a48039114d22fe018802f170e288445f8f8591622c8a7c1cb8100622e827bcc5fd1c9e036a7bacdb3165a2c7c5808acb1f6e2c6a7b9ccb316d51f4e3658ea3251e1f4a600c7e70fc647c42d48c009edf182c30784d51de201e27aac39d0c0e1d9a233c08508cd07560ea8e009ea33d443138b209ea300bc7a88f55115e191a7afc767041e3f741b34f5d8e6231ec9168cb89eaf22bc5904f558c462c827a8c621164112ce259875093b7130425c89db0262380a738c60f0c1603bc26d8e3494a739c40b9853b14a53d367268b689e7f3cfc3448685143202d279fca2116be1a5c05a4f3d88a213fc2464f3b90fa22640d5c48b0356124a6c7cd8f0eea02fc0f9913a9e73114c634831f1e52120479bc239069625740814f2984964042790c4252a6d3c764598b6e9e3707842494f13900e48e44664f1187863c6a386c5bd0e1a0f5c2464e3987520cfc1b08cd513ee38e405f80af1f813bf61d484532302326277cc33f20bd3bce3d484d90c5e176477785330466014a777c62f24ca3dda776c0ed18313bae9568fc3238a4e62122ca99048a1f32773c78123c2335c60f4ecd868a0552349c2331ef5006634980189d7f108465988cd1d761a2c5494ebd963e510491d4ebba3d241541144eb588a62c7a758c32920f10c5e0578382862b406c588426184c2098c18a83171d313ab601580270bfd3aa60058ea18a7e442274dc95304713a5e4ad86cd0da20a1c081905e9cfb21747204e7b816205ec0aa4e77a2ea2c72737c71303be298a731d21722b939460cb81ee9c8347a49b182869c7b2dac5248db69c630784091896c9203240411444a989521d8243dc87b0e3138ae4bf8286818b064c0624e0381a203645414e0184522a4a6d1cda310f632d26eccbb316b62b8c57f8b3104964b9a27bc4f71bb1378e3608c7098c71afc35e86ad255a318c38f4de18d7e1af435682ad235d0ee61dc911880f701441e78f9900f5365e08b898e997b10841b3907f01921d542578cbc94a7210473884731e22221452982029b2b1b3c6b98ea09b07360c5c5802f170e0efc22b88e5036e361c12583869b0f35cc5b74d838e0e2e2c5b78d83063e24726c1cb8b193235ce4598b229a972914248475b8f6e1d6a6a0c8992111213e42782869a7f0abc6564d3b809624cc11c4cf7884a02d2673d1990e01338616e8a9299b3025c04986fe998b211c5254cb9847225dc1294c81948a028237ad1e10de9317608b89e310211cfe3d8873e988f0f3c89f4c35811a183a617c8d52a1e2f7a39fc8d50e7d30b607892ee9577136c55d4c25810a263c1964c1b8f222d2a604cc510285301e3d581069807175c2c342c181e60b0403c4bfda53a1d9a5f5c229206d2f8685d876697a31ea47bd4bcd89220b3c45c4ac383ae24a22b1cb0b23662ce2001c78700060b2642491fd11c1000e68f8787158631040dc8207137e0a1c4248e7108e62334465818b0592158c32780b5000614f2561c849110a0bd46804abd909240c4442408f99c2023a01dc235078a00ec8d34abb90521da255cca3d10a628b255bd1a51d392ad62b68aaa95630b4c555c18b0a312aa65d9932f1741023e0478ba495472134a2f486d85d208ac1e3886c95271ff43fd80a09153198c32f88910d0202fa095c1dd03ae2adc050402f825622a40178aa895230c6411c4a8f87a2259a545cbf900dd24360eb8102825704ac4548ffb08a622a47fd8a8b109224347e74a8b91c63fea541c2dd014129ee25f8c210ea20b544a3470184520282112d265154201e201cc0390e010436112810c910308944404a77844a45e2538c039044a4ae2537c039044a488a536c039044a4882535c039044a47da2b4c039044a15a2531c039044a48fa52fc2252191016e112803900b5297601c8225223524de01c8225126d296e01c822517f9226601c82251131294e01c82251835292e1128039205d12de1128039096d29161128039238d2906112803923451f2601c82250f91008601c8225004126ce01c822513650b3611282cc943f00e470043d7844a0f5a1aac039044a0d5250dc225151527c601c822524d127be1128e3093bf089401c8f7293b700e411289f093a300e41128a4a9343089401c8f82933b00e41128e628dcb00e411286e49337089401c89de810f089401c8086929b) (ReplayFast.packedGroup 6 0xbe4143456d91de2e243fa844d11ca00bc5c3805916fe3184207840d081219e40d38b0b089a23745108ea30daa1b4c3858d7709220be45228287129e262405086350ae215b45af931715aa037c38a929317011c567e18fdf17062d34891871498c311348c08e7491df1fd4226805916fe3e14208918311c921be31b8fd682570d1c2238d0507da0fbc246848b058a02dc095479d8b1e1b7a372c8a1219d129605f894d12a63de20f8c11f00b22d7c5108cc3084610944658809017e254c0f885f919ea18020f8cb0b023e357402c8b7f1196129457883cf08462884212880900d6271c05f895301422e1446384af097e12e45a6814900a21edc0e886e503e2001c06d88ef0c5a21bc279852e8dcb232c404863f21a21b942fd44a588462884212880900d6271c05f8933005e2e1c7c2805916fe1e6c3ce821309491e763ce8149009a122413c4bd381e24f2a2b3c56709852e2e46d840926392ad646d8ab187fe0abc35e49d7868a0c624e9c3d5216525c63ba87790e7613ba36fc6df1293048c4eb48bf8c6e0b2a43ac5c11fa9118e23181fe906b0ea40808d0490671b0463147a39946238a3bfc81d1bc208bcad284db1f6901663bf80588dd70ed4032841f1e3e03641b388a506860d142fe85fb097e12c40c282dd092625bc195822280b301646c345699092228c1a18345233227443b94225876a466c2b44059971601641bd82248ad312fc53690950bfa17e40688569124d1b6e107823117c61aec677469383a60404093452b9a2a1d9a294c7b10ec10f2e22b891c80b32dbc02c8d72835f2f4c2fe4059970a411c0178b8700b217bc1d48b8512e2114c8cb81af084631a464c88dd0e0e28845b78d831f1a028405a89d313161b6c03f83ca835f1234466848b119e478479f886682af111c205833f1e3e3bd46df836100260fbc06881af02ae229c4b285e50631016602c87f485e7469426d876706de184a176c6211d6d09f6092878d1c2909a631983c71f6509064e8877680b301646c341ad86563c2c10e8d7b0f45063e2268e751aee123424581ad05f22972062c0750c6603bc30a900509bd02be667833f091a0d8479e8121015e078425b896a80b327cc5c29047005e2e1c0628b4d0f1a00bc5c38b5f07522e141209265031e114c7fa8a21010e2c2c471883f04d20bb446587eb08461024179805904fa499407980791d06175c046854b1796161a179c7eb170a0dec0178a210e860bcc07980791886157c5788d5714ed0bce1bb8373046a5402176c42316be49943838a211556157c03c80f304fb42845b74269805e2e1c22983a90e0e2884467827d23c223320c7c02f170e114c1d4870714422ce40c7834708223eac13e424184d210441208b3884d309a4161802f170e114c1d48707144209f67fa827d0a3109060178b8706f623740628b4d04822d7a134c02f170e0dec46e80c5169a2d7c0c788cf048310242108b0b04822e043cc80591a7e1c8a120c073106e08dc62192a4831f316c59c40c596be00bc5c38a21018a2c8c1d48241170a242c5c4890517162fdc0438ccb11c62c2c5c1883f031e19e49328c5b0e462ce20c7c6eb12162e242ec862f186a1cbc0e8848d08222ce40c78e8284831fd4112cbf7188103165af8707005e2e1c1348b850f0e0bcc5c08731044a031412086b711fe2e2c8f58b3911b64ab482c8b6e84832ac45c440c597022e14419862f170a2e0411282ed24ca23fc1658b8b11b647ac59c9235255a10d415b91a909aa2fcc60085a90c2a08349d7887524860904062930485db01dc039869317123eec7c395a508663ef2112cb81170a0894294882505da0b845c490690a5514a61128b81170a14a4419cb890d2741a44588b8a8a5349943f5862f10462f7c29482cb85963dba294c5290c2a12bc66f452990e606740798ee31f7908965c2862f106a11ec11282ed05c223fc5c58529204e3102294c3ff088a3102179c02f170e09a45c28b5f05e61fac294883310420bb41708b891706000c295cb8b117e41f459c45299dde2d7a179ceef09b200bc5c382f315e20efc3b3862f041e08dc5858df51fae2e240648c6085e71ec4349426996be18bc2ec826917021ea426c853305e63eb45788f7700a24994779882b1ef50bce3d484d91f8a2e0c2ec862f0a52139c546897084d32d7c4858b891f0a00bc5c3887906f618bc280870714421e043988ab105e62334467880b101219e428c8ff5030a3c8448282f717161c3c22b9027089a08e404289a7131e48a4295821d04d22c2c9028c3511be50f2295ccbd0eaa130c004800b1282126a179c707005e2d7c4858b89170e1e043988ab106f61404510840908221094211842116722c2c17988cb0fd62024050806b135614ac3aa84c30012002c4a4849a8a572acc56a802f170e242c5c48f850f021cc43178a21041e541c1bb8af100a603cc55a852b1162139c5c58777245a1c3c134899d08ae478a55ac4cb09aa3e42558c74314422e0c16d91d719da2afc558405997021c1c84d802f170e2e045108b8300b20b6c6768ab51cc13f3e10e8cbc986b0b2c61a46eb8dd62dba7e0c3c718ca03dc8994fbfa00a0392062cf5b018a101a651c8b317ed1bae6b986eb19462e2a7decb0b034e2ce27c8d5551f213ede22291229f633b0c88280ff00d9186e0dc830112390f5615a82af0c36)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4c2c08bd31b1a4c248d2927c82cb18dc92b41459fe22ed45c38baf15c62a0c51e83a9028a2e841468b19067e274c0b280c901de0ee41b190a906c231c457f820f0812107c87888db00b21af4585899717520a6c39988a70bd6224429b80bf0fee1f520b2cbb5170e2ebc5718dd11bc62ed45718dd10d7a0b0c3138c4b00b244dc2578679170e2ebc1468b19067e05145d08a830752242c5cb8a3d0bde059424a84cb1fca2d6c5d48799237e1ccc3fb88a71dd227bc9ae85eb11220f344c680bf1d2e0cb420f81dd1a9a3f840c64165976a2b8c6e88833226e12bc36086bf170e2ebc14681451216314426f80c702ca4944a38428d828a2e844858a83262e4c4c2188bd30d5a12bc6988e89041e30e20a2c90b028a066e2188a02828b2a0c1d4837b16320cfc0a280c91f962f320a2c02f104e4cb448586271ba244dc35f86c109a620cc62880c702ca066c0a281430bc20a342934b87805e2b8c5da8a8310f222cc5988b8916320cfc9fb8b8717422ecc48b4bcd819203bc62a88db0c1255b25d9c61d0d6e0324077836118aa344a5c4c02f1c7e245a5c3c02f16321d0c43c8ae3176a0cfc5c386b7122d2e1e3138a831ba2182c06480ef095e0d8487d93ba922300bc4884045808a2d525c2c03100b12b0e0ee8ac2915322a433e865e970743a42488c6923d238c2185c20906152a8671582a094a7306c57741e383c61dea2d7cde714a5168e2d785a30e5d162e2c590668b0b16145504b818fc22f2c2a58df300f12dfe3058e470b0a15dc3f047e58b0a15dc3f24443a0ce44ba0d0c1a108852dbe2d8801496bf37ac466842116192d36013802906cd2d0e8e78b4295073fec5d945378a7614dc5414b39805221e410f8217043a3aac2f188910bd217ac4c683cd07a2255459c8b47081648a41b081df03ba037259cc6cf164739f44704b0b88660abc4cb4af18d7a0b2a56acfbf0c1d28861078fb48b5346743f387e31e8e16a47ad49d3876a436a4cbc33505dd256649c880f229207744f1845708aa3dfc0424847908e517a4a5cf010e2602840c4841f06c121fe10e90cb07720d7c0c38a1a8feb1c446508abf014113f6195878726e6124c0d581dd09fa35023d1d51320f91d7e2e188f2873b184c1ce84db0ebe56920d3c0b523a101660d387f511ba01640f8c02f1225069e3fa81f11616069c91d8d86834f1fd40d388e512b22dba301c56f1271069e0178b87034e1e0402c8b7f0fea07c4585920f063e34f414383b50c06001c005906f230e252a301c05916fe1fd446e8ea3005e2e1c0d387810e6207c4585920f063e34f411c8977050e08a41da8a21044625648a488e301421dc43018abf04a632ac19f8ccf06fa158e05d84c684471e0439883b5252a3b9c10f834511be1d541e6849718f9069e02c87f511ba2e040d38ea304461e8a167c25303f6002c666422380b22dfc3fa8b81034e2374751802f170e07c4585920f063e34f411c895d045226244b783b511be21244598b23067e48ec6678bf919aa093c196822309220d8c0ef8ec8834f07c40d38b390fea23944708d0f1a72111441f8b83170a50f440b87e321660f5420092ad0aea38843d58070820b107c66d928b020907c602c8b7f03e22b540ef802f170e0f043fa8a21241e0b3c22a8563171231d42b6d165045221fc6c88f010141158e3fa82cf088a0d4c0d38b390ac631942b688e1107e343c4248b83170a50f44e9495999461fd22b6c2cf0fea2fdc46e80590ad90b3e02c8b7f0fea483c0f88ad5034e23944718c6912b20b3c5c4495980b22dfc0ef802f170e0f043fa8a212306108c24882f910ff24549098dfe859f01645bf81df005e2e1c1e08353118e124424682f9148a0b3c4c48997138210ac033818703161c6443f8d370b8d07c60d38b3906a61fd40178b8700b22dfc08f8f1d16462fdc0f888c7086225645e98af1241e3ce24acc02f170e0ea40d387f500b22dfc5108b5f241e32644718c690e2a23bc2fd86910e161a345e68efc91df0c0c4a7831701b6061c8a3431781660c5a181c95904523b2418183868e2b229438a47cd8bf6362c38ac5e7098d07c60178b871e3a2c8c1d487f517ee0d4c02c8b7f14422e245b787cd16be29246788f8d23163fd40f888cf0846326463487148f9b00bc5c3805916fe1fd478e8bf716de2c8c08f81a716724c5c9898581234a2f4c57888e50daa3ce238ac021122a466453b41f19712016452481f1119d069e3fa88dd005e2e1c02c81a707522c8c73a856d91663a8a206c00f1f9a2eea0d3c56d00b22dfc4778b890fea113446e918b1aee39d475181a7081a1c523cdc44d10ce12244b180b5058a3e8a206c83f089a01645bf8a2103be33fc2488719081a103c18e82f9148a16cc27e80a1170a16f44138b4d0f52227a0d3c02f170e1fd402c8b7f034e39d46bb856d23162d7c2268a2117021f340ef8cff09221c64206840f05f2291427e80a113121304909832d0f3638123e6c7f511ba01645bf8e751d4611346bb856d23161c566b9870d98d20d1c3e68007098d069e2b688ef171201645bf81a716161fd422688dd231635dc73a8c691d461c345c0871515aa3654984824515e11c5602c802f170e2dfc73a8d77089a28840ef8cff092210342078a4519560282386c05916fe069c5858a21149e3f7c98b8b4d15aa077c6b684910e1a) (ReplayFast.packedGroup 6 0x229c2f585e31d9e1e041c0824f05ba268c5d98c1f0eaa200450d84c303ba1a0486e4bb38702093c66b8bb280231ce4008932694a31ce442a8c3a905720ac64f8a5090573bcc777882b17a139f621180b4933f1d843b387b114c900de2e190891106221c191803709d6399c36882391266267c56181df1fd6576a4cfc719242614463408928806f170c443832328024224288850b1fd6267c64a87190da21b3434080369cdf2b0c38c4e678b861c5c76d8ac29cbb42c400a43a597822cb41d28afa9bd322142b588868f13079c354872e8ad31e242b449db8056276a166c065059905fe3c2817e80030d0c0004c139a9a37a21dcc8a507712f6e2f18c12947735cc5ed45f78bee244a3d7c0770f5d27ae91589ea80071fbc00146c580e628ea325c64b0d891b1e32586c68d87192c361401d8c96007200dc64b00351bf6325916a82df192c0b741758c9605d22adc64b0ab5155e32585568abb192c2ae41718c9605c233ac64b0df9016633a80588cdb19b402c46718ce20162725d4bb00b105ae0b5805882c3058402c454f8a9e0162355c6ab00b11abe35780588d671acc02c466b8cd601620aec15d00b1199e333805882c7058c02c416982d20162356c6ad00b115262a480588d631ac402c46f78dee0162373c6e700b11b8e37180588dc31b8402c46a98d520162353c6a700b11a9635280588d471a8c02c45538aa60162379c6f300b115162a280588aab155402c454d8a9a0162723cb85121d363e43c886294df00a46c749ef804e29ba040c68501010b3603082cc82ff002c0bf4001800227ba2b9c57306c11d1e01487469517228c54544b7a2f612da4d0c02b134135663428d5885cb0f541724e3d918e51f23e4c7c916851bae3258e3c80bf017c3754e2f876638ba718d16716bd38161da919a9c07399c56f408b81162da2675d1c316bd30fe61f8912994f350467540e98c5e03a2293c7ab0a4d0e76527839c8d271e9478843c38786329a1d3c3a70d2537fe3c08c1e9bc7009c701403b8f5200ea3adc3c70eb5277e01489de929b00ac4a649478052251a643c077190d24ee015893a881b0f1c2064881805222021c5c09307151a563118694993f18dc64f4db78cf636da392c4550e4931be6378a349bb33e7c5b44d958d7e41623d0c7a116f120864108e5c9b1b14046914d8b8f022a0a6c3d18516590b8e1718b929b07439c5af4d7ba1da2dfa6b9d509150535369608b7e97e32fc45af4d419d122a0a526ca4d14692efe5df8b149a5f0ed4697466f8cde016269fc8b3144519de33b80589a6f095c1cc4d319ed20162697d01d14452fb60fd8bec81c33144070402f805e3e7268ac02f1e99344e0178f74944700bc511432f805e0cba554c02f155133be01794e0999300bc6ec4639805e18e20bcc02f02f1330e0179550861b00bc1864ca3805e4d82631c02f2959312e01794d8983700bc82d4bcd805e50925dcc02f277d2ec601793b6975700bc9524ba5805e4d625cec02f26911906017864087b700bc1ed4afb805e2bea5c9c02f172528d60178a34922f00bc48b4b7f805e2e921ecc02f07b12cb60178b2c96d300bc5d5490f805e243a5afc02f17612d5e0178b568c8f00bc3234645805e191258ac02f16d12b7e0178b14949300bc56f48b5805e22d23e0c02f0f811eee01787ba922700bc5ce47bd805e1ef23dfc02f0f7d218e0178bb88f93371c59e425d805e00c4489410da41e4d8c114403184ba241447e88af021a237464780311492016443c8a1d16f62d745b88e6f16e61b345fd88cf0bf2109421184c10f92069c6b643b98cb619840d99092821b22bc5af88fd120a0974431803110f20ee424a958516f234bc5bd8b730062016446e87c30f021cc44678425084631cc465810d101222c44f480bf16fe3d441d4803918350ee6018890511fa22bc69783b911fa22bc9ba43b984ba241447e88af16be218c1dc8c4b17a610245e69552987312bc61c4c4b8062016448288fd04ba22bc43c8b7906a617bc6978b7b18962dc2630c53f0cc1312e50e8b7314ce2b4c3c083c103be34ac4678cab0da21b342128423017e028438c89530452069c06f87a38a0e48b21dcc0311a5e2dec01788cf08120ee492c922b011a53843d1837687732acc1dc95130fc5306e3c088a7229e2244430c24f1bce371c2cd8860927f17ac2f1833f2206085c448898d245207740ef893e96bf00c402c890511fa1fac5af88af16f62fde8708deb16752d7e4578b5e9767229c7678bf90bd60b74862456187521e0494987310ea60cfc8658217043e229c767914f0bd622441e68965131a02fc196867d195615846648e9702aa197a5afcbb3120a387440c87eb11fa0974018805916f6232c5af8a491c9603cc39887811e2e1d4a5d9c02f11fa2ec43f58905006201646f58b92851b0a3498b49ff965e150c5cf46fb8f6e1bea476c7b700a218f48dc466592fa0b7481089fe87ab00bc96186651659097648288ed04ba23f45d98863102a48ac3f083d5115e1004204955311fa22bc5e6425d915e23f412e8bcd806234ba5bcc02f16f12ece40a9432970f03d45af4919805e2462585d3650fa22bdc5cc90cb1621280e07a88cc93d71f8c1ea87e081c30384063446990c2081c4f54281856a11a41404997972a44d489345e18bf217ec06a894c877300bc5e992a4851b)) (q (ReplayFast.packedGroup 6 0xdcc81e838d1f0a05bc1004aa198ae01e23bfd0af1c7e2a8485786b70efe18bc61a8cff086e10e40744cff9f0e03cc1bb8373044e0f6a3bfcaa1215e23fc35b8cff0efe42cc0798f8717be10c400790bb03d22de2742c54d1e3907a6310860b18ae3ff43f08e8523e207a42d150b38c3a2de2857ccff1b5e245a7aacf8701e6183c457864699ff2cb448588fd17262a0c67f90af1ea933fe47e8a831542242c5c98817165a042452490af19fd42c640b8de111b21af43398bab0bb633ba67fd23511b62d0c2048cfe9eab4c5c5bc4aa196f23d5455050afa2ea1ab211dc0f12376184c8ae801f097a08ec2704f55965a114c79c477f949e066c54190af1f8620741ce877f0862003c85d8f5518ad066e52788ff073a066c0798c552b4a236c26d8be0a15f2dfc8558b6923de2cb2855c827149e56941ce88db00ea01dc1b78e86a0cb0f0456c4109a0ca22cc084508395ae31345714ef39f164a4261ccc71122d0426841810908eb0f0456942598c8e183a084d0ab0d7e096403a9065073638cc0788ef315664c5c61c82270c2615d42678109018e07ac0a0827b073222c423a939d02e21bfc3364c39a1561afc841931725452b3e1df8afe88b3135422c42599c7e420c12c83c1159d0966855807500ee0e6c8329083064e03a4857890b04b220c47aa8eb684b301543dd9085052a09648a24acfa106242c56e90ab00ea01dc19380e9159e1e7c85784310d6e083c85d82350c2630e456c50af92161adc8558075210641941cd8ab306e23e1c1078d4d064e08d41e08add1aea2b62855d08320ca0e6c0078ab306e60dc4079807904620c9a849c0f318e1421602a87bb0531420e7859064a0fb188448b50799f0a05ba100c0f30d5a10c41008fdb207a01e42bc84cf260619b2838c437188d41961ea83a5261241941ea83a526122de2835cb7920cb0ea459050638226456a613cc2717aa2ed261dc731109630ea0ecc1d91251416e82b83e500b219c42ba9302a0af183c309871d0aea19b24accb5311ba28b45c7891710f22562826c31701b924de49b874d8da20a1a227c44f0e99411e41c904580f21af4307819d11b506463568f871f8606444e7cffd0c251a7e34f88598236273a3cac5530cd91a76125879124aa4ca413a82730a0e0c9434e453d8f561e52148c7d50fa2216429e428f851e0a443db8054a07b4aec04650378a9a1f9a817cee50d1217ac32a80bf06320a7c1fa4e8382c640a4741816aa05315543f050279bce409c39d8318a04f379c3ba877304a227425e3c313002a1b9c33646c58aa61b145e3484f90a2213a7bbc6cb0cd93b163f087230a9a01e2714c7510eae1cdc16989469acb15fc2ee4c598c5a38a25e3cff913f7154c498c6e30cd922de75b80ef11851cfe2a6866c88ef20fc3f043b382c6016218dc6a31c8905961d98ec508ee1cfc4fd8da718aa3bc424a84d90f621d941078bc501920c6c0b28df504ce2c242808363280a0cfc1a18345079a24c402782e51162245a1d9c7b109b22f1469781650f6213645e28adf0766292223bc7b124ae22dc23b862f121d22de3d88bc688ef2e1418d8b7b08ee2dd45bb8e89116e232a23bc31b18ee2dec62c88b108ed316619f8ec116e911de7a884771aca3dda27ccb7907762b4a0b2c7b102c9105e19f8c58867b46dc5d7431b8c46105a0dec6e909f2177400a81bd0c3d096e26b85d30b0e15244cf840702d205ac00a839304b60cf418d43bd8d4e19b2136c67921d61a9a041c0830e7216642ca8a8d0ef61f5c17d81fb0822113412983bd04da122a5eecbdd018d408e0b58670a0370f1c8a8500f88aa24727fdd18f0c911b1e03b80730d8d3fe635286a900f13fa629885ad23713f9607b83fd07193f76371872e9f23306c7c88b7e9fb71a9c91a4fd79506306c4714fc989563f227eacb2d146a24aa7e9ca831836448a7e8d0bb0c25160698984d30c4e4c4c8dd85810c9650ec0ca822f01c13efe1b98377046a0f6a550c8af15051a7677487188ccf237448b93f5057d12a6333816b11b61a7495642bf8f5636ec15f816302d612a43b085270b0219b215fc7ab0ce219dc35986b10952156415f80790b3e21ae19a886a85fb0bf45504f9f89a61d8278cc55f1f3e3c627dec4090842236c5af4fbb9236282a7d9cd7716853eb60cd84311f570dcc1b880f706153e8e5bf8b791b5e2a0c7ba8a0a9f3f0a6c95683fe9f3b14d43364f9194162a0a185c4051d3a0c2a7c6d20f18d20a1a7c2c0930616143a7bdc4312366319407b837306ee0f14a894ccd850e26443998c0d199a002c24f8a8d0ef61e1465c4f759166306a379c6f70de6005279fcf3f15053dbe3488dbc9ed3071c0b84f4d96863cfe2268f3994162dfa78ec66d291a016278bcf071b56556c338451d9e0e15d47fe94a70ce2569428e81931b6935c656f8b2d144635c2636c63718d93c463938cd90ce13c2e4598b789de710c45594eef912202fa774c1dd03ae1c020a8c3ed07ea0f5c0a882869d4703344a64e978cf223649234e8996ee2dd43f78b7a9cdf2dd43f68b729ccf00fc5b34e318d0a2324a0e4d039c622b82288c67d0a2132862e18e6f279d26be2e18c951cce32840eb8d02819f1e04966867b0bf212e489684ef049a26d44d680cf040e286c07c424d89de26bc4da83cd049a081a681c2291436340a1bfc37f193f) (ReplayFast.packedGroup 6 0xdfc3c08203008e458c297437f971a31345d04203990631cc86c8c4d1a362b8a0cdc19b014a3e1c07988db102e1fac7e188af0c2612bc1bb820f10c61d5c5b9419b814a3e1c07988db102e281c10040a58402029447e819b11fe080c078863700f633f410793650c2212bc457832f26f9080e05288b1115e029447f82030d7a0b0c0cd88fd170a080428081090bde2c849b28863280a2dcc5b88b7525c21d445bb8aa3108216ba101c0a5115e080c46d430f97362bd471680aa8407029445880a50fd6066c47e820307b60cbc5b993651e45080e05288ff04021dfc0cd8b2111fa140408485ef04ce1fac5c2835326ca218c0488b730ea62dc45ba820316ee2cdc5f7834706fd080e9b288630fd62dd43a88353061e11142da8cd7044225cc4d4820320290c3e3f591b305363a42052c201118e029408f80f1156618dc2ad8bd319fa42aca89820f061e1ab430884af10663a04a578c4d028a555a740c3f51d0120ce22291b319050c3e052889b0401029610080a50ab642ac18786bd106622cc4984833861e1ab433c8201014a156c5f3430f814a080418788329d032ea45d08d4126b52a6e47086cf16e120ce10080a50ab620cc855877f11b61fac45a837706e6083c1e28613095e4d9494c90b921861d4c2a7958a940f156c48b4833840202942ad90ab0efe236c7ac86130fd612bc2658377041e16140b18161044e4d9494c90c30ea62a6a2c2c0591e0e19c22adc6b70c5e183a052c5851166080405290ab0b0a281c33c86ad122e4d94084855b190609645cb8a3d17522b8c5988b471a560d1c36886cd114e3b942f585db80da0e022adc6090d5a365441985db175602343db84f30d2a173c2ad84ac940f02947ee425984b255245c740a581e608042c28d9500f2188c35b8c35014a20d4459890b0efe08046fa86b71efa12bc9a293ba906b0aac38f850f0df9029635b8f7d1b2a01e431186e11e2e20d438f866d014a281c6d545858b0a3a0407985851eb14316a8583f49fbb03cc7acc91718e2236a2c2c5851216492a78bcf1d1e2e182a2c2c2010d6e18bc61a80f30b0a03a441ac2ab0e3e143c7ad948f0dfa17347ee45858efe1adc91a8585121608043178c3501e603a400f807705561c7c2878f470dfa025c2ac860b0cda12bc36592a12775080608482011eb21af486288af01e241c4559949d04021af47ac8835219f1a6c8338df0a18f229433050c59eb222bc8624f5984021af441a8825149e1afc36086ad0d6e245c7ac80f11566432486393131ffa4a7467e50c99c360abc643850f17d205bc2ab8ef29eb320d41008f59219222cc1008f59219d432635e8825149e1adc32386111ffa4b6c94e83769eb3080486488b3040220d435e88251bc2023424a80c90d6e245c52786ad0cf21dfc08490b11906501486c8d65189a3d6286ccc83172e2b5c5928b3b02da31a41a38fb0a1931adc740c6ad0cf22f9a23cc6b70d5a19d435e86c1122e3a040f78a4f2162046423c801d039d3a067c58e8124e215441548014906b20d44578201149e20d447e90c901e21af48388ab30d7e0c34084949d285e4d941078b7525c62dca867ca4f12621af21bfc37f1a09432641a88af106a431610088fd0d6e19e45bb915716e141e6238816e906b080452786bf0d821af435686b7021220d408f80f1156641c4862931309be41e48648c83189a555a864cb97164a2bcc1228b3aa0f350bc83c8c86a18b4314863cc83215d43166e48445215f0fd45be50a59166153a849c8e5172d20d610086b7106a3d5635686791d1f22cc5f3cb710a9e2f9a41ac201149e1af441a893186ee08ac498483582121dfc10086b70d5a293c41a80c9040204243bf86b70d5a293c33c8833011a1254a578d651cb63d626b2d4050d9e1b443668e7f17422b8c59881df1ada049c09680ff0a0e33be0368dc6926324c41bb429f853e2e5a498c23119dd153e3678b7c840308042a789310a9e23fc98b8bcd04023f0c46d87eb0efe4c5c25790a4987350bc5e98e8e926323fc7aa454f84023f0c46d88171f0e03cc03a89170a9e0ddc1b983c5215e3a3a2a7c20111b6205c48b8f8701e6187445a4201840222bc10088fd033623fc5d283c3895e2f3212cc6cf291508ee0ef83c2840308ec45988db04762acc10082592126245a100cb7d0476242ca2188db0b0a242c85687eb04022dd45bb89c915dd09962a78930847708ec132890b10b72df4417cb75164247bc5bb4585a4820e721facc4d16e108ee13290ab11b6245c63880f304b220bc11d42658efe30e4310890b0c1612bc1fa93bb262e0fd4310860b0c3a03cc485805511b616148ae9047003e0bac1738bab0f760a4c1329377012e024c3658d6525610fd630e80f325690a7e64190c5144a2e345c78b3b164a1ccc1a38e5f1936229c36c86d70cb2216c1fa8239053e2242862cc83189920d6a028f7716622e845718b5b168e2ea46df8799068e20d49ae8a51049e3b0444882389eef320c6268d9b1f7130e63bf90ab11b6245c3f58c3918e212bc7fe90b921864314641948b189a3dda862d0bd0765430e9498ba0a17b1b3c72d50b9a5262e32855d0ab122d30e6309860b01e6188461c477f9e161dfa22cc0f108b142ce3098ffd253942be00f926699ff34445bf4be1801e10c441884db087b2f84309420191fe0f1421e9507044e))) (q (q (ReplayFast.packedGroup 6 0x5e656f8b2d00aa288c8ae801f047e1eec9a7830915f505b64898b6916fe05e431d8d1f0cae458208ac6b702da06f417e861d0c42182c08a8fc3103a3dc426d819d00f20e7616f87e71eda155a08ac0c900aa00741ec8a23022a10240ce9243251a1eec18484b51ab60d9c19f93bd07410456186801d0c1612bc02a83d914463e1c46d87eb22ba007c253823f0f760c2425a811517422d6c5d781ad835a2bfa08acf810ca21b2cab4861f2076045217ec1bd0d6e0bf47e18b7d0812207400e839d1b66320c7dc883f20722cda1ceca23280a0f0a17ec01d0e0e0bf45be8409061a288ca0283c319062dcc5bb839d16122c840348067100202ba1e1c409255a157c953839d95a62ddc634815085fb0c3400e81bd02da1adc7c388db0fd60bf45be437f8b7e220a17ec177254e2dcc5698b7711ca238c5848b210db2213c70289f701fe12da0dec01d14461adc17e885b0c3a1884064860b09b606f420492ad1b66320c1b093d3163106f617e885b003a18741f281bd190600746d9885b0c3a032451193d306d72c6476f8b46837b1adc310860b09b63dc45e78be91d3a06f217ec01d14461adc186885b0c3a1884064860b05fa12bc5ce88db08120d8419f83a11652511c73042fd88f6398a0b6c01d0d6e04240b682fd1f8620740e38b7d1cca3ee4365883f0ce21f8c0c982df08750bf600e81090d6e0bf40e38b7d1cca1b2c338866d06470f944e742fd82da007408486b71f0e0b945be8e650d9619c40c8866c85cb0ecc0b18ffd04f74c0c3384203833a064c2c28612840319c42c29302838f1adc82d92ac82db007442d81098d6e187437080b787ca19c2052c2fd1829007605b88b1003a003c35f80a5262e10c453f81090efe00742048431001e1afc5f080a5016e23f422c88ff02da1f0c1869317170a157c245848d143a2d2c5b98b7116422ddc59b8e5703ba3a7c6fd832907de0fb40508153040105b622c9317038e146c0b681e8838f4c5c2af848b091a28745ba8b7316e22ddc9138ac282832e3459d8b250a5a2e3a05bc01d001e1afc052845901e22f8421881c71c6602dc41190b2816f007400786bf014a4c5c05b8431040605020f5ce75166d06ee5cb844d1675050605281c7078e38cc05b801d001e1afc98b845901e22f8421c8431171206ec309882d0a3a161433681eb1b0233646e68141073209ec02b41c7803a003c35f80a5262e02dc2188c8305ca245c85788230d7e15343368059038e3e2c3f042e5803a10c4641800f0d7e029498b80b7215e007400786bf014a02dc0788be10abe10c42048109171206ec309882d0a3a19b43658c832126399451e8b3102562d1a05bce3f014b02dc45880a484ab07dc4a340a585ca029400e800f04aa10c46ca820285cb029400e800f04aa365426a86bf0862102408486131e3a15340ec848d21ea282c172431d8b6e1b3438b4255816e22cc12a429fa80a122c246829f05cb4bf4571429f91ca238c634803305f224740ef81dd0f362b3212ac0a5003a003c21886470376080e8628b7c83771afc0b88e850c1d029648581bb04060292104cbaf089a2d02101c01d08620766a858b7c837722cc05b40a5803a003c2af8409021250140528b7715a604640a8c48b091a074c0ec4119a56e2df2052c0a504a902de00e800f086210240848119016e365453f81ba816f007421880b70212102408c82031a1a0c440ef8493063a22bc3bf8119003a003c35f8be1016e23f40a88823087207bc5c284310c8e315c8b4801b0b1649c43f082091ffa184c1b590852069080e45781ba840307ec33241bb96e212340ef8ad282a3046405b88fd003a003c35f8be10abe10c4204877f021206ec6ca8a7f16e22ddca0281508377102445781ba83d34ffc5a041bba80a157c5b88b7702a2146c0b6c523078633720a8c48b091a0ca419190f5190a489c774411991fe02de0a8801d0862320c204877f0212046405b81bb172d02de6418c4d1cca31a40b69405164a2cec36c8ec3068e374c05b819b9d9e01b208cc1510232245c00e800f0862320c35f84090efe04242a6866d00b21b2c0e3814d1de60a6c1f581bb1cea2f942464151803a10e421b80e9003a0464052890b001e208c35f8be10abe10e4218810902a2187485d81e882a3320c5bb940516fa238c634883f10a22cdc72b8bf305360542052c00f0d7e10c42a68f1d0149046608c801d0862320c00786bf17c210243bf819b053e447c841419b82121dfc00e8431001e04642af8409280a320ca57819b0377447c571419b9cb6238c36a8283091612340ee879a82e33c5c3074119921600742188c83001e1afc5f082550c42182c25793d31771029635f9056803b0424052801d15662f4c08c819b0d7a22bc867949c823300741008bd3014a03c41ce83772a2618dc559883303361adc35686bd0d821afc48b822b0c224324265811918a2031c7b481710c3e06ec804411987ea555a00ec01d1162066c35b8f55003b066c52786bd003a24c2023c73106fd0076052819b11aa378435b86c103de293c35f86bd0d5a08043bf810906a60324302808d040623f467c90cf003a22bc08c940516e62dc45bb8b370b161cc43f084ab1caa011c1728479868e0dfe2238c9e840702940cd88d51bc2023424a86050c12032452786ad0d6e08043bf8109122e11e485884f31906) (ReplayFast.packedGroup 6 0x256208cc1190c1604cc09f813728c211140bac3990486348cacd41379a5e04da0b6c8e522820d840a8c33f164104de5848f0f1641046632383e50b0a182a082c1630b0a184c30580ef0c8d025e48b801b91fe242c00d4041a67e2cda00dc01b1166007400d8041012e1adc317860b099640b408280ef01ca03a408c8f8717be0ab485d8c0104190466020862f205a006c00e80970192510c0b64105a05a03240a840978d6e18bc30584cb09aa40b46fa92ad11b604141b580ef01ca0bf48238097106a0bac17385cd0dc619b43978fc9027204dc2988fa90f79041630584d502f20f9417e404196f2010490c40b7aa3227648a6409f83b24f4a020c0410d6e027c31983c2813f006c020837b0d6e007405b8105103a3f0c21992ad086a136c75b809f0c2504165848b7d0b424ddc9dc86d70db2111450e8b4b16ee2dd4569879f2332296c39c812312be3c6437c8105014102de35b81c71f86236c10080af82c63152020c0410c661adc00e8e370c1603bc25780af016e2f7c7c3843b05be10e205bd443277502be35b80410c66182c7fe84af1c6e4d5c617900507b1025e46d83b11eb501060208097061a007435b80af0812373c05b861324ce125408c883f2a322c6451e8d73175e2d6c5d08ae302262d1c1af89d32516085c660831905ba286c1bf80be8233235c5e540b7803a01040578dcf033a485c26f80b6815f025c02080af061a1adc7c388db00ea05dc03987eb0122064406486130c1e499c395801f034605d404981a5057227d441f9519175e2d6c08c8883110a16fc49441918082054600e815082db2c646b98c2a82a3350c58484f91dbe2cda05bc01d0d6e01046a18b0909f22cdc205931c815f1adc00e80af023a10ec5ef82df0872184c98180b6823b06740c986131ffa0162057c6b7015e3ff40c8827a815f3c74972866c8083007404b801b0d6e02bc02083e51ec6027c3058ffd023a492400a85a30fc1047604a9570813f1adc39587290e3a0422020c01d0036025c04f86b7015e236c956855f16fa10d430992ab1ffa46a4056830d161231cc08e8f63018e03f4020801516962ddc5b98ad314ce16248f48e0519b615a4767893c823b3ff4935410991b610d495683e50c0e41247b194530a8e005423581ce815f025c00d801d0d6e1fac4128bdf17ea208c05783e502b6184c93384af1ffa129c861810913721f6c15a87290e3a2dba084c9f519c60ffa057c7eb061a2c247b18ee308020ce411f844515a62ddc1c783bb210a31045ad81ad1741027e35b81c705ca3e1a04bc6b7012e41445d24097a496007435b809f11b61ca40e38b09174a00ac2578613076a236c956855f086a102400e83e50c0e485c92194530aba025c2c48727088a02ba04fc47b00361adc00e88d7013d02be5bb815115a5027e04f80770b06184c1f292431e91027e03c82e1080a3d6c28783e524ce05bc132401b91fe242c04f80af0c661adc00e81091ba236547be8fdf01de12bc26580e505562e745dc811d003605c40b68b2c85571adc6e88f7d099603940778d9500f218cc1b58bdf055a1f9c3f18f6d0aae1b8433891f127b5006e05786b70212374404f8f7d099603940778d950c6604740b8801b0611047603c92ad055620d41ff86e117d215643364109813e02bc319801d14461adc0848b1916620cfc6fa83eb0739042604f80af0c66007451186b71bea042408e836b1b660fae35b8e37019203bc7e58f8686d731b461792ae823b00745844109a886027c05786330d6e38dc636860b01de4ab482384cb11b60b840728f47106a025c6d58108813f242c00e809f015e306c5418a23165a04741b58adf1686102c19f8fe31c6d0dae31986b7200a2de46e88edd078603bc07283eb09bd04765b4912316fd027e05786330d6e007404f8dd11dba03bc1b58f8717be10dc6e7843b05be10e408e87e71eda155c2ee86e10e5e27e433844399ffa1f9a1b5c0af0d6e027c6e880c9003a288c21c8db306d64d1421cc6b7015e027c76e84af0c66047c46383c3028a4f4cacb933908a6337459340c58dc212aa04fc0af0c66007451186b710b603147e18409078636cc21c809f163110e635b80af0c66216c06283c3003a1adc7e18dcf103a04743198e37208a039415687e3107e3ee2062c85b015e047c00e8a230e0e17bc21c8b1916620cfc0628c83168e333c2058cbf06c2060449a92792099031631986b7018a3e1c204809e88730074511885b015e18cc08f86b70872320c73288e30d9612ac36c8b210e1a2cda255cfff0cd910e635b80c5086f1adc7c392ad0c662b541f5c2b71f110f668d480e48787182c73884db0eb24aba1ced0511771042633686cb254102be48581090c5e007435b80af165a306c5418b6916f218749e981791dee2d0a057c1090c5e007451186b7015e187406483e5061205e46d9836b1b66288c7dc8f6706c2102c2dc43099fbe3df42578d9527764d1417ed2ad208e424446d40af821237d45be801d10b604243178a230d6e1c1c0de8db319062ddc5b98fb929ca2b4c3c98b0916422cdc70291df0816330405741bd8c1e05e61f28179033a10cc9218af082f33e1c771807315e104561f285848213242c35b801d022a306c5418b790c3a1884084860b02f23dc426d93d31f8620741ce904482f3182c064801d07b205e446d84091ae1)) (q (ReplayFast.packedGroup 6 0x42ec273883f041a090c6bb87c88213006c06390c5003a031c35680e583d61b2c5848b3704e219c2063c041003a006c46380c7163235cc48b8b9710f204746ca8145255a03940ba86790d7a34ac0b68109175105d60638a83023a01046ca92ad1efa236c25787eb218505b60ef862315062e8451e86d10d9a1e040c88ac102ea22cc598833f073e113c7728ec1127e107c05a40e5820a039208ec0c716f904564728445156903be4598b2c81cb188c00e86ad01de0452063c0c7023a1b3c02080e51b2a4ab4311801b003a31342229289156203bc0de411d803601040728d95255a188c09e8917102e4114084c2af1be2143c7c540e5818e007400d80410cea2a6c08e910d01ca245c07781bd102e236c956843509aa17540f781090c2504fe004849f112d047600d83f51536237c65840c78082006c00e86ad020a03bc0638623022b3df408a860e818f006c02080c71a3a0472077c63718da183c95680ef1eb1047608286ad003a0474956843509aa31b430983e524863c4208ec6ad1eb204360b18400820b1ab448b881711b604dc95640c78d5a0074365867102c63d6421992ad09aa1f4a020c01d00360104082810d16322a0c6b98113168e2e8448b8b9708160d8465d89d316722e5c51e8b190bde231c356813f018e2b8c36581df01a60472086c105008204340b6801b172622cc3678e6482db010400e801b020a04344598e651a5e1b3c51289a5171a2cec58681bb08160fbc729848d02a6196443386311d65043602088b3021904fe3568dd11dba3ff478e410d803a041402086ad018e1b2c64188e4820b010400e801b118e04140868b191ae6051409f88b315062e5c5ad81df063a245c43c8ba1147a2cc419f89d30e62453c0c8816d12961d3c3da416d823e1b441438993016a203c069868102da359209fc10d003601044638145020a007458c8d73116604fa0baca3d092245240ba80a0832319f46554175948a08a417a8aa8827f2a0c5cb8b5b17421e6456081df063a28f4598833f027e076c76d894b016a1ed42278101032104fe5d0873316620cfc45385eb1dca19345cb8b5b150635b42de86d116620cfc5d087991582077c18e811f147a35948a7806d01a645c438294aa821b0104082810d003606745c9410d827e006c48b8817020a010400e8d2f021a189c0ba88e1107e48ac4728ad5088a236455841758c4e1b3c73f86d70db222cc5128b8d161a3634592833f0e62118c6a388a70472085c448410d803a006c09f8917102e041402081a311ca2384a1e8445107e2ad4956855f02f202b40ba88b3021905b66c684b2821b34bc4729405228244940b6810d22ea2b2a086c1db0f32077c7bf810d1c820284318821f242a1d4a0d1c01d003634bca02810500821b3c36b86d915ae22cc0cdcb0d17922c9407f833f033648ea0cec8b322ea2cb20c8c4911bf608a209fc041116604fc72d41759166509a09fc01b020a1b3c020813d916652ba082c3df0082007400d85ef118e1ab406386cb0dee1bcc178813d020a2ea458c8a83147a35cc0a28ba1172e2d6c69581df0f322b0438b811d0b6e3f8466d9149031606d41b0833f08cd041600d8041003a1ab406386f70de6041409ec6ad056a245c77988170a9a4aba08ec7131e021a7a082c041003a1ab406386cb2511031e25586710cda189c1914041803a006c04b80c7020a010458c8d7302262d1c5d08b9708162ce46d2404196f2025c0208817020a031c00d801d1a5e2c2461b8a9b07ea54f4a2e830511be06ec76d8d4316720d7c1b18409030e236c33c86bd1e5a462c16187008083031c0204105823a04145be411d8d5a031c04b801b003a205c46d8409023a10ec6da82df05d210e4309860b0192191c09e813f17e6223414c86251dc22d0c5818d2f06cd04165bc801b018e1ab40b88647012e04143098ffd291219b2082c01d1a5e1ab40b8860701de31c43568b09166e0d045c540e58d5a1af4219801b07ea111455840c796fa2de406386ad0d7a10cc1618679003600742f78d2f15360fd446f844517ce047c200814d0cba197c45285eb0bd2165ca728b0916e22d2c5b98e411db600041e640c7812e006c00e8105102e236c9568435026e19d45be813707ea2a6c222883f1d3205e4072860f0c26191c7fe857b13ea0ad41fd84fb018e16c472e40e59d3203940ba41798a961f820bac6471ca20f9490b90490c16073c7fe857b13ea0ad49c041378a9a0164099ce8302d23e2a082cb7916fa007400d88c7020a2a6c1fa88df0266184c257817511b64ab42af813682eb12bc3f58b7326ca3fcc6c6875082db39dc5a741338036007408283f51536237c463817901de3d6420492ad0abe04cc25781368267032469783f5088a2a6c46f860b026604fc0ba816c82f3032400d801d1a5e04141fa84451536237c182883f012e0f7c463864707ca182c2578401080e1024956843511ae157c267857b24861c9c0568307113e1df45b88b7326ca2c2469e87550ea2087c4ac83610f8a04664528896820b006c04b810518e23d6495681190c2612bc7fe8585255615ec33683f907f605a40b586cb19b23e9472d819102f2083c691936526f9064678a87bf113d05e612b820c8233006c0828f59255a157c204801d118e04642578ffd0cda1b2c09bcd2326ca34bc5b9875511c21d4416a90f71a1e) (q (ReplayFast.packedGroup 6 0x142c27580c71a75051601b8097023300c408ac8af16ed00de072801d012e31dc00d8d2f022a04644578c370f0e2d2c5c2803710822dd208cc01d0036025c072811518ee2e1469785ef11fa28c45a08ba316aa1e341a0840b0e720d8476788a7029e17ac225844919762944143808512a20f344c781eb042a0844914411598ee2e146978a25134a2cec5a782e3171e102c39c88a71d9e17ac65d8e0914a2004414383cd03e6539c0b340e5803a025c63b8d2f00820394020809711fa04540b288af11622c845778b75262a2dda08ac041003a025c6978115012e04644578b4a82331e34020801d1a5e025c63b80d3028a07e435e82c30cf223f45c288af023228745bb8b750fe2016c01b414591fa0f7c0a287eb142a2d545a982bd1ad21ce447985c10df2032c5f741458fd623f4457811996ee1d7c5ba411598ee039607288570d79039640e81f881a7006c3d3809681971fac62a87d102ee0bec4be80a0812f010404b8827265a032c0e18041012e209c43c801d003634bc2f780d301ca28f45cb8b5b168e4ff4089878d0816099c3d58dbb06c23e7c0568ecf19763824107939917523b040088a51047202144a98319131e07ac10a832d0925039600e801b008203943678d0b26423992072cd2f134a2cec205807d0f560d7c12c820f2731034e06581c30082025c413801d003634bc3a186ad11b610246e780d301ca2d6c5a393fd02261e3465d8f2504ce1eac5c5820f2732080c2c28ba900f205340088a5105860fcc11c81f52275039600e801b01961ab40208097104e236c06980e51b9e045436586f70de6522c7c587e30552185c82241159b9e1024338866d032602a46c0861f1166189c2938c830c4a447c56640d3803a032c0208097104e1ab446d8dcf0386006c6978b97134a2cec5c5807d09a6519c73a8e350d96064c33840cb8082025c413932d041a070c04b8879003a006c6978041118e066c1328115147a2d6c0a2878d03be0c7406988b316620cfc8a780cb023211440808cce823308e40428669204d032e06580ff024d034e00e801b008234bc04b81c3041a066c132811516b6231c0a281df063a1e341ef882701a634ac38b86790b66236c20492ad0022417488f84db223a2e2c29a811881a7045400e801b008234bc04b81c3041a066c1328b5b118e05143c68a3d1fe21b4439c81df063a0cfc8a78ecf1d8208a42f5864d00da35b43bb85bd0a0e04b406980a1083a334c6a74115803a010404b820d0336209c36788e511c204540cd820d0d9e007400d8041012e099468888b311e909962a7826516fa209c4728a9b022b0454a1e8445107e10cc95684351d0e38843d5952884cb2dd46888b7c849b0d0c4eb419b841a070c04b8879003a006c6978a25172e41548f4831f010a263c5b888b3164a066c19f845309022e0c11fccd5065908360e18041012e209c00e8d2f0d5a07e646d8409255a136c7af41c3803a006c58c8b0d03f22c0c68581f90036010404b801d104e1ab446d8409038613647e88bd083872c64581844d161a447c5648fa70d962c24338866d0c4e37449ed81c30152187a0fcc01b003a2c340fc8b1922ea407458041f98036007408290f71632238c58481b591664502063c1df1ade14442494041818e36bc020417188924102063c0c7003a010463b8b85003617bc6978171171a2cf41a0840b06c222c40da406f83f201bc00683cd0656279444c88851bd220420f7c3cd05ba13f4a3741b5967a32ec1a08a290a362c9c0a78cd5062e2a2a0a7c40b06823b3c4538cbb06c234b41f685eb0cb2053c32a81f51a560f444aa8d5e82e301044588170823b1cc401b884d023905c602088af02e104762e1811d187606d20f5c1dd227105c6063801d1b66010463b8b8518de05c43e1803116ee2cdc2058cbb1d56085c4488b21130203ac223903282e300740208c77018e006c6978b8511fa05c20e7d15b171d071e3c985e90bd635d49138cdd0fda085c423889105ba08e44d186d1135e159a0b8cb71166e2ddc5ba8b21244e3c940b841bd8e664582063c041115e031a0dacee90e321c5c34080b50e9905d636886cd02e9068e4a486dc818f2de40638041003a31dc00d8d2f03462dc45b98a6711fa2ddc50e8501170a17bc14481ad8f26381419f914f114e3b3c0d6867d0d02194c32a80bf1152269c10b85670ea906b6389871124c2170477441a380360074063804111fa31dc5c28b7716e21b443668b73143a14045c28a67051205d63c9833f1d9e229c2f5824d19dd05c619f8b730f262874a328b751cde229c6ba8ee521c617ac10b8a9082db107c50d40c7818e2de208ec80119f5031e5b9801d0036010447e8d2f061a031c5b88c7718e622c45c28b4b16ee2c8476d8c951c0a0cfc61d914f1dd1042619f8eaa818f007402088fd061a0f7c63b8b8516ee031c36886cd143a2d2c5b98e0514ce00dc44c8ce9109a22c44bf823916420a9419f8ecf114e17ac448806d042e0812063c01b16e1010602080c702122e8400e81131ae62c645a3840b00360d840648a831976245c5cb8b7d0c46183c59c86ac8213007400d80c70212047480b86cf134a2e3459d8b0d03761cc445386591a59047608e8109018e1b2c80b411d808204243568f7d0996188c30780c702e2365400d867127b6030c439815d03860ab47ac861f24e2) (ReplayFast.packedGroup 6 0x2d545b38c691aee23945cd8dd916563b0c04581b7018d07660ec91172671076600e91170036376459581d911c620fc0f541ef903a1b1435380e5178e153495641eb903a37c43f086bb28323f0c91a8fb5081244a458941d996ce2ddc4718b9b16aa1f0c38388c70116070c1f880c6838747a40cdc6e10d4e00dc338854d02c64ab47c3408b97362d5417c8e0f21d2228c452808b17f5031e25f808513c64a4c773880f204a2972045cb9b061a2d545188d1701162afc66b89388083228c19f8349157e29ea00ec01d00822ea4a3a93d28083007400d8041018e066c0e188b316b62a0c5b6879f1e961be45a38a3d16620ea41a38dbf14a2379c760863f117602842078f3c838700748db80408337031c5be40e58d4e236a063c0c7003a039402041718d0e36f2072c84311663ee2063c01d00820764891404184124f4c5d7401d808200745bf8b6911663f4a01bc6e10779007602087070036039400e8a2d17522d4c5b2879f006e2e640b885e3204a47a48cc80c716220ed402f92b7024608e44948a7312da107424981e1212a2b1409cc4b10499031e00d817123d2011491a87eb18aa168469c8177110a1b5c4944037803600745b280e516a61e7c5d48a2d0e0e231c01b8b1100be3814112902523d24adc6734037803600745b280e516a61e7c01b85e317f6346433c80c9246a44cc3f5820f1e55007607280410036031c00e8139163228f45b68b5b00be1e7c0b885e3204a46dc37c80bf1aa23b04274824c82e31b84353819b0ce20fe40b192b482730af40728843003a031c0208707003605c409c8c9b11c21b2c8919199088a06e40cd87390e1e4e2475d85e3114e3c640fe8cb9138206762e290888273006c68f91230d9611140cd813906f630a468f86d70bc6448c0dc88431e961be48cc8a5b01424e246a88ec10d0e07f465c8503211104e66148d1f0dae448c4218f4b0271066e353810511b619b433892ad086a0feca0c81690a8a152400a90231c3e1f044f641719086053a065c03f16c62c1c3998be3043e085c05240c781ca01041ef801b006e007415e80c716da2d6c8128045246a28f48db86f90e72032c9c440c788621c1c42180c719362c7452b8aeb02cf0cac95b88e10db237a4844919917d5031e0b38843204a30a40228d1f246a1b6436b87eb18aa22140bb8928803b006c06380e50082210c0b3801d193622cc58e401d94ea22cc00e41679086006c0a7cc9b25910516399843117c6083c1b88fb71f8100de218804100361b843538fdb0cda19c42bc80ab10721ebc17580f706e218ac01b40e58082006c5d780e5028a0af45d78b670bc62c4c5aa91e9174628c49b48ec1151a0c7c0fe834513a1051600d8b6701ca178c5d18483008a48d43f585a127a604361b6847281cb2d5400d8b6717460f7c38388c70dc21a9c336867102c605a40868b13076a039462a88db255a151400a82bd27a64ddc1788739243e06e448e40e596aa2d9c5d18a31061a2e6c25f87331582461c672890901ca1494493410d96aa3f6c05587eb061a2e6c25f8e6080832de45be82bd003601045ae8b090b422ddc5a58b75143a3d2c39c921f021904e68a0810d9a3e448c0dc88430271041662a88d7021901065bc82bd00822df2057c0390471010602085a100362d7421893d326ee11140dc8455080202ac41785e318521b5c52b8b4b16ea2ddc5778287204a1be45469089016a1a1c28140ab815e3f6a022c6bb04da08dc198404187be1c1c00d88c701560414218936516ba2dcc022820f06e244cc064826d246a42b402083c7012d011618687531a2e0112082c0ab062a031c5b9810516ba178ca3280e581ca229c0228d1706b63462082c30d062a0ed408288a30e6653945a98ba316ca017c1124139a332017c37c8700820b03940228e67097e2e92072c30d0ea6087c10b80e5014a2d4c65a8b64814b347c891884323fa06e405240e581162d9a063c2a3277502ae4898b7f16ae2da453a8b14812f0ff407b8e168083519400d830d003a10c446d87eb0ea220bc1514037a15a10c446d801b006e04e4397857f0bba167c1de4037a3560ff4811401d97322e845cd91ef164d006e01b8daf0082007400d8a79122d007601b8a8300362e4c0558b431a16007401b80ab1686006c0208097122e20743568fc31b9e10f42698b79018e034e4598c4b15f5031e40e87ab0a4e4e646dd8161253a19c47d092d90de502ae00d8097006e2a0c5c98105033a00dc5bc4097806e2a0c7a680371506006c020891716fe2e4c5ab88271a22006c020803716f22dfc3338afb0f22355c0774037803a025c63b88dd003634bc02080e5006e136447e80c7103a3ed46d3899f0c72083c3f1883f20ce069461b8cbb16762d04574832b0156422413985bb0492092c23386f4818f010404b803711fa039400e8c771a5e059406980c70fe603244598db31dbe2cfc574935f1635031e020801d003634bc04b8b8518ee039401b88fd01a6031c0b284d90e8630dc59b8341081632ec1b080c90c2218dc6098ee510821e1c5f787391d821be400985eb03dd034e0b28b410682102c6ad80c90fe62dda063c165134a2cec2058d5b01921fcc5b8403781ca007404b8c771a5e010401b80d3028a22bc3c38c3700622e1459b840b197638240b8820f27323ed43e084af04ce2d2c5c285c30a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130466f40a596e6029413692bd16ee2c241da879311c646648c3845708a6299c997870f197208744ed8f92821b07f412940a5a57a023c00d88e3088a114c70d8b210d760a62009c22910fe32e490e816d0025023e00d801d014a07b4086808f150504360a58ba916da2ebc5d08b470fda1ccc0868113163235cc20593bb17c6010c1b0410d86a61404086414b82962e6ca2e8c408297218c14485a102960ac428087ed05910ac6ab08b4085130e5c0a741ed814a006c0f6944317522e846479062844318646bb41ed814a0074280870700360d4c0f68a83147a2ea45b68baf1742323c5a387ed0f261ccc6ba915b069a2ee467284b90c9225bc4e082210b8a211415842219112367c194822083db0294a21414b9aee2cfa047c08f1f65029600e85010e0e006c0528a8317522db45d78ba10f261fb439993bb098246dc44187731daa32ba0a2c3a91fe104365d791b717522e8439987ed15061e4c5f193bb155207cc1668dd50ee63b5411081ed20e5029600e81450a021c1c00d810d26ca218c2d080a51f46399c92283b502960a244f98f44851331cc64d88e111c60a248cc845704ce1dd4387891d047232e42f18ec1001609320a5c8630b424d945cd814b26d6326c4719187063e099c38784571971029600d801d028a04341ef8501057202942d0812081970d0c65c40a5814a099c2d0886326ca032c16e8b9916222f8c997821701f21d446228ed513e612e4277825312f626d216ec5a110c64d9444188e118822af43dc897f0fa21be4a2a42c98e0e1684471919908ae220c66e8c4909822faa15cc3df0b42218c9b28b6917462d9c5cd8b13076a23848c3929315821f443e7831f13650a2642187ed0fe2448c8cc8e4308ae221c6248bea82970cbc5d18b9b15f21fe4399821d230e46243aa894d01b22682052c32f194602945bf891323ca2bea052cea7019602945cc8b1115ee052c70290cb043a1e5c25c88a30e6e378c1b140a5908648dc44283291c86461c052410d828a168408688b31936511a086c01d0b42218c14493650a021c1c00d810d16ca2e643a88883188a3b542608cae855722ccacb410d821a448a144c1450b42326c4598b2a828b1c1c00d8145051239bc5bb428987be2df443185a116ea2ddc5ae8b7316120b241448c4111c22af42f183ca851341bc56080a48197032c5b24145828a2de210ac431042905165be801b0b422ddc5ba8e6f028908568998371079e025a0a2cb731936051459041eb938207aa0ecc3970f15007600e8a8316f22da442481219eea238a037c43100dd022e5b48c41150501be91a86bb00bf0abc2d44045914e49d4610401d803a006c0228b6d00be076403782ab0572022c204881d16da07bc21892ad0bc62c6484a8ae3042a3ed41078120842b18aca0c84d10fc20c4cab891a918a21ba42d6861e8243353c7f8406f83b2007402f8743003601145b68baf16b61e7c51e87c3118e0aac15c84091da62bfc10a8b470512178c2fe8121163235cc0898cbb1c123acc0688ecf19aa01ba090c0c90812008c11a8b31075234146b5848d02422b8a144c81d00361a9c01b86e1051219c4a0c81932201085600d8b6d0572102440e8a3d0e0e07bc10a84310bc6409458c8d73212a122c24683291166046c598896d126a333a15cc81d1f86039433c8fe68557076400e805f103a01142578fb50ec2083c3e08235209e2c6435d8fc3081222cc8818b3083b301145be405f803601145b68baf16b61e7c51e801d17420a8c0ec8b470556112c22490c318761fac1148b7d1436017c7278b190bc60a22155c04503b22d1c00d82a317422db45d78b5b0f3e28f400e90c30e62345c5be82b918fa1e0c27481f305561fac51e82890c922c6402f8a1a85732df43f58731147a21f46d18e5309d22c6414482ab8bc6393c7fd8a1a85131a9c01b854d2b4909c61d48dbe83b3006c02282a316da2ebc0ec8ba1175e2d6c3cf8a3d21861cc463e87830fd6200c4008d1709d20854050820f03e618fc68c80c91bc644cc58c41d980360a8c5d08b6d16b628f41f881d916fa430c3f588031002085405a844f1fe1085602f8e4f1632178c7ed41d996b6006c1518fed00362db45d083df147a231c59883a921861cc4773880110fa368c24590e90ee245c445c4045842a0a24022808b9166320a022c289003a076440e8215011607bc42488b308a6115422b870700362c7c58e8a0d11c21b5c0918287045225b41388045246909c63cf90251446450402f80a112521d1c20e8270851300740ec821501163a4c00d881d08aa115c222870703de21244708b4b143a2d7436b879f204a386c09182870d7625b47e1923508122c241da805f12521d1c138d4ff0925076610a808b03b2114c14482ab061a22cc229845508ae1c1c593827116390aae00d92c885130c3422a8457109209b41448b4a853310c47bd8fcd1f0d0a265b9870704e312fc13888e11876247213dcf63002909c62f18c2903f2238472786d7045224a450d888484db006c5ae42658dce0052112c1610ce108560ec88e284231c1c52e420d8bc607e41eb8465091a1a1c0c085fa83d7286c0f541f98bc63bfa0f5c5c5125222220ecc8490117007400d81d91682022c40e933b1aee20fc3f094191f6a083c65d8b13018f08d43e0408b918e006c383801d0f8607645a08209222e) (ReplayFast.packedGroup 6 0xd1c5a3836916b607bc57181ed0c5a329c57f84e70b3239ac30f80a5094a3ba491a86911c9e3a5c38c84af026a37720f7c7810e66077c0f782098ff2334c60f41ef814a1d042f0419d8e661fe40ce41ed879e3a5c96a41d98a72171c06d8957138d068e2fd8e7b209504f60d1813d2511068e09e952c833b086c3a9413d803a0674367813d16e1067600d81d903de07b40a78d2f116629f40b6819d11c645043c081a2833b05b487b8781033907be0ec86d30daa006c00e81ed029e231c0e1887903de22cc471959708aa114c4198b27053633320f7c35315723cc445988df0daa1b4c4298d7b1652217c1438ee70c6a07bc08f88ef0f9907be77386d30daa081c4e3808513c62b6c87a8cab0292203c6e0414f9b5a053a04ccce5013107b60ec86d50da62dd45b9946510a61e0464d87732712282c18f8d770f660214666897f132225e417d8e6b059d076600e813d003a2dc20e1c01d122d0706358873e835314949f141a38e621dcc8c388e3063e1ecc378822327c63abc382419d90be217436a88df230e452477385ec833320743f187e114ca50647da416d98de282209fc4f700290076485801c820b0d042059033197502de11c828720de1e044e982231eba04fc12640ab8c7e0282052c7eb18e21d440bb894c813f1e045b9409995820282045c5e30d0e4f82044c781151901be3c08b0e80d32d943998b62806f05a43738670803b027c459808b003a22cc04f401d806e320c0448db3003a481c6208b3109022bfa00ec089006e36cc00e8069013e01bc40e862900361ec46dd80a527321d842048dcf11b242ec10784cd1c6a066404c8bb10156344c8818ef7163102ae5b38b13158a2b7204cc0511811022600e8069006e01bc64180a70f62555c620911280df00dc641801b011201bc6d98a2327a628f45b68b3117522d1c58c87391d82178c0ab408999060222037c01d00d2027c01b8c83003601bc9e9807196da2cc45d48b470bc62a92037c2351bee1ec400d86a70dc219c407b925d1f7d00de04f8069003a00dc40e806f02da47c403888b3088501c605b81ef00e23f0c70d86ba80e34ab421a84d700e21bf44f34037813e22cc01b819d006e00742808707250616843c392a113e62ca45738c9d2652448c844832b0b32115c6f48bea806f026404f8069003a006c3d880ab16da2cc45d48b19067e393435386e1006e19c40b189ed09ae38d2055d28304ce0264383801b03b21e1c95089f3141a2ca464e8bef224616648cc8457123a32e42f1800b0155029646d91c50ec5026600e809f0c5201a42808431014a0264082819d96622ea457f833d26a904162d081050f0e310495b9597192e115c22a87391aa20a6c11c87d7093e56f2082c5a119362caa04cc43100361ec46fb82351f7e03dc63284051d3a2fa463580990416005414981c90c3e145c1c98e170ed1027e5bc809f16f902de40e87b11bae3baa04fc09f016d039611088e4813f01a404f881d003a140438381ef00de05b441f8b7711c611140828e1b0f621c0c03a8eea813f027c853801d0a021c1c1368b7701ca2dd4421810504ce210c2f1837b23d2466447086d7047225dc39c87871d8204343ba41678862295a082c7a102ce2bba072c069214e0074353887127a61114082923501ca10cc95685d309ae096c2a2858683372d1c053939907562c620b6c81d1be21f8c35d899f03823f0a0a5c9f3164102ae62091992b2e450411c824d1d810296353843101563f6c2008e9d1c2e20c46358be9003e15643374069814a22cc034408fa3d241548cc8cb880d301a4045cc1b011501a605288b300d20ea4047839b029600745988a23074a06745ef88491f7210c491a81ed06e101a605288b300d205b45a38ba100362db400e80a510c618a459883471a0a03f40cd873118fa139c30f8c1d0dc1066e04780a5003601a40b68b47166236fc6828ba116da052caab873110962d1c1a38a3d114e17942f188bb12461a9c37080370ce206940808b190a9a4f6c57184bd20e201e20b6c069014a052c4598c83188101a605288b302da2e84398808f014a066c00d8b6d10c6052c5988069155234cc6f38aff059a1cc42f18a3d114e17d419f83550bc22c6457184310db608f2034c16d1742007404780a510c6006c0a58b3116da066c28080eb0e62178c51e8707114e17d419f8349163201a422881a315fe0cac79481a90921068e21886db22660dc406483cf074e2b8a034c84b0bc622640d18069079a1a1c25c865d02f617fa0b6c08f014a066c00e88630296140438388b302da27cc593416d803631cc8cc92b723d208a44e0823912ee21244718453163e1cc463c85e300d205b4453414b814a052c4598dd882972e6c5d780a503860824634801b16ce1cc44598b4114622cac41d83472222052a0e1c0a5011e066c0e186d7051223920e1c1c3014a238c144c8b32671070e05288631166070a0f5c1e12429070e59593391736006c5b3801d014a18a404788c703860a240f58af885331244908848c85133ca412580fd18f63e0427386cb0c3d07ae595933907be28c4133885f0e623b9c14380851332263c196848b21d210ac8b8833f029722ec45340a5814a2df2034c229029601a40f541ed84621aea0cec3d51e120e92052c0a5016d05b60868067033902960528b7882970a1c11480b51436)) (q (ReplayFast.packedGroup 6 0x1e41618223164e2834378817f15ce08c45de823c82ff05fc1098d16847b0b0c1338231053249bc2608ee884471b54369831f045226241d48481065a12440ef870c831b1cc43b68271164d02ae4a88353114622941a3834f069a2c9c50683cd0972070472795a501560632110cb1b167a28441d4873108c6239436986d51f1a3b9c11c863503de229c45d90d283df229486a803882cf2c9459d83a9028b0d1c2318113a2222972052cb61163e114c1d48b3528da397c5308ed91c1616743868229028901c640b8133086248d420286b30d62555200bc68d002d001e03880071e1501c67c8800780e2001c052801d0036059c0f78b6d17522e5c33d85e3168e17ec89680c90e723b047598113069e008c57f878f26524294695865b1e66036c29c8e9a83df00740b38259000d07665b08d0b1669059e0ec800700362db400e8b970cf6178c5d48a3d00e20f7c0528ec1225a059c58c90a50bc6196c0d1853b049a25920b3c5e30cf617ec064912d17523b0451e83df06f6059c218924722662bfc18583c70f1e05345719329209619847b78a4b0d9a0c94233900683b30f7c00381d903de082e33d86cf164647a44b181a38bc6068a0f7c071000e00746cd801d11662a6a0ecc007003a006c5b08dad1af101c6003801d003607647bb807083db2d8458f8e8b16690766003801d03b22ea45c791751651076605280070386209c3a1801d0036076451e8b6d172e2cc42f1867b075248cc2fc85fb0e723b0425780c90bea0cfc58c8431246a14f4899830b032a2bfc107814d0d8619842af853b0a721a7449d41d9800e007485e9498809b2d848ba8b1e800f0134459800716e9013600e8007171e2ea40e188792b2e2ca46bd804d167e3ee4634920f068e383c3868229090205160ef89890531013600381c31752565c5948b75014a0134588833f0446120457b404d800e006c0f68b64800f1ce400388b316fa001c4598145014a070c00e81d91a5e55046878a1d0d962c24105885314160c7c22281b91e322dc457786d303521e3c1438239016a2a34800893300990766003954103860294413801d003648d435986b1203601e47d682371f8211145054007828a02940e1801d03b228f45cb8b31075207bc58c81a9116a001c0ab8b46800f2cc41d4833f229e28f4110822315fe1e3c5428481152a34cc2288855050e08e42f6863512ba34ac00381028447209c15f87ab1b761bcc2548e9d081223646a785851dad088659886cb04162bfc3c78a851a6606dc2ce86de8417209c15f41ef8386029441381ed1886555a0f6c1c3014a209c91a86790d661ac403c82371e5e49ba0ecc01d293207646978e5b0daa1b4c0b680a5028a070c4138ccb160206a4429831f1f7208e4333893315ce1e3c54690010bda013620e8a9504320c941a2827914d2274402641d99cb60074a4c86d3014a070c413874310f2231c4298a0b1f7211143928833246a3c644f1829b0d661ac43e880790586204a0a2c14503af006cac94145803604f65b68b1f08a6516a095ca830d9e306c47240a5814a2a0c0178b7911663f5a055c6790d661ac42fc85fb00f20b0c75140a5803604f45b6801d172e2e845d48733147a070c05285e30cf636dc0fc88a70bf217ec25c80ab1a5e2c640d4812a815702cc5cb912d0cf6178c43c8353015645bc695865b03b21c42055c0b317422e5c43c854f0d9a1e040a280c916b628f409a87d901562bfc0e881df15c60f3c62c413583ba061c0a48493091a270417b822881571ccc38c81a70ff2334c3a940a5803604f45b6801d172e2e845d48a3d014a45bc0558d2f163204ae3c0809981322b043999187025502ae09e80ab07523fba055c01b027a2db400e8b97014a45bc5d08ba9147a070c3c08ce516fa04d45a381d711662cc46418aa71dce093c05541d78e66229c1a38ff0826b2db45d0878119ca0d4c8b78733147a21e446383df03ae294465a83690ff2086c45c813500223ba20ebc3df16da2e843c08ce522de1ccc51e887903da075c0ef8ae303de2bfc7359329014208a44be89ad10aa05fc3b982a10b2630320f6c3df16da2e843c08ce506a645bc3998a3d118e1c5c10488b3026a069c9548b30831b229c1a78f78814b04f45d0878100362db400e8b9717521ccc51e80a51a5e2c648c381a915820264095c63f114e0d144a685fd06b64d6a052c13d16fa051409e8ba916fa006c5b68ba10f02339400e8b97147a070c05285e703da2d1c0c688b31662341409581b702060f5c4ad418d827a2ea45be801b003a070c5cb80a503da2d1c4528b6d17421e046728733147a077c104820b15fe4ca410d8691081e3d9406a8719092612340c6826b04de1ee41f482050de1086e2f385e5014220f44d6863f184205fa105c01b003a04f45d48ba10f022e5c0ef8b7d038602940f68b6d19ca21e413388b3168e28f45988c8326ba04ac14c83d7131507b64528ba10e6600745cb801b16da28f40e1887903da2b8c4598b3103de329c57f85990902092c22788330de20a6c109820483df10c41e793cb25aa0dc407686b1192507b61ef835316da231c4598ba10f02077c1048ce5147a2cc49ae81ed026a02d413384810f66329a0f6c1df0d22035438c83a70f3904d645c8117261502965b68ba911662e8439988a706a61e0467286cb147a2cc42fa923326ba) (ReplayFast.packedGroup 6 0xdec6fe90551646229c4a880b5068a36a420e80b7064a56ca053cd0b168501f603e8fed009901f6026800f0036564c052801b003a003c026959300fa06ec45983f480fb001c00785e3003a01340e18817086248d433c85fb01920dcc1e38e8e80e3257c081404d80fa001c038800f0386007400d804d16da2e5c2f1867b0bf212bc7e2809d8f521eac4468198809b01f4007801d003601342f1809d014b342c105409d964a2c34229833f2476238c3b688a680fb003c00e809d0386001c0388c53074a003c3e18879003a006c03e8b6d172e2cc457f85e30cf617e489684af1f6a3f14107877d0f52092c5ad827504e6141428483210ef20964388407d80fa003c0e1800700e2314c00e83df253e23943678a9680fb003c00e801b009a01f41058b2480fb006c00781c3000e01c462983a5003a013461485e323d2205c229917518d22cec57992352502470433c838120221e3c18f85f911460d2c1be8287092e0f32038c00f0386001c00e801b118e0294038807d16da2e8459885e30a8501f61ef807d03da1b3c2f185d0814b288c3e18879014a28f45b68b9717422cc458c85e3259a19ec6c5833f01b203442b985f90fbe10742608939014223c43a940a580fa1b3c5b08b8d164a2c342f1810880e3003c00e8071013b04ac5c94071801e00740388c83168e313459d4071801e070c0038817003a006c21892350cf201c404e8b6d172e178c69585fb15c6032489993cb2a26101465681950fca1b0a04ec071001e007400d807d809a4494455942680e3070c0038817246a19e4218800f0f8621e400e801b118e01c451e8b6d172e2e8459885e30d9a1b441d485f90bf62fec26080c922660dcc09a820f1bfe24e477392151066077ca8983cf15c501c60e18007102e48d433c800f003a006c36786d70db228945b08b8d164a178c3988463047207bc453400f800e070c00e801b001e01c40ab809d014a189403e40a59166055c40b87ab1b764cec9cc876120264a7411984cd0a4e154c359816111b602ac83d81590dfd01f60e18007044201c6003800f0386007400d8071013a029456f8a2315062d0c205807d0f564e641078da4814b006c0e18007102e003c038809d003a029431287ab273236ec119933b0ec21334809852702c202ac3658e7503362cc2052c01d1a5e36cc64181c310f2006c5a38b1b14222cd459d90d3070612048a78c990da61b5445d8222813b205c05387a91cb21534a0c95a51da20292007c09d1e1602745418c1b001e2392038c1c3000e205c0c680070386205c099807103824ec463541c1a55a100c15780a511b5003e04e8b2d001e2b7c19f8a2318362a0c00e8b93000e070c43c86cb0daa07040388b431896102c1f6848b1aee0bfc1628a450a8101c640b8133255a3d84055400f813a306c54181c3000e01c41cd83a5001e23940e0c6cb0381003e40b800f2b4a1acc5dd4071813a2a0c60d88e5013a2a0c0e1800700e22d0c4898b2d1836006c58a801d172628d440b86cb0da61b540e095a50cf21acc03c82c302ce3b6411480a1098217e445d8a98813b075c7f6809c84b3167423441d78386001c04e825b03ad08f60d487310f021c3c8c3823d047209642f6425b889a08860ab932083af070c003809d02ae1f0c43c801d03ae096c1108d2f04d6189473a8e0b1db2059c63482671f1a08a44bf8989020a0a64587870b1dce09ba135cb3d1606284477391490f02461c634920f063e17b2110c1d704b6070c003809d05120efc1e0826b0736001c0e1881711ca1b2c6bb883f2052088435986b111b201e41b8823110da0c9a135c157102e2ba4566840d0a9a09ac365847711cd0a261a98157102e4c8473a8e0b02ce3b6463486cb044219e435986b100f20b0c962826f8452253c52687810e62169c05091cd195633d2072c40b01c909ae35888170441096e04e801d2b4108860e095a483af075c04e4157902e04cc0ab818d8d6204da0abcf63255a1004202846b055e005403c85530d660eca055c1c10ce202963598078813b001c3e181c310f2007400d88c7014a28f45b68b9717422cc46c583a90e6202746418b471dce2a9c530824f02ce055c0558eaf0175059e0ee840f091902ee4a389391bfd02ae398863f123e27746ff87550982203a04ec7310752362c51e87c310f2231c0388b19067e06a494a85f5230e229c055809d0de218fc49c856b089e1fd42cc8c3081570ea419f8381049e2fe41c1929503521cc42fa88a7013a1bc453689392426256c492890c814b001c3e181c310f2007400d80ab0176320c0528d2f02ce36cc0b68fb9241e31a442f8287044225fc0c68105114e2c0445d8380847b1cc43c08d3d230e229c378828684471b4c36a8123010a257c4c7829903be1c2c76485fa8177001c0e188170266006c00e80ab1a5e05b4111920f017608f422a8453228234f411c8287164e06a43c08731230e1bc42f688a704b3087c619824c847b205c47188e5107e1b2c814922b20461acc76240bba41e05b45b18b1f1bfa2c1c2298c99063e3b9c69e833f199e452445388e30d963e3405d8671016a131c33c8caa84472c945868453063e0e8c52e40ab8386001c0388e65003a006c0e18879000e01c40528c8302ce08847dc818d102e1b2c18f8f8d01561b4c36a8207136a08a44c488a70382003cad286790d66))) (q (q (ReplayFast.packedGroup 6 0x3600088fd0019005e3c68b48801b00fc007800118ee0ed40038b8500fa178c33d85f9095e4b34068912d035204aca7280a70e8603ac40e8639002e498400640178002003c63b812b076a001c0538b8500fa178c33d85f9095e1d0ca7280eb1f6a083c1af841d081232ec40e86390f864b34068912d035223745958b41229e467c00b8de7128a162434d8014802f096400b87130e22164477440eb8bc619ec2fc92cd01a244b40d480eb24c21e1c006c00d114d03ae59580eb174504ae007800118ee0ed40038b8511ba228c19f8341068605040d492cd18520d64458912d0cf62cac930812b0f0e4dca0a0c001001e31dc19f801b1bc9001e00080070f4d04ee36884ff0e2504d64ad828702063be2095c5ed08ce46d2075c33f225a19ec9878c290bc63b9491983cd0632256c4b281031dea417c02d81a2814f000447e800100362e140078c77014e244c0038b9316d2218c4588b150cf62cb45118b150bc60cfc78f80eb0e6228d468a857313e204c479a85f90816286c4a687df12fa093c1528204801b1cec39e83cd001a22644d58feb11f6131204cc08b18520262067c08b019e41bc06cc8a701570d144a681ae814f00fc00780070002006c05580311a5e31dc5c2816d014e178c06c8b8d07422c9c5cd867b225a49848a78f35023b08e4084cecf1f2a229a06cc0a70bc60362053c86316c22c7c5b18dfd16ce029c08e81750359036683780cf114e0cfc5928b2b0cf6381453840cf914607e44e9906f0e6a02de6f186e506c502ae0008b85001e31dc00380ab11fa34bc0b6808b016e178c0678b8d17322c9c5cd867b259a4c3c8968ee52466498479a8319079a08e44ad8ec91df1033e2f188a70e6e1cd40e781f913a6378c96640b782da0e8419f8d8701322ca2055c00f000e000463b8b85003628645b28b6116c602ac47e81c716cd02ae5b28b1f037a2d8a053c21f083a353a052c4af1441003e00088af001d016e366874c809b0f6c7d5400f801e2de200ecaed270a31fc556400f800222c400088af00022e1403e85e3001e007447f804d16e219ec2fc84af1f6a08d4898404d80022e1403e85e3001e007440e88ff06a60f7c2189235233e433c34d83d30cf2419c00a822f0bf61f842a88547015a032429a80791f7e05dc08f80db129e25848844047971e2c945528b3a803b013400e8001170a01f45ba85e31cae3b0200ec0a700fa003c0008b85086223f45e192cd019244cc1078235003a2e8c5948af70f0e430200ecb7719d21372007c03f000e00040078031170a006c00e804714522e345cd8b63164e146c59e85e30cf60ea41a392cd114e0c5c2fc912d24c20292023c01d000e0004007801b0156011c0008f5700022e142f1803100b644b43e180cf24c21cc405b40cf8a862d0205bc5e30bf212e42fd8c2903f2229c1a381ef12ca26ec73d8c6080b7178c02d40ab803a001c000800f170a006c02385e30cf6016e59285431675011e0188353170a28645b08b67163e2cd41d48347008d0076000805b00390296451849d0bb5016e00088af00fa00040078031170a178c05280a70bf60324899820f10c6178c2fc8c2903f22fec6ff874516ee498440180cf00b61dca053c00716e1029603e8001000e2e1433d87a6813b17d44a6407d84da01364578000801f0004458800e807f22c4000400f800223f4000800f003b22bc5b9400f8036001c0008b8506a6003c3c9801d0bc630a401f83df245e050433d9261009a2ca46bd8523225a0d1c10690cd21c60a1a026c7930bc619ec2fc84b924c21fb48ad834f0632013201fc01b00022e140038353001e1e4c00e8c2903f2178c01f8b8f165235ec59f92cd225a19ec21880c90bf2498489984b906160534330853f137e26ec10381ef219a438a01fc01b00022e140038353001e1e4c00e8c290bc635d43f68cdd007e050458d92270e920136423912d047100fe003801b00022e141a9800f003a178c66e84b91aea083c39981f92266032496685fb164a19e434385f5215a48d441e821515e5007600d800700022e141a9800f14322d945b08b1f0e6635d466e92270752083c00e847916690076257801b007e2d8450c8001086244cc1b8801d246a19e4a1d8d2500ee157c2be8ca116923f941e784e102761ef4299401d80362d9423d8215262a2bb2007cb9114622d9c5d18b2b0bc619ec39992cd17f648cc2fa88a703f217e40f784b9138a0f440a4895524ed001e47f8001803600740e18007001e01f40008b93162a2a0c02689130d9e342c5a1881711c2239441f8445016e0362026ca8315be2e4c51a80a707be19ec36791e91e6a02aa000c07d003a013400781c3000e205c00d800116da2e5c2f1867b0bf212bc052809d0ec102965b68b971632178c33d85f9259a03448968a3d1742010c65d80a50157178c2fc84b920de2a3c0d140a5a14a2e5a000c01b00fa0074026800f0386001c40b800101561b3c62688e1088a20fc05b80d9014a076206cc9eb179d02de8098e210f560662055c01d2b420132000cd2f2b421b3c62691e91a16082c5838b6300023cb469587131c820774242896312a21cc405588a51abe0d82055c65d1d9a229a000cd0b04162d8c5838a190d9e1a0433e80ab114a195432989d3115202d400091931c8102ae33e86811a16082c5b18b07143247a43679363189a) (ReplayFast.packedGroup 6 0x24e2084c0011f2615bc3988bb50e1e486c9f88ba711c2238c73587ed0372042448e40b7800202da0d6c4151e1904160008b4528f204120cdc80523a5060e44888a682db05b4043418180022d14a3c8341081635dc73a8e53213a0be45228989047d05ee35780a482ef04bc26441698256146206ec06504320c9454a836709260d140f0927901b904c68f48130821300048f48a39021205a420f91771a520d7c3aa80b302f606044528343218e123432e849908aa1b5c5484169800247a451c8939014204c6460952314b504260008a39021204ae0c4818b06cd042642c86a0819f1b3c6c8404383161d4c55f82d30a310096012804316d22b7c489800117ae2d7a055c287109e312482140998bc60422047ca8712e1010e000802501560004047812b0002010c012808f019e391c3428d5d14622e4496680d714c5010e6978001004a023c6c18b95175a28e40678e47230e178c33d92cd011602640fc92611e6a17e45388043097224b483f8319082625944dd8ea0819f000458b8b0d21e62c4a047c001004a023c055cb0716c62dac5eb8b66811f0004012808f14522e7c5878b9b27a20ed443188cf0d2e1a1434c8b851f0623dc5358a59063e3ac448d80b50e1e312452189750e7a4224129408f804a1c1c431808f170a31dc1da912b00022e142f18bad0262033a047c00110c642641da8c73011e2f5c83b81ad175d023e000886321320ed4639918723f22eb45da88e1265e238c398831f0e1e114c22b891d0026023c1338182804b0004055802517262d7c56f9143162904ae5cf83951a6902ae697800101562dac0128b6116c62c1c50c812b00622db483b91d51c2602d4907808708aa24546458286815700040128169015651345cf40ab800200940b480ab170a00c42f18b870c1a02de20b88a6815700940b4817720ee02aca7280b70f02066a0bbc00114722ed45ca831f241e08f2055c8a3114a1e0405540b791421cdc39a845f016d05a60008c77162e28245868b0f163233c4347918b1016233c796842514810096482802501df00045418adf16be28d45bc892b01dd02ae8c388a720ee4644055413582ee38442148e1d0dc2233c099807e804b00945b18dfd160e04d40b4890516d905a60008b6b0f02286483b870f02d222947038a41074656520b4c8a7067e565209ac3b5160d0096482802481b32874531404f8ce201160b18e1d02650096012804517422dcc0008b9f145222cc5358b2680971b8431485d90e5e523c3384045804a013c0228731026a348c63980d91a7e461a022c0011a461c1c43c8a3916b2303c3988d17043a085c10f8045114a29b431f8067125e27044848a1303162b14025413580de1cc4691919118e603648378a6d1695013e3c08025009e05a409a83b5035e1cc451e9187203e41dc8c880a10c7e06ee453833f1fe106be1da8c7320ee06b6398910b0e1e248209ac001176a0004398878114720ed408f91870e1e06b445385e70de222cc59783a3026906b600081a9867e068e4598b2e82d3009402783b50c7a176403781690efa4a640288e250df614cc7f485ab09e2138c65485830e5e227c21081d104fd066e8c380d8830700043988a3915fa4fb4619899a809f00940cd88b314461e042808169000228e45708b2f01ae1e04398833f114e260c8c385f50bca368431f821d043e0c64497804f030602fc3ef8abf0c0105a66398168833701bc3c08c7309f205a68c3873101b341dc8c8901f014218fc06c406f80022dea012c0010e0e21e458b8a09161e2c642c6806f1612009458284bf02d24a4c3f58809279a066c08f862b14c61b844598a231602068c1339141232e29740ba911083472c04511811f15ca380caaf824509ce20fc581861f245640a4628419b80022c14037858d162e487c58784bf2526345c16a8a09159222cc5118b01096a099c0cd88a5220a290434c80d51b09066e5fd88a7237a0102012c001161e2c645848b17141222cc5808463221600940b4818d1b72472c16b919703333aec050418d9602288c31485d916321c1c3708789228238744718a5d107e44447628db2804b0004037858d162e288c3878b0f22162c042808a09159212d41338c992136465c0129535148105d63aa929305aa09520b4c001161e2c5c03793cd2216163450480f524020b6c6ff88cd11c623843b9869905a61c120acca6b163d055e0b68a62829b1e645a4412b800204aa0a0c66d0aaa408a095cb6b08420a9a075c001173e03d45ea40d18bd217ac1e683c90a6e016c454401d803a2c7a053c23911222472052c6f300f901fe33c867080fb1e543388169002900fe59e8b35196a2cca00dc66d0ce202a4a2c400f84720a1c18c80b50d063cd2003c5e316b9000600088fd000222c4003400d8fa233143ea4007801a00045c2801b162a003c63b8b2d000e19ec01f807d1686102c03f407d807e00045c2801b001a2c5459680070cf601f403fc001170a006c0068b150bc6029c0078c770bf202946a7407d814e00040078c77001a00fc40e8fbd083a0f7c3e18b8500362c542f18b2d067e288c003867b1e3e2da43838a350e86231c2fc85fb095e0d7431c807d16ae12ec25880b5022e31746f189850e7a093c10282a500fe2264668407d814e20743b0800f00022e1400d87b1133e26547b685771e86457c361403f9f46)) (q (ReplayFast.packedGroup 6 0x2a4c8e980a081f70a9407d42f18d0a178c65b8a62810f2c44acb808683ab19fc0ea8dea827737ac33f813b1c010196178890500c90bc600982f116f10bd6351827b806e01144fd827a85e3004c56f88b315063f540ee42eb8062075a032c1d700262e4c0ee81f1170a19fc032400180021b1a173c0010b010b960008d0285c3000432542df80023a2216ec0011bd90976000825c85b300047a742d3800227fa166c001132d0b260009544834300040d042c780021baa162c0011ee50afe00087ca836300040d842b9800237ba12fc00104bd0ac60009416854f000489a42a580021cb2149c00119850a260008bda8503000451d427f8002303a13ac001058d09ce000860c84df0004321426d800237e2135c0011f5d096e000927a84b3000416c4255800228ba129c001072109460008f8e849b00046c440fb800203ea123c00108b509160008d7e847f00049f8423d8002507a119c0012a39088e00093c08443000454f421f8002521210ec00128f1085e0008bf0842b00046e5420d800228e2105c001122108160008ba683e300040f841ed80022cba0eec00116bd07660008b1683af000448c41cf80022b820e6c00116d5072e0008bac838f00045ca41c380022ed20dec00116b106ee00086c8835b0004220418980022e7a095c00115f903460008b44804b202c7cc4013802600945b9408f83563c6a012c8af0002004c5cf8b0f01a22e6c0028b3d220e218c51480250bde2e8452c800311c22e64365808f171a128c8cc8bd50cf220140e080eb0a3201f433885551e4204ac0b58e43041e0e2a047c00118822e7c47081b9220e28a469e8e1310ea521c05f9031060226c4047413580022e7c6f58b8c81d71a8c33640d180262dcc0098b0f01d600043e1801310f22c3c5cf8a2919662f542b888b3164e17dc6aa818905aa29da05bc8e1155e232a036c06d204e237c1c0406580620b6a009c001002624640008065006221e4398878118ee2e1400980250bde31cc09a8b95174e02dc56088a501a2107c0ee801106be124c10e8217037a0cb2068c001170a1e043988031016e22945d38ac110f203444588b2f0ac21fdc05f8891042e093c6f387c7040903463c0840b1976004410b80d1112205cc3fb80be826b03d46f587ad171d01960008013121e000400980250bde1e046398065176a2c645cb80051c2647546598c27168e19e433f804500b219c42aa8553026a1bcc00a81cb039a279c5ee413580022ed40028b4708423d8c15a8b31080e111471c406580021e043988065162e2c3423e920f00cf546c7634065800221e40d68b9500ca04d45bd40658f02486c398870f241e08a44c48287132608e40328067083e0774914821d1a8a3e4c1af880f049a125c54641358f02486c398870f241e0a1c4a885ef026a107410f92951b5242041a28ff7242904d63c0921b0e621c3c9078287016a2afc65587810e621c3c09a88a50346114c471856313ed068e00081a2826b000409a4105800251e45058104835b21e40d68429119e00cc10e812a835b1e04398847d1d8e115c04341a99c1e094455441838d56206409b40c58aa619da009c0250bde1c1c0098c770f02031463981a9030604520d4c01302d322bc03740c5920a004e0008707004a17bc0628267002605a4431909918e6060c0198bae83071cc483b87ff1aba0d5c63388cd157e085c0c58eef155505a60008013018a1c1c01285ef0f021cc4639847d02d22c640028c2717aa32cc5a388090cf2060c0228519006e19c49068f8b0dc62cc4140801483071e045ea88090e6211f470880bf16fa188465e8217112206ea0b4c87904ce00ce3c0921b22161cc423e81090066115c7fa81339b2e0a62084c7810e621c3c90d8ec7010a10944c7871b119d032e027841b1455013e83a87810e621c3c8858a410a3e289a009c0010e621e045da8b17147203141338707004a486c3878109009e2eb48fc8c4118f223840dc84530196004a027c0010f862c5c43c813316f605a435186e1009e06020b4c0010e621e04387921b162e28e48f48239112204d60d488a682670004398878114720d0c10b90a913a60d7c60f8755030e180a084c001176a1c3c51c93f111c2238c0dc823916f624744598b2f067e379c0c140c5818a042494c802502662bfc10e8cbd0c422df2099c109018a41dc94c8c7302661c1c01285ef026a41a490d910b15f2087465981c102d104d683b929918e6001401281ad03862ba409a8421213a3b1a0e1c6211f9d06b683b8aef043a3f3c3198e191d8e38bc56940c5800204cc0849299004a42645048b190b1a2b948858a89279a2c2431081ad03821a8c06241c19d7628cc05041ad96321c3c9e68ae5151228244598b01228212d464c8ff5031a1b644ce413382121c1c01285ef035a04ca0dec891131906be050853712fa12820d6c0f526ca4a648658a050f5a2bda099c0f516322c445729201265e23845858249048e4a4c52a88cd1822238c1f189b2821300043988bb527da2bf458b8a3925321c1c01285ef19d63e4c90d870f021204cc5d691f9198e310463c8aad11c2125c0dc899b002504ce00087c315fa4fb47c9856f0e621c3c90d87eb162e1c1c2f78879035a2d140d791e916f61a8c37081330ce106be10389e5101e107419292151b5203740928278835b000451c81ad1df6) (ReplayFast.packedGroup 6 0xf4032818d001e06f415281cf0f1a239436b831f00da08e2007c0650f56108465988cd0cf21fac7b8860f06020174060861e800307c4032882b0f52176401a803d0002076410081cd0bc608340d280dd1166073c0f68cb7067e1a1c56288a71d9e107439e9055063e003a000c1f100ca20ac3d485d9006a001401e887901ae050c00088b30969050e58385e30d0a28243a180dd11662b2458091bd0bf2233c4658ccb024b15bc2118a7681af07c4032882b007a108409288b31b723af2000c62910561ea42ec86ed03ca043c397861f0002068406b850f0a2e29943b241258c5220ac3d485d90842233c342817681bb18a437681e5021e0144397800101af402cae48142806b00f40f880350107070c58c8421119e19e43428b6d0c4222cc30780c9050100d6002803d01ae00d450481d9160a0c7c0418b071b72409421181c0810707c403281b5010500d609280d7000a00f40f8806504020bd4383887902b2384482a822d280a0bc457680dd16920b14210831f23d200d4344928b050e13a4456422d836a108418f8b4d1d7e0aac47b41b58c4220547c581b52456078e4618eb717023bc20acc707023e056431588b7058610844678689169a074618f81c0836b3e2c391412581ae00f40f88065024a06f43c69055063e47a475d823912d226240ab81cf116601b68f49055041a0a940f68ccf11ca0cfc07f8ecf00d9055e133870710f2047c459818d054a07b40e68299067e3c7c0f041258e0e01943a1887902ae06d482a940505e22b445a482c51c5e10845ea831f0f1a1a2411481c1134627048b282d50b920d9c0928e14836b0194310842103471eac46788cd0cf21fac7b8860f0c1636ec77884db0a4d055e0328879023e22cc0c68157029d063618286b50d72149a06bc00507be00f40f880651056035c50481d9160e054e34285e3119e232c2118425063e41548f480e583820a1c2b7856512c64afa06bc1f100ca00f40a980d7116603ec0f88065105644ac75e40d781ca099c41585010e8606340e681cf040a178c06b8739196e229c3418343068a0cfc2fe831f20aa47a449d8cb9092e1dea0c6c18d0d0a178c65b8a01125622cc565418d8bb21ea4415862902ed039631487a90bb220540728f8b25b21f8444f80150b4a0a142984177943238446598bd5063e3aec33c86890fd62a4c0508b65242a4b640e886e90e5d054e03281f1007a054c100806503e200f40a9811f10561c1c0acd12b01bb28645768421119e1a2418f91e901ba07020a9c82b0f5217644598e2509ea00540a9815902db0a94505820482b344ac0a74153902a4b620a7ca1902b1041601a8049049240343bc400582da00f400281c303b2034476c9055020a47a4715411d8f1a2cca002d527000903963d48c4e800b0c1c01e80650e8621e40028a0916320764581844d18b63fd4344818d21c10016072803d000a0834068821d068209b470490551db239d432c81530239001601e887902ee00140a74177aa6607c485080c9116636cc1b0414f94220bc459a40e585fa070a043c6cb22b100f60f8806501ca00f40ee8a3515be2a0c4958b2d1f46205402286c521ae318c00a908f1ff200da03ec8cb0f9e19e47ce403d81ca00f403e8b6d16fa07c437081c3163232cc33c8671008a2ea44598b1916620a0419f85f31d8101f603e8b0900fa03940f8806502ee020e90081b511c501f601e81f100fa021c037870710f22d742108a1d23222f54659831f213a29ac2b88b7510a6109c6878a5f12862a4c7dd811702361e3c4bb897d131e25b404181e12451021e03e8087040a332c0d1408783e201f407283df007a053c38388b32322396c2108bd5063e42745a68a5d123a021c46f85950b321ce42138a9303c61f5a03ec1f100ca03940bb806f102a435c36280150dce32cc33c807c830317644764177902a011437086710d523fe476282af107e2732072c0e503860bf458c40e582da05dc01e818103b20734068821d01c9060617c8b0882ef00f4032874310f20604a99817714122c1c581844d1fea316c4668697031b47845058a7682ef21e401e8181031a05dc002953314222ccc59a8283167e0b24466878d0e721a5c3fe877309d624820bbc879007a06040c6806502ee0014574924d11662c6a0bbc7ab02ed06060ec818104ce080645980fa831b0804581844d031a282c588418d960607c462d86791166012c76c818c8407113479e8ed914b908060028c37116629ac58d4177902a4b3c7e2403d83e2019401e816d04063e8a0b6c1dd15be00145a1403d83e2019401e817716f900f60f8806502da05dc0378b09040620ac10081770d4600f411642f58f1e1e34575422d94a650145a58b7515de2b4c8868421063e4274546928b2002274201ec03d212e0edc390822d0efa55ac121959a84070bd40bbc6a3105622cc31090a10dc2006c17f866d032e22dc054872102ee187a100c6a3006e0c24100883702c6080c33886e31e0508063d586a306023e7c0b58200861320ac351830500360bd617a88b480371a8c45986210dc2006a0b6c16d060f2c2417c806e860b00f4180909682db07c435180651056188485086e1116636cc64182ff032e0c040b68ae509022c020b6c16d04410c063d58dba832f20dc0cb889485ff1a8c31086e1212e006a17ec005168d0be60028b3685ef)))) (q (q (q (ReplayFast.packedGroup 6 0x63a0cfc0350e86522c0cf87391a02282c387861a833f51d459f8a2d019d006e000803503e20c6c351953900362df400081f10d4654e401a831b003600d43a19405031f2cdc0c6c44d019d013e00086211d2a45f40be804f0f8105f626d8077103e03a40008ea5018e1d9a0a8c0e3028d05163c78af88227000403c81bb10423b4433885150a425162027c00109b23f7c02787f281d7000426c8fdf0fe60634027cd67058100d601a804f00dd032e00086a301d615542a688c524ce206c793808c809f00d45be804f28ba3104a2e8a29167a029c0659448819f310462d80a701974384505808ba3c2019e2b88a76809f1e0439893cd08fa31cc01a804f0196022c03340a7889a3fd2033cb710822113484e8210809f2cdc01ac8b3006a029c641804f17422cf45938b6308220d1c0338db90405019e8c19124809f22cc0538c83006a013c5b68b4716621cc43c08411068e36e47fa85f508fa33b41f683ef17da3a7a027c8b3014e033c64180350f0231cc83a93cd033e022c0278066819f320c5088b1b0f0205445448f291fea443c76340a7916600d406881c3031205f40e681ed0e621c1c1a388a70bc611740a24067963e40ac1a38112809f104462d8ff50d2e41d473a8d77213a32042454035806a013c06881c3025622cc0f6821f1e09013e01a88b32aae22cc01a929918e6013c6418067033e029a033c0011f7220fc73286cb2532188474a86a32a72182c25780cf00ce03ac39f8ffd0aaa231461a82bf04562eaa067cae9167a2c6c56693cd1e52040410840a7a53231cc5748b3d22164f3454481c0806b013c01a81c303121cc43c080d1041a1c1c76c870f019e07b41a38e5f15324444453824f014d033e00081890f021cc438780d11db2188474a80cf04ce541c204821d035a4274620848b05863092067c0010462089c9328aa0806b00040278621031e033c74a81a11a4603a41618d8f0f0228a462d90e10d161a2401a80f4834303ec459818f019e31cc0d08b3117420d1c3988ecf08fa320c5538bb3049e104462d91d70369068663988b3031e033c0cfc14f0196415459391c9068e117454c870d1d9e3ec20c7c26702a1033e133804f02a2000431086a30c1612bca9c86e1019e3e0c94987ff01d62ebc0258ffc819f1c1c208818e80cf03d49b2947f0ea235245ec404f916605f4027929918e6019c0cf8b1b168e2ba459d8b3d20aa2a2470680cf1481019e94c8c7300ce06845988b971f062bfc6538731068e475480c8a891a662fe405a859b120d068694c8c7303422bd45db8b26834341d40458af3176e2c92033d29918e62c6c5a38ae916762cf45448e0d00cd05f610680d1038606240e381ed043e1e04398834708c631344718c691416382c54c8ec3010a048c3868fb1130a259c24d817d20421d52027c26702a210440278001082222cc6418c5b0cf24c5c8708571053d067e0cf8ba1171a3a2c593419f98e6013c20c841b01962cc448b8b970e620d1c43c91d523da06a445380bf022e22444f48860831b1aac82c404f919e19fc3458a25172e013c5c6415185ba28445a38b3d10f200ca07dc3530001004e5c2820a800300040ec8b78800305440c68c77084203ec0d08a2300261d0c5c280010f0e066c46786850d16286458f910717aa355454e833f030a078c76789df049644f2000c0fb031a31dc5c28001033d03ee07d815183b201ba07dc1d5031a31dc21081a11446004c3a18b850f0e066c467867f0d16441c5ea80fb016a06144b581d902a23b3c1af81e30656277c24981ab251607820f1c88114dd0766457818c83ab063463b800103422cac19f8421170a233c92f86790cfe03245c890a116ed074642087ef08e64d746f382a0836b1a2434580a1120653d20d0c8b10319067e8958b66830b341c79d818501690636000820a82ef1a9440f854d0d8a2f1a0acc6e11a61055e365807c829f118451341439aa6020209dcdeb11961a145b04139855e3fe207dc027005232245064037806e27ec00a40ef8d46391400d40dd94be01f206bc24f1bce0e14080889881834d74528813a800303045bc800101822c22000c3b50001030669f8000811740647058ec680030004482800118ee2e14045806f1966025633f8b70811722bc00040838cfe2d82036c7a90c461fcc26c8fdf033e14cc2ea82e080cb36e461e8b6080bb20dc7118078807b01240ea40358f8629da000c00101dd003e39c80b6800300f40f8870700ca1d0c43c8001001e01bc584805d19661a1401a8b6c80bb2df42f787070e8621e401ac4211966233401a86890d16143482a831f1d76268c4e080a10b920b5490a8b4b04fa0d9a01ac4211c2232cc5ea8b4d23d20c7c75d868912d207ac050400f800200f40f88065161201bc895882b16b9000601e81f10002020a002cdb916d9000601e8001000a003c50481d9160a2c1c3429025119e108c0e8400f800a000401a81a5007a07c4032800f041a06f40e685e3204a022c82a831f1d7608e44b489890142107402e81cf02ae080202ed095027240fa007d12b1166053a002c00503e2019431088b3001e450450588e3162220fc40a922b0e46078a007c1f10c4222cc032803d0e8621e400780fb1c2210846598bd5063e2d3433c86891d7e29ac3078a7715ce032410c8366801f07c401a86211166000437681a5012a) (ReplayFast.packedGroup 6 0x31c47241a1800a06cc5e083d503aa06d41e0887907522c6c5068b1f14c6438451f87eb034106d61b28000836700140ea81b3036907561d481ec836b00141d48708836700141ea81a5178105d6002817511664a8a0d6c00101e22acc71982e925bd05d600888b3035a000445981b504ce07c443c80050736047c3ad80c11a4603645be8b7301f60c7c398910b166e11342088e7516962d741089197097e06cc0ba83ee83771e0483241b583e200044598365035b11d400241ab80020d943178c351d2a095c11380e9066a0a3a0d4c3bf02550696146800083471b8c13240d981b22d720cfcc731bfa010a0c8c7a91bbd063e2e78865113d063648281c682cf059c0004047808e232a0b3c0f1130e425a0b0caff0f4a2d6a00dc905003500fe07a88cd1b86104459e8733007d05761518e6c826752e45b1411596662cd45078b3c81071a1404140c78d96225204cc00120521f842a687e3013201e412682ad01860dda04cd02902ba39240b040638ffe0912027d2630001011e342833a806b0004932845900f10016002811500dd00160008035000a2e1446e8047009e018c08a8c8f02ce1a142fc88cb095e1fac3b380c70ec1018e01a804f008e00145c288dd00c604cc08a8c8f143a059c34285fb0bf236e4469944504a6232c06a80cd095e1fac16b811b017e2ff44b380990a6a4b4c1f383b882cf011c08a8b5c82672d048ee8b66822b22bc0024063800214040278047000a2e1408f8df7116204548ee8062822b00d408a804714222cd458d8ae90f0e465c4698d2704963c4c05a920a822b2d040f48af91e0a2caa027c047006a00145c28c910d0a2cd45b194b916cd011e01a8005008e013c08a88af280a2cdc45e8b20809f00040238167185a44c40008167185a00d40999317009e41820b3c035000a324433c8047187e04543ff94b9006a04cc1378b3702a712bc836414f98be0002099c03503ad034600080f110dd033e5188a6316cd00d60a78034808f22c40024035808e00d400288b10441011e0008035000a011c15380cf046a1eac068805511620b641d6821481a31eac018820501a22e1408381ed068e04748b9806e823b39340e640cf806a011c15381cf04ce071c0028031040a21e45c281890f02064410488b101a208340f682d926ba059c09940478002011c030c2350f563bb46b54047800200d400280d1170a062402381bd00de0a341634047800201ec0e685e300220b4a01ac005120a011c0028b85006a047465282e2806b00140c68061008e1df401a8b8522e6033c5c29173031e23a43f58152831b00144828047006a00140188b85031a2dc433f8deb0fd6067c62d811c833f00046fb932d019d06360008005170a0b9c459878d019e37dc08e8b53163a28545a484470349033e3c780cf15d1011e0028047120a01860028b85166e025462d4047800a24140308035000a00c40c694051162011a0c7cad70cfe094a023c005170a063c62d867f0d162e3c1888b25008e2fdc3fe8347205d063e58d8b3f16762ccc5fb935d00321ff433f8c3d14a233dc49b418d806221e45c287a922e623a4a0287eb014e054c0c680cfa3ba033a0c6c8e9167e2cec5748233166a465c69580190ffa4ca405a805a82a700045c288b10a7a12bc0a989fd163e35f45b0415384663f9c59a414f920a0012031caed163e42347824061800a24140008061023e00d40028b851162018c1738c2d2939033e6528b6081834c640004061800a241400080351bee001443c8b8500c2527400087a9078e404c9318a17113a102412d8db9187a22fc5b04061800200145c2811f05ce22cc54b867f18b60182053ca6315a100f652893290079018e002803110f22e140308063011730a4531406394322d9458f8b6116920d1c80c80c080c328445318b34806b00140188905000a2e1400dc0f5119619fc51f8b3a800b00140e1821d003631040e5401b800200140e1803500220884629823f1f710046459806e800b082c000801b006a01845a38411000a2cc4641834709022bfc6dc8b6d185a2b8c6be8b9716fa18840d14005882200140008411147a21e43a18c0715fe1e3c62d867f0d121a2c5cb90e104d220ac5718b5b0092067c0318a77016a0044528828680c70c9416a827880c3006c01a806100c6029c43c87430f86022a031c06300c30184641801b006a053c05380010e862054629932d019e283450a8c8d1409053e0308b1b029e0a0c64d414f8002018458d8a111906006c01a881518a64cb457482f51666120479491d9114622941a4834b06fa217c8f489d080c30004030801b006a301c0a980a7889a029c8708c5b20aa282c0a78ed923c215c45394153803628441418b3f15d2003c3c787fd0ff64ca40e0408b889a10440538db921c2316c50c808a80c7006c50881531669018601a87c310f2006c3a1905523d20c7c10389e526420634870806100c6203200dc20b000200d400d818f147a2d1c5b68fed1662320c1a3848115fe314c5d481a58e720d1c2088ff51d8243841f685e51d3e2a4c0fd8648833f112c8ed418f831e22d40c78c8303e21c1c0d2819f1f72282c3b5828304e22ca20d2c1f1031e320c01a881503431b843838fb91cca31a441f885f20521f8c3f0891d0a9a154c0d2801505660aa47fc822500f1041e0838000831f22cc01a8743143a)) (q (ReplayFast.packedGroup 6 0x1ad4257942f041e1c8c1398754813b00041e38147022201ba03dc001003600d407880410386085c00281c700220a9462688e300de20fc98993171ffa1abc355823d182e3b148d28c38806b0004078801b0082070c10b800500f600d415288e300de20fc4618723047901ee002807b0036022608481c28037010404e88d1022a05740448ba115fe2d6c5b68b31232e0e2400d408982ba010404e88d1022a2f040f8870710f207ec0c088cf11960b5c08f808918e6042a044c08916c5060608f86850d161a2450c8b63163e426c8f4811b0142114c64c896d11c607846a5415d800207c400280f12a72000433c926505b610b4872805e822b07c443c8115035a060208ac001078e010404e88d103e20014459811503d20a8c5b68c8f02ba17e433c827a83d31c1c00281e90cf209ec07a88cd00d22dcc000840909ca083c1bc80c9146e2d2a0f4c1e9000902760208879023e02741048211029a21e45e0811f253207ac10088cb18e6085457a8b27259647a4231905508a6434c79b9010842b233c16b810ba3d2042a108c001041202740f8863d01e20004002860f0cf2499435c86b505b610b415783ff1e8e143c2028be9137a05bc2ab4209813a07c443c8005006a0602100c11f01b107ae342868914322bb45b18a89278e070201ac0011c662acc174842f0069027600081f10082001403d81eb0402350457f8b6d1662465c04e8045006e1a947fc8203a34a3d8204ecba101ea2ea473685f10e660674919809c8403001403d81fb800a07ec46782db081204ce0228133006d07ee94c8c73000a19e401b8a7d01ea4d94abf85f1157e1d4c3a8847d0d3202fc3a48139165100de01b800083d7001403d81f1008222cc5be81d5800a07540f4c8cf05b610240228f630189075694c8c730e0e001433c827b01ea2334034869703aa07969b28b99084604e20ead29926ca31cc23e815196ea04e63878fba806f011401b41338272101208ac00101e200141e38ab3150210240638a02821710947634091a53201fc04880f519e252ba048c005018e011a03fcc7315da2d8c5b0920f278e2a248ea81331d8d01ee00080f10c6e226c30886af0d56132c03c942f045605ac64340418002047c133807b012208340c481c3022a0d940e685e300fe06f413f879917f6393c2fe91e90022075415281ed11c631a418b8041098d01fe0008005022a0d940488189079e01443db863d0bb23c24712807f1ac214cc03c84a7040a01bc21f85832352042c0a841098212071a0d2c0110549045604881c7038601ec084c011054a3132048c00100f621e408f81f106ca04540a6800106ca21e408f810901160242084c00106ca099c43c810900020d9443c8181823e04be45980d8822b00040f8836500f621e408f812f022a053651e8a6316d904be00087b70bb218f40288533095e0d944fe81e6822b00041b2875b04ce21e4084c11f18e6298c5b18b1f23d2426c1d481088113178c0f2407b800a04540c481c300f6067c1028011054a282a03fc1c31c4a139c044407b81f6070c106811f000a0f7c0e3807b037a483c00881d5054a07b44718c6900de23bc0d281cd146e1f342b891e10d2222e477e407b800203ec0e381c3000a047c03d81cd0022075415281ed193238344718c690d9623bc11f87cd008a01fa08ac1f10302348c08a4091829a2d8a034c09116c601a40214115800200140cf80f506ca1c1c1e78267022a1b8431588cd08120b6c33c81b30ce202a430f837106e604bc11888730bae1cba0cfc0010ce601147fc803780b200dc2a68ab68303000400281f106ca0f3c02887b70c7a17647128d610a66139c2538ff9087e06040d98e792046089c14a8243033e371c5d0419f81ea027c0cf41b38dc219b20cfd3650f6e014431e85d90a6612bc71284e70ea235243b9418180021edc1e780511ac23c2403c8159008a06cc0c0411581f603d446682db03164d945b9819f203e1d4c23e8cb50be2251c7cb8b52818f000402280c6808f00140228047080a3a74200844518d611fc4718677039220fc08a4137800a01147b18047018904ce48a8d90822b15543ee81a11d89031e15b8ee3234a206481b40c5800a0114200844508d6239400a86cb0189011e0008005081246944678e3d103200fe33c8136803712fc12587311f26371c2fa84e91079001600280c7003622c41ea40239f36000200dc005007e000400d80c7170a001411a8c2d008e07540e68023048e178c064852a808f000400d8c2d046a07a40238001018e2e1434280050736233c204914b06f1011e9e480048037001400d803f818e22c45e0401b823e00140f481d5003600fc08a800103d200140ea803f1bb230fc3ff8365008d00fe00281e9003607540638031007e00040f4800503aa03d402380f10c664b7c30790b7188d011e00281d5018e2fdc5c2401b800a07a40ea80c7170a006c6ec8c3f0ffe04cc0da80468267000400281d5018e2e1403d813a803700140f481d5018e2e14018801a822b031c5c280cf022a477409941e99162031a0f3c78116c507962fc802b14c5078e00091f31199031e063820a83b30f0412f41b38d4a1b8c2a2866e83432ffc000417583da0ebc0e740c7800a05d4641927f018e41ac00240c7800200141ea8bc1073606cc31581a10f5608d484592631dda0de460c825b03ce) (ReplayFast.packedGroup 6 0x6b400d41459736202c52040bb8ffe2dca051c01300322e1413a4063857a090c06c4013800a006400d80631166028c04e88cb00261a145b388af017503ee6ed824881b31e1c0a240a3915e047c00280190036018c4598013013a033c40287ef0146023c46782d70176178c756804081772c7c4f98b6c811f2f0400d87070032047c34286890d16232450c8b6715da201c195811b12da023a051c0050032006c03187eb0026027408f80b101da0924121823103d2102406787670fde1344a0c80e3235236e45b24063916602bc031801b0e0e006443180bb01f62f04465868501b228645b38b631bfa0cac6cf875128823b5413b8509014503ee05d88b3015e018c13380db9196036600c88630d0a1a243458a1916ce2c7c5b18dfd07522f8c23e8ed5016a086422785b48177018c0578019148e1a142f182230f86047c06787ff100a201c5148041119d02be00c801281172e143f5822302b20abc09785a880c7006c00c800501e206d46e888c30cf21ad40978217036e08aca8988cb0446085410081c508861f8a030c0630729015e35586af036e042403c4041823e17ec0c3806b017e26fc4a98d5901b5006e0eb80198116006c482801b170a21e408f806101b201845b8801b170a00c4458806100ae01040688b2116ea1ce417a867f1bd6006446787fd15de287467b80ae809b03ec05d4001809a000213cc0fb1c5109c6877800084df295c000426da07a0002134cfbf0001099680d800084b70b9c00042578bbe0002129ccfd0001093e629800084930a74000424785e60002122cc570001090e6fb8000848330d40004237978a000211acc2d000108ce4c38000807700ec0004231a2a20002117ce27000108b6410800084572acc000422786ea0002112cb51000108868be800081cf039c000408d811a0002071c0e30001087e74a800081bf03ec06f421d9d4a000210cc0fb128d085e8728000842b321c0004211a8420002104c6730001080e5e680008403372400041e99ad600020f0d507000106dea17800083532eac00041819b8a00020bbd1a5000105868d3800082bb03ec1a8415b81f625020a8cc43000103ce079800081e303c4000414d86e200020a3c377000104ee1b9800081b703ec06d412f885a000208ac42f000104461b78000821308dc0004103845e0002076c23500010396113800081c30f1400040b1879e0002057d3291a66215449b40578036241402b808b80de0186457801a80af000400d803101ea2e1401080572532232c466867f08122e348fd8cfc80af00046ed8bd2804303d409d401b804201bc01080570386006c020812b023e47a418f90550246257c45982a503da3ca4240834b0205015e0f880210386001400d804102561e3c03780411166018411e4021800a006c43c811f00ae28f40f8802114c62db404e8b7c804307c4002801b0082008402b8161159e2d6c57f8a3d1fda2cc41258b7d0c561b840308ba926522944a5584e709d2187c07e8387070a11440574061800205dc022820302b1015e010801b00820bd402b8021000a006c020887903e20184045809d1169022e5e0808b14322bb45a48b1f1d6a47a4231824b23822fe4451834b0481022e08f808a813b000431580f1262622dc26d93a680c300040f88057003621e408f8269025d015e010801b00c2015c45a80010e0e001480d817700b3016488688e280b3115c22a8b4b221a2dd44708a511239015e03088b50002018401080050036010402b83c7203601d42af8829013a190485a80c9016201147b1903700b20fdc06240b1943a2d745b88cf10d1e17ec5ba87fd1142054202cc001018e01142a680e3080201641b789e0813b000480d8ab30d560bca030c0050042006c02088b303e21c1c03088e3107e02749bc88e511c631a4505885f165224740db8f28813b1c8c0ac40618e0e001422280612b2e396c9368a510372403a030c045211e0562020c0610001008600d8879023e03440208021029900d600080350f5237dc4108261013a404c0c894211f1601e40ad80e0813b000440a90d710423f6203dc78f15d90086000801b1bee001401a8bc1008203443a18879023e00845768b1f23d2114c2318bf920aa3cdc794402181f6047c00283df0bc61a1475691cb1b720b5c8f49197009e31a40108a77005a15bc2b285ff221202c4449404fa32e47a48e58db905ae178c3428ead000a0f7c22a905501c901060f8800500361ea4027804100e73fe401b40718f1e2bca020c0010f52404c93191a500f2058c0768987071900d600090132035006e07d811f0082006c0c482170352070c01a81cd00e209fc03d8011054a07b463488e300e647a42f182891c9e0c5c181941a80e701bc471883f000a08f404e807302b101ee07d81cd037a070c08f81c7241e004415281ed18d2238c47787151a3101c600d8035039a0624020812b0386085c08f807b00220a940f68c69021247a418f87311e52048c2fa80708213239436588e3107e00442ec863d0f12027600081ed0256001411e8f29018e3874022902901fa3ae203dc0fb003600d40e68189008206a40e1820d023e00141ef81c7241e01ec15281ed18d2238c47787cd0d223bf43468ee7117101ee00d8010806b000400d81890082070c10b800501e200d402b807b0c66027415288e300de183c41f93131186))) (q (q (ReplayFast.packedGroup 6 0x18e0028019000e0084639868900c32df418f81c121362dca02dc2d105aa33ca027d1e91d8d011e31785d9048248ac4468fe88067004c04a8be68043060c0228177080a1004a8981a9071e053200cc005000e07c4310821f1c3a22cc13080190cf24284305800b111e0adc86b81111e8d006600380051196233c3f58409233a3d1ca8981a8801709141208079055e10e2003c00507be00640038b85001603d4458802127ae232c0c586850d1228645b38b65163e108c08b898503a1008600c800700162e1448280208017001c5c287c3001600ae2f18685000a0f7c46785f9084a108c0159153119615bc035811b137e259c88484990285002e00c800700622e14133801314322b445b38a4716c637f41e0819b1aba2f8c345847d016a08640fb80d71bc9001e00c8267000e03d49b2800b10f2018c06793d711962f8c21284230d2e08640fb85f1114d002e003936501ea00641338013008e22cc4668c7305b602c40c586850d2e108c03589bf00160794019875109721d4c6a6829103ea0862005cc8f00162e82019c00701ea0064466826718e602c416d869700660792023c00726ca03d400c8267119631cc46693350162062c2f8845f08fa002e3a9808f114d001e02782750032013c63987c304ce001443c80b1000e067c063805b008e2df2003c01318e600141ef80070d0a454c6dc80a7232e108c2fc88cb019a15bc4f78a7700d6046c005900321a226fc4b380810b3202ba02dc019009e00140cf813716f9013e3e18019002600141ef805b04be096463980610d0a178c8a98db911963f9c8de80cd084652cc2b7806b0236013c4f789bf12ce31a475440619166016c639801904b2001403088cb0cf21a3c0528255056a1b8412b814080c309ac009825f04b20014a59808b1f02114c12a8061232e1b5436988e303be21ec0a2405b8f860064133887900b631cc05886850bc636e446582d714c6454c7f39197019a15bc53b85e1017e2fec8688745097207f44d892310eed02c60098ad116da02c45b140af8a7e0ee202dc879000a00641338013008a067c0638c7311660f540238b6d17422b8c15c8b971662428c398901f232e233c0ef80bf022e10240f7898f0802453c2228298803302bc5c2801900b6099c05d936511962dcc34586890ea611f410c81f703ea229c329846c817702bc00c805b04ce00c44588b73002631cc1ea8731170a232c345868900261d4c23e8219016a07dc3ae8f5115a6035c5bb40af8032016c13380af01764d9446588cd03164cd455f847d0ea608640f9959c81a3232c466818b0bde004c23e82790ea61d7405f82190c8e269c0058501098502ee057801900b603849b281e316e502be105801904ce004c43c80bb07aa31cc05740bb813a0014104805b01c202ec93288cd081204ec079826d1c3a01e4267854b180502ee05d88cd041e10240a640bb983e04d200cc8af00b6006405d9365019e41f43ae40cf97362e840018b9881770064459826b01762e6c4f98ba08177016c00c88b3119619e4466818b04ce02ec33f868904aa054c13c40bb919a102433c8005014a3a7415a8cad0fd2095c33581408033016c00c9365017602dc06788cb0eba19fc31094ae819f03840f140b7a6ca2e845cc8d49016d02ee9b2805b0bde099c45988cb18e6028c53e8f82814723340c5875308fa2afc10c811b1ed607dc453401990f2016c1338013000a22cc00c83d511961a243458c73119a028c5d0905523d20c7c19940a391961a2c344867f0cf209e4257860b0c4200cc5cb405b80b61ffc5b9805b10f222cc457826b13e652ca02dc0f50232099c009805b014502c61e0803280b7004c02d8475002622cc1ea40af815e2df202dc05b18e62df413380af80662dca03ad2650355016e63980af000a03d445982090fd617bc133801301762e84571880b10121cc40678075119e10242128025017e254c02d80b1172d016e4e181df1a56037c0a487190f46016a03ac07501ea1fac33c867f172e188407482450c163ff48d440cf80f203cc46181f0817703d43e18033164e114c8ba8ff523c22e3453b8621043e552a058c8c3000a16a415b808d099e152c0bc8d21095902be07a826700260274051cb9b296607645188032813b0014009819f0412060c022817700f2100407986af037d00661048183008a05dc03c8e9d02f5004e00c801300dd006e04e825a803322bc0098019003601060e581c3054a310200dc0110027004c00d8b5d015e01048e5406396da000c5b2401b8082006c00280f10c66018c465867902ce185426d817680c7006c31980f10146018c0208019030e232c5e086790c2a12bc466840904a6083c3ab8b9b1c862c9c85f8af48147010400d8267036a02c405d80db0162028a05dc0b1014622c4058801b036a010400c91cb04b102c602080fa811f07dc10c40638032018c4314041802602c406880bb143a038c00380cf011e1fbc4028807119e0104068811e81c7004c05d8b8501c62df4009814a8177034405d800504ca157c05780cf0fde201c08f86850026001c4678a1d0081047e0098b5c819f006408f80ce81a302c405d80130036006406887c101c61fbc5ba822d076d038e009801916ed02c605d87eb0026006400280b1046a03b4121823103d21d9c268941901c646a4a0440bb8026006405d8b76830f) (ReplayFast.packedGroup 6 0x21543b98de70b2613b467087ce809308a41438a931196233434b8e7c807b004c0e98451074e0124246401d90f2001c009801d1166396c3659197280a00f4611873910a6037201ec013280a00f4acb8b29063e015c52e909d074e012620480c904d100f60098adb19962b2a00ec0070e861a142f18db923963ab416b91971fce15bc00e8a76805b004c00288b3008636e4204914b04d1003e01e8b5d007a00b4009804f009250145198b7510a6003a027c03d16f90126003803d005a0124383882b00b101260238013280a015c5b8403d805a001c0098005116604f4026804900a60f6c02d805f00da013ca02803c80bf188410f82ec80b701dc0848160809f0014003804d009d01260038013000a03bc075804d07b6013c5718aff172e2d6c66481df0092083c09680c9044d013ea518013280a013c02bc31f1a7a077c907856c809f2b6c5638d571595013607687ab02a22aec41b80f3036d00f65718aff17522e5c5ad8a330079003e18f8a5f001d00b60168b5d005a001c40a824f0f8621e43a18013000a4cb4a028043146607c43838b7d20aa47a418f812312aa011c5778b4b0092041406f804d11c6121446688cf00b6019a026c04d063e1dc446f869323fe12240e08689119d013647088e50ee2121c349404780262b4a021c02b03e100b60038815049e004c00283df280a010c5b68ad115da0c7c45983db163e510475a8181238232648698a4311c63fd48ff8f290d96272c451834b107e03f4080837d13d6048c11c828709ce27444b38039016a187c5a48155092a157c314802d0342044a021c007102a093c0098005005322cc1ed8261042207c4310821f044a008c08482ec8033015c30940098bc605c2003c00702d2001c0e18019039a004c0e78009040a308c0c48ce504e6083400283df036208fc680870f1a1e282c66587b3037225fc014819d20021c1417d86f101aa3334606864f0bf500a60038019001209cc0e1870f040a308c6878a0b037202144bc81b10f6626446658d01047e043408e82ce8013001c00481a5056100260038019039a004c0e781890052001401581f90bc6070c8f488790f860f0410683df0e62486c3878ebb040e08e414388a713ba26d44df806f008604ac0bf800902ba0c6422984b91dce203c94940098bc6002405980b9017a14fc2fd8289024e198c33c86290bb2021a021c005005621e43e182671166004c0e781f9078208340f682a5069207bc7738687009900ae039812f026500a643c8007038600640e68013039e071c1538c75241e0f040c4820d0e62486c0378229040e0a1c4c489b5005204ac0bf86f11ede3abc050921514a900a613388b3054a0a6200cc007003205a41054019800e00640b48007038608fc64d801103d9006600c80070062070c43c85ef0312004c0e787310782486c3878ebb129e2704014812b005601bc0e181890c4222cc0f682a51932092c79486cb2902371a015c1cf038e0a9c36781db059a012406f402980620064044806f000a08249328031038622cc31082a50c16087c4718e1d107e48ac00540219d3a068c338401d8262028200cc005013a0082003c019170a001c014802b01ea4d9445893d711961024342801d0352083c3a9830e805700a400c8b85000e004c3e18043064e31cc01588cb119a37ac344868b0d0a2d9c5688b6315da108c76a8cdf1b3e03e405a80bf11d61424143895303a6037a015c02b148d010e00c80070086233420488af008a083c60f8b72808b22c40d44043803222bc5b98019115e123c014c019170a00c407a88cb005200ce48280828053006401880f5000e004c4588e8d119a10246398b8511961a2c344936508460f6c0d480b503c604ec1078ad915ea2e6459380c91e8205cc1d382868033001c00c80f526ca00a406793d71196062c639847d0ea22afc05a80a1136e00cc2d0937727a6013c1f0845708aa30440558ba280672bfc5d789c9175100a600c80f5000e00cc0148061119500a6019801926ca03d40038013000a0f7c2f780b7119623343a986890d161024211820f005202fc0a38751134e03240278aff15c62ea41099329112206bc9808009017204a42614033808a2df402280070066010c0ea81fa8087006407a88cb04a20e540218ce516b9011600c80f50066232c9b28037157e011402182b8808b006407a8033002600dc4658679119a4d9438386e1009601a465a8b531fe601f2021c00718e603d4466842311964d94128813900fd00ce002801926ca03d4003801307be17bc46588cd0cf2062c6398423006e1d443a981e3157e010c01984af07b602fc08b870704060dec4d380d10a02084c261800902b6126a01bd36501ea2e845cc8d4902ae343a019c8cd0846004c0c586790bde1d443ae8043014612bc3118613019200cc571823b16b500ce9078ec68033082c3e1801900be00cc0158b5c806700140228033006e011c7fc405f80321f0c0038c7300be018446588cf05ae00ac5b6810b16c501860f58e7280bf0014022803302b2011e0978f608067001c0098c73003221e40198b6d15fe2e845718b970572428c3988d2b03be32ac8cb821b0e322fec2c781a6806700640038137012100660028019000e0084009803318e6014c03188cb119e1fac16b8409084a0184023805f24c901860098b7d00c2013c2b7856b1cd1)) (q (ReplayFast.packedGroup 6 0xcd41c6401180662e12001c009000e001400181c30f0e1e3c3c681cb025606f4127803b02d9000e00480070022006406c8bbf01da00742f18685003e36e44658409280609bc001401f800e1df40028e3b180a06da00ec0110032002400380d901da2efc15e8013000a007400f80210cf21a943548177036e025c0648529095e1802010c00501da004c0108177007a06da010c0070efa135c11b401f8012001c3be8005045a041c0ac88b4803b245c00cc01100121d0c0038879003a0bd403d80190bc61a1400f80210bf6233c01384250059008694d8006803f001c3be8013000a08b440a90130322435c3b1833702ee01e4081818f02be08bc00a840108d60f6a00cc01d0022007c0108005000e01ec17a8009119e232c20487eb03220064003877d0026001406480f70c020c2c7a940218086001200fc005000e01ec17a80090cf21a3c038802b003e00840a382330616058c0b58837032100860098053000e1df40028177004620a4805810303221c74811401f8026001407b80210222008a00ec0110012004c00f801d002e178c3428037007317ec0648db104d100de003877d020e002200bc017000d007600f800901da008c0a380c9003a43ac00480050076093c008813c803b002400280ed0046051c01d801d003e0044003877d0cf21a145ae8629006e36ec1c586e9032d00de00480ed000e1df40118765099a135c0a380e70a4d007e00480ed0022001c3be8013000a007c00e803700721a940db91ad0ec900e60768013000a00e40a3803d81ee008201cc00501da001c3be8115183100de0048011003e0074002824f01da001c3be80130bb2008c0a3876501ee3a74200858517d23fe443b886a8047001c3be8005025e045402e401f800e1df4083401d8022002412780ed000e1df409e801d119e10240a38d090ec90076008813d04a20ae43479498803308cc0a3816b02120e32008c009000e003400882bd02ca0362008c009000e1df40098005009a0bd48b984d9105601c400780190cfe153c6958ad2801f03cc41b821c801b0024003877d00260014110811501e609a408380d91f8e0bd2004c00710c6003c00681e700122e14018868505b500260088007001e00340f38d8f1a46218c00981f1001203d416d91cb0cf2012c04f40098026501400380050f8600ac3428a631fce36e48e580090ade1d2c16b8a76801f001c3c08188801b001c431800d170a00c407a8905000e1e0409a400d801a003c00380052532038400680f5119a102409d80f303c20394046830b1f0a05bc3c080368023001c00981ba801f001c3c09334801b001c691929910c6003445a800710c64a6469180050412038403a81f0801b001410488b3001a0adc12b888b1e8e05dc26a85771ef9003631180070efa0014165800d02ee01e40ca8df31d3a1004265847f03920682006c62309aa175430886950119001e0038169001d001e002800f170a004400e801f1162004c0118409000e09a407b8405053603241ea940522a62b4458f8b6716ca4e145198423007a1fbc0064023919e38c4466401f80260014007801d11620f540088b85000e501400f8269019203dc8a9840115a22c7c5b28f4326ba28cc01e8589045200fa00fc00f00221024482800f00ca2e1200ec011001e2e140038013003e007413480c9115e454c5ae401d801e00c4009801f07aa001c0088b85000a10240bb8db9119e23342af881f14322b4458f8b670d16201c05f8185003a03b40a7876716925064268803d204e46a4056401f9162003a008c011000a003c01c88b1002601140208b85000e0124134804701e603b40b2804f08e211bc7a186ef0046007c37e84fb0e3e101403c84db0b9609c460588f8804703cc011808d02de385a027c039008a00140208007002201241ff829b16ee2dd416f916c809310240bb88cd0d6a1fac1234011801e00e44588045008200445bb4045800a003c003804d008e24140208044808f0014003800f1162004c1ed805b170a09a40d480f30206011c18590790185011e5c283ff08020aec061809302dd01160038005081205dc46784db202619e41014041915e003a01cc00f000e004c002803100720104458826901e605f4110909f00f20424157805b05de0a2c022404182ee04540be403985d6003a008c00f170a004c1ea819b14662754a0280470142001c5908b71007a19fc0ef92611201003e00780110082004c00781cf00920734008817503da070c1068007000a0a9418f8ccb193200f44718c6904720a1c102883f210e093c4f5922b025647042408f291396228c1a5803901fa0df450f849523610126105800f0386001c0098005009a00441ed823d000a013409581ed0496004c8438261265a0844172820f0046089a008c011001f003c10580070736004c0608326805b01240168b64809304c401fc2f71526414a001d3d32b2e000c99c402d8d0a36e48e581251fcd00765768b1f00262b44a208aad1bce1de439d831901fe1dba007c20b005a003c00e8b7d143a2dd461191970e72282c3878457009100b600e803f005a22d201fc01d16f900b6007801d143a465c01686851b72472c82a91e91fce0b5c18f82290ade0282016c007102a001486b80c5081205dc01f88ce803b003c0038013005a007451e8ae317521ce48cb88b316624d742fa803d0092) (q (ReplayFast.packedGroup 5 0x844006800f1b261f82007c00115f62d5c3c88b2d04960e9405494190ece083c0078d991491003e374862b0c3e043c09f8c50801b001400188151166093c00387a90bb2404c0c8822d006a05dc03c83db045d001e000800715062e4c12e8cfe801700047d1800116f2000c002804d102a001c00d80288007000400180071686002c8ee8b14801700045a18a831aee00045bc8001150600bc002824f107e2d0c003800b0c42017c10f8109116609340d4400b8002342c5c9400780022de40008a83000e010c004c02f0241001e0008b43000e00045a18005049e034a002c00116f200044898a83001e004457d8009162a001400187310f0a1a1480f93c71512004c0cc40098002244c541801115f6003400488b3165a3b2c41f802f0e46002a008c001001e00340048a83002222cc60d8f390412002a008c00112262a0c58a88b3165a306c64c86d90dae07fc00880028027358c001400b8c42499410f860b1c3a01e42ba91a90015003e000800d00122a0c4598c1b001d004614391cb000a000c8cb8024801f00040158f38801b000454188b31836097479c400980022de4000800915f62d0c4598c4a801300045bc8001001e003400880090026000400186e1165a2d0c5418411249e19c2007c00100060034007801100122d0c00388b3002e1b2c00e80550c8a367407089fb0cda19c42aa948f0136132400c82970029007600080130f6e176407089fb0cda19c42aa80f70136006400a92d91c3a064c09d401981c2071469b8e4a802f000473a8a828023000c0008b1523ba2d0a007c00116f20004001800d162a00245a18007082218ac6dc86e1001e0044009c6790525004600080030dc218ac5a189fb036619c405485550c3e3144870810f01ca1fac7c58098801f17643db8e2500a214cc253843f195219b2006c00116f200040028003001a2d0c5418411122622cc5968463001e438436c86d7050e28ac012400f80023994541400d80022d0c0038009150639d436583dd019500260008b4304ba001e0008f3e800b000451a400383ba000600380050012000c5c280010f0e1e3c3c681cb025606f402681cd003219ec0c64001800a000c5c280070026003406c80311162003c03d8db10001003e00680070026000c06c88b105ea2e14004877d001e20ac1348071081230f2006c003170a002400380ed002200345df85e30d0a36e42048016801b001c15e8009001a0592008c003170a004434285e30012004c45880388033000c5c285e3001203b40118017980a051a008c005000600c4004804d002603b4003877d002e008c0a380f708023d0c43485cf0022232c3f58dbb113e) (ReplayFast.packedGroup 1 0x236bc1058001000600c47d1400380022de40008a8300120004003800b000600145418815049e435c45982631836))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464939 : (runProg 6 (evenMask 217) (s2464939,get4 s2464939 0) p2464939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h58 h59 h61 h122 h123 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464939 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2765,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z3903,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 Z296 7),Z2875,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3976,Z986,Z986⟩,Z1586,Z2333⟩,⟨⟨Z480,(R u128 Z3295 128),Z480,Z480⟩,⟨(R u7 Z1127 7),Z4048,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2431⟩,⟨⟨(R u6 Z644 6),Z3521,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4133,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u70 Z1949 70),(R u51 Z2649 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3921,Z866,Z866⟩,(R u32 Z1494 32),Z2250⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z3994,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1655 1),Z2355⟩,⟨⟨Z528,Z3320,Z528,Z528⟩,⟨(R u32 Z1168 32),(R Z4067 u43 43),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1839,(R u128 Z2471 128)⟩,⟨⟨(R u70 Z679 70),Z3613,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1378,Z4152,Z1378,Z1378⟩,(R u71 Z1993 71),Z2665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u51 Z2807 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3940,Z897,Z897⟩,(R Z1531 u96 96),Z2270⟩,⟨⟨(R u65 Z396 65),(R u123 Z3087 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z4012,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,Z2374⟩,⟨⟨Z574,Z3380,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4086,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1876 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3689,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1394 32),Z2025,(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2830,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z948 u115 115),Z3958,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1550,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z448,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z448,Z448⟩,⟨(R u70 Z1093 70),Z4030,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1743,Z2409⟩,⟨⟨Z613,Z3441,Z613,Z613⟩,⟨(R (R Z1292 u58 58) u154 154),Z4115,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u6 Z1912 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z761,Z3813,Z761,Z761⟩,Z1429,Z2063,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2770,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3907,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,Z2161⟩,⟨⟨(R u71 Z302 71),(R (R Z2885 u64 64) u184 184),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3980,Z992,Z992⟩,(R u32 Z1601 32),Z2337⟩,⟨⟨Z503,(R u128 Z3302 128),Z503,Z503⟩,⟨(R u71 Z1142 71),(R Z4053 u43 43),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1812,Z2437⟩,⟨⟨(R u6 Z651 6),Z3545,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4138,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1958,(R u51 Z2653 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2791,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3925,Z875,Z875⟩,Z1500,Z2254⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u123 (R u121 Z3026 121) 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z3998,Z1034,Z1034⟩,(R u65 Z1673 65),Z2359⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3325,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u32 Z1178 32),Z4072,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1846,(R u128 Z2478 128)⟩,⟨⟨(R u7 Z691 7),Z3639,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1382 32),Z4161,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u71 Z2000 71),Z2685⟩⟩,⟨⟨⟨Z161,(R u51 Z2811 51),Z161,Z161⟩,⟨(R u51 Z905 51),Z3944,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u32 Z1536 32),Z2275⟩,⟨⟨Z421,Z3178,Z421,Z421⟩,⟨(R u6 Z1065 6),Z4016,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2381⟩,⟨⟨Z578,Z3386,Z578,Z578⟩,⟨(R u57 Z1231 57),Z4102,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,Z2551⟩,⟨⟨(R u71 Z729 71),Z3699,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1405,Z2035,Z2706⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2840,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3962,Z952,Z952⟩,Z1571,Z2311⟩,⟨⟨Z454,(R u128 (R u123 Z3242 123) 128),Z454,Z454⟩,⟨(R u70 Z1100 70),Z4034,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 Z1749 51),Z2413⟩,⟨⟨Z622,Z3469,Z622,Z622⟩,⟨Z1306,Z4120,Z1306,Z1306⟩,(R u6 Z1920 6),(R Z2593 u122 122)⟩,⟨⟨(R Z786 u96 96),Z3824,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1442,(R u57 Z2081 57),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3911,Z847,Z847⟩,(R u32 Z1485 32),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z310 71),(R u128 Z2893 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3984,Z999,Z999⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2342⟩,⟨⟨Z510,(R u128 (R Z3312 u96 96) 128),Z510,Z510⟩,⟨(R u71 Z1150 71),Z4058,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1824 u44 44) u164 164),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3553,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u123 Z1358 123),Z4143,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u7 Z1968 7),(R u51 Z2657 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2796,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3931,Z882,Z882⟩,Z1514,Z2261⟩,⟨⟨(R u1 Z373 1),(R u123 (R u121 Z3038 121) 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4002,Z1041,Z1041⟩,Z1695,Z2363⟩,⟨⟨Z556,Z3352,Z556,Z556⟩,⟨Z1193,Z4076,Z1193,Z1193⟩,Z1850,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z700 7),Z3645,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1386 32),Z4165,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2005,Z2689⟩⟩,⟨⟨⟨Z187,Z2815,Z187,Z187⟩,⟨(R u51 Z916 51),Z3948,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u32 Z1540 32),Z2280⟩,⟨⟨Z431,(R (R (R Z3183 u58 58) u61 61) u190 190),Z431,Z431⟩,⟨(R u6 Z1073 6),Z4021,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2386⟩,⟨⟨Z596,Z3413,Z596,Z596⟩,⟨Z1237,Z4106,Z1237,Z1237⟩,Z1890,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,Z1416,Z2045,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2853 u115 115),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z3966,Z964,Z964⟩,Z1576,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z463,(R u128 Z3246 128),Z463,Z463⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,Z1773,Z2418⟩,⟨⟨(R Z630 u69 69),Z3491,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4124 u43 43),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1925 6),(R u51 Z2613 51)⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,(R (R Z1452 u61 61) u157 157),Z2122,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3917,Z856,Z856⟩,Z1490,Z2203⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z2903 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3988,Z1003,Z1003⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z524,(R u128 (R Z3316 u96 96) 128),Z524,Z524⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3599,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1369 u89 89),Z4148,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1976 7),Z2661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2802,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3935,Z892,Z892⟩,Z1526,Z2265⟩,⟨⟨(R u1 Z382 1),(R u128 (R u123 Z3083 123) 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z4008,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1701,Z2368⟩,⟨⟨Z565,Z3373,Z565,Z565⟩,⟨(R Z1213 u96 96),Z4081,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1866,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z706 7),Z3663,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,Z2017,Z2693⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2820,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z3952,Z929,Z929⟩,Z1545,Z2289⟩,⟨⟨Z440,(R u128 Z3200 128),Z440,Z440⟩,⟨(R Z1079 u150 150),Z4025,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1733,Z2398⟩,⟨⟨Z607,Z3422,Z607,Z607⟩,⟨Z1275,Z4111,Z1275,Z1275⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨(R u32 Z751 32),Z3756,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1424 u96 96),Z2054,Z2729⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2859,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u148 148),Z3972,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1582 u96 96),Z2329⟩,⟨⟨Z472,Z3257,Z472,Z472⟩,⟨(R u7 Z1120 7),Z4044,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1795 u115 115),Z2422⟩,⟨⟨(R u6 Z635 6),Z3505,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),(R Z4129 u43 43),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),Z3899,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2766,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3904,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1478 u125 125),Z2154⟩,⟨⟨(R u7 Z297 7),(R (R Z2880 u64 64) u184 184),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z3977,Z987,Z987⟩,(R u32 Z1589 32),Z2334⟩,⟨⟨(R Z496 u43 43),(R u128 Z3296 128),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2433⟩,⟨⟨(R u6 Z647 6),Z3522,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4135,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1950 70),(R u51 Z2650 51)⟩⟩,⟨⟨⟨Z35,Z2787,Z35,Z35⟩,⟨Z868,Z3922,Z868,Z868⟩,(R u32 Z1496 32),Z2251⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),(R Z3995 u43 43),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1656 1),Z2356⟩,⟨⟨Z532,Z3321,Z532,Z532⟩,⟨(R u32 Z1172 32),Z4068,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1840,(R u128 Z2473 128)⟩,⟨⟨Z682,Z3632,Z682,Z682⟩,⟨Z1379,Z4158,Z1379,Z1379⟩,(R u71 Z1994 71),Z2666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3941,Z898,Z898⟩,(R Z1533 u96 96),Z2272⟩,⟨⟨(R u65 Z399 65),(R u128 Z3095 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4013,Z1057,Z1057⟩,Z1715,Z2377⟩,⟨⟨Z575,Z3382,Z575,Z575⟩,⟨(R u57 Z1225 57),Z4087,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,Z2541⟩,⟨⟨(R u71 Z723 71),Z3690,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,Z2028,Z2700⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2834,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z949 u115 115),(R Z3959 u43 43),(R Z949 u115 115),(R Z949 u115 115)⟩,Z1552,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z450,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z450,Z450⟩,⟨(R u70 Z1095 70),Z4031,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,Z2410⟩,⟨⟨Z616,Z3443,Z616,Z616⟩,⟨(R (R Z1293 u58 58) u154 154),Z4116,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u6 Z1914 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z769,Z3816,Z769,Z769⟩,Z1430,(R u57 Z2070 57),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2771,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3908,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1482 32),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z303 71),(R u128 Z2887 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,Z3981,Z995,Z995⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2339⟩,⟨⟨Z504,(R u128 Z3304 128),Z504,Z504⟩,⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1820 u44 44) u164 164),Z2439⟩,⟨⟨(R u6 Z653 6),Z3546,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1353,Z4139,Z1353,Z1353⟩,(R u7 Z1962 7),(R u51 Z2654 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2792,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3926,Z876,Z876⟩,Z1506,Z2256⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 (R u121 Z3028 121) 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3999,Z1035,Z1035⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3327,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u32 Z1181 32),Z4073,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1847,(R u128 Z2480 128)⟩,⟨⟨(R u7 Z694 7),Z3641,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1383,Z4162,Z1383,Z1383⟩,(R u71 Z2002 71),Z2686⟩⟩,⟨⟨⟨Z162,(R u51 Z2812 51),Z162,Z162⟩,⟨(R u51 Z907 51),Z3945,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u32 Z1537 32),Z2276⟩,⟨⟨Z424,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z424,Z424⟩,⟨(R u6 Z1067 6),Z4017,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,Z2382⟩,⟨⟨Z579,Z3388,Z579,Z579⟩,⟨(R u57 Z1232 57),(R Z4103 u43 43),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1884,Z2553⟩,⟨⟨(R u71 Z730 71),Z3703,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,Z2039,Z2707⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2841,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3963,Z957,Z957⟩,Z1572,Z2317⟩,⟨⟨Z457,(R u128 (R u123 Z3243 123) 128),Z457,Z457⟩,⟨(R u70 Z1102 70),Z4036,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u51 Z1752 51),Z2414⟩,⟨⟨Z625,Z3470,Z625,Z625⟩,⟨Z1307,Z4121,Z1307,Z1307⟩,(R u6 Z1921 6),(R u51 Z2601 51)⟩,⟨⟨(R Z789 u96 96),Z3825,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1449 u157 157),(R u57 Z2083 57),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2779,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3912,Z849,Z849⟩,Z1486,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z311 71),(R u128 Z2896 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3985,Z1000,Z1000⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2343⟩,⟨⟨Z512,(R u128 (R Z3313 u96 96) 128),Z512,Z512⟩,⟨(R u71 Z1152 71),Z4059,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1825 u44 44) u164 164),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3555,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4144,Z1365,Z1365⟩,(R u7 Z1971 7),Z2658⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2797,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3932,Z884,Z884⟩,Z1516,Z2262⟩,⟨⟨(R u1 Z376 1),(R u123 (R u121 Z3041 121) 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4005,Z1043,Z1043⟩,Z1696,Z2365⟩,⟨⟨Z557,Z3353,Z557,Z557⟩,⟨Z1196,Z4078,Z1196,Z1196⟩,Z1851,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z701 7),Z3649,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1387 32),Z4166,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2011,Z2690⟩⟩,⟨⟨⟨Z188,(R u51 Z2817 51),Z188,Z188⟩,⟨Z919,Z3949,Z919,Z919⟩,(R u32 Z1541 32),Z2281⟩,⟨⟨Z433,(R (R (R Z3184 u58 58) u64 64) u190 190),Z433,Z433⟩,⟨(R u6 Z1074 6),(R Z4022 u43 43),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2390⟩,⟨⟨Z599,Z3415,Z599,Z599⟩,⟨Z1269,Z4108,Z1269,Z1269⟩,Z1892,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u32 Z745 32),Z3750,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1417,Z2048,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2854 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u148 148),Z3969,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1578,(R Z2326 u125 125)⟩,⟨⟨Z466,(R u128 Z3247 128),Z466,Z466⟩,⟨(R u7 Z1113 7),Z4040,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,Z2419⟩,⟨⟨(R Z631 u69 69),Z3495,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4125 u43 43),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1935 70),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3895,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1453 u61 61) u157 157),Z2124,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3918,Z858,Z858⟩,Z1491,(R u123 Z2215 123)⟩,⟨⟨Z315,Z2904,Z315,Z315⟩,⟨Z1004,Z3991,Z1004,Z1004⟩,(R u1 Z1649 1),Z2351⟩,⟨⟨Z525,Z3317,Z525,Z525⟩,⟨Z1158,Z4063,Z1158,Z1158⟩,Z1834,(R u128 Z2464 128)⟩,⟨⟨(R u70 Z674 70),Z3602,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4149,Z1375,Z1375⟩,(R u7 Z1977 7),Z2662⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3936,Z894,Z894⟩,(R Z1528 u96 96),Z2266⟩,⟨⟨(R u1 Z383 1),(R u128 (R u123 Z3084 123) 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1704,Z2369⟩,⟨⟨Z567,Z3375,Z567,Z567⟩,⟨(R Z1214 u96 96),Z4082,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1869,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z714 71),Z3665,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,Z2019,(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2821,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z3955,Z935,Z935⟩,Z1546,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z442,(R (R Z3209 u122 122) u125 125),Z442,Z442⟩,⟨(R u70 Z1086 70),Z4027,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,(R Z2404 u43 43)⟩,⟨⟨Z609,Z3424,Z609,Z609⟩,⟨Z1277,Z4112,Z1277,Z1277⟩,(R Z1902 u69 69),Z2580⟩,⟨⟨Z752,Z3757,Z752,Z752⟩,(R Z1426 u96 96),Z2059,Z2730⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2862,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z3973,Z980,Z980⟩,(R Z1583 u96 96),Z2330⟩,⟨⟨Z473,(R u128 Z3291 128),Z473,Z473⟩,⟨(R u7 Z1122 7),Z4045,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1796 u115 115),Z2424⟩,⟨⟨(R u6 Z638 6),Z3506,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,(R Z4130 u43 43),Z1322,Z1322⟩,(R u70 Z1944 70),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u1 Z804 1),Z3900,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2767,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z814 u145 145),Z3905,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1479 u89 89) u125 125),Z2156⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z2881 u64 64) u184 184),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z3978,Z989,Z989⟩,(R u32 Z1590 32),Z2335⟩,⟨⟨(R Z500 u43 43),(R u128 Z3298 128),(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1803,Z2434⟩,⟨⟨(R u6 Z648 6),Z3524,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4136,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u70 Z1951 70),(R u51 Z2651 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2788,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3923,Z872,Z872⟩,(R u32 Z1497 32),Z2252⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1028 u5 5),(R Z3996 u43 43),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1661 u161 161),Z2357⟩,⟨⟨Z538,Z3323,Z538,Z538⟩,⟨(R u32 Z1174 32),Z4069,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1841,(R u128 Z2475 128)⟩,⟨⟨Z686,Z3633,Z686,Z686⟩,⟨(R u32 Z1380 32),Z4159,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u71 Z1997 71),Z2667⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3942,Z900,Z900⟩,Z1534,Z2273⟩,⟨⟨(R u65 Z405 65),(R u128 Z3097 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z4014,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1716,Z2379⟩,⟨⟨Z576,Z3384,Z576,Z576⟩,⟨(R u57 Z1226 57),Z4088,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2547⟩,⟨⟨(R u71 Z726 71),Z3691,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1403,Z2033,Z2703⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2835,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u115 115),(R Z3960 u43 43),(R Z950 u115 115),(R Z950 u115 115)⟩,Z1553,Z2304⟩,⟨⟨Z451,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z451,Z451⟩,⟨(R u70 Z1097 70),Z4032,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1745,Z2411⟩,⟨⟨Z618,Z3445,Z618,Z618⟩,⟨(R (R Z1294 u58 58) u154 154),Z4118,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u6 Z1915 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,Z1431,(R u57 Z2072 57),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3909,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1483 32),(R Z2165 u105 105)⟩,⟨⟨(R u71 Z308 71),(R u128 Z2890 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z997,Z3982,Z997,Z997⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2340⟩,⟨⟨Z506,(R u128 Z3307 128),Z506,Z506⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1821 u44 44) u164 164),Z2444⟩,⟨⟨(R Z656 u142 142),Z3547,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨Z1354,Z4140,Z1354,Z1354⟩,(R u7 Z1965 7),(R u51 Z2655 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2793,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3929,Z878,Z878⟩,Z1512,Z2258⟩,⟨⟨Z368,(R u123 (R u121 Z3029 121) 123),Z368,Z368⟩,⟨Z1037,Z4000,Z1037,Z1037⟩,(R (R Z1687 u105 105) u113 113),Z2361⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3328,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1186,Z4074,Z1186,Z1186⟩,Z1848,(R u128 Z2481 128)⟩,⟨⟨(R u7 Z695 7),Z3642,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1384,Z4163,Z1384,Z1384⟩,(R u71 Z2003 71),Z2687⟩⟩,⟨⟨⟨Z163,(R u51 Z2813 51),Z163,Z163⟩,⟨(R u51 Z911 51),Z3946,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u32 Z1538 32),Z2277⟩,⟨⟨Z425,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z425,Z425⟩,⟨(R u6 Z1069 6),Z4018,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2384⟩,⟨⟨Z580,Z3390,Z580,Z580⟩,⟨(R u57 Z1234 57),Z4104,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,Z2554⟩,⟨⟨(R u71 Z732 71),Z3742,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,Z2042,Z2713⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2846,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z3964,Z958,Z958⟩,Z1573,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z459,(R u128 (R u123 Z3244 123) 128),Z459,Z459⟩,⟨(R u70 Z1103 70),Z4037,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u51 Z1758 51),Z2415⟩,⟨⟨(R Z627 u69 69),Z3472,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1309,Z4122,Z1309,Z1309⟩,(R u6 Z1923 6),(R u51 Z2607 51)⟩,⟨⟨(R Z790 u96 96),Z3854,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1450 u61 61) u157 157),(R Z2086 u43 43),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z850,Z3915,Z850,Z850⟩,Z1487,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z312 71),(R u128 Z2899 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3986,Z1001,Z1001⟩,Z1640,Z2345⟩,⟨⟨Z521,(R u128 (R Z3314 u96 96) 128),Z521,Z521⟩,⟨(R u71 Z1153 71),Z4060,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1828,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3560,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u123 Z1366 123),Z4145,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1973 7),Z2659⟩⟩,⟨⟨⟨Z88,Z2800,Z88,Z88⟩,⟨Z886,Z3933,Z886,Z886⟩,Z1517,Z2263⟩,⟨⟨(R u1 Z377 1),(R u123 (R Z3050 u115 115) 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1045,Z4006,Z1045,Z1045⟩,Z1698,Z2366⟩,⟨⟨Z561,Z3359,Z561,Z561⟩,⟨Z1202,Z4079,Z1202,Z1202⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3651,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1388 32),Z4167,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2014,Z2691⟩⟩,⟨⟨⟨Z189,(R u51 Z2818 51),Z189,Z189⟩,⟨Z925,Z3950,Z925,Z925⟩,(R u32 Z1543 32),Z2283⟩,⟨⟨Z434,(R u128 Z3198 128),Z434,Z434⟩,⟨(R u6 Z1076 6),Z4023,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2392⟩,⟨⟨(R Z601 u5 5),Z3417,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1271,Z4109,Z1271,Z1271⟩,Z1895,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z746,Z3752,Z746,Z746⟩,Z1421,Z2049,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2857 u115 115),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u148 148),Z3970,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1579,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z468,(R u123 Z3254 123),Z468,Z468⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1777,Z2420⟩,⟨⟨(R Z632 u69 69),Z3500,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4127 u43 43),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1938 70),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3896,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1454 u61 61) u157 157),Z2126,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,(R Z3919 u43 43),Z860,Z860⟩,(R u32 Z1492 32),(R u123 Z2216 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z2905 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z3992,Z1013,Z1013⟩,(R u1 Z1650 1),Z2353⟩,⟨⟨Z526,Z3318,Z526,Z526⟩,⟨Z1163,Z4065,Z1163,Z1163⟩,Z1836,(R u128 Z2467 128)⟩,⟨⟨(R u70 Z676 70),Z3603,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1376 32),Z4150,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u7 Z1978 7),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3937,Z895,Z895⟩,(R Z1529 u96 96),Z2267⟩,⟨⟨(R u1 Z385 1),(R u128 (R u123 Z3085 123) 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1705,Z2371⟩,⟨⟨Z568,Z3376,Z568,Z568⟩,⟨(R Z1215 u96 96),Z4083,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R Z1874 u5 5),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z717 71),Z3668,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1392 32),Z2022,(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u51 Z2823 51),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z3956,Z945,Z945⟩,Z1547,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z443,Z3211,Z443,Z443⟩,⟨(R u70 Z1089 70),Z4028,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1741,(R Z2407 u43 43)⟩,⟨⟨Z610,Z3425,Z610,Z610⟩,⟨Z1286,(R Z4113 u43 43),Z1286,Z1286⟩,(R Z1904 u69 69),Z2583⟩,⟨⟨(R u32 Z755 32),Z3810,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1427 u96 96),Z2060,Z2736⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2863,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z981,Z3974,Z981,Z981⟩,(R Z1584 u96 96),Z2331⟩,⟨⟨Z474,(R u128 Z3292 128),Z474,Z474⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1797 u115 115),Z2429⟩,⟨⟨(R u6 Z641 6),Z3517,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1336,(R Z4131 u43 43),Z1336,Z1336⟩,(R u70 Z1946 70),Z2647⟩,⟨⟨(R u1 Z806 1),Z3901,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2768,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3906,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1480 u89 89) u125 125),Z2158⟩,⟨⟨(R u71 Z301 71),(R (R Z2884 u64 64) u184 184),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z3979,Z990,Z990⟩,(R u32 Z1595 32),Z2336⟩,⟨⟨Z501,(R u128 Z3301 128),Z501,Z501⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1806,Z2435⟩,⟨⟨(R u6 Z650 6),Z3525,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4137,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1952,(R u51 Z2652 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2790,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3924,Z873,Z873⟩,Z1499,Z2253⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3997,Z1032,Z1032⟩,(R u65 Z1670 65),Z2358⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3324,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1176,Z4070,Z1176,Z1176⟩,Z1843,(R u128 Z2477 128)⟩,⟨⟨(R u7 Z688 7),Z3635,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1381 32),Z4160,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u71 Z1999 71),Z2684⟩⟩,⟨⟨⟨Z141,Z2810,Z141,Z141⟩,⟨(R u51 Z902 51),Z3943,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u32 Z1535 32),Z2274⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3158,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z4015,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1718,Z2380⟩,⟨⟨Z577,Z3385,Z577,Z577⟩,⟨(R u57 Z1229 57),Z4089,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1881,Z2548⟩,⟨⟨(R u71 Z727 71),Z3696,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1404,Z2034,Z2704⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2836,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3961,Z951,Z951⟩,Z1560,Z2306⟩,⟨⟨Z453,(R (R (R Z3236 u59 59) u64 64) u191 191),Z453,Z453⟩,⟨(R u70 Z1099 70),Z4033,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2412⟩,⟨⟨Z619,Z3446,Z619,Z619⟩,⟨(R (R Z1295 u58 58) u154 154),Z4119,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u6 Z1918 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z778,Z3823,Z778,Z778⟩,Z1434,(R u57 Z2074 57),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2777,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3910,Z845,Z845⟩,(R u32 Z1484 32),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 Z309 71),Z2892,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3983,Z998,Z998⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2341⟩,⟨⟨Z507,(R u128 Z3311 128),Z507,Z507⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1823 u44 44) u164 164),Z2450⟩,⟨⟨(R u70 Z661 70),Z3550,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u123 Z1355 123),Z4142,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1967 7),(R u51 Z2656 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2794,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3930,Z880,Z880⟩,Z1513,Z2260⟩,⟨⟨(R u1 Z370 1),(R u123 (R u121 Z3037 121) 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4001,Z1039,Z1039⟩,Z1693,Z2362⟩,⟨⟨Z554,Z3351,Z554,Z554⟩,⟨Z1190,Z4075,Z1190,Z1190⟩,Z1849,Z2483⟩,⟨⟨(R u7 Z697 7),Z3644,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1385,Z4164,Z1385,Z1385⟩,(R u71 Z2004 71),Z2688⟩⟩,⟨⟨⟨Z164,Z2814,Z164,Z164⟩,⟨(R u51 Z913 51),Z3947,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u32 Z1539 32),Z2278⟩,⟨⟨Z428,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z428,Z428⟩,⟨(R u6 Z1071 6),Z4020,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2385⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨(R u57 Z1235 57),Z4105,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,Z2560⟩,⟨⟨Z735,Z3746,Z735,Z735⟩,Z1415,Z2043,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2847,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z3965,Z963,Z963⟩,Z1575,(R Z2324 u105 105)⟩,⟨⟨Z460,(R u128 Z3245 128),Z460,Z460⟩,⟨Z1105,(R Z4038 u43 43),Z1105,Z1105⟩,(R Z1768 u43 43),Z2416⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,(R Z4123 u43 43),Z1312,Z1312⟩,(R u6 Z1924 6),(R u51 Z2610 51)⟩,⟨⟨(R Z791 u96 96),Z3866,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1451 u61 61) u157 157),Z2117,Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2781,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3916,Z854,Z854⟩,Z1488,(R u123 Z2202 123)⟩,⟨⟨(R u71 Z313 71),(R u128 Z2902 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3987,Z1002,Z1002⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨Z522,(R u128 (R Z3315 u96 96) 128),Z522,Z522⟩,⟨(R u71 Z1155 71),Z4061,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1829,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3598,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u123 Z1367 123),Z4146,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u7 Z1974 7),Z2660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3934,Z889,Z889⟩,Z1525,Z2264⟩,⟨⟨(R u1 Z379 1),Z3052,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z4007,Z1048,Z1048⟩,Z1699,Z2367⟩,⟨⟨Z564,Z3372,Z564,Z564⟩,⟨(R Z1210 u96 96),(R Z4080 u43 43),(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1860,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3661,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1389,Z2016,Z2692⟩⟩,⟨⟨⟨Z190,(R u51 Z2819 51),Z190,Z190⟩,⟨Z926,Z3951,Z926,Z926⟩,(R u32 Z1544 32),Z2287⟩,⟨⟨Z437,(R u128 Z3199 128),Z437,Z437⟩,⟨(R u6 Z1077 6),Z4024,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2396⟩,⟨⟨(R Z602 u5 5),Z3420,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z4110,Z1274,Z1274⟩,(R Z1900 u69 69),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u32 Z749 32),Z3754,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1423 u96 96),Z2051,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2858 u115 115),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u148 148),Z3971,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1581 u96 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z469,(R u123 Z3256 123),Z469,Z469⟩,⟨(R u7 Z1118 7),Z4043,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2421⟩,⟨⟨Z633,Z3501,Z633,Z633⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4128 u43 43),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1940 70),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u1 Z800 1),Z3897,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1456,Z2135,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2785,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,(R Z3920 u43 43),Z863,Z863⟩,(R u32 Z1493 32),(R Z2218 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,(R u1 Z1653 1),Z2354⟩,⟨⟨Z527,Z3319,Z527,Z527⟩,⟨Z1167,Z4066,Z1167,Z1167⟩,Z1837,(R u128 Z2469 128)⟩,⟨⟨(R u70 Z677 70),Z3611,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1377,Z4151,Z1377,Z1377⟩,(R u71 Z1988 71),Z2664⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3938,Z896,Z896⟩,(R Z1530 u96 96),Z2269⟩,⟨⟨(R u1 Z386 1),(R u123 Z3086 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z4011,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1707,Z2372⟩,⟨⟨Z569,Z3378,Z569,Z569⟩,⟨(R u57 Z1220 57),Z4085,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1875 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3670,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1393 32),Z2023,(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u51 Z2824 51),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z947 u115 115),Z3957,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1549,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z446,Z3231,Z446,Z446⟩,⟨(R u70 Z1091 70),Z4029,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,(R Z2408 u43 43)⟩,⟨⟨Z612,Z3427,Z612,Z612⟩,⟨(R (R Z1291 u58 58) u154 154),Z4114,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1905,Z2586⟩,⟨⟨(R u32 Z758 32),Z3811,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1428,Z2061,Z2742⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2869,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z3975,Z985,Z985⟩,(R Z1585 u96 96),Z2332⟩,⟨⟨Z477,(R u128 Z3293 128),Z477,Z477⟩,⟨(R u7 Z1126 7),Z4047,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1798 u115 115),Z2430⟩,⟨⟨(R u6 Z642 6),Z3519,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1339,Z4132,Z1339,Z1339⟩,(R u70 Z1947 70),(R u51 Z2648 51)⟩,⟨⟨(R u1 Z808 1),Z3902,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2142 u58 58) u170 170),Z2764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464939 ok2464939)
