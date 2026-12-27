import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 128107668906181) (lf 8389533803)) (node (node (lf 1187977) (lf 15436144742) (lf 1187977) (lf 1187977)) (lf 846777897163456660) (lf 132506252353741) (lf 17249018089)) (node (node (lf 102815008776339) (lf 16644472884) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021037) (lf 999920078253801626) (lf 3162371)) (node (node (lf 55528894308389) (lf 16644882534) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595545776) (lf 9445746397716005191840) (lf 3408193))) (node (node (node (lf 1122437) (lf 1089553) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 129206375243971) (lf 69826438291503)) (node (node (lf 3557007381) (lf 12214255633) (lf 3557007381) (lf 3557007381)) (lf 31339772813337) (lf 1540282755513507910) (lf 1040475)) (node (node (lf 10805813403) (lf 128655343566906) (lf 10805813403) (lf 10805813403)) (lf 69823350956087) (lf 139103053766861) (lf 3195149)) (node (lf 30239724199971) (lf 6778626117) (lf 131407277777095) (lf 3457353))) (node (node (node (lf 79791760605864921497911300) (lf 15436128358) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 14832771277) (lf 140203773452495)) (node (node (lf 118207768879251) (lf 2031633) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184565) (lf 5973401673) (lf 141304358887647)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 69825498701855) (lf 3490073)) (node (lf 8486285992611741450374) (lf 56630151012419) (lf 62129453998121) (lf 3473751))) (node (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (lf 132503030833321) (lf 16040714439) (lf 141303419314385)) (node (node (lf 119307817394325) (lf 98967321215016) (lf 119307817394325) (lf 119307817394325)) (lf 104466155389082) (lf 123709622395033) (lf 141304358969537)) (node (node (lf 123708011454617) (lf 138553095848026) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238511067168) (lf 140202699579599) (lf 3391797)) (node (lf 6789194545579406164104) (lf 8486466157489772093574) (lf 136905372803241) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 3020251173) (lf 7969930299079227113608) (lf 7584129101)) (node (node (lf 1204243) (lf 16107233392) (lf 1204243) (lf 1204243)) (lf 1396149973103861782) (lf 8855446076609906966672) (lf 16712016057)) (node (node (lf 837756402579759250) (lf 125356540198966) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472885) (lf 6510321755) (lf 3227907)) (node (node (lf 99517413531813) (lf 16644915306) (lf 99517413531813) (lf 99517413531813)) (lf 9445602263833815416992) (lf 1876069) (lf 3522881))) (node (node (node (lf 73735) (lf 12080021509) (lf 73735) (lf 73735)) (lf 7449485359) (lf 129207314800843) (lf 132507192090831)) (node (node (lf 810733704834072708) (lf 13422362641) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737953542169) (lf 12617996333166656798742) (lf 745531)) (node (node (lf 10805813397) (lf 139650460008506) (lf 10805813397) (lf 10805813397)) (lf 106115691405495) (lf 1008927827197264028) (lf 3326221)) (node (lf 88858040197222780681601030) (lf 918844288368394372) (lf 1071984270166769830) (lf 3342667))) (node (node (node (lf 7379454313395251101828) (lf 2031621) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 5436465223) (lf 8855513644349823500462)) (node (node (lf 118209782145171) (lf 17046683665) (lf 118209782145171) (lf 118209782145171)) (lf 136901614182553) (lf 48934106505241) (lf 140754603065566)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 7084410014100092207262) (lf 123710025195735) (lf 3391779)) (node (lf 89462576903014139050622984) (lf 113812943986883) (lf 128108608659625) (lf 3391835))) (node (node (node (lf 9961593105864873607174) (lf 12886007872) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855234388183685070992) (lf 62128917192783) (lf 1153054011731804336)) (node (node (lf 7969822190145161576596) (lf 128654135607336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064504349) (lf 1008925627905540248) (lf 141304224751809)) (node (node (lf 8265006124671624741008) (lf 131956428636256) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691421857) (lf 1843297) (lf 3522869)) (node (lf 8560118009301034107016) (lf 99135754527523827993837576) (lf 9150666052579048063144) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 8560262142083443753096) (lf 1957999)) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (lf 104465954168998) (lf 186923151458372) (lf 141303956054201)) (node (node (lf 1946378261) (lf 139650191573046) (lf 1946378261) (lf 1946378261)) (lf 9298010295745849426076) (lf 6241869853) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 138554572243056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13356277955) (lf 15638241477) (lf 3424579))) (node (node (node (lf 1122439) (lf 12885991488) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 663629) (lf 132507192058031)) (node (node (lf 47830836387863) (lf 15033573472) (lf 47830836387863) (lf 47830836387863)) (lf 101717107974313) (lf 122609976533143) (lf 1024061)) (node (node (lf 14832345237) (lf 138551351017536) (lf 14832345237) (lf 14832345237)) (lf 106115691372719) (lf 53332690034775) (lf 3293455)) (node (lf 100617059377319) (lf 1026932878649892996) (lf 62129454243941) (lf 3391829))) (node (node (node (lf 630813) (lf 17046741118) (lf 630813) (lf 630813)) (lf 91880723694654925561987088) (lf 14027448523) (lf 7584211025)) (node (node (lf 7896026205551422750854) (lf 109961363914776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11584834534455803985946) (lf 53332287234073) (lf 1153061708313116862)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 1581121) (lf 140202833862871) (lf 3408169)) (node (lf 89464347826477860678565896) (lf 127007486189767) (lf 136904835915977) (lf 3408225))) (node (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (lf 31339638464533) (lf 101553310987325458780586000) (lf 1153054011328954544)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 12765570287955624935450) (lf 141303956250849)) (node (node (lf 1306066984232058915) (lf 126459138850916) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 141300197744817) (lf 12986944728738600452128) (lf 3473719)) (node (lf 102816082665643) (lf 128106595147973) (lf 1925227) (lf 3506535)))) (node (node (node (node (lf 73733) (lf 3506559) (lf 73733) (lf 73733)) (lf 11611234469) (lf 12175328519692063703115) (lf 62129856897071)) (node (node (lf 1220629) (lf 10201735192) (lf 1220629) (lf 1220629)) (lf 104465886920854) (lf 1531274456746983444) (lf 1024107)) (node (node (lf 4093878293) (lf 119859250413626) (lf 4093878293) (lf 4093878293)) (lf 35738356244527) (lf 105181121531399715726917660) (lf 3178761)) (node (node (lf 30239321546787) (lf 139654889193596) (lf 30239321546787) (lf 30239321546787)) (lf 1613893) (lf 1612349146718330950) (lf 3227975))) (node (node (node (lf 1122313) (lf 15033475168) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 14027432139) (lf 131407411994831)) (node (node (lf 47832447049751) (lf 15704342545) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184567) (lf 999917878962077846) (lf 140754468700348)) (node (node (lf 2080595991) (lf 123158724870216) (lf 2080595991) (lf 2080595991)) (lf 140200686117023) (lf 53332690001999) (lf 3211543)) (node (lf 127005338427555) (lf 47834058006599) (lf 62129454243881) (lf 3539285))) (node (node (node (lf 1417373) (lf 11275395112) (lf 1417373) (lf 1417373)) (lf 106114751783081) (lf 13893198023) (lf 141303419363561)) (node (node (lf 84628054252200188107194376) (lf 131951596797976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104466222637226) (lf 136903762043081) (lf 141304359002337)) (node (node (lf 53330676293657) (lf 126458467762266) (lf 53330676293657) (lf 53330676293657)) (lf 35738356162593) (lf 140202699612375) (lf 3522857)) (node (lf 128104984289447) (lf 127008023044291) (lf 132506789388489) (lf 3514795))) (node (node (node (lf 139273) (lf 15033491552) (lf 139273) (lf 139273)) (lf 1387141674136010772) (lf 132505178595529) (lf 2072805)) (node (node (lf 120407194837147) (lf 125356405981236) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 122610245001371) (lf 9482770506747171700960)) (node (node (lf 93469629776035) (lf 138553766936676) (lf 93469629776035) (lf 93469629776035)) (lf 141300197728433) (lf 141302345474209) (lf 3178813)) (node (lf 129205167038635) (lf 114912455614601) (lf 130857655943338) (lf 3342703))))) (node (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 128106595131529) (lf 8389484645)) (node (node (lf 1319057) (lf 15704342535) (lf 1319057) (lf 1319057)) (lf 1499191) (lf 132506252353737) (lf 17249018073)) (node (node (lf 120407194820755) (lf 138550545711156) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021021) (lf 120960977551514) (lf 3187075)) (node (node (lf 55528894341157) (lf 138553901154406) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595545760) (lf 9445746397716005126304) (lf 3440961))) (node (node (node (lf 1220741) (lf 1187973) (lf 1220741) (lf 1220741)) (lf 846773498580123812) (lf 129207314784459) (lf 110621361574202983892762670)) (node (node (lf 86321931657363) (lf 12215001142) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558569) (lf 12617996333166656798742) (lf 1040443)) (node (node (lf 10537361557) (lf 131953878499386) (lf 10537361557) (lf 10537361557)) (lf 69823350956079) (lf 139103053766813) (lf 3244301)) (node (lf 56628003266595) (lf 112713432342723) (lf 131407143297191) (lf 3490121))) (node (node (node (lf 110512261243017) (lf 15704342533) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 14832738501) (lf 140203773452463)) (node (node (lf 100615985504407) (lf 2031761) (lf 100615985504407) (lf 100615985504407)) (lf 106115288604825) (lf 5973401625) (lf 141304358887615)) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 69825364451415) (lf 3522841)) (node (lf 8486322024707362447494) (lf 56630687883331) (lf 132506789404901) (lf 3490135))) (node (node (node (lf 385041) (lf 12482723847) (lf 385041) (lf 385041)) (lf 132504104607917) (lf 16040845519) (lf 141303419314353)) (node (node (lf 101715631349897) (lf 102265856147496) (lf 101715631349897) (lf 101715631349897)) (lf 1548349) (lf 136904298930329) (lf 141304358904033)) (node (node (lf 7084274890716363292816) (lf 139652607492186) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208974138999439392) (lf 140202699579551) (lf 3424565)) (node (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 132506789159081) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 8560226109437932765320) (lf 7584129069)) (node (node (lf 1812111379) (lf 2031623) (lf 1812111379) (lf 1812111379)) (lf 1396146674501730326) (lf 8855446076609906933904) (lf 16711884985)) (node (node (lf 981871590655615122) (lf 131953610063926) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472877) (lf 68725987057755) (lf 3350935)) (node (node (lf 125905692598437) (lf 138554169589866) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 7047258181) (lf 3547567))) (node (node (node (lf 188423) (lf 12080685108) (lf 188423) (lf 188423)) (lf 4228243495) (lf 129207314768067) (lf 132507192090799)) (node (node (lf 810733705035423876) (lf 14630469649) (lf 810733705035423876) (lf 810733705035423876)) (lf 31339638497305) (lf 1540282755446259734) (lf 13946306041454304903226)) (node (node (lf 12684894365) (lf 119859653066816) (lf 12684894365) (lf 12684894365)) (lf 106115691405487) (lf 1135028616763637916) (lf 3162383)) (node (lf 96218610196643) (lf 8412634141899923931268) (lf 127558852591782) (lf 3178833))) (node (node (node (lf 237585) (lf 2031749) (lf 237585) (lf 237585)) (lf 62125695672361) (lf 6375989319) (lf 9372026984762365821102)) (node (node (lf 118209782210711) (lf 17046839422) (lf 118209782210711) (lf 118209782210711)) (lf 9150449853405433594024) (lf 6510288969) (lf 140754603065534)) (node (node (lf 12819095703) (lf 128657222615126) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751483038) (lf 123710025195727) (lf 3227943)) (node (lf 89464347826477860678582308) (lf 118210990497987) (lf 136905372803303) (lf 3440987))) (node (node (node (lf 1302663) (lf 13422362631) (lf 1302663) (lf 1302663)) (lf 8855301943827497320592) (lf 53331750395977) (lf 1085498367650955440)) (node (node (lf 7969822186296669536392) (lf 16644374568) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860085) (lf 1117015867454455960) (lf 141304224686305)) (node (node (lf 1335331) (lf 16644833376) (lf 1335331) (lf 1335331)) (lf 106115691389105) (lf 53332555735073) (lf 3359031)) (node (lf 1400875) (lf 99135754527527676485861384) (lf 8855486620552901755048) (lf 3408231)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 368677) (lf 1663051) (lf 62129856929895)) (node (node (lf 10403094675) (lf 17046683655) (lf 10403094675) (lf 10403094675)) (lf 104465954168982) (lf 186923151458324) (lf 136904835801273)) (node (node (lf 2214830101) (lf 105565599039546) (lf 2214830101) (lf 2214830101)) (lf 9298023808193998979228) (lf 6510321741) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 139654083887216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 128108474179749) (lf 3490115))) (node (node (node (lf 1237127) (lf 13422862408) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 6241755205) (lf 140203907735759)) (node (node (lf 47832447000599) (lf 15301640209) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 122060287959238) (lf 17249050845)) (node (node (lf 14832607389) (lf 139650862661696) (lf 14832607389) (lf 14832607389)) (lf 106115691372703) (lf 53332690034767) (lf 3326223)) (node (lf 127005338443943) (lf 1630279) (lf 57731273498697) (lf 3424597))) (node (node (node (lf 9887797121271134814212) (lf 10200743943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 97318524526761) (lf 14027448519) (lf 7584210993)) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (lf 105016045559963) (lf 123709622509769) (lf 140203706269886)) (node (node (lf 53330676293663) (lf 139652339056726) (lf 53330676293663) (lf 53330676293663)) (lf 35738356260913) (lf 140202833862863) (lf 3424553)) (node (lf 97318121824421) (lf 127008023060679) (lf 136904835915945) (lf 3440993))) (node (node (node (lf 1695903) (lf 14630469639) (lf 1695903) (lf 1695903)) (lf 1387141674337476644) (lf 101553901283135817486237712) (lf 2072825)) (node (node (lf 10404224882845128286226) (lf 102266661453876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 95509714830349899919622172) (lf 122610379350219) (lf 141303956250817)) (node (node (lf 11208532131) (lf 128658162139236) (lf 11208532131) (lf 11208532131)) (lf 141300197744801) (lf 12986944728738332016672) (lf 3506487)) (node (lf 129204361732267) (lf 110514274869385) (lf 131407411765419) (lf 3539303)))) (node (node (node (node (lf 172037) (lf 3539327) (lf 172037) (lf 172037)) (lf 12684992683) (lf 120410416455883) (lf 69826572574767)) (node (node (lf 3556941843) (lf 11274616849) (lf 3556941843) (lf 3556941843)) (lf 1515577) (lf 1761367) (lf 1024091)) (node (node (lf 6241361941) (lf 123157785346106) (lf 6241361941) (lf 6241361941)) (lf 35738356244511) (lf 123709890977997) (lf 3211529)) (node (lf 56627600613411) (lf 5167947843) (lf 1612349146718330918) (lf 3375433))) (node (node (node (lf 40134926082057) (lf 15301640197) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 13758980293) (lf 131407411994799)) (node (node (lf 84022336846697872777953286) (lf 15704662122) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107875993) (lf 122060220711062) (lf 2089087)) (node (node (lf 4228112407) (lf 128656283091016) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 69825498701911) (lf 3375385)) (node (lf 127005875298467) (lf 56630151028807) (lf 62129454227529) (lf 3359063))) (node (node (node (lf 1679517) (lf 12080021511) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 14966972619) (lf 132507192074449)) (node (node (lf 88520954929301) (lf 16644243480) (lf 88520954929301) (lf 88520954929301)) (lf 104466222637210) (lf 119311441666201) (lf 141304359002305)) (node (node (lf 106113677910169) (lf 128657491050586) (lf 106113677910169) (lf 106113677910169)) (lf 35738221944865) (lf 122610245099679) (lf 3162411)) (node (lf 128105521160359) (lf 127008023109831) (lf 136904835899593) (lf 3539297))) (node (node (node (lf 270353) (lf 15301640199) (lf 270353) (lf 270353)) (lf 11363464596172608667668) (lf 132506252353743) (lf 2072757)) (node (node (lf 102814874558611) (lf 126455917625396) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472891) (lf 122060556427466) (lf 9482770506746634698944)) (node (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (lf 141300197728417) (lf 123709622460577) (lf 3277117)) (node (lf 102816082649251) (lf 128107668906183) (lf 15772237994) (lf 3408241))))) (node (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 128107668971721) (lf 8389484589)) (node (node (lf 1450129) (lf 15704580202) (lf 1450129) (lf 1450129)) (lf 34638441930775) (lf 8265082710607389065360) (lf 17249018041)) (node (node (lf 120409073901723) (lf 139650057355316) (lf 120409073901723) (lf 120409073901723)) (lf 106115557138605) (lf 122060489179290) (lf 3195139)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595480224) (lf 9445746397715736690848) (lf 3473729))) (node (node (node (lf 1351813) (lf 10201636888) (lf 1351813) (lf 1351813)) (lf 1433647) (lf 120410416439491) (lf 132507192090855)) (node (node (lf 99516071190675) (lf 12482723857) (lf 99516071190675) (lf 99516071190675)) (lf 35737953558553) (lf 1540282755513507862) (lf 876635)) (node (node (lf 12684861595) (lf 16644522042) (lf 12684861595) (lf 12684861595)) (lf 69823350956063) (lf 139103322218701) (lf 3260685)) (node (lf 56628540137507) (lf 125907571876035) (lf 130857454854342) (lf 3539273))) (node (node (node (lf 6198790635083801870468) (lf 15704563818) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715651750) (lf 990906280989769924) (lf 9372026984762366017742)) (node (node (lf 118208171548823) (lf 16912449553) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184553) (lf 53332287348809) (lf 141304358756543)) (node (node (lf 10671579287) (lf 119861129461846) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 69825364418639) (lf 3162395)) (node (lf 8486322024707295297670) (lf 56630687948871) (lf 136904835916005) (lf 3539287))) (node (node (node (lf 647185) (lf 12483354682) (lf 647185) (lf 647185)) (lf 132504104607913) (lf 8781650092566125297862) (lf 132506789224625)) (node (node (lf 6789122479188201341064) (lf 119858042454056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026805) (lf 136903761928345) (lf 141304358904001)) (node (node (lf 8264866511433774596240) (lf 125359358771296) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691421881) (lf 8265145767599913156766) (lf 3473717)) (node (lf 8560118005452542083208) (lf 1646665) (lf 136904835670185) (lf 3506533)))) (node (node (node (node (lf 1597575) (lf 3277179) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 8560262138234951729288) (lf 8389533741)) (node (node (lf 1812127763) (lf 2031751) (lf 1812127763) (lf 1812127763)) (lf 105015777091735) (lf 5973254165) (lf 141303956185305)) (node (node (lf 981886983952629915) (lf 16644489270) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472861) (lf 6241869901) (lf 3416479)) (node (node (lf 125906229469349) (lf 139653681234026) (lf 125906229469349) (lf 125906229469349)) (lf 5033746499) (lf 6778560549) (lf 3359043))) (node (node (node (lf 319495) (lf 12214902838) (lf 319495) (lf 319495)) (lf 7449468967) (lf 981897982156300482) (lf 140203907735783)) (node (node (lf 1237015) (lf 14630920282) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 122610110881991) (lf 2072701)) (node (node (lf 14832378013) (lf 125357211287616) (lf 14832378013) (lf 14832378013)) (lf 106115691405471) (lf 1135030266232406172) (lf 3211535)) (node (lf 100616656707747) (lf 1026930679425286276) (lf 130857387475110) (lf 3342673))) (node (node (node (lf 368657) (lf 16912449541) (lf 368657) (lf 368657)) (lf 62126769446957) (lf 7449731143) (lf 9372026984762097385646)) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9150449853405299277976) (lf 6510288921) (lf 140754602934462)) (node (node (lf 14966579351) (lf 131955757547606) (lf 14966579351) (lf 14966579351)) (lf 9371810785588483047582) (lf 140202833862875) (lf 3309863)) (node (lf 89464347790445215167578120) (lf 127007083520195) (lf 132506789404873) (lf 3342685))) (node (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (lf 8855301943827497287824) (lf 62128917192781) (lf 1153054011731607728)) (node (node (lf 7969822190145161576584) (lf 138549740404776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738221977645) (lf 1794139) (lf 141304224686273)) (node (node (lf 2617548835) (lf 138553498501216) (lf 2617548835) (lf 2617548835)) (lf 141300197744825) (lf 12986944728738600517712) (lf 3408183)) (node (lf 10994736874783114616866) (lf 114912455614661) (lf 9150634525732254580904) (lf 3424615)))) (node (node (node (node (lf 873787397950718084) (lf 3441023) (lf 873787397950718084) (lf 873787397950718084)) (lf 499757) (lf 50033081278531) (lf 69826572574823)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 101167352037526) (lf 186922882859028) (lf 1153058409375531192)) (node (node (lf 4093911069) (lf 109963645616186) (lf 4093911069) (lf 4093911069)) (lf 1564735) (lf 8389402717) (lf 3547567)) (node (node (lf 8412526040113757855876) (lf 16913465468) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624729795) (lf 127558718357668) (lf 3162439))) (node (node (node (lf 1368199) (lf 14362386518) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 630853) (lf 140203907735727)) (node (node (lf 30238650327059) (lf 15302008932) (lf 30238650327059) (lf 30238650327059)) (lf 106115288719529) (lf 122060287959190) (lf 141304224522429)) (node (node (lf 8117414157133615939732) (lf 117661166649416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200686117047) (lf 69825498701915) (lf 3522835)) (node (lf 127005875314855) (lf 47833655337027) (lf 57731273498665) (lf 3473749))) (node (node (node (lf 1286277) (lf 10201653272) (lf 1286277) (lf 1286277)) (lf 106114751783085) (lf 14966989007) (lf 7583965233)) (node (node (lf 84628054252200188107210772) (lf 125354526933016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103916399583387) (lf 136904298930391) (lf 141304359002361)) (node (node (lf 35736342732825) (lf 123159932829786) (lf 35736342732825) (lf 35736342732825)) (lf 35738356260897) (lf 140202833862815) (lf 3457321)) (node (lf 101716168335525) (lf 118211393151171) (lf 128108608430249) (lf 3473761))) (node (node (node (lf 1695919) (lf 14630838362) (lf 1695919) (lf 1695919)) (lf 1387141674337476628) (lf 114912858317001) (lf 2040037)) (node (node (lf 10404368998033204142098) (lf 105565196386356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187765) (lf 122610379350171) (lf 141303956119745)) (node (node (lf 11476967587) (lf 131956697071716) (lf 11476967587) (lf 11476967587)) (lf 106115557171377) (lf 12986944727638820388896) (lf 3522871)) (node (lf 102815948431523) (lf 119311039013063) (lf 15973834954) (lf 3309933)))) (node (node (node (node (lf 303109) (lf 1089543) (lf 303109) (lf 303109)) (lf 11879686309) (lf 129206509478091) (lf 69826438324327)) (node (node (lf 29139004497941) (lf 12080021521) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558581) (lf 52232775721031) (lf 1024059)) (node (node (lf 6241624093) (lf 125356808634426) (lf 6241624093) (lf 6241624093)) (lf 35738356211759) (lf 139103322218715) (lf 3227913)) (node (lf 56628003282983) (lf 6778560579) (lf 13208364209916567142438) (lf 3408201))) (node (node (node (lf 79790579942186610048679940) (lf 15301910628) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452267) (lf 14832738507) (lf 140203773485263)) (node (node (lf 87421443301523) (lf 16107044881) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297257) (lf 1777753) (lf 8523604031)) (node (node (lf 10805829787) (lf 131954818023496) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 53332690001951) (lf 3408153)) (node (lf 127005875364007) (lf 56630687899719) (lf 62129454227497) (lf 3408215))) (node (node (node (lf 1679533) (lf 12080701492) (lf 1679533) (lf 1679533)) (lf 132504104607919) (lf 16040714443) (lf 132507192074417)) (node (node (lf 119307280507029) (lf 138548666662936) (lf 119307280507029) (lf 119307280507029)) (lf 855787295844155546) (lf 136903762043033) (lf 141304358969585)) (node (node (lf 123705863954585) (lf 131956025983066) (lf 123705863954585) (lf 123705863954585)) (lf 11806208975238779568176) (lf 140202699612367) (lf 3211569)) (node (lf 128105521160357) (lf 7896134315035445444742) (lf 128108474212521) (lf 3375461))) (node (node (node (lf 401425) (lf 15301927012) (lf 401425) (lf 401425)) (lf 103915996881045) (lf 123709085556937) (lf 1876149)) (node (node (lf 120407060603027) (lf 128654940913716) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665325) (lf 999920078253801626) (lf 9482770504547611443392)) (node (node (lf 55528894275619) (lf 128658296356966) (lf 55528894275619) (lf 55528894275619)) (lf 141300197630113) (lf 9445746397716005191888) (lf 3350935)) (node (lf 129204361715875) (lf 119311039013061) (lf 130857655943338) (lf 3441009))))) (node (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 8560262142083443769540) (lf 8389533797)) (node (node (lf 1712273) (lf 16107044871) (lf 1712273) (lf 1712273)) (lf 1396149973103861798) (lf 8855378520966094717072) (lf 16712016089)) (node (node (lf 120409073868947) (lf 119858981978166) (lf 120409073868947) (lf 120409073868947)) (lf 106115557138589) (lf 1810525) (lf 3219847)) (node (node (lf 99517145063587) (lf 131957099724906) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933327044768) (lf 9445746396616225063072) (lf 3506497))) (node (node (node (lf 1613957) (lf 11275378728) (lf 1613957) (lf 1613957)) (lf 3288719399) (lf 129206509461699) (lf 140203907735787)) (node (node (lf 99516339658901) (lf 12885426193) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542185) (lf 1540279456911376406) (lf 876603)) (node (node (lf 14832345243) (lf 138550948364346) (lf 14832345243) (lf 14832345243)) (lf 69823216672815) (lf 139103322218653) (lf 3293453)) (node (lf 56628540203047) (lf 125907840344261) (lf 130857454854310) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 16107217008) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 1695823) (lf 9372026984762366017710)) (node (node (lf 118209782161559) (lf 16912621692) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184537) (lf 53332287348761) (lf 140203773386943)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 69825364418591) (lf 3490077)) (node (lf 1384489) (lf 98531217785703672605851654) (lf 128108608659657) (lf 3359067))) (node (node (node (lf 647215) (lf 12885426183) (lf 647215) (lf 647215)) (lf 7084346957107568115856) (lf 1712209) (lf 1153054011731804368)) (node (node (lf 7969714099905612644488) (lf 125355600674856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311931) (lf 1117015867454570696) (lf 141304358772929)) (node (node (lf 8265006124671624773776) (lf 128657893703776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691421873) (lf 9371954918370892693662) (lf 3506485)) (node (lf 8560118009301034123400) (lf 99135754527527676485877828) (lf 9150666052579048063176) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 401453) (lf 8560262142083443769480) (lf 13429788190295175299116)) (node (node (lf 1234000593027235859) (lf 16912449543) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105015642742935) (lf 6241689621) (lf 141303956185273)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 7084401006900703232156) (lf 8389369947) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 16644964464) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1450199766641705027) (lf 1603338648727093284) (lf 3391811))) (node (node (node (lf 581639) (lf 12483338298) (lf 581639) (lf 581639)) (lf 7449600047) (lf 1053955576194228418) (lf 132507192058063)) (node (node (lf 47830433718291) (lf 15033171985) (lf 47830433718291) (lf 47830433718291)) (lf 106115288719541) (lf 122610110881943) (lf 1024093)) (node (node (lf 12684861589) (lf 16644571200) (lf 12684861589) (lf 12684861589)) (lf 140200686117051) (lf 1826911) (lf 3244303)) (node (lf 127004935774371) (lf 1026932878448541828) (lf 1908841) (lf 3375445))) (node (node (node (lf 630801) (lf 16912523388) (lf 630801) (lf 630801)) (lf 62126769446953) (lf 7449862223) (lf 1974385)) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1531963) (lf 5973286937) (lf 1153061708313116862)) (node (node (lf 14966841503) (lf 16644751446) (lf 14966841503) (lf 14966841503)) (lf 9371806279240076607646) (lf 123710025195679) (lf 3375401)) (node (lf 89464347826474012186542088) (lf 118211393167559) (lf 132506789404841) (lf 3318163))) (node (node (node (lf 1695879) (lf 14362001415) (lf 1695879) (lf 1695879)) (lf 1482805) (lf 62128917192777) (lf 9445818464106941382832)) (node (node (lf 7969822190145161560200) (lf 139649252048936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738221977629) (lf 6376087579) (lf 141304224555201)) (node (node (lf 2885984291) (lf 139653010145376) (lf 2885984291) (lf 2885984291)) (lf 106115691323553) (lf 12986944728738600517664) (lf 3424567)) (node (lf 10994736881380318609451) (lf 119310502125765) (lf 9150666052578913616040) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (lf 11879686315) (lf 12175328513094859710530) (lf 62129856897103)) (node (node (lf 84672462880915) (lf 10200743953) (lf 84672462880915) (lf 84672462880915)) (lf 855785096552431766) (lf 186923151294484) (lf 1040509)) (node (node (lf 6241394717) (lf 117660227125306) (lf 6241394717) (lf 6241394717)) (lf 35738356244535) (lf 6510321693) (lf 3383707)) (node (node (lf 1368103) (lf 17047683198) (lf 1368103) (lf 1368103)) (lf 111063963566275) (lf 1892455) (lf 3211591))) (node (node (node (lf 1630343) (lf 14630821978) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 761933) (lf 140203773485287)) (node (node (lf 47832446984211) (lf 15435874321) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719513) (lf 118761685827734) (lf 16980353213)) (node (node (lf 1302559) (lf 119860189937736) (lf 1302559) (lf 1302559)) (lf 140200686117039) (lf 53332690034719) (lf 3162391)) (node (lf 100617059360931) (lf 56629748359235) (lf 62129454243913) (lf 3490133))) (node (node (node (lf 1417349) (lf 11274616839) (lf 1417349) (lf 1417349)) (lf 132503030849709) (lf 16040730831) (lf 13577312605488242360368)) (node (node (lf 84628054252196339615170568) (lf 128653061865496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015911211163) (lf 123709622509721) (lf 141304359002353)) (node (node (lf 53330676293661) (lf 125358956118106) (lf 53330676293661) (lf 53330676293661)) (lf 35738356228145) (lf 122610245099727) (lf 3506473)) (node (lf 128104447402149) (lf 127007486173379) (lf 136905372803301) (lf 3490145))) (node (node (node (lf 927837191354318982) (lf 15033171975) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387139475112755220) (lf 123709085573321) (lf 2039989)) (node (node (lf 102815008792731) (lf 119858847760436) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187757) (lf 121510733373595) (lf 141303419248833)) (node (node (lf 11476983971) (lf 16644866148) (lf 11476983971) (lf 11476983971)) (lf 106115557105825) (lf 123710025113761) (lf 3359035)) (node (lf 129204227498147) (lf 128107132035271) (lf 15973834922) (lf 3285391)))) (node (node (node (node (lf 565253) (lf 1106053) (lf 565253) (lf 565253)) (lf 12685025453) (lf 120410282221763) (lf 69826438291535)) (node (node (lf 3556974613) (lf 12080783412) (lf 3556974613) (lf 3556974613)) (lf 31339772813353) (lf 52232641372183) (lf 1040491)) (node (node (lf 85837127663781805736280084) (lf 126456320278586) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356211743) (lf 123709890977949) (lf 3178765)) (node (lf 56628540153895) (lf 6778593349) (lf 1612345848116068390) (lf 3424585))) (node (node (node (lf 79791760533807327459983364) (lf 15435874309) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 14027432133) (lf 140203773485231)) (node (node (lf 100615582834835) (lf 16107315312) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297241) (lf 6510288983) (lf 1720444884026638398)) (node (node (lf 10805829783) (lf 16644636744) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 69825498701903) (lf 3424537)) (node (lf 6715398561535624495238) (lf 47834057990211) (lf 57731139051561) (lf 3424599))) (node (node (node (lf 918828892453732484) (lf 12214255623) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751766697) (lf 14966972615) (lf 141303419363537)) (node (node (lf 119307817394327) (lf 139648178307096) (lf 119307817394327) (lf 119307817394327)) (lf 103366643761306) (lf 136904298930377) (lf 141304358969569)) (node (node (lf 106113677893785) (lf 16644784218) (lf 106113677893785) (lf 106113677893785)) (lf 11806208975238779568160) (lf 140202699612319) (lf 3375413)) (node (lf 128104984289417) (lf 8486430125394151096454) (lf 136905372803273) (lf 3391845))) (node (node (node (lf 663569) (lf 15435874311) (lf 663569) (lf 663569)) (lf 12148056213) (lf 132505178579145) (lf 138555109966004)) (node (node (lf 120409073885339) (lf 131953475846196) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 122060556427418) (lf 9482761497348356702400)) (node (node (lf 29140078370853) (lf 131956831289446) (lf 29140078370853) (lf 29140078370853)) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 3375425)) (node (lf 129205167055019) (lf 128107132035269) (lf 7584178277) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20243954adb872610ba56cc53115851f8e24887e30b1d2b5e19f829893f316c41cf83e713f2124256ac6d50d912b4e10085fa8f67201c3d94ad1885617d23f0c8070fc11cfe403873e959f16d4554479f900e1e7a3bac78b0ee92b3631b86c895970e7c24c4ac985860dfa563c18104ed281e36b8a06958b0ef4561c4a10b322b063f787c0953b131454e4abf8c2217d255ec8010ffd2aee1de89fb88de0f9a3dbc7b713f609d255cc0b3054a2a341908a9305112ade14489df050d1cbe3978068956b1bb43364a8b8db6296a3ebc7d90fad22ee54588ba956705dc1024ab18c0e22fa557c64d0be92ab630985988ca319442b64aab815a12da554c1810b1d2a9e32c85f4954b27bc3d74aa3899a05642b74aa1813e09da54fc4cb153b11bc2b6476f900e1dba54dc8150fdb201c3f649f3830209cc4f989ec9533280c2484a9784ee12342c74a95818e03b2549c7c30fb21dca548c3bd073e2a3e25089cb092129065208492947f060451f4a8d81661292543ca8704e92a2e313866c95130e7c2484a878f761d7a542c6110d912a0e0dd85ac8f1306ec2d547158e2a1e22540c42f0a050abe157838890170c5c144476b833e167a0aac76b10221cea04ec155013a0352382c80b0e091cb639680688423084410583628fd31fa41f34a7f82a60c7c1b04a7d813e125253dc2e506bd1c7e38f805294f319cc4614a778cea230a381c09f09251c06381870094eb0ef42504a73813e09d23d3c8090f4d29c61c9843b075d29be15a8a6d836a079a502c30d140929ae31881b90b4d29a636486cd0672279a524c3db1491299e22183a894cb110c1d74a638c6219ba530c2ab0076036252fc4b507ea12ea52ec13f02960e124e1c52313851b4631a86d094b70cd43664a59858605840764a5789c2161252ac3d10b49294e2e685a694a319c411b8666949f061c526c1ab03c91e8640087a094970f3c25c4a498c5e1692523c3b30b5920a60cb82868e2708a41b046b1832e169a357c849003a006c33b88290ce61abc42686b104f11abe3b387130f6e007c00d8673109a1abc24b4a458c4e27923dfc8070f7d290e0c681e49483272c25047bb90221eea51fc24f03a11cce1de85988e1701a438587328fd31fa4408879a8f631ec440787d08e1f1c3c3cf4a3d820e0b823acc7150eb11d4e403875294770cd45054a398c2a166251bc6150b62166a51ac329052528ce0da85a694630cfc16d4a2f8ac228b632086c894570f4c2d24a29832e0a62513c23f00ed1c3e38787d2944b1d843c047798ef20bca3b0c80f0ec1288e2a484b48fbf203c3ef4a21936e1d3a3a0c7d90e81287e17182da943b1dac408877e8e8b20243a24a1b829e0d3250cc50709fd285e2a886cc942b080c2fb4a13803e006c24a47558ca60d72388c7110ea928462ab84290a09283e31686ca941b26dc3af4a0b855e0a4a504c2bd05291da638a8768940f18b43644a058616017a501c7130f6d280624a87e38fc620043da49ff84ee27f63db89fb8fb21d9a4fcc79d13ef203c3d849f58b1e27ce4eb87648eef156425d474b900a1d2a38bc7170eed1e8e38987a2889f0f14250844f0b311e66402879893e31d7c4f7c8110fd127b61cf858e93cf11844f349eb840217f24f4c1af0ba616aa4f3c24300ed279636e86c8937f0a742d8824f033e06042cd81cb0fd220443a749af937e259c34c89ae93c718cc4f0c6d70d91277e05c80b7135127763b887ef90021fba4e8c2d70a09271e1a185630da526fe4df89af935e25b24e0c71f138d26fe4df89c103fe08040fc88b110f220e434b869b12de255421584290846005403b805f13a2041c1a1813305b527464df89c103fe0804458887910721a5c34d896f12aa10ac4e8801513b7041c27f49d9865a0b6a4ebc7110fc52756059828893a7067c14349cb93961eea4e3c60b00a526fe4e081ff03f222c443c8839138e26fc4b786970d4225b44aa810501fe01dc02f85f50a42118c27d49bf938e22c443c89af12da1a6c4aa8105137d272635986c8938f21e445889c9138e14144aa86a112de0b6c1a189bf937e17d24e3c9c9138207fc0fc89c712aa1a844b785f50d8f1b1c16d49c7916221e441c850313a225bc34b896d138e148c02f49c9938207fc458887905aa27244b789af12da1a6c4aa850513a3157c2ae80768e1b1c343b08274939f1b5c4e6c6270d95272e38b87ae937300040c189b89393270416a81f9116220e434b86a112da2554181805f138f148428149c38a42017a4e0c879116227044b789c3137e17da4e1c9c112de270c1a182e09383270c2fd82df0d2e25b418189c0938722c443c89c7024a270c08285f7137e25bc4e085fa9387270c4e3c2d90bee051c4588879048601dc4e2c45d0bf5270e4aa869b12da1a844b785fb116220e416981250602017c20e89c3029225ac36a86cc93872554350896f116221e403b863f0bed270645888390d2e1a844b689550602108c02f49bf8c7e18f403b472d8e5a1c8602987078e0e1c82380c701000126f621585fa937700044dcc0530e02202438f49b790221daa4dac4291367157427d49b185ea0b6a4d7c67312d526b6212839693571acc36649a9834a069c4d3c00100d21c14405872c934b1cb403449a3872617d24d0c0c7096d267e0da85aa933b25dc4c085b1131d266e4a784bf12d5) (q (ReplayFast.packedGroup 6 0x1a8c5c34b9f85ca2d225cec7b7092508b603c807d03a108a6114822d0395126639589a50e3e2e141d0849887370e6c2484b49813e2d245128274973707dc2fb4b9985ca054c1af42e985d22e5e0508274972b050c1c24b93801a002401a4b9180760faa5c7c977171b17fc4c74b8b88b62b6a5c4c6250b492e1e3398996970b145c2898720941b283442c4b838ce6257a4ffc09f13fe2e02235c51308d52e062668702916f22dc43f872c96ff031c25a419b833a066c4d3446b88d615b25bec24f06b92dee063829296f305fc1394b778cf219d44ca4b758f6212425b9c4bf098224e25b8c2a3050d2dbe12782a706b92db623083dc96d717142d24b69924e19cc49248ad915a0034004800b0ef920de127883696cf17fc4c84b658ce625825b1c5130742124242cc2e510b12d865b08b6312aa150c4a34b638a6a14ec4a24b6192de254c298896296bf07cc2fc4b5d8ac2158c0064b5b88aa117c2074b5988da11a439643fd87fa10043354b578f1e180c3e44b55837216b25a9c97716a3180c4c44b4f840217da5a5c45b0be92c6e2e685a495271a7434c8920952300dc01984b694cf117c1f14a398d361a644ad4a1d8292042244ac98d0c0625ea43ac875130e180c4ba489180e2159a446c06f00d6159a444c69d0d2e24a2442c14d019d2206252887d95260a2a43cc14d01a102062de89768093020402448758c02181c4b9487191a602cc483486d81920a4a434c69b0d3a2462432c2170bed142e3be850b0fed218602d810890bb00dc01a85ac831f05d40c74859854e0604139485588560e5a427c159055a0d8a0c7c219031d20de18b82a3033e0a1c50e835c90471304548481f8b6228e200ac8470029203641a880c901320c44044807905a201a402c84f10091fde41c87f68fb3212c3ec47cf90a21f3a3e4c8450f911f1e41987c68f8720ac3e14793904a1e4a3c8c8410f211e3e41e878e8f1b209c3c6478b905e1e2a3bec8370ef901de4118076806300840184811804a2c6a407c23114cd01260108048808b008402240478042011a01fc079007d00f603c803c808301e4020403f805200fa01ec02900790106014804080ef207c03b400d801a01da005c00b00ed00260048076802b222400a480d90e20052404c8690029201e4308014900b224400a47f790f200523ecc88d00291f3e44a80148f93221400a47c790da00523e1c85d00291e4e42a80148f23220400a478f90fa00523c6c85900291e2e43280148efb21d400a406d80da0052035c06b002900de01b8014806b00d400a403180620052037c06f002900ce019801480a71df402940698f9e01a2384c7f70e11000640280008e3b201438e475b90121d6a39bc8090e6d1cc64038730871f203c1c74171901e05c23a4c80f0f911c9640887248e8f20443e3408f8f16023a3a1c78b0e851ca63ec8728823f1f6408f47358fb21f0a355c80d0d550e3e3c7838e8e631e441c747298f260e3a392c78d071d05c63a48170823f1d1c08f408f8e6a023a034c73100d1014e39480528e471c8c02947098e4a014a000c709000127ce2df89f293bf00ac4ef49a9805a26a257ac03715e929a601b8a68813b0aa404e4b1f85922c7a58ac2c916292bc615b8af0817700ac05d41a9805a06a21e3c02f078d11c603f8470807f006401f403d803200f2239c07f08e5010600c80409637086458d4a67810a2d2a532c02714cd122e0138a648913021c24543e3806e0f8a1eec03707b90f8601b83e087bf00dc1ef43ad804e0eb2024c031009112160438484890f021c244426d810e121a054c023015109a6042826884cf02141334163810a09b2041c08302c505a60418168808b00c402240478062011a0b2c08302c9279e01b89e6819b00cc06640cf8066033a0e1c035038506fe01a81be81a300cc06843a9804e0ea2055c023015509ae042826a832b00940ca41678106059a0e2c0350389070601a81c0875f009c1d743ab804e0eaa1d8c0270761064e0128192832300940c8418f804a063a58ec02316392b6e21d8ada94e3009c5384b4d89aa12ca5a5c21704d52d260ac82a906bd2d1e099852d168b01741894b43808603b25a0c42909f52cfe21485f4967b118c22a866e967719a422b8670967318443344b37885218e42fa4b3588521192599c2a113a92cc602180ee965f041416d4763900e1d8a596c12107052cae0a482da965307e416c472b8e5601a2593c54d0d99200629786cc8fff14bc2338572845f08bc11682868e4f014c3e787268af715ec338475d8ffe20043ea470782860e1a382c7050001094612880530e0e1d72592c1ff05b12c8e17182d89643057c1c14b1f8bca139434a4b1d8126048c0544b1b82ea064a58cc04301c92c5e0bb82d8962b010c27280ec962718443694b11834a166a587c3a70b292c362f284d90d292c2e10082d896130f2c25b4b078732163a582c5590da52c0e132866896031bd457fc5e50d292bf623f866a95f708e42fb479590121e5257cc1b505212bde0dd829895eb0f7422984610cd5149e292852700bd112629c857308921282187c05b00ba0c3a579c4bf09212bc619980c305252bbe18b8286944f00d45134aed8c6a0d043654aeb84b618d43374ae989962a22573c18115cb0e7c3f14ae3846a19a2570c2350cd92b7e1a385630d992b7644680768e57) (ReplayFast.packedGroup 6 0x324e0ff82e098e72f5c01e4b7d98e6142c64f805502ce2b2c412826f00ae001c0028003100a0c4c6498b7d189b13743ec4b7d8a16327c56588250046008400380050006313407380ad0fb2142c41882f115962094416829d000e001400182c90f1a1a6414487c90ede29143c18b7d002931863208c609927142c418882d00ae001c0028003062a0c5c3c582d919261b4a653c1ff0bf9329623084b29947090c1a64c9f991a19cc64f4ca183fe0d041704c9f991a327442886df000e001400188050d3a1a6434d878b0f921df42a686c90d9a18f431f834300ed32760038005000631cc64dc697100932661788c7a992f0a7418f80b905112e5e1778b96992b154c37186c8877315141dc4a7b853a0c5c53d4c93847a01dc31e8204992320b424d850b10620a740038005000602b406881450512052c18b8c8f85b61e2a646c007000a000c3ec4c59804e00842f18c589917008c010800301d603bc09f80d09597000c00280070fb220b42858831053a001c00280031596322641c8c498ce6201461dc2f1013e14542668b9c8f6f027c26187b70e052b2e4168acb106a02cc2858831053a001c00280030ce619d4402883d05e2027c2618c17150e09d4297875f0ece26dc501874105121c0c06a83210a0e054442886df0b012b2e0698007000a000c26a8acb0a0e19cc402850f18921df2565c50b1062000c00280070ce62014178882d053a027c13a8767140630ec003800500062b2c3e38607108e1dee2ef877a9597133c565450b800e0014001884b0a1631ea544c09f1511321e2ef8c32990b035c0aa828a8a17142c34b885098f3138c63c4c83858e001c002800309ca30cc5d5c6f3175532060c085bf13d9314e2f08c5298ff06fc2d34c7d837e16b23bdc0270042120c269841085e70bcc384877a876b0ed44d34c7b8ce6201263cc2c717ed305e00380050006135427184df106a1e4c419839f182d2116422882a98ef02cc04f8c0e97ef008c0108bf698eb138c5fb4845800e001400186770fb1142e639850b065e000c0028007100a1a74417450b80060014003850b108a1b2a639c007000a000c638c6730fb131be300801498d329d43c848458dc21f62285c82d000e001400188450a161f62633c1050a0a17cc170450b8672001c00280030dc21b3429785550abe158c0a68143107220d463387930ce619dc40287c30a1630aa633c02300420b1c0724845908a310e0038003000a19d43ec484598ce18fc42280070006001431a8c4298cf01dc319863d18ce001c0028003002a31a44224c6d865e31ae17d82d898d3001c00280030c0219e44024c6780ee18f44228007000a000c3198c42973308dc1344a6986362e6208ec6db14d104561b0811506b9045e36c86c8822704741af81170226124a08ec11d0232124a632c4db0969318e2988a9c98c3190c03b4c5f83620cc414b4c5d83fe17da62dc321050d314e010802518a53166241841098af154c4f14c25984630940b34c55976a2032629c26503d1314631a863300ed313e2d285ab0c6206fa626c0550046008407780eb018a059a544c181151209da625c057004200940f281e9046609aa5dac02300422ed2624c54909fe30045114c478c0e2012618c5d7186220f2543c4c3013e2a1c5464ab989862ae2622c0ef01d604fc0b34c43907a31062ff8014987f12fc0ac8703187b1ec42b74c3b8cea20f261cc5d107b930de1978c358dc21b32619c607002930c60038005000617842ef878d13e620ca617c3a1073a26ea616c607107930ae25f8a8d13962e02614c0230042056c06180e4984f051c1a44c2582821b32611c14302cd30862538ac10b3d307e2ef8410983b0f0c1e289a6983714245c04c19813e27dc24a4c178986027c3db8494982b120c2074c1387220f8a608c4830b0d303e144870d8e1a1db2606c2db04360b82605c2e7106d30260a18082980f0cfc16c4c058d3a26bc48d48b19162002c00487f6980713fc2828133087a017a4dcc17d137130060a280cc97ff0a24115828a97fb06d415e81e497f71774021840c97f3002c006803297ef058407743b987721282104c6250b4d07b6131866c82df05bc10481ec97eb1d0c3e24bf38c0e19d44594bf18c022622046c745011929ce1548a7297df0fc41c883aa97db00a4016887b0302073a116c22d030222ca5f5c72b0e3200fa5f4c0530f592f9e2ff897697cb194c0e5450d8a1a12425f1c2a7125d2f861728b7c97bf23fc5dfc607177d2f7625f84a0855b0ab40ac836097b70e4c21d83aa97b3182c3904bd78e3a1c8a5e7cbcf07cd2f560ab811b0add2f4e303896497a3221c30380f496b3181c46a407f80fe2d625e7c7bb0f352e7e1548b9e96df0b945b74bcb979613ea3fac46d0ad9183e3fa860e979b17fc4c44bcb8292140a5e4c1bd0b592f1e0db8290978b14244af4bc3970a2692467c8dd119e1bb446c4b87859e22245c34bc18872121244fc89f0012003400587c2977f19d447c40f58cea21ea046c139011a03d25dec5b50b1d2eee005878c9773002c3ec4bb784c619c25dac0c701d52ece04684a4976313745bf4baf8136124a5d6c4e50ba21a525d5c5df0d292ea61e985ac974f14ec2524b87970e2e96351899897472e145c04a898ece1d0450187650f42027c266803b073e2a24530856b07d52e860bb8202970f))) (q (ReplayFast.packedGroup 6 0x1ba637886e900292ed60128831004620e40028003000e19dc3e182f1188620f460b80050006001c33b87c305e21a543748c31108d008e0028003000e0d7c621883d004600842b48c9b10a231244128c35176a03940618673100a181c34e88470f161b746288c2c9893001400180070cee1f0c41880251891311e44286cc988b0d7c18a833f173e20ba61ac055004600846224c2d867e1b2a614c6d70d992ff629884a4976b0d7c02a80df02ce050414946e9988630b20eccc43107a001c00280030dd2311a02bcbb506bd009614d8c43107a0d7c00380050006212c33b87c318521fac02b8851004a1e4c15582a9104e20245fe8c530f22005451b819705221a8c194878a804b015c4288c290fd61ef4425835f03b230d40124bb589ba2ed261ac3290d4620ba012c0050006001c14d86770f860d7c02a8023004220c41538827196600920ecc0050006001c14d86770f860d7c621883d05260a4405680c7032e20d45d3883918f220c4153882717fa1e446568a370bc2211a02bcc290f7a001400180070536212c33b87c303b220c415382a9104e20945fe879100ae30d463085e50f8d015e1af8055004600841a38025051e039465880ea804b015c010802503c207942f08c8c98c3310c41e85b306be0a4c14880ad018e065c41a83bd1841076661487bd0536212c1af83350dc20a4c05681d9018e32ac41a41d986be0a6c19a829105261b840028003000e19dc3e180550f260aac41381b1186a07641c3813f019e059403b8561169a11843674c29800a000c003829b109619dc3e1835f193a21446548809066a1b841498c290f260aac4138cb5029a1b32614c35f0536001400380031952202419a82910dc230a465a86cb159700146308aca996b0d7c14d8005000e000c6548809066a0a4437081b10d9a1b2c2318076995327dc0028003000e0a6c33b87c3188620f415382a9104e2094654882d0d2a2c7c33984e31066201441c839f0a2a1242659c28f01ca03ac0a08cb189c6059a657c4290c5217d2656c0270042001c0028003174e129c41c83b3077a1f1c26f840c986b0a6c1af8293015a30d441a8cab105b1b744164c3586be0a6c14881b10526001400180070cee1f0c06380cb0f2601dc1548561186a2022655c801094932a6621883d000e000c00285e1193f00543038c7a97fb0d7c01080250ba62ff264bc4fb1923118c2fa4c8f8c7a15743694c8d846a09aa645c6d30cb21b3226bc0c709ae288a626c35d0e2a1ee2612c23f03812df60ac809f01a92b2e12081c0905b1b84625478783820a62115c35f05220a6406382cc844f08ac113471382da09ca113c22706b91a4633d880486bf001c002800306be1f62285c65506c511ae2618a8c86bf0d7c33b882a876b143c249435f8a1620c4416869110a20c841af83b508d6206c38a8cac88d70d7c56588250042008c4168b7d106a142c418829d0d22214419083b5051202b40738151192e322c64f88390a76208440e8007000a005c00186bf045e32b43c187870ec61efc3eb84bf109611242b782c9134a1e345bc8b84876b0d7c6268b7d106a327c41c869110a214ec2858831105a0c84565882500aa008c01087730ede1cd43c184bf094a02b464680e686bf2df441a8c9f10721a44428853b0a1620c441683211596209414e8821103a008c0108017097a309442584e510660d7c3b687730ede27dc3b087350fae1e0c40a8113094a0ee4235820b0d7e02b405c872101ca26940a8871286bf20b464f8acb104a142c4188c250d2221446268321053a01540118021051202b4072815102ce04f41da881b0e2a0d7a1dac50b193e0154612802315962094010882d16fa20d4418829d0d2221441908289015a03940b3813d02a202dc1438c971072212c2728833097a313429d8821103a001c002801700061a8c35f878b045e0b6c1af82e30f061d8c3df8273077212840b683b4991b05446478166989b32340a08acb104a0084011814b189932362858c9f16fa2b2c412805500460084001816701a2313607380e5184b1a2c646469196fa327c565882504de142c0118021000e00140018c4d0f1632346128691068603446544c69849e29ee23786568d23142c1378c9f0006001c0028c4d0f1632346128acb104a008c0108ca90d22000c0038005189a1e2c5be850b04de21e40a28a7b0d991a4664887730e6a142c1378c9f0006001c0028c4d0f1632346128b7d106a2b2c41280230042034407380e5097a139434888330d961b34630852f18d13246285826f193e000c0038005189a1e2c6468c25159620940118021192232a6073868b01c93246646800316fa20d4137850b00ae015406888790296324465486cc984b015c02a8167028204f46558c24995b20b464f8acb104a142c418829d00aa008c0108289015a32b40734b7985da2de2105c2ed04e6082c1ae408f8136023a656c15102ce0504647c13d06bd31364258007000a000c339869d10092df65658825000e00140018c4d0a162b2c4128c9f16fa031402a8023004232b253dc05700aa001c002800305b60c4c36a87d886bf142c418882d053a001c002800306be29ec1718c8e995b039c61184b496fb001c00280030fb22df44288c9b800e0014001867319352df65be8003000e00142ac877d109619cc34d880499570b6c654c6d50625) (q (ReplayFast.packedGroup 6 0x1c6c020444b8266049c16e43b5824a0422103c20704450d7e10c8202845304a41c241d98a8e0c9435f419d8a7615b203bc3a1073a26e202bc4a708961292011c19d0452166a010c17d04ed005e15a8296800f027c01040058bc21a52001c845002e12f400380050006008c14d884b00ae20941da80770f8e20e45fb8831054e209c62c85e51895015e02b84c31069015e425829b097a001c002800300ae1e4c1da807705560aa43e38839104e2c044044023800e001400187d9002e12f41af8007000a000c03b88390046209c15e83b50f8e31642f280151896076434a407786be001c0028003099a12fc412880d057e015a011cc43107a005c25e8007000a000c0118673100a01dc34a83b5190e1f1a1dac4bd06be001c0028003099e130462a882480ef001c00280030dd1008e00b835f000e001400182bf05721e4c41884cf0986027c3e3880d093e01dc3c8401786be001c00280030046005c5148824856718ec62e427b8c6e1b2a013c6d70d95005e0018005000e008c1af8017076900960a280ce802f008c1af8007000a000c00b882d1011005e1a8809f188620f413780d300460094003800500060acc0e38181059a005c3dc8769193209ea00bc09f002e1252010c39f1402320200bc2b306a2008c13780d3038e0b34345809f188620f401282b30302005c4208351004609bc06981c7059a001c0018005073e1f1c2e8877d0ff61d4401380210822119c26b88470906322226bcc43107a060400b8841004a093c2de865703961844358449f8ba2009c01083d309b21032159c827000e0014001835f0566008a00bc02306be001c0028003002e0ace15e87d884570bb40c1827a80ab0f7c25d4017800e001400187d900aa20d41158839000e0014001878d155220c4011802506be0acc15f87c30f26027c0ac882b0e7a1ef43e88a610f8e005c24f85150a7620144288c450daa200224fc023004e008425085730766119c20486930815005e02a8835000e000c002835f00460afc3c982b30f86027c012822b10722aa441881590f1a20ac39e80d5015e02c4621883d0b6a1fac3de844f0302208440e8017187e1f8c24f839d0336167a115c007000a000c3c68aa91062008c012835f10960acc15f87c30f26027c03bcc43107a06042da80270042001c00280030ce61a2c40282f104f61d944eb89ed0c0e1f1c4238483183d015600380050006008c1af802515520154348885100ee20e42a484d7143e001c00180050f261e34621883d0f860b3426a84b50966027c05683b310561cf43f580d7103e00ec423877b0f8d01de348885106be001c00280030f1a2aa44188023004a009c01080770c2a211c56587c310960afc3c98159013e20ac39e87d116fa29843e384d9096a1ffc60f407780460d7c00380050006287c11580551066155c03b8aa9000e00140018023004a0d7c4178a29857e1f62419c22b06be310c41e8007000a000c3c685b5004600945148077051a12ec1e7883310960acc15f87c315121e4a514c35f000e00140018aa90b2e008c0128a2900ea070414c80c7162528a62cb835f000e00140018aa9004600945148b13943e20ba514c35f000e031c5bf84bb09b60f7a417c0050006001c3e1835f188620f43c685b510621e4c04f882b0e7a1fac5be8a290b3520ae621883d0f0f06043bec76104ed1a4602a822b06be001c00280030b2e0cfc2ac87870d9a1b4c6288015188620f400380050006212c30386d5100908ae02a835f000e0014001878d004608ac1daca1f105508ae4178025188620f42da8aa91062216442580070006001411589f30f8e136401187650fde0ed43518850876b0d7c2ac84b3096a0ecc1468b130b3108ae172822b10550156003800500061df402a86a9105d08ae003800500060b9c34840558006001c002877d06be015419f86a110a1015600180550b2e1e1c0858007000a1df4011835f15961f0c11587671406212c15f8793013e0ed463d4acb8006001c002802306be287e15987d88457001c00280030f1a008c0128c43107a0d7c137818104560afc3c9809f143e09ea115caa90b2e001411581c104720b82554c02306be001c0028003105b0ae43ec478786be001403880cb0f0d1ede06582988047008c1af8c2d0f6e214419a8293052220b455486cb0d9a05345654aa9988620f4003800500061b94619482d86be008c3db8851066a0a4c5548003109617944168b1f161a311a3dbcc2d188620f4003800500061edc61949cb982e07023dbcc43107a30b45548023000e001400187b719061f623dbcc2d1552008c1af8007000a000c3c987b70f1628d405687d9000e0014001867717561f0c26f84d9107220d428a8ba713961c0a3dbcc2d1552008c0128007000a000c425867717561f0c26f84d905d620e441a85150f6d30b60038005000631c44024c1784822bea554c8330046310c41e8007000a000c42586770f86305c3c685bf073e30b441c8c790f26027c5548494985b310c41e8023073e000c00280070ce6201433b87c3182e1e340c085bf0a2a1f8a554c7b513ae2aa260bcc43107a001c002800318a6327a554cc43155220f203bc35f067a0cec03b447b88f6199a5bec35f000e001400180ad018e2df43c94bb582b20352011c007000600143ec8007000a000c63d8023107200140018007176a) (ReplayFast.packedGroup 6 0x2a944b68991186205544878c250fd20b8c3d282850cee240c36586cd0c2218f4264868b0382053458b8293124e0ae46094c25857a309436586cd05220a4c31e814d174130963d28673050a254433b89030cea25e418a8347066a0cfc3458931124e18f43648b9f0a5e23745e78c248fd319cc4c18aa512da26446188155121e19dc481867512f223b43f48315066a0cfc4988927054e2f8642c8a2517c11fa633a867312f219dc48188ed030230c44c18aa512da26440aa890f0f4a0a142d886cb0d9a184431e84c90d16065c0a6859b05261fac14d876104e51e961a2876a850b2f945ec86cb0c7e1fa20aac6750ce625e42d88677120605544a887a5050a23b40cf829f030209cc3b287110fde072c329859a8f4b2f9433b867312061e943f4868b06720d0c61ac93105ca249a3d2c63f0f4a1b2c493833718270b9449842858ce619d44bc8677120605544a88be5182618fc3d286cb124e0cdc1428930982719dc33989030cea25e43f4868b06720d0c4988285124d2f962b08bc38c7a1b223f4c6730d9a2f0c2b1868a8f4b0d043b5c63f0d950a1614e8317173e237426e8b1f1282132c1cf846f050a0ecc25985590eab1aa44b042858b620f9c3cd87a513de1c543aa859882ab16c425f82850d9a1b2418a8611048618f43458339068624c4493815505ca237441b88ed163e25041de839f08de1fa42cc4285897e16c42978bcf12821dac1e283c317ca1d943b887c118262a342528315050a23743658b1f0c2218fc31e88ed0d1606044df814304e624c417182c707052f962978bcf128212fc2d888c5109a1c443f78c35151a129446e89df163e166c476829f03022f9261ac4bf118a21343de87c513ee1dd460983150d96184431f863d0b361a2c09b855f135225842848bae98272314447884d156e2ccc14f8c128ed72b0c25086110f821f1436587ef0eea0c543b58b331827304c4764bcf897e16c41de839f08de2f3c53a4c318cea19cc5444c2d8486192260ec56113ab0f3c2594155853a12fc059809f02b227540aa80d498272c7c46e4aa58ce6260c33a89790dbe304c60e86c904862a94345863d0c662b2a612cb1f12812a9636f8c1d0d92184418a86730aa2254433b89030cea25e419c8347029605041a189311522249c14e82e5154a31dc46e470d8e1a2752552c4e30b0216142838c2512820ef426085b3073e16645528490984b120c58a8991137e23b260ec6730aa6053c2a6868b12c20d0460bc6a9124d304e33986df0cea25e436586cd0aa6155434586350c7e2b2a601c5ff13151a2e042800b001a0024402408f853a231444780b3013e130c45b86a9151a0b8c17789270f7a1f1416d89f70ec203c424a8aa1011e01da264c0850a5e19cc4a889830cea25e41488299057a1a2c34482bf11da011446e88850b6a1324008894118030f8c5fcc40d081e10fc1d745518dbe154450b4bf78bea21d22a8c08509aa154425a86c909662fa60a589e697b302141a38345144e002c00680090d261dec34582949787158436686d30d0632925d3c04303d12e8e02181e697430904374c0850dd12a2656589788c8f0aac54446458c8a01d43234a898b7e2a2203bc01d00ed2e4e0178c1c950f1aec5c3419b805a066a45bc2a1150d20fe41f88b696f30a9c5bc4b7d88c62d2a5b3c6370b590ad615a8c5e918f08e45d0435f88b2231a0bac17506bd2c4e04a8c009603103422984108f2302140058009001a1e42404c08500160024006880895972d9c4c54a5594aa2aa2012c095004928063058a0095632e344c44aa9810a0024006800b0d212a4648786731219289e0428a268dd3002c3744a779332267c4a848b58e861ee2042c08514ee22d253cc51515e5232e17888c3853a09ca451c6191785223600881088ff30c8440e408591861fe404288a28ff3230c44688cb0daa1b743fc4a61835a0a4245fc00f0151021644688cb0c0e021445f4a5389f20b6a514c6270dca1c2e19786ca8c471c2c3114a218c5a294a50fc28b1442073a502c0cf05fd2806390871b007d270e0ca817893730aa461d499f897e2e9a47dc2a30b6a067c2cd87f30eea316a478c1e903ce05cc0c948c7872a0f7a45dc65506c1228e33988c691332e1438d477d84921df2446ca790d2e231a42ec2a5013e0bc4386885c8a8f1d4c0e840b18162151c252485d86422752428c42b09f5212e2e4899e908f2f644d2450b8a1615ca422c20f06b9076e14c81db0525186e08382de88e72fa42394087820e140a042c087010a180c45d4327864e186c35f484181de03b404880d0907b103c60984108ff32ac446342ff852a309414942fd85fa0bfc02f470b8e161fe241cc3410c7e1b4a381c4c30e0513262648ac4906b06cc2d34833879a16aa418c3390d9920be36d882d8c860cdc36548079146002c004800d100d20ae498892715de243a413c3cd006d209625f80a110021ec424948219132002c00680090f25207614e8286833b11b4289819c9003055c28b856e8fff238447d88f111fe23d441b88f28efb093439640038006300a3bdc00317f11ba60018b9280db000c03646b180062232035c00300d500ce001803280df000c0374035800600d2349c003152100de00180368d23000c42e45278006149a2dec0031409135e00189c280bf000c02f449f813e056411580d91746)))) (q (q (ReplayFast.packedGroup 6 0x30ee1648b30978311445e04c35817a01aa4ddc2b918611dc633b8673120619d447c89bb0ee130c60a6814f052526ee4dd8677158e23f433989030c4e2f62612c21704cd26ee33b867312062f644dd86dd0d96053c33b8ac711fa17d42fb845b0476227a60ec4d906bd305e0d781e497ef06f42d34bf58c0e240a5efc14f0b4e169422f8a2697bb187447d4bd98d2e24125dfc42b07b92ed604285df0906137c5d5857d058e0b140228b81983e103c1c8848a958f19dc33989030cea180c47c4abf8bbe137c20349fb887a10ba4ddc6770ce62f7c48148f5897e14c42b648e38cee19cc5df890290170a7440547ff923a060447142e791ea23cc17387fe927b052c1a441558a0a13ec0938108811319d43398677096612d44df8681127a023c309808908b20d7c1ca841113f61b4c0a58a2717b21c9411d823502aa0304021869302f2065402e89bb085d055604284b3072a116425a89bf0d0a1a0433a86730cee05540228b13001e078c27f8193087a2ab602c852c93f719cc25984b5137e24f4044839508b21b8401086770d8627ec03881450c9217cc1708aa58cea2a3634e8a3f9246181c48e49fb8e4a18fc11e842f00b6017421e831309fe0b644ebc095021126fe04286cd17d21b2249ec0210cea24f24ddc6d30bee052c11d8724927b1fa41fcc60707f11fa634d895c8ef716ec1cf84cb13f51dd62d985b112791dc630388fe8e4b0214004877a87f31a6c4ab43f38a2a143c4aa4155810a1dec3498155019908ae06080a901dd066e1f983f9088905565ec8bc6811312d401086750a0a13ec0a28095024e0424042887517ee2b4c41c8461001a1a4a010c6750ce619dc4bc89831206213444788c5154a25b40aa86e10dba1a04341893113220084044896103362504265846f0456254425983b306be13ec28389f8833719cc55281550dba260c010896d0d021a0c3708931132202244b086130cea023c4bc8677080e10440cd8459072a0f8c25a877509fe051404a868b00621dc402d805d02120c4c3924771828a1a2c217863f0ee11dd634184b50ce61b84498896d0cee240c21e852d085e1dc4361863f0be6112c3458927019603141728a9111ba0a7418b8b488ee31b4c2fb814b04761a2a0cdc93112da240c28284fb0a0e2d1c093819b08c217d4601419b833612d41e58145012a1a2c08480310e4b0d04328c1fb05b1066e1d989830b6225441f1838b03361ebc4f78aad0b322afc4c5419b897e00e42d888c5111e21345c0849315e62ebc46e80a100ee010c476824f054e07443a789ef0f76167c250844f0a7a066a309c50b0a0a13ec0938547888214b2285c4510872121a115c4bf0b620ef41cf846f07ce27e43ce879b0a0e145c28987df13ee13ec2c78495082605f40c1809b0e4a26ea047ca710a0a13ec09384430a59022633a867312f216c433b89030a1202242598951097e14c44118c3f1282237404787af0f6a27dc3dd89d70fa22ff42b7856d015a05442338b15080e23b41cc8ace811f30fc46e8825097e23144478af3175e0e6403b840d080e00e4021846711da15b412782a70a8e1f4a044c5090b620ecc044890f011e254425f8531158612843df87d30ca1023e28484b516fe02b40474089876614242d8888f109a0a74352898b01121b4c18a822b0a1614c429b8951096a02b43548289124e1db43b8876f06821d843f787830d162e5c2cc820b183a186403f8941099627e2285c22b062a0a7428488c5111e21342858951096a02b43548289124e1dcc1a087d70d162a7c60e89408a1714242d884bf1586128430b87bd0f8a27dc3ba8af3073a2ada115c343182d02261d985090c22118431f85990d161fac3f889f70e6a2e0446e80890a62254406284b48113022425a8bdd12a1022605680c509562542010c6750ce625e436e89910dc21a0c34286810d8a1b0401085610ab2158c345808912c1023e46e84cd170222d406a40898d52249c62e8c02804314bc33a867312f226442d8893112da19dc4818951097e2f3c4a0808f015a053425287bd0f821f143df89f70ec21c443a187150fa6200406a88dd011200840a881670256048416d892705ca142a044c29d054e243c4768291008606c45ad868a8043008404c8b3101de23b401c8a3e804305344a884bf118a223c4268493092a008411585090a260e744b08ac70e3e157447687010d16022406884c983620a4206ac09f05522ed2047c6730cea25e44b689910a5e2f3c4a084bf126219dc481829315220a74047898b0c261a944df896111da157c0b48b1511ba02cc04f8159151a2fd406a416982ce05a4094804301d5023e33a867312f219dc481896d12622644297829315222f3c4a08b4b011e1a2c62e892705ca0c5c5cf883711ba23b458a804302ce04a4075408f8a5e24c448181430abe05244b0808f0d52237449380e90bee0b6c0fc8285825e0c4a0aac67302aa0a1436586cd08c6189c31a898b0d16157c60942858ce60a144c587e90d92090c319868b068613223f4c14f0fd21a2c2ae8c138d4a25823f4caed09931a9c49342858ce60a145228627029e2d2c3458aed066e24c4522814f0c4e0d441a48335847617da142c673068e0d1419f868b124e18cc364855d0ea905563398aa512da19dc4818983132230c40aa890f184a1fa41428335067e30d2142c6731306) (q (ReplayFast.packedGroup 6 0xec21d4c3f107220eb20eec8d5002634940ee8593138633440058105029e13f456d842304020ea42fb85c70bb21932668c23f159707ec0bc49c386820d0c00541dd9a4a235400983af14e20eb402d805d15a6100420184fb029e002c51381fb068207742f285df159619ec4e14acb9a3a345443a8aca83bb053c005833b06820cac0fd8a270a5e2b4c0078d390cf602a40bc819503ba178c69e80d101d6334455cc92f129e243455c88da9a7b152428186fd05a61ae269dc2d30a0534e65698b529a43263c5e689769a2f345c6904d258b22349269bc8890d46249a19ac2430669349600983af14e2016c6924d35933234ce699897a9a4334844cc4d338c0e264a692cd251a63053c0a384fc9a4b003c6924d2f9a5634b65c38a3e8247048c0844d2b970e249a46ac59111a934a630089949a4f03ac07681290151235646a807314e2003c00983af00b6349608485028a0315742804d2394e2140a690c6970d3e262a54dc9730c3a25c246ac8d500262a6c68fc5df0bae0eb254dc59111aa004c2d783af14e20eb402e85cd0bc62a6a68ec89513312a6e569850309f60b5c297855d153605e40ca8d1b8cf62d4e5a9899495370c540cb89971536260268ac69f12e52a6e54d861d131134464bc888f118a260c476890f0046240a60cc99912a214ec4b64b4b9832252246ac8d50cea23546888013075e29c41d6805d087e0fc42e885e51a2a2b4c28182d7169619dc0ca4b4b80ea2d2a68cc96f097e254a5a5c64502f2070c33988751695345e34b8699131923562c888d497e32fc44c74d1595a619142324d13929e14ec4b54d0d84be088a46acd1100260e641d78a71075a016c200840311a9306629d896491ab2b4c007831509f6140c2ab854b05a6266c68586ad0cf61ae40548ac70dfa0dcc1b68351065203bc467c8cf18323432467c8cf11ae17fc46a4d118026157427d841b1a05343e5698d0a9a1b1db448688db1666253a685c875151134264c585ff12f1311647f8c4511f9341e4bb8d05931e181c4ca4d038b220eba680c30300bd33fe21f83a8935326a41434c3398661e3a67ec05f084617d267dc14b028a0b8267cc145012a034267bc05b00ba0c420e7c181054e073a3e7c00b0f9d33d613285cf03cd33ce314862b0e4933c61d1840b08720e5a60bc187182d295e2418a5699df18dc3694ced8b4a16b42e481be99d706241404c7382ae0564639490b9216181c4874ce98b92169a673c23f037d3396538840a98b306f414c8c5909622d52671c28f0b590ade15b8296804f18d40134ce1868a0d1c0064cdf83620a5a644c25903c125363208c88908b2534422894899bb0f6401b4cd78f1e31043e44c598f6e0a6462c8cbd19ae00ca3dbc3470f6d336e15d804901cd33665d085aa99af0f642d64cd586520b6a669c5bd0d71334666889928f9f002400687ce99a326342ff897a999f18bc3188724999b158c06585a30975332e3018970999318b437286ce85630ac457c4c6f98de1f22663c3d907b633160048036901b0034004800b1019330e30389829983079c0f2821d04d532fe22983dc996732cc4a54cbd8c82190c3924cbb8092139c0754b5d96ba12ea179cc2b01662a8445b85150a2e144c06a818305e532e615b8a34860f198c1114305860e0c1402f4cb789fe13ec07f842300bd28961ae8a2504e52ca61808b28996b1b6450b4c098b0e30242be4b758a120e7c5ba88f4996718044a642ad849e0ab25b6c5a716da16aa0fec1fd001532c62ea83dc995b16b42d385c707b932ae32186ca995319842c042f985f20bdc02f4ca586060c0402f48458c0e254210ac21510892f162768868823b2f144b54085810a0472001c0850005002e042800a80130214004400d810a00325aec08516b9149e04285268b7b02142de44d7810a135a022c0850089011e042804693cf02144f3405f810a017a64fc673132223744a0893111da13940024c9d96ee25e433989769937021416c82db03f203fc02f4c99810a1b6c19786cb0d720b6416d86cd047a118c08c84f50012042a644c3d10b512fa604286e90012003400580370b512a5615d8a9497ab08840c94bb9810a00345dc4add810a15742af8adc97772de43904b2b8b021614220826c85fb021417e44738ada2f542394407810a1744205840709ca01123eec4b30976136c0664779810a00345dd444d810a0a542d58be90b4d0d4e22e820d8a0a1ddc27d813b824e275a08cc14f1655008e14f819f0b6a06042c787dd0fce27bc4db87590ed2166c2cf82870516008c0e5827304ee113409d820d06a604643958778990f004400783af00ba064a5a5c14f13321a8c493869f13160cec5a5868a898b131453a4a9b8d7e2a6c2cd4c8386421afa63dcc7b13321a6c4b14c7b8d2e1a844b04c7993221a5c4c94c7792be1a844cb4c718bf617d411e82028f1702140058009001a1e2a630c7f10e6a131429d8a74800b0b143798004885b11641ca842c98bf004c213820498b3032414c4c558c861b4a4ebc14513ad314e0a78c4698a3170c2d34c4b8b8e169a624c0ff05bd2fd60fc85f691f323e447f4ba38bc62e8a47ccbf511f1311e0a384fe956f113c55b4c458bfe23e2621c6330d91095e12b866c97b30ce419b889e958f1dc448048e38296025a3b8c6770ce6240c56388fd0ee2238c47f8a4517b1) (ReplayFast.packedGroup 6 0x35b464b8aae86cb0d9433988d48753239c4968c0b12110d9609188d5164e0e642d78591075e0eb41d4805b00ba10042ef85e51aaa0d9437086770d9a1b2c67b855f17320e041c282c702c90d9659389470cee27d448e836512361f8c48b49f592d21a744bc88ed12a2240c0c087e292d32f4c4b447e3897e1f8a4a3cb271aea19dc6bd8bd30a2a25e44768931120606044fa8858926b2dcc4a38934906f20dc4984d7b932214544b44b278dbe2c9a46ac59111a92aee4c18951132225b455d89408ccb19941c34d798dd21c9414b4095812a00ca6bbc7a3100535d649385151235344e68989969ae71a8c34b8926992f10a464b4b7d84aa088a0fec1fd16f9005e0198035002d32462148c909ad335c42a78d6909fd35c6214854b09f52df62fb8ba116fa193256dc4ff0a06157456d4d6b85a21c5c3cd420f841e195a596c94f0986236a07ec00901fa35aa092c125165908a609782289abf2aa45aa869095732ae44cb48d59abe2352048c0910065357e2458a711abe13ea6b7c8b711b5235646a8d209217242c4844d6d8bea08f42fd4d6b9aca017a6afc48b075e29c402d805d1abd2d7e31f8b5e94fb240c53e88dc9ad301c432680f89acf181c34e89229acb18fc0f985f69ac7040c0354c338d160c1e0058c32819f0c1c0d8829105320aec0674d5b8c8606cc2d64d538da613ec66bc45d15b523562458d5311aa356c315862919ad356e6ad88d49ac307f42fb4d5f8a0628740078c709aa729c45e540f981f2040c6a9805e812713ec04985029ab729c42fa4d53973601aa46ac8d51319024e0a480929a7f25ac26688da9a5b110c27d4bdd8302240a46ac12316a6122c645802714e2157c2ae88d495c309743364ab58aba157c69f46b780120422183c6e90e4a0a62146c5cd0759048e2c886b71aa60c1c146812308860ec42ef8a058ce6342a479c54b08c90eae2eb85df07550a362c886b71aa60a34183c3930bf60cd44d182d70a0a053c479428d9a42354c1c986b702462b8426b828d059b07e42fd428d95c21adc09184d70602148c28e84430762178c2e68403080217646a983910726004c696828d06562ad4006867b08c6064428282d7060d0a366af8bdd1ab60d340098011067a059c33d80a9051a0b345024bdd867625dc4cb898911d626044868bdd125d2b8635b8d530726358428282d7137a2d4a183c30704462b8432e8465001935866a9814f16a60cd44d186290019357e1a08343001a157431984649a5b053c6964d5d8566342a6adcd5b069a052c0a784b89ab70cf425985571ab3002c1874d578ab235544f386c89aab15642594d53824635462c8848a9a9f0cd40fc8d4d8bee17ec214864c8d6f164435b4d4b89e617d4231864c85cf0b9c4814d498d3a249269dc011085634ea6a3c51f00bd34f612186c896fb05e403648f388c6003235bc6b7024634f427988f3029e122c5be800c9a8b002c6a1483785ca20da6a1c68b001230ca6a0c69d12392b861218ae097a72f4c4b64837924e243c4988983132220dc4764d3f8d160034005800916ad34b6039814715b6141235bc123073229c424580111a5a34fc28285af0d6e263255ac26315691ade0a7851d09ae141c2ac855d001a08ec11a86b7044605ec339899b0fc625da54cca990fc934fe091844307622d4c2ef8d0a9a7b048c2458a71002234ee2828d2d824e051c08441238b2234b40918a710bf60b5c2814d318bbe17443264d2d8b2234b25a0cb41001134b60918a711a6223cc64b8cd794e22352479c2430be9048e2c881228c3b276c30e84fa919f002422d808690c312ec25984dd16251ffe3258aa88d8b1a8c4cb428d81ce0a34077466380ea0d2230ecadb072601ba1b2c7ff11e50c3e2ab800d00121a4a067c095019d0b4e4c5861d130507761ff843f0909048e538812310c234b4340812314e2218427d8d2d0d8a19ec356830f1a62077418a839905a6198c1a8832906ca1bbc1b98ac70a06041c58e8cd7001a155c67c899b119e03a420084e699af0eb435884010d25198e27d8d2d0d8a34c437e854b19ad0b4e0918a7110c213ec69686c50a5e19ec1878d3103ba1bb432c86630dd60d3469d800d0a06155c16b82d301fe2c740b38ac71a7a0e8c2f1805f0322088a69ec99b075216bc2738d3d132e26044c4893f129e18745624d3d8b9e16b4024828f01ce25dc49f88eb000e236a69dca71075a100428181071a731a4c3584d2d9a761ae263ec5d318f9251e26589469a4730cc402486183ba0c3c4308d1699af00340048cd6977300245dc486194e234c44d98860861f048c1218341046a0c3c33985009a2b243414e892e8a03265c1a5c69f13110c3e2ec8d0b0cda1a045a9412394e234c42ec81dd0246140468a834b1a460c3c27d84631a5a19cc690436586da0d9435c4d2d8dda2ad41b386b89a2b29c469889b311ab0c3c281450194e234c42808d2311aa2d4c2ef8d2d1511140653889b3061e1404430c00d00122d5c345430f801a002443083ae8247048c3398a710a06048c27d830f111926364c689218d461a7c490498d92521a9c4c6488d970e2492187c071066e1b1435c867b061e049444683ae824729c42818d151a15024e04981229a4b2a4c49386a713152fc65f889949a2b01c446a85df16a533464bb8607131d23561d683b1002221822ecc3ff087e))) (q (q (ReplayFast.packedGroup 6 0x10142c045938bee07e42c8c2b7196d0b5619a8b24856f146c6a3425386be12ea103c62b18b90156006872500a907f619482b683eb109400641dd80ba2ab20ebc22106250706282810703ea07c401b83d504ad058e2e28d0a8247070409181fd08860b52091c1c103ba048c1298cef1916348412981dd0246070436681d70db607f435a84d719de1b4c66b8641191631542c985c70b9229940b18013040e095e00681050a09094e44681fd03ae135c0e084430b2229c41d882cd0b9a34820ebc1c103fa164422183b10b9a341a0e0c2570ce607f40ee8257024626ac2c88a7103fa110c1d781dd04ae1414291801103ae042403981c1125a34820e0c59114e207f422183af03ba095c28280110a46075c084813d00e214745f783b1080212cc4eb84d70026048c4c689a3137a197410d8d130381075e2c88a7103fa110c1d781dd04ae141426b85d917de048c18082cd020a175c2f4864508ca003412981d68baf16440fe844303ba095c28e83b108022fbc28383990bc619ec259899b0bad008e44588c1130223ac01189768baf2a644c088eb12ee2b3c48042578b22077409185db04ae2c9c04742578bae07f422185910bb6095c1d7801114e2077404785050a3e0424039892d1319175e0fe84430b22176c12b8a7103ba023c28f85d700bd176e2c881fd08860ebc00883b10802176453881dd011e141428f88fd0bb6042409e85850dc6341a2edc12303fa110c2c883af03ba023c5f788fd0a3e017c5388505020a0b3468585db0dc61b4400648fd83fa110c2c883af03ba023c28f8a710a0a00441d884010bb223f40848073027a16145a98aa7125923f60fe84430b2229c40ee808f0a3e017c1668b528cc3222469545db8c661b3c3308464875700dc01984b883230be40fc8b0b0322098c17c822285ab17142e883b083bb07740fe84f305aa0eac2ac855711fa176c2e8892d140923f60fe84430b220ec2201c2f905b90eae0ee86730806157c2ae82d503fa13cc2218591075e0eac00645d7859a342a201c1dd0ce60b540ee81fd088616442018891076217446a58d168807164416a81fd09e6122c46883ab9ada342a16ac1dd03fa110c12bc5d70bbe0ec20eec403181607740fe83ab09ae100c27a812311f907760fe83ab0a3a135c16a855d0abe1b5c0ee800d0c6a095a47ecc0d1319008e011890c87570eac201c2d503fa13cc4de8c911ada00342af88fd111907066388059154e189433c867b070a0ec405484010806178c07381c105322ae247ec55f03f2135c1dac99707271a5c4ca42d59aa207f60fe8393076a19cc16a84fa91d3180c4b348d78aae156c00648d18a96153c006457f8a2a259a16ac1fd07260d942bf82d48d830b6411883808a0324ec474894b11fa235c28080068aff07f41c9857f076a177c2eb80110762016c50e85028aff0ed433983b503fa0e4c1b28bcb1a2e157412d800c8a03130426188d0876b07f41c983b509f50ffe654857e876b07f41c980110a020ffc2818bcb06ca0ed435c85911a421b5c446450183fa0e4c28180ff07fe19ec00880a90b220d945e5852f0722004c09185010aba15642a6800d004e1b04321882f1ab616b461185ef032208e411981bd0802100c1d18c45139a017a360c0270bce17a41d1805f0602094c35c86c103ad294e1028239047a16b2280c1fd07260d9428049cd85c6088a46ac2f703e22df230ec90d064224ba0ebc1f103ae088a1ffc1fd07260d941d5c59116a50d965e58c971ada003212dc6dd15d907f60fe825b0ce6347c16ac5911a1507f612d836502460ffc30e89db09f613fc65b810505aa08840fe86810d9907f621d83ab08520d9446a89f503f9235621d83ab085201b452985f68c3b096c339861d02460d94557859111aa2ad21ffc25b06ca048c33989cd07fe13ea529c64d1a6217145ed49cd8c3a048c1b28b0b0b22294c55a461d9a3e096a146c6dd1399096e12d83650246340c30e83f108760a3255ac0871a452abe56984f91595187612d836502462c2c12d8365024635ec1ffc43b19350a361f884f915960b840fc81ff00be04bc3ec828d119d0fc628182d50bf50a360a6809684b7140430e859106ca048c56d810507e20a342f18bdb1366002c31a81fb0356096c122428d87e20d9456d81050c3a16441468aaf024617b41ff8b8b0aba2ad4013800a956b2b6c07f8ab503f60b64570831300ba0eba570c6350dca2b825c5c1231aa50fc61b28adb01fe041430e800f0b220a3455781230bd2179c200840307e235545c5852f0aba153400581fb05b20b8c6858c6d02ce02a40678c4599f23114073890d1ade253a5c5ccf71a1d18761b2861d171635ea687c4fb09fe10ec07f805e851b0d94091828d166e0acc6878201001635f608282e09a0713ec21d8d029af7021c3ec4d0f8b220d943ec8a71010d0a362c8828d181533de0fa82d90602342a605c5911a4127d64fa81b900152f760fa817883af075c1224bd397ba23b25ccc5ff0f912dce036806f00d61ffa565c20105c12abe6a8836511aa021c33d8591075a2b2c2ef8aae95970d9446a867b010e16445a98ad30fb12abe6878d2293eb2b2c005494795a601bc496c5f51ada193246ac59114e10d9646a867306c9224603a88909213260c4bc899111da24c4487861511f50d9646a8591075a177c1b28d2e91cf) (ReplayFast.packedGroup 6 0x4dc30888c1111621242d7808d10a213fc27d8c530206051420987d902d6076c4868d15062e03f41ae8b930b321fac3b088c305d21634391838f00010d7612481a706ba166c4f7877e811b253c492892f12020b944bb86090c1617c4460888b109216bc27685070a3a266c4b5880b121a345418b80fd0fc602342c68249189a1242405c63f0c7a2ee41a389aa8e2f03e432c85e7124a008c6958ab5018a32d406588db12d62434168c317173d03e64bb8659131e03e45e6416f81420db207ec0b70136303a07cc02305a221444da84ff09f6108c07c80fd1771023618b8b9d0fc6028403b871f011a1d6c0b742d19a0a2724011408d85ca0c5c24887af0c1226dc38b871f1016023416847e391861f8c3b2875f073a1fbc4db87bb156d34164bb86591a09354619b83391771353608b851d0db213ec22e8c2d0d99198e0398662821301cc0088425021214126a3c6db0d913386230845d072e01ba324c07300e21922418c6e710610d4e230835281fb358407e806c860f1b34121830699131b341218c88967f18f459f430799c20d1c1834d318c7a342a695c243188e2ad44f383530e49347e0a0814b01d9343e19b83390d152d4612f837e90730034183c009060d1c0e4a88703120519660118b511a1e19e432c8add040e273232cc02316a2343c33c8659139a19e431388388cb32d440118d0f131a008c33c86591a3e273441cc839091e17dc5dc82010d6d347e33c8caf1399322e33c8cd68d6f0d0c2ec806a827b04f409086b696a3008c6878b5119162b74654c341004d322e36b86cd06820d0c6544b518046343c5a88add040e2d4a5a8c0231916008c687834106862ee44ca8977195e2d42687c02319ae343c645802715b9343e0118cd7124a343c56e83351a01343e0118b791a072494680c6a713112de636b8b7899f30ce419b8ca899ef18d43654cd7924a330e34e8994995326345dc4ca3801600343c74c97802210ba2bfc57f1315324631a83450d9532261a3868a988f15640a581470a0a2ad41294bdb85860e1a5cdcb4f00d92de631386c886cb10ac1b24a158ab21b224bfc55f188d1016060803287ef101407743b584ee163424a436d813601da011c997076a25dc011898f179a0fdc091802316f225fc1da85e9142a2ae45ed842b17b6108c1b64a1580462e6c4bf436d992e16f464d832d0b7a1ae464d82d506da289c6a7800b119e00c450a4c6d8a16121c22b85f4989307e430d4bdd847205dc0e24bdb810e2b4c35a87d8942b064c0f0825906e219345ed8a14972b041c0374b7d888a11d449643f792fe0ed401185e7172a2ae40918ca50a42108c30f8b7d010e0fdc1cb87d8972b008c5ca86fd004625fc35c8b9b97362ae25cac97f0a3a008c1da85e702462e5435a8d711ad22ee416a8ab89737135c2908d4f17b52e5623e8b7c96f319ec4bf4b359886348a3e6c1ab1911146602987cd0a312a1e40881e092ff0ed40118d0692e3088416a48fb92fe330c4b848b18a3611f42be40238046265a368c1f905bd196e0a78b9487e3312407f839384760b6a1c2ccaf070a1ae42818bcb07e235b418686b6870b108c669434b801a22c20fbc2f906560e12011c34b0726008c55c812311f607dc2118b7d010e196c65441f7994a326c65786d08047008c1c98ab903ee160a47dc4d709e60b32471cca50d7107de130848f060207e430d87d9030b06140fb8222911b0b0c0b083888c3f108c56945ed8a2a1fda2edc5d911c60022247c42b195e081c12b4473884617ea0c8c2070015008e1a583b50bda0e4c0918bdd00461bb42de867b0d7232bc26b8a870321008e0118ab8825719ec4804023876a17b41c985db02462f7435683e50c9e0b3c33d8901025611cc4b5802317b6053c19d8caf177111ce2a7854b18d904ae1c983b50bda048c5ee867b12020b3c2ed86ad07ca193c095896b004632445ed402391d62f8c4bb8181125e26044608849121a1874011819f11f620741d0861f0eda1dcc3b087d704ee2de4247848d08e5176e297812b1a262cd40918bdd0bb61bb42de867b0d722e1c26b8191832224922edc52f0256344c09185db111a160c18081f90c361f645858b9b19220b7c0828ca299532d3c56887d899230cf419d8bb9085218a44e8c9d10bf131b61038bb8988b041c2ec8a1105c2156c0ff800898872b4c585842305f1064660581909847187c1e2859898170cac1968bb8966b18a423c83cf1669176e21585da97df0be464d477980121de25eec42308fe14842224bdb99362ca46804b8b805e00b42cf458389ae32da095c51d0dd6120c35c85830afa04ac27084ff09f604f421185bd01052df62118444964b2e140ab8574962f0bec35c4ae181922b6e1e58036959f153c27f40af815e2e4a55cc6a312492ab605f8032836f272c55681b71a992ad625d83fb09692ab60bb89ca93e327c413a4a9998f21a5c4c1890f126218546414a658df20e2230ec61d132d28762178086919f233c4ed49cd932a1a644c4498d8aba310a1dac679076923f619e833b001509161708245020a002a368c335029e2ee235ac42b072e17d4230892c8cbb2b4c1008179085217dc120864c8bb70f2c1cb441f89fe13ec07f841f00bd176608389db181a0b6c28282b7026610f429645d7820a171e60685c68b930bdc58b8bdc8b8f000c16d45838b06)) (q (ReplayFast.packedGroup 6 0x1d943b38761173a1fbc3a08781086e182c2cc84190a3202bc04e430789c205742c0408d906e2494183808c86db028428b8492860f1a74394899484e30284249408d906e249434e88371302253c492826f011a24fc1de84ed125e266c4b5888b118221244ca89f9131e295c2db85f1193a0e7c3bd83070f3a1f7c4fb89ed092a026c08d827106d927e641b89f912490bce25f82f294fb12fc5ba430f8ab60c3a506c07b141920961a288248e6716cc3994a2f8c6e09ec51786c90ac629f2542c6370dbe1b242a986cb029e29f619a8aa893530a2405c80b71351127e154849e85e70a8417945e98b7617a22bdc6f70af5176e08385da94d30aa45a4430789960c1a09ec4bf0279147e28f813e8d830cac3604a5b801a3512506c01918e520963218c588aa31bcc5da40898aa20222267c5171049067625f819c800f133c00340e999b603a206ac4cd01a923d628488f4841b156410649c985f632621c2c6ed070920c631f8b9a9017155441847d99a7621423d3c483157d045e2a681168e6301d462f47298d4e2624351880b132d068e390871f134a068c38044998d4e1a8c4c48b79132d09361618ba6821301ec03e8362811b28344f7883713360234424888b118225ac4a78901125e1b144c782e5049a236c52b8109093204f6050851717390426480829b17c6345447580430e52042405f8293052a0d1c1a28a27168218f44e441098fb22144215852309ae141409d80a90212359409e8b188e5329840d68345198114f629e859f82a615ba0d1c6190346166a24cc5f109da19e4227c98f05ca253c4c088c1111621244ce897706da026c13a87650ebe1d9c3b087ef0f76280c3c0844f14d2182c20c849886db0b941b687650ebe1d9c3b087ef0f76280c3c0844f16c629a4305871f0e56106630c82270b350db6172827504e6060c0be836d0c120b9438f87210f4e1c041e187310f0629a420c87f10b3e166411385398c2e269220cc7350e52128429c84188e630f0c3df87ed0e62113c20c4a57906e28964c48679171d283641b8a0d1249188619186210d7d283641b89ef13f327e45bc86c493f320dc49288371a0127be41b8925198620de339883693c712d460e84ba937f136425a8ae1096525d63388b3b090920de33a883692cf1b24366898d0c6a094a4a5cba103cd10ce53e84330a311c3604f82a10e1911262728c3a8637138c18cc2c90d29093617284bf02b2027c1548b9f14e62e7418d83190ebe1d9c3b087bb0fae1e042248363134a09345c249499ada05d42fd48fb8cc61b4a041c6f10906020c34a413f8dea138c1638694810723ec2c2857d025a04fc04148fb8de2120c52b857d01c62e022bdc26503ce07a40b98bd50af60e22466c69712f520de41b80210cc120de41b8a8c84a7136402a81470296094c28248378cc22914692482b8d2e34ca309c4e50086023c30984108d1f34dc49446658cca04cc09683888ccb14b4220867087532c740724307877a11bc4fc40c9920a250c57388ee811b0234339808d0cea0322173c24f14490326064866511f5032604686750191084e14f82ab119903264a48665011a2e4c0648213060e179455a84d9096626fc37082e70d1e359c1d489748d1f20dc493430793de0232109c94901922e4c332808d042617945468927132225e4476890f12060a7c0cf8c0313c624c4506882a84272e4c04686650b5e13b4183884d118a26444bc894112a2084c2b486df150a17a2183cd410cca359a064cb93011a2524332894b0192296c36f86c9060e34c4644430790ea2cfc18342e980121e3a064c08d05d22ad426c80c9019612cc1e783cb137e1c941d5868f068a2f1a174c08d05d2259c34686cd0f4a2f941a3805494b716bc52d83e50bca2a34493888f118a26444bc88ed12da25444818bd3126212fc42c82a7049e0b943b2875f0ec2289438887ef0f761e0418d831903a2113c4278bea94b716bc5468a5a972719946974b5789fe13ec1af88609697264430a899895771bd41c04ab7909a23144c88979128226644a886150bd12a6e38188dc94b7084c4bc426984d20e1a1d4c3a912390ba604689670d1a0ba24f7c9670d1a1b3417486c9188e2f9412180548bd30e7c26087330fd6182c30485e89147108c28d84fa842725b44a884bf13222314447884d12820e7c1de846f179e2aec4fc85390a7a1e743cd87df13de27b439982131145278e37086cd0d9218f468749b58012328a4a5c6e114b519960468d25148a252c444899887ff0ffc28fc6f10bbe178402482c702c2138c07685851082052c33243ff8572177c2f0804902c2138c07680ef07fe02fc28f80a8935705cc01a4967936a12d24a5c08d1a4a291469b49498cee02322bfc9350afe25ec4a489ab16962b122bfc8950c06252c4b3857f0a76208a2f4c9f7092217a424a49b589660d7c09d49ab953625ea4bec97d1996260a474c009001a2d5a405cd4703b618f46a842e98d920ba436647e393c62ee238bc8e912d917a608d851886bb0a7c48042e986a630b209dc4fb0276141207cc18b0445023664589770cb2263c5e6808d01f2008c31e863f17720ce468281db8db61b32046c6591a42341433d808c820721446b184fe811b341407c80230c7e18f45dc892f130219642f4898f12021c5c4a78925125e240417289770c12182c31f863d1772) (ReplayFast.packedGroup 6 0x8d428b8ab8817319d433980c912fa032418980310ce619d43b582cf02ca1c5c12580b882cb1dac189803101920674339867502ca25944b6857f1271067619482b905260a4428b80250b8e0b846068891156505963b5831306520ae414980ad0522065c01880c90cea05940ce824b8d2e22520cec31300621dac19482b9052602b41488197019219cc327867506a225e44cc8a7705a61ef43e089f70fde166c39985b51282327c47685170e061a3c0128a1882cb12fc2d785df18420ef449d869f128503263b589af0ed60c4c01886750ce6067412581650ee20b3c25f80b90a2a233434b80c882cb19cc37982650bc20b143478665195e32dc27f805d00b20bdc08282070ce20e24374848517460592125c9850d2e260a064c8ef122206042da829f019227fc28b88de817312fc379890312f2213460c80b90a2e25041cf85b31a222b1413285e116710676189876b06520ae4148829317de016c02e861f19fa272c67985e10d1e319a018c677006102e6462890f04962372018c675140a19d4189876b0ce602e4370832f0d9a261c4188a57156a0ba459d852f0d8a2d7c006834b0e4a2b5c28a8009104630ac018823510420b1c2728d26817319d4339882b0cea25a4189876b059e260c4818979109a266460c88c5111e26445a58bcf12820674485824b11ba02e447685e5060e184a125c46b0f7a1f143b0874305e506764cc8329057228d414880ad032e29dc5608a36817312fc14f819f0b7222042cd8ac5158602cc05c87eb0fe21fcc3f783c513ee1f5c3ac881706da0674193872b02fe092c38f47178e2e259217ec201040e17dc314800b020a0b7c30f82fc96bf20c400589c30d6d2426484899891cf10ac47386b51ada352c04743138cee0c4a5a4c23903c52d0612d86dd131a2ad44064b3d9062323c35b880c94f716dc53d4b3b9062323c35b879095af1ba43928ad7100d2c96177872095ff30341024ae1863a09241b04abf88de1df432b4719878616620bfc7190e3e00fc0bf81d09573236412d86dd131a2ad441048ff91fe096c36e898d113e2ad62af8ab186861b32189c675062523e63e987fd0cae092447c85410a7e2694592877c91f320543fe87d311f215ca4d4c1530ae523e635f83590cad1a66190829d13510c4e3398312893f1ecc39f8763093d0c4e189869911f1295e4c388310d16277e1a186b685d3261c17486b7136a20c6418810719411ade0828acb0d6d0ba61a089c30686003417446b780e2157c35b89d18856095a418c63f03fe20c421585fc930f157464784290c7a274234cc3130d3225444b689831262213444788c5004232745a58991097e266460c85b1099e2b0c1e283c3108e1d8c3df87ed14ee28dc056819713be2a4414a829b057e0af446e8bd31541211e25f85b115860f143e98815033a18840ec88468d330c4c41583130d322cfc43a469986261dac34c8a57130e25cc55289b4930f295c303898710722a9631f8c5c94af157c4fc428582323034142809694a305bc13945ed8d2e25422c4c6731a2d0c4e18986730b1232bc68b43138b1219cc3b58a510ace224408c8149029a053c5a382e1181a140c189805b025e025c2f6457f8b6615fa528c76b0ce627e42c48a5114ae299e1038d1694af1a5c3454a518ce616243b587cf040e34724fcc071020a13fc282843d168e077429682df0262176c2f6c5ed085e004c10245ed8856080403545898ee219cc3b5825b0dba00844c689f90a5e157c0048791001a002c40680310b12299c3c785ed104608d42ef84e517f127e636e825b0d9a29144e1834311d127be2718840923b1b9448e898d15ba354467b491d8dca33e4366476b8ed6023448e8924925307a40f282330389247e2798b5f09ad2476480867b19851dae04687708d8b15742af86e117b21dac44f444f8de6199a046c08d015e2494227854d0d89113e0578925011a113c362855d15ba354466186db0d4e1dac4c4444f815e249434e8b77089d245615d8cde889f02bc4b5894f124a24bc04684ed0d8a1a744ca89150a5e133c56e899b0d4e113c14d82a71a2a23ac1a284c8922b2b74353898911470cd4013478b858a2bfa24cc5e1063102be04680af0a9a126449486731ae5126633984988e83137c6084499811a02bc2a684988e5308a42ef84df09060014198c045107908a637a813f02c20b1c27185170bc2012442080ef01da02fc39280a904ba0cc4114457b858a15ec00247078de2177c2418a508d1f1bcc1628265167a159c0a787068c1b183403f45e98012003400586750f1d1626404834b104226e434540af815e247c2c486a31309162648f869d0041160619b876a8a2f0b1c2728baa89331a745d24437866e106636e8cf6860f139402185e516b6159c0a68143162908d6004800d00161f1a057c08d015e08d43398926846b023405782350ce62e9211ac08d004202be55286ad0d3a245c6ba868f0a5e15742af86dd0f1618d43658235015e19d448e40af904624542ef8668811b20dc04689770cf227ba04ec25f03160932046c09d011a20dc4928cc30dde147424c8ab11146334a04ec9ef0d5a327404689ef0a3a1ab441b8925125e0b942b4894f1302230442484ed0b1212644c7899d171a262455c8997022e1b64308863f0c7a17a45dc893f026e040c0b5830711b62cb404f8a730552))))) (q (q (q (ReplayFast.packedGroup 6 0x32da219c9531266244448288df05e21c32190c951109a26644628931121e240c46e83211666130c17782ed0eda27dc2198a9a883f0024637432192620c8420f464988ee0f240fa88f2846b153c129403b9042203411a8791113e201c3bc80b30986027c150803b033e3212280c50112e5147e28f854f0a7d15ee37885e10af60c6c02346478de219a217fc943126625ec488890511de0bc417f89f28c27152c2a785ed8d161a5c3e745eb92f2250448188ed000e237210fc8210ef226d411a8007113d085e1338217043e0b6220fc95112061c3446e41f193b607ec0f8841f00d90956404868b101a1f3c403882110ba227a0fbc25503ed15fe37a813f058e0584271884103bf17ac0ef83868a7f0b1c0b089ee89930af45048a2705250f8628d82b705f2353c15b8c4916160f82257c9db10a22cd2247cb5911b111ce4ed8d71196e0f8400582d504421972232c42b10a20b3415b43e19a4610ac428851b076217d442a8ce107c10f5615f8024864f353c685430f930625e43ba8ab71305094e12281050bb22b2c035424580e201cc4e84089820a0cf460682b7159d00c601880030ab220dc61b86730cee022410a86dd12ce355c36641c3865e1b32044c5590ce602241228683142a1b341a0833f13ce070c12942e99062342a122c073138e0d0c35b8648842b01cc4fc41c388ba14fa0d5c25d0cd1001637982c5000a09942f084dd0cd2011c4a540038ce6000c33041919086220c45c872c817320ec43d88b30e59000e0018588802f00dc01984ba800719cc00b80b90062000c26c81ab0a2e08542ab855b0bda070c0c88692842b12d44ea82e9162609142e3800f065a03320d5c031000619cc0d580b9042a155c2ad867514b60cac0ff847317dd0bf62158d6c842b136425984b5079e0f2c122820119f619dc33a821514b509161d58091188a0cac2ed40038ce606ac00b80b9006219d418780030aae156c2f681c30cee06440cacd3909ba06520e1c55b0aae31141958008832b1e343e3878f0fee1e4c32387c2800700c45ab81dd064e0914009820105fa32bc0ca83df02f221840e18003072509160188245084614fc2478036861f19cc33a80b9006212bc33983d4848b00c41878b56835719dc01880b90ce60b1400b867508ca155c2ad857f0cca13642f28bab0c8a296c19582590c2613240fd81ab048913262648107181a0b840c98b488c27010c12681e7102205cc3094665858a342c00282650bc2137402381e703d2289c37482390356184e5ea82d88aff00c4232855b0aae19d405c8673058a15fc26c8bab14b60cac5f78423125915fe01884650ab6155c33a80b90ce60b14257800504ca17842f684dd008e079c0f48a27188a26aa257c55b0aae296c2bf832b155d119633a8031017219cc16280170c262d5c23284ae8c2719d401880b90ce60b1400b84d90bca27545d584b50c262c4c2e3832d0656296a232c031017219cc162801716ae11941eac67501720f541008ad3188617dc214832b0c99187e1508aa08aff296c19581ff188a26f469144af9a16119637982650bc21992212c07300e204140358257040a10f420143d58062023c05c86b51a460c9e6228107065a0cac5088054861f14b407f850513c610ac0194017802e02e4194867305720a4468b8bef08462b4c4e54017806202e415c8a3501960ca44368291064e0c3c53086e9002e10941ea850509f603fc339852d0882110c23288550c8a1bcc13285e10ce102e605c86730cc1032606382bf01922dea189c1b103cd02e63398677017212bc01884d91a2e081c189857e87270e4c16f45ed8856235c3158ca68b7319c4333823704cd16ce4bc8941073e34422bfc20713aa12d44fc872489931a4c0668b08895f19dc05c8673099219d468e8031095e081c657855b0f9d132633b84c88a7f218428244c9817219cc68b8673006212bc2ab855b0d2e081c34544af840e12ba193c2bd061e0c9c18944af995e27e402a4327857a0c3c19342d3896612d41af82d2893f08e411f82d8890f103c206843f090d02e605c86730cea34ba21bc50513f613fa1dac4cd093d02e605c836d8ce60d2e33a8d0a864f155c2ad84af0dd22822189c5570ab63562187c33b09910bfe14e82a311c10bce14e828885d312cc25a839505a72c4c28240b98cee02e2125c33b067a296a10ac65d05aa06761108194817319d441580b882cb12cc1af84fa817319d401880b90ce625a44bc89311306240c4268999118a223c4c8890911da16c45a582a7033a237404f84cd02ca250401888e7042a080432e8ad30bee065421489710c99085626c8d23137e0c3c19d8c44833b2ec406382bf16f6155c47e82fe817319d401881c7017219cc4b486fb12f224c44c18903109a2664462888f132223742d88b4b013e0aa4266815902ca250424f8b0d0f06205415e860915322a442a0853f06422b844d28a69042a2c920b2c46f0c12182c47c87b30ec60ed2064ca27052902e60e380d3059219cc37d89791262260c4268999118a223c4c88b0d0b622d2c4a08969073e132c23786090c1623e43d9879f07d600f444c849080631dac189803101720cbc5a0867312a22cf465940b98062254c33985ec806319dc18980310ce61bcc32786750ed602e41978437131a1b3447f8ab50f221a2c2978ad7136a0d2c28a88231856) (q (ReplayFast.packedGroup 6 0x169428283d7172908560578673019a00942e582148267077429682050266186a0fdc429042d02be33980af03f60d2a10bc63913d507ee59b8024815f033405781fb065a0cac00541fb8ce6009410b85c51a1602bc339802503f603ba10bc0cd0ce6009410ac1c1065a07ee33b89f8815f033401281fb065a0cac0e080af0ffd07ee339802503f6171468580af804a17442e28673019a0854082810705ae26f40574215804a17442e28673019a141427f843d085614b419a81310bb601ac057c017015d07ee33980cd004a070433b82148383020c51389e70b4d0596121864a819b009406685cb038229240b241c1819a19cc2ec80250b96070403980750c5e00ec52a85a507ae114c03781af089e172c10b8af4838300942e5816582ca07ec37986730bb200942e580cf03e207040ee8425001a08a612e86310cd1059601285cb02ca07ee53585d70015059633985d9004a172c06781f1038205941ca82570a0a18c407f85a70a5a08cc220866a83e300d401b85aa838313ec27f810501060e5401b41658ce6077401285cb0b5616943188ba1040a041433b8b4705b9033601281650ce617640e081f100e60f6c25984bb09ba033415c82910cea1a1c0dd808f19c216920f8c673038219d468581f1004907060128673038207de33a81f683eb0f5c4d641c183820db20efc2c5036609640f141c1804a19cc2ec82530382033c15985d103bd070633985c5019d0596012867502ca070433985d9011e07ec03983db166e12cc25d81f509ba0334343878883f700940b286730bb219d404781c103e207d433b89f9168e19443ff41f583ba2dcc66e8397087a14b4529844a83e3176412982b303af003400580168383276c27d84ff03820f6c0fa845d10c22a0c00b41c193b613fc33b867301fe04140fd87ff03e20b640eb89f519ba12cc34381c083f713fc07f810509f6276c4288423002e326c0eb89f482cb059433a80250ce607de59b8d0a83eb01d403981f509f5059601286730cee17644fc81f70ba205945a380cf05b21ffc0e081fb104d07de339867503ed05963398164819f176412982b3001a002c01b80ce83ef342c2ec8675004a094c15981df801a02ba0e0c5ab0b4a090432541658cea342c2ec8675004a094c42880af0ba2033c01b80ef969e18ec00540cf99b2357a057c3dd1abe18ec61940898b4e06e40bb8d7d17d1021e2d68d5f02ee35f2041c5ab17421692018c5d307ba27a4018405588ba11642d2403b8b4e11842d5403187ba00d42d540258062009436f854d164e20dc1a083430cea008401d898d148a270c474403b804a19d433980310a9a1b7c3648837164e34c41a18341138600346a1402580621dc401280af0a9220da012c6750cee19cc01880250a9213545a684b5019e00ec37a805513aa154445887250656022202ac549096a033c0b2835f0a360adc17c81c105b20ca419582d300aa05842298584807700c4012854909aa12d433a80870076177c041403b804a00c42a486750cee19cc01d8d0b1a9e164201dc5490075033e082814b0b8d021e01880250a922d341af8505020a13540b282b7038212d4339808707e2345a043c031004a15245a6835f0a0a041433a8673010e279c2fa8d0a810f19cc2a486750cee00ee1258d0a804b19d433b87710ce600c427680870dea009401d852f0a96153c06784df0e52242c52d81f706621a2436082e305f2146c2c381610d69033e33980cf065617b2067c6750cee1dc433980cf0af608a4533821e819f15a4187890b14b615fc422848f116e0b8c16c81ff1a2d00ee04380310dea19d433b86730076137c2a888b101120cb41958a5b08ee15f419382b681130be42e385d901de0b6408280ff0c8a172201dc087004a19dc339803101120124067851f1a2e32bc0778207065a00ea077c1b717dd033e33a80870ce600c468583e1019e0cb42574089810e19d433b8673006215ec044832d1a16033e1f08472811300c404386730cea19dc2bd82c50b8e03fc04482f900be097c55d4089836e342a012c0310dea0ca415c8a3505220094044854b0a9e35e2044c2b9065200c437a80cf0112058427088b105f20e0a012c23904660b841c381610049022615c832900621bd433a86770b8e033c58e813f02c2138c1ff81df01dd021e0188089010e19cc30982070b11022633980891a2d033e2e380250525022604382cf0cea19dc3398031195e06dc044859103f20b344de820714e20f8c3d380cf04aa16cc34b82fe84ab1bc42f0831a819f32bc12a856909da094c18a83210d2e10ca044c6750cee00c41038089001a1c9437483e3075e132414a87a7057e087a043c6750ce600c40678d0b0cea153c339854b14b615dc0ff866505c213d427c8086819f19cc33a8d0b0cea19dc3398031019e1994125c1b70b8e176407f8c9b08ca075c32e8d22836f017428d8cb6819f00c43398675019e092c6b88d4f056d033e01880890c9219dc2e38b1d019e06dc14c83d50521033e26f85e5057a033c34a82931ae215e422480248c9319cc33a80310ad213b4415830e8aef0cec62e81ff174228f414c8291057e22121f8ccf30bf10cc637a84df0f1604fc19841f788fa15dc17c81f707e2017a2e4c81100be172446a8d230c92296a35ac845116e123c46e4087810e0d944a34665866a353c1a682b70a9e) (ReplayFast.packedGroup 6 0x7ee2dd897683ab097c1bf81d5044507de3218c550d920cdc37f41f58dca20b20f8c6431069077e130866a8377056c56441b9819e050416c824b090a19aa0dbc13b085e10dc02d89d6833b18b4685419b8c8223ea0cac62d13c905e649888ed12f2249c5f0890282c715742af800c82671b7468540ef8aba28b2044c5cb011102ae31d8834811f06d415e844d15f1015631d85fc800b001402a855f0686175a02ac005004a01542e586dd04b62634044c62d17d10156002802500aa15642ae80890b8a174407780ab011e0022077c01300160f743218b548157001402a8025011217142ae80ef011f0d044188cab0daa342a044c00500aa15740128089011e00241a082348113002c4e186430111023e33a800500aa157401280ab0daa023c066c341195502ae00280550aba0094174808f801a07c2043c64300da0f342d2405580aa001401280af019a021c2e2808f0156002a047c0250b8a01540668025000a02bc04780ef801a2aa44da80150c6e2e62047c005004a190403781f515aa023a066c025000a02bc007810713b6002428286410852106c56a8132815f0d0462a40878cea021c0058025000a02ae3208ad50199021e002802503e2021c0e08c550019021e32083d70b4901560028025150a1b7c2a68b27145a19cc1a089c30d16003420f403184962d1c50e400580aa00142a780250062172c057855b0d1e053c0828071137616243128acb18fd001601280550062172c091800514d6002a002c0af004a00c42e586f300aa048c04180870ace19d41e9800507b2070433b81fb046a0652043c1230452002c0bc403180aa00c40a78105004a02bc0a18071010e174c60686810d1209a2043c67500aa00c42ad86730a9e01cc29780ab010e0ecc1ee83951796141c0cd408780aa00c42a7855b015624d40a78105010e2b2c0128673029a14bc2d280ef00d628f404b85f301322f2c283819d0d2e254c4b7899302c6250a0cec99112a225044b6816389261ec454e40ef88560e5c0b18bca81570154018855b015e053c08280871596009433989b10a9e053429780ef00d6025c08c8bef013204bc21180ab17960c1c283848b0882101c1d9819d0d2e254c68c8a40833b254410b8a40833734d434b899112f225444a0896d0ef61c3c54e416388860ec2077c087085601540188025015e053c5e583cd072e110c5f7408780aa00c40a781050ab601c4057802503ee01c4039864b0026021c61c80888063009402a80af006219cc0b180ef0b8a0acc59b8a5a81df048c0e080830ace0f642568c4501de1a4a0b1c0250cee15242a581630ba617142e882b300921ba4392821f03fa14fa0b1c54b0382020c077854b036e05e2018c673004a058c0128055024607043ff80cf147a050404180af0cee06ec00989f503720b8416c867509ea13e417c819d058a079c0cd8031075a152424484448377009402a812303821ffc0678a3d010600dc10a83cd05b20094057813f0cee0bdc33a819303be21d42f540af80aa009405785cb0ce6048c0dd801314d6002c2a78105029e04645658677168e092c54041bb804a015405785cb024619cc33b81bb0c4a2e245fa8cfd01fe08dc1028ad103e108de0e081b717d106ee0128055015e06ec0388105029e07da0ddc5cb024607040dd81f1001208d60678a3c8377172c0918011001a085431881410c8d048e22f84630b4902be3398055024619d40578105029e2b2c68540af804a02bc09186751aba002a091c0250cee02bc02a81bb0b8a08d41598a5b020a0814035842b0bea048c2d08854846b06ec0b18024837719d40dd42158ace337404141bb837602bc02a80251a1608542b380830382311466e42159a1606ec012867700aa04140a7820503e210ac5e58b4705b508160a6814f050907ee2b38cc7010507de57f82e08377009405780550a9e020c0e08179069606de31d81ff0bfa28f4215803682f3153c468800903e1050611b82330b4d033e11c823d0b4d02be339802500aa118c22f8b6b015e03360fd8d0a815f009433b805508be118c2d28b370aae152c03a8073024607d435888cf03ba2d1c102861a80ab015401280af019a172c378862f08f50336339802503ee02be01280af00aa16243128592810f004c0078071065a192c04340af86da015401280af019a174433980cf0d021a1c595814101dd033e12980ee819b02bc10080550ce600942c886770ee219d4067831503820cf4196810505be0b8c1108179035e0852057c025015e17442e280550ce606dc13680cd03760acc00441bb837618ec52d41bb95a21a42066c59100b219dc3398071048a08d403585db028202ac34084e30b0902be02a8673004a164433b8059019a01c4122823500d6176c0a5832d015602bc26e8a22815f009402a86730cee164402c80af00e2091411a806b18a6176c18a814b02823124283809901560b8c3b88675037616ac1ee8b15042b20ac64e8991152223b44988bd3053a0b9a0ddc6750ee206fc58a882b12a22a444988941053a13045ce40af815e03360e080ce815f0cf411a4055804a02bc2e580cd00aa003c0098a6b042a01cc3178a49007629542d281af037605dc65f8049069a034433b86f30cde0dbc1b583670d2a0b7c1d484e884af168c335424b80b62d1210bc96d097e254202ac025015e172c10a862f00aa))) (q (q (ReplayFast.packedGroup 6 0x1ddc1d98981151624bc5bc8925133a02bc0eb88db0cf61edc1498901032e0a6c172809f13e21672057c347037902165dc8925121a02143bb80c50296236c0ed867b125e0b4448040858cf224344928085125e0c5c1d9813d13022ee45bc898f12ee26740b386110b321fc43d1877b127e075c0574167977207d4582413d82ce2ee2096c179124a25ac07e8031027a0d4c58286c9062a1b6c49781f1025a1ddc06380ae825b0d4c096413d806203f402a8bb9027a30a451241b7999a1eda0bcc055006205e40dc89cd02f3015401881b70cf205e469041f186a6198c582412d88b204b436441bd837a1b320ebc0c518c906f6359821682cf33bc0f88a2e827b052c0a382350eed040e00481d681fb059c0de876b166e059c0de80310ed624944b5899b00aa330c0fe81f719de2ee40a387d9062a18dc4928b790a0a263c209816f0cf62404486892f129e3454172813d048a03f4081416f8d5a3272081c2e50ec209cc13a89f71182222c4248b6310b223ac11e818302fa05bc283871f02061c040d78a47071d09163b6878115de2dbc0cb88eb0b4e32c42d6423d93ee1d8452884908477026458c41fd99de18dc0fe41ab8c3206aa0fdc177037d07de6778637068e2aa20fac6c903e31acc62941bd82ce01540188179037306e410f417982f22ee41a18c6704c106e631e8429136614140ee80ff19f905e631e84290b0607e42fc4057849a05cc0e240018e461c7c0008057016e2ffa0b3c9cd02f20154018876b02ce263c0dbc6d7156a1f8a0d5c1a70b3505e60188a071449059e4c4867917cd058e017802b094e21ba02bc72b0e0202dc02b4155941a0faa096c6b309f502064c7808111d504ae4c7812983f624fa043c93f073e25da02ac03100aa009462a833500aa00c4094802500e2190c0028c55047e021c3648075036e1a0c25a4129806201c402a80250c86001462a823f010e01d4094826918722d9a094c07500aa0094321803118aa08fc0388005010e32b456a89e51a150156018805502520cdc48e86d30c7e2fc2094c055132a00c409483411a9104a636686d30c6a1bfa057c8db173e04aa02ac055129e02bc018809314490226008808882430ecc3bd40af8c7e0cd45824093940e024a044c3cb0fb90156018849b011201543b5883106822fc431a86d280ab022424d807100ea00c462a81f7015e190c11f8087195a2d4c62a823f00ea09a45108054811300c40448121012718d432c80928243022424d876b10622892049c6d715c6024a074c50b19c9024e31a86d70d9d022603a849b0c8600c462a823f00e202bc0438cad0476281c4c789770bee2f32043c0110b5a0e540aa40318abe1574018800b02c6002401b8087004a024c4da86e916ce1f240448c4081271714041408795ba00c62ac80310c7e021c01280e9012624d42e8824481d3009431f855d0ab206f45e485a70ba20bf41ee4093824214bc2ac8225006220c431f8087004a03a420c827b0dc21b5434e88631226245c09483b309421ef43df89f70fa6024a094cb6b147d04860188087004a02ac074827b0daa1b8420c88310ab214bc4c889511262249c48788ed062e0a8c09083b309421f1438a8b6f0ee104860748419004a09ec36a899101561b8431f883116d619dc0bc40ab8ba602aa074c0250c7e157c2ae8559047e08ec0e08b670bfa17445df40878062021c074899510623522074c6db0b01021e2ac80311062021c3b540939426246c49189271aea20041364087806220c404388a319ad021e01880870dfe0cd413d4087806218fc04385af0489021e2ac894f131e00c44188925125e25ac4608849133618fc2ae852f024206f42d6891f0b4e021c4bb809311d617bc12783e50cf6240426782e517c621640c087650ec21c443c0860903a2213c5004093806206f431f85ad0766169c1a28831124a15644a7896b1336157429782b1025a1754480879d0f361e84273893f07ba0b943b087bb0faa11bc2158a73094615cc04988db015a054407441218ab220c4492863f0a5e2434090877f0f3604a44758d5b076604b2094c83102522492096c0ab036633a42ea89770ef624fa094c31716de04aa090c7bb136e253c48684a1062e0ecc5b38d5b032e2dc4475408798960d941ee40318062021c01286e11059021e0188559010e1dac09081ab17e1048636d833705f60b6411e86ca810f00c441781f517e100c614286350062009420c86dd0b962b8a018c55900621dac1428ca9139900c6142855f0aba04842e18a6b0382009c094867d010e00c46924129824219f42ae855f050a04842e186350382009c0dc8d248243346c142855d0242092c53580871a0600c60088341020e009c018839282430a140f8829102420d140138b52824324942ac82cb02421a9c280412180921564273855f0aba21040b381210252016c0968cbb0a06325c43c42918682009c33f41f18b9e07c2142c36d1312263c5c7860116ed09b62b6853d0c1909a60388075038233ba11ac2350a0909861a186d28497173432c422d913a08b444d4245819e17da11bcd15120108d622c8395086d08a61618b4284470f341cb421f93be2ee210bc85109fe0f7c0a28776835719640d5421584c206240f4420584c625d20d5c6350dca06aa0fec3391551015631b805508560f7457d8b6680ab0154553823b04f5) (ReplayFast.packedGroup 6 0x138427280e10cfa04f405e80db0bc6024205ec4e109b603442728043004602440748d23074613ec220840a81230b0c021826508fe2e8c20583a30069000e00b82c3008603ac52c80bf04520264052815102b619ec05e813301ba062404881b9033600c40018023032906e60488133002e08a40ad80430586175433e81b3001a2fe20cdc19b032b20f42068487087e085402f4091802e010c16180eb014a02f4114815b026603740c4867b02a2026405f8a59006e0f341ca81950122066e2f2812c8123005c1148043058603ac052813302b6037401b83cd001a0ad404841958062000c01184fb0a8e20f20c4c4b907960eaa099c0bd002e292c0ca80bd0086005c05f8a59026600c400180230312097c02f8475083634b42084189832a005c0218a59058603ac01880030046029405f81e7049a05cc01a8189079233c402f4195817e010c2ea83d1081e11d402f818d8312097c126413384de1dc433d80170452054402182c301d6029404c8a59025a04cc0b3c67d01b504ce161804304ca11e40f3824d081e05cc1e48034825b17742f180db92d2266c4af894f023a00cc2988c3c817b19ec02180db017a2d6a081c96112ae037e303895c81b7005c114815b00860b0c07580a514b2034406e8adb0086005c114815b14b2036a06ec1870f9a002a06dc4b701a315940188566817f0b0c053815f1661005e00b867b017b17942f185dd1a0d008e01880228067066c2494017817a00cc021801700e6031433e80bf0026300205fc0330586005c0ad8b31017a030c021809184fe24a200bc0bd00660b0c021809102ce19f433b80170e4a0f3c1e4812d001e02fc33d81c503ce03061328d06802f00cc0b380bd0586010c12c824d03ce061c0d8810301820f2c2588016812302f401982c30086029405380db01be024406e840d07920f2c39280d104b20c4a06fc013030e19f4526800b025a0f3c5fc40dd81220e8c182805f04be065205ec0330586010c2ea81b3017a1c941e88167081e029422b8a331456034205ec5d50586010c60b8033017a052c0ad806b16620f34053840f081a10fc1828b5100bd00ce16180430266175460b803300e6076c0ee83048067010c16181330baa06cc0c680dd01be136c27084e50e4a0f440198305037206f414041b9860a17540d9872507a219f453780d1002219ec1d78389081611e437c4033826617540218033037106ce0d9825903cd077605e806b079a33c20edc0dd026617541618043182e037c14081790e4a02f40a5806b06fe0f340dec1d30b5506e61e8803b88ea102a019c0dd026619f40c685d50586010c60b80df09c213941d183ef006602bc05f867b03720a040bc8725007616940e9862f14c906e62ea82f50372079c0d9834f070e1be466783fc837309940dc418d8266175406e84e505860634140824d06120bd4132867d03732a344ca418d826617541618043182e06340de830905ea076c12c81d30371076e2ea81e70366076c19c814d199233bc5468a8883b732f452a41bd826617541618043182e037c0bc81b903a60e241bf86c3067229520dcc94d0e4a02f4419806a835b178c68341338586037433e84e5026606b414083091a0d06b62728133031a19ec683413381be0b0c02182650bc62e8c1268173032a0c140c3818d09ca06b4019867b0746341c02185e308fe04cc20541ad831a13941618043017e19ec68385e308fe061c0c6867b1a0e099433581e7048207120cdc3f30a1225820cac17903ce0dfc14781c482f301d4038825903ce289c1bf41678586010c598840f081a057c21f813d860a33ac02f41338586010c09980c1079e0f2c0628033149e1c92099c2c3008604cc0f3824d02e6040c57880bf03621c941e4812c8207071403a8071020504ce33b82650cf619f4683412d806603440c381ad03c9045e5388c710ce2342a081c3e300220342078c6391a1502be05e815b1631024e3da89f70f421f441f58a0d0ae902165e28889123200c601880850a9a00945428673032a0d2a042c085167e03c4018854d010a2b3405786c90d9a18fc3138bb90686024c0468103132903c601886d9132a03c46a44103920219f466840f1810a20c410f40ef90ca19a2057c0310a9a285c07881030296051c51187770a0a134c1af4093815e00c2042c08501de263c4c6809281df262404980850c9e34a407780310a9a3532049c0931772021455a8d250062153436680af8a3a314a049c093015e2a4a078cd3d142d024e04989948197190c36440938062153408b80930c863532057c085006215341a086cc810b00c437186d917e101560ad8bda806302140188025019618dc36486e119de02bc0028055025a309c49e80f109fe12d4099868d0b4d03c6042800500aa00c401280cb19de18dc36486e1015e04b41a480f10ba2169c4bf813383ba231c2fb412d966e07da078c085006200940658637000a33bc3ec805501e20f745b385a518fa03f60bb85f68197021433a80ca81e3001401280ef0dc2066a065c085015e009401880cb033a1b22065c0af02660212057c673010b05e44928cc302f224944b580fd00621ab40968b79131e0214647863d0852284433d83151a8e08340788901125e0ecc1e785f905ca327449f81eb1ad61dea042c12d02f225ac07e805500622ee404281f70cf20d1c58286110196)) (q (ReplayFast.packedGroup 6 0xde3d88036837314942de402798ae009c6488116812f025c0354027804e062461441af8d96053c36441ad8dc21c2a0b0c16109c2161a0cdcbe50f4a2b7c0054195829e03420c9c3ed19fd06262a98188831b1704634418b88c603420c4c5550015061e0098b6c82eb18a4315800a82e70a9c3c34169938a17da0b3c6c90d962bb40a7800a82cb1284253853110e1053619d8c92817b02f44ab40938c12024a0a3c2df05b2051c1a6414386860d04005403788de00da0a0c20105bd048e19c83370015020e0918082827b18e431d800a80df0cb4005406d897612d41e984ea80d701ac037806d001504ce0218b7f018e2a540a181688263158c2b0800a825f002c2a98bc2825b0b0408ec6f50d29045e1a3800a81e311bc53e403782b213442ba40158a1227fa006c5270d71002e5dc8009801600340048037002a19cc34586070bd100de01b85cb004a03c201bc0f10016003400480370dd216ac012410d80ba16e2078c8ad0ce61a6c34540e189be0382075c7df0ec22a5a070c5df1829037620b84f081b70ef4630881e81b3204440781e08183023c24840bf89b20f4c2e884b30246020c0a684b6817b181c4b040af8dea137c3c540a9800a258a053c391189d02964ab89610c06256a04ec8711289023e4a0839f12f101d60a08a6280ab22d406c403b8c12270201ac3b70776269a019c3f312c214244b640178ba6023a001c043058606cc00b84bd09b613840014017881e347c1e68cc4800701d402182c30366000c01d80910dd2056c00b825f049a08841c44017800600ec0c9824d06ce010c16181b301221ba419682030296056c0728099028e053c19c8075163e005c019803502620f342d280e90c2213f45b0831500a900ce04c8147029e0c540548011006617dc68140338c22168c074840b09161ae427e896916c202944fb80328123079c0f2825f032500ee01d8339038100ee04e80af0086024416181b3017a2fa4196806b014e00ec587805e817b02740578043012201d458f82c3036602f420583a700be00d40f28c0b014d00d6374803b006902f605782c30086168c4f381e703ca0cb412f80a6815f28cc425833313cd029e03a8b1f0086024418a8017058606cc001834f02b6052c072809900d6028c02f867906220e240e98ce90c220594638842316c2015602a80a590261afc4cb4075802e010c16181b300060dc41b981e7049a1ba468f814b065a0ce427284e101ca05d437c80750cf2064a048c3cd074a102a03ac059031602a4643840b0b4617dc490899680ab27dc08e8492802f010c16181b30006099467a824d0dd2056c00b8059043208840c581d50712347c0a580e50152321c02a85a307ea077a02ac40b0cbe2c6a00bc043000609941618cf5049a06bc00b815b14de06cc02f8193007626ac1e683a5081601d402a8389029604bc07240758cbe33b201dc2c3014602ba00bc05d08fe064c1d382570815000e1618043002e029c01d85d50366305c03a805f0006099467a824d017a1ba40ad80e5014a02441e689aa817b11fc317866a8007010c01d85d5058606cc00180a5015e00241e8867d0cf603c42d240038cf6029c03a805f00760b0c02185d5182e02f433e8003079a348a05ec3a70746348a001c67b00760b0c02185d5182e19f46918003008600ec2ea84e10cfa03a41114075807617540c6403b8cf6000c27284db014e005c16180bd013219f458c815b007606b403a82651746030404b80bf021a28d424f8056817f041c3b540758cfa000c2728d06807719f400184e5035a005c16180bd01322c640ad80a7027a010c33e80bf030e01d40f3826504b200ec402806f107100ee1d1803b001901d600b82c3017a026458c815b014e04f40218035074601d4513803b879200ea03ac00309ca138400b82c3017a026458c815b017e074c0608075014e04f4505838100ae1be41208afc80eb000c26d84e1002e28ec02b8075048208fc06886d2818302f404c80bf03a6005c1618b190cfa000c272836906f6282c02b82410cd2341a05fc01705862c641408377049902f633e801700860b0c05e815101ca029400184e5017e0ecc68380a7058609942f18ba30122093400989aa817f02f40a8800309ca136c27084bd002e02fc0188a3b01ba030413280da81bb178c06dc96912be253c08e8531148103060758056817f136c27084e5097a02fa05ec00309b6138427284bd002e02f41d983fb07ea19f46838265017e28ec3728aeb00ad02fe4a7899512d6344c28a8a40817b19f400180dd01c2029405380bf017a01d426d84e109ca005c161804301b603040f38057049a05cc51d827d01221be415740dd814e02fc05e80750006136c27084e5002e0b0c021867d027a2c6406d80c100ba11d40f38057049a102c5058cb902e60dcc08b40a7802e0b0c053815f163102fe33e801700860b0c0ad80e500e2000c26d84e109ca036c060824d00ae09f419981ba80af0b0c021805703cd02f600184db09c213941618043017a0294004867d027a096405f80db8bc6008c06d40bf83ce2e8457e8d06817b010c16180dd0006139405e80bf0046024407586e91486296a075c01700860b0c072825902f209f412640bf8006136c27084e5025a010c16180dd0006136c27084e502ce02461618043042a024402f40bd80860b0c06e800309b6) (ReplayFast.packedGroup 6 0x16b400381770472236c0df8af11772109c2288aad03da32e4463404980c218942fa8219009219cc47585f7127e05bc376867b12020bec2de830b061a231c210841d087219b42d6825d06ea0ddc00383dd0406002c46d88bf018a0392011c6730dda018c35c806b0046148426b851d040901ae339812318ed0196376867300462edc26b40618c4a0182031c6730b7a0bec49280630d522e0a031c5210709018637685cd160603ba025c673025a010603085d30c6e0b24032814f00c602ac134804b019600c433a8677008201ac4a0895112da258464e81a314f901ae01883f88083088402040658dba0982030c0cb0ba618dc134824b0b4a0ecc2d381970156012c031803103ea019434d806112560a94483406592a225b449881e9121e02cc26382a51101018e2d281c10355018634d8c05128a027448388d3098e21f40b2404b8c6e04c451786830295010602180e8801f001400c8bd7008100164608005004a22ac339869b1189001600281270d2e2312002c8c1001e232446080051136174c02586dd009f18b4130404b80962302026c06b00bd0016460800f000a012e5f988bc800b0184031804d00ca012c0278005107e071c03c807b00fa229c33a87710cee02e401281810b6a22ac28780951152145c44b82ab013e08b402a8751097a1d845d5861f0572228204ac06100c60134032804b009e001441f85b50302071c1f2839f000e27b45738049112e1f9426582c7140622bc24b809918e901f63b8806100c60134032804b009e001441f81c704de0a9c17881090f061d4c33a80b90b6a08b2002c8c1000a003e33988c4800b0134032804f00c6012c0308005032201940318061009e012c33a8094800b230433b8127118a01940318061009e012c0268005117a087c30380b8800b063c093827f038e189412b81c9000a22cc2ca8c511712033c2fa89a302ee10ec0c9842d0cd604bc1038263040500160e48257113a049c462827f038e0824067819702ee06fc03e8005114e0bc40e64005824e231434e88a506523354460800505721bcc51a8125001d07363888785054e04220e4c257043609fc10488c7024e231446080050d3622aa03ec18100fa01e40e481cd054e0aac2df88a71182225c28b88a8831f071c032806300c2013c025804d031e087c05c8231024e0a02118c2571179087e33a88c0824f19cc46040ef8c4a17dc2fa86690cce03bc11884510872099c00585bd00be1ae409389d9043d09fe032806300c2013c025804d04fe02e446085cb0ce622f4140c607118909fe2e288c0812711bc574860b012509f6339812c84db1b9c2c086e704da202c31e800a84db1b2c3648337031108fe371880b02ea160411f426b806221ca129c2b30015081e657820700160cb408c8252848b11a4299856c83e314dc0f841f38c5617dc0f98cfc825b31ec0028660821b137c09640e38d5a09ac44440a98ce62664444869b0151038634e808480eb0b64022c33d0676002a009c04509be177c37886950906004c3a0857d01c605745ad87070015004e03a84df0bbe1bc434a8045057e19cc06586750916004c0128c7a80eb011426f85df0de21a5424186730f4e307c07185870b0a117c086824500ea002c2a780e0848b177c378848309be1a540228c1f01c6161c0868673004a038629580590b71011624186f10bbe137c02280e108220e441228675075d09ae0028c7a83bb09845fb8a550d0a0d1c61886d283572b540ee81aa84d31b84130c6cb17be1b220e0c45f15a9052e2d283db096a1b4c0a581c084b31ab4081c6750205095e31285f6833b1754536412f819e309433540cb8cea032a066c6190a71032e06680cb025e0962066c673019a095c0ce825704b30044010425780622a1412b40cd8dbe076c01880cd04af21a401041db8d961b241a08188819b033433986df0d922f7c2e581da819b1b7c36540cb8dbe032c0668188849b1a8c042424b8ba628ca0eac63303aa1b32122c05b0902110c60442418b1a125a11fc1890d9108d61968b2e8467173c0da85a880231ab40084223970e0212041c4b70966031404140958c0a180c05c401183a62d4a007c011028a003a008c095028a0042110c8110bed048e37286270d961b242fa845b0245087e312820901de231a10cc5cf04ca2c0c33586f71781085e09181310d99047615c811c832b116c0ca42158a8226a2106c495116a035a0fec0ad095506be49381fd0cc1009e0138627139e0cd40d78348812f026404b4085810a2da20fec03110d104ce15d84db026507de04d827683571b54365405580aa124a0d1c96d08de2642053cb8b0345004e00980a6821716c40d540fb8c6e17d2035c0fb00d50406080806a8147028c0354107820e01aa008c0110215003e007810a83eb234c34d88dc83e314242cf41e992c225b4298895083bf24ac4dc88d280131b842c086c90d9a18f419c8008825f1b7c0ef8343068204ba0efc6df0d9a1b2c31f818883b72a14685414f8ce626440ed80310fd1032615f84dd16fe2684064886d03bd032626e89a107b62dfc0a780c883bf33742588af683bb053c0e041db8ce631e2074c1e903ca203c119826b00ba17ec21680e8830f061c04841d383a600c42c441d38ce6074a065c6cd145a032c0eac3430015074e51c8c1313150716131821b0cb506f631e863f0015)))) (q (q (ReplayFast.packedGroup 6 0x1b6c19781c30d96062c0a486c681132f942c0821680d30224202403d807a01a438d404d8bea008e0ff81f90046002c20e8731009901be195806e802300444af40dd81ba1aaa054c0a9132d022e486800981160022065ca070c5a283c119845f01ad00760d3831d050d006600c801d03a103260ae80c301d903064128130811f030404786d28183190432181b70015023e06b83db19c612ea045c0e300621a6c008404f8116044407940378a1200dc57440098ce60022020cbbd091a05ca019c10105b50026004812c804311c401787ac80130084004804103a5002633a8009009e1b740198a890c6e077431b85a70bee08e40fd404f806619d413086370c5a2a22019c0090ba20082004c00900421b742e5804e8013037c4c189911282002433a89790b76032c4b688dd09a2068c01880330182023c3da87a10bfe2e444c5804111d900264c880c912621b8406f89830cea25e42ff898b001209ec0778d0e81bf165c01040c98042264406488ed0cea010468440c99282032c4b684cb006200cc4c881a30022071c2e080df18c615b44a8852f019219d44bc80c1011e1ed455e87a10bfe06341f3898b0c220ecc5b38cef01fa339a06fc7d30f6619d406040138136028400940bd9aee0faa052c1e5043a079a008cb6504b219d433980a50022239433b88f7017a24ac153867512ae0604339896101f61b743138a450d961a740428167067e115448386671196172c3af8959136e039205ec67312c203ec05e895b1452038205ec67512ae19cc30189608167018401d40119706004401980cb01ed00962c682768023004446980bd1706258433a8957004a137424c80de804b2e0c4b0810312aa0094054867512ae004446980bd163e24dc1cf84cb128a12443d787bb0c0e1a744ae80a501ea010429780b2804b2e0c01240bd817a257436e8b8318f502f65c180bc820719cc00888d304aa040a05ec675017900463b88011099a255406580fb8ce603de05480258d2e2582008c67312c203dc01282e305d6021416289610cea255c008860712ba178413286f316060e041968174804b19cc4b080f7058a03ec15089070ce6074c63d802501961b840d68c37033630c40c540fb813e2e7207bc0d30d2e02a406581df12a903d6042825b03aa1b22078c6cb032a17d2077c45b01f5018e031874b035103a62de8d0c81cb067c4e98c5b062a0a340544047808e183a06bc345022d033e0a98078819b25ac4a78d130a6200c44af40bf91d60d7448640b9884217d2059c95914ea24da009c065005100160098005019900ee002803a806b004c0028034815f001400986228157004c0028c2e8003004c0028000814f0014009823c813b004c0028abe813300140534095800a0942046c013000a211a041c00502fd01fe002869880fb00141da4079802600143be4077800a1462039c005177501c6009800500ed01ae009807e80d3004c382406580261c02031c013000a1cba030c00500261caa029c013000a01a2025c0050e11011e0028726805f0014029402d800a1c8a015c0050e4100a6002871e804b01840d740138026222a00bc5d507a6136c0414013805600bc025886f00261eec00b8877097e0192009c02510fe011c43585d1009621bc014802b0e76004c433802d015e043426f813f10ae216c08e88530426027c26180d6805b004c43387af004a21fc023886b10ee09f401886770dc221cc42d8c1b10a60b1c5d64013809621bc016802b0026217c00b88770cee216c14e828b0ee61cd425f802b005e12a45fe853b00d5005e065807880270d44012887f008e21ac0318673002e223c0098bd080c721dc3b8874f0f5e012c437802510fe00b4014867510f6005c3398857111e073c2c58a78808f012c4378029005e130402388530cea21ec1cf807110ee018c3e087a107d216fc2dd885704aa221a038c67510f60e7c025886f098200ac0178673111e29e43d787bb00cb128c4cf806500d709ac44940478cea01ac14d83e501a6011c025802510fe19dc42d82a905560a84433885710be174c0da818680d703d4025886f098200a4015839f041a027c035404b804a21fc33a80710ce6012c008888e80e3215c012887f017e21ac33a887b0b7e01c4429867710b60aac5f687510fbe3202038c02510fe01cc05f886b0cea21ec01680290056032426e867710be216c03e8857053e01c203ec5d3063101c62df8181143d00964458597004a21cc339807080f71b243658335026101ce0398079912619cc34b888e80e71b7433a887b110e1b54303888e80e31a6c447406b8cee216a032c5430a6202a4065887680c7126c260816280c321a43aa404986860b6c16c80231616040407b85f502321b3436c86d50c4e18440fc805f028a33bc018807100e6263c4af898112d61acc33c8977133a01241c883a316ba24fc078894e809325ac22283970912297c1d9894f13362b62011c20103f2040407b842100bd001e37686730cf62404003802300c61ae402485f50bf605d403584d700ca08d40e2808d0276297a024c673024631dc37686730cf62404003802300c61ae426b8523195e07cc03284f304c6002c52e823514be0232003c6ed00c218942fa80490d7210f40038b3709ae147424281ec800f18942fa86ed00921ae421e867300c2086447585f7127e05bc33d8901085a) (q (ReplayFast.packedGroup 6 0x5ec583400d85760292004c14f0289001e0138190800700240018191000e00c2001c031033e02fc00d804300120a6c01985bd033a000c35c86db015206443508035011a088c051805f16a207e40b4806e800700cc00480bf033e006c14d800d000602a2006c5bd001a033c36d818702be0e0c19781a680071a8400480bf006605dc02f825f0d7606742de819f00360034021829b032606140018223017a00e60b480388007010c2ea81b3036a31b40058003037500ce0cf801b017e015c00485d5008e1b6c05480430536064c350805d006603a401e4057812a002402386db015202fc0cf801b001a047402b852f0a6a0514074819080af025400480470db602a40cf80bf0036010c084829b00ae177407886a101a6016c1d1843b080217fc046810d108208a41118ad31869034e36d869f021a03a45be408d80121b6c05f829b06e60df405e8c6b0445016e02d8043011a0dcc1be80bd18d6093205ecbdd150d023626d804302f1015e3568b77017a002402386db0152042407d861500ba016c05f819f00360034021829b011a23c41b8837906fa015c08080f515861a7c11183b3021a0b6c5858cf1020d02f600480470db6024204ac6b3008f011c0b7805b034e00244e480918d4202a2023c0090d720bec02e805b017e067c00d80430536024421d8047032225242fd8c7117ba22fc0f281e108020ddc5984047817e011c0cf40918122111400486b905f602140c886a901d1024600480bf033e006c006850b08ea02440ad800b1ada0642048c01b001202fc0cf800d0a16017414d809103221ae417d805d00b6010c4a485fb18e22f7445f83f703c9024600480bf033e006c006850b0d720bec023c043053617540c8803d929217ec46381e4801b1bbc00681b902c211f42de401b839202a4350801a807307e4166806f02e6100a00dc01b039202a40188009050a00d6126803385f600cc159863900de035200dc1c9015200c4356810302122b1c357819f01a6022c05f81c700120a6c07d80390dde0474351808505f6006c64e85ff01b6043408082d5006a14240b3814502fe053c326804c806b132c237861506a200d401e8a7b0fa6091c54f85750a5e14d40a8814506fe053c037401b899616dc3568ac70d5e067c069808b017e071c00483510a0e0254086803d0fa62a7c29a817702de017c0fc80f9003603c40bd8ae4807b18542db846f006a083c53d84cb0f661e7c3f68091175e2c440508047086a0e6c01e83ea806b132c30a85b70ffa200c3d987ed0fae2ebc54f8541006902562f8819081231ecc2658492808f02540858046807307240548031001200e417d824c80730724054824d0212040c00480bf033e00c4006811d08de1ae428381c9015203ec30a85b70d5a0a6c33c8c9d01ee021c2ff84cb021a0734037816917ba080440881e30122091c01c80bd027d07360848103023a11bc1c1838102a2091c2ba875d027d0726018819f00120a6c36d81c9065e272417d8b208393033c0d3c6a9010900d6588859b0b32069c01a40f984be0bdc0fc80f880670acc5a785f5029e0524074806f00160be401941b58c7206d20e1c1c30be907162fa8bf5038703a402f4175820a05d4026419f8116067c56341c1954a04c209ac509097e129424980ad0475028e07f8141026a028c0a48010837f053c0b18144801b1bbc446825f001906de074814482f308ac114405789b608a4062804302f2015c005825f16020f3c02f843f081d06d60a785f4835f03fc00841ad994a0b6a0d5c1550289068e083817e8237046c03b40d581aa002a0cfc2a101f906763568b76833704745518116832b1a9408641938d3e0432034cb7f096a075c0344191821a064434f80a881ab041416d406d823a03f403680ad01a9059e0b3814b0015064608686a5019d063e1e1839d151d01ee03d84b6831b10c432b407589c2010c2048bfb08fa11dc06c8ca500e9020e29d8082809b2d3c02640cb8dae032a0c3c4ed0a510046281801082ff13fc0084107820e00420bbc523002105ce27b801081ff03fc0084105820a00420b7c5210021059e2ad801082cb153c00841638a9600420aec5490021055628e8010829f10a4008414b8aae00420a4c42b002103a62118010811b193c06b40838c2a023200cc0190105029e0538b9c815716fc57340038baa000a00dc05d01d1004e00d8012803f007c05541478a122ba2011c2010045029602185d50149051627d8010814b06d40ce80a5191a2be209fc109023a03ec53d81028013002411b40bf801202fa040c0090101033600480cc80db0024036412b801204aa09dc0091a7d021e004808682530024094412f80121872096c0091a29049e0048b2c824b00245f14123801223aa08ec00912d5045e004892e8223002437e410d80122622084c009131d040e004893e820300244a740fd8012236a07dc009130103de00485e681e300244bb40d780122672013c027006101ee1e780d70531009e36b80270c4e278403d80f0804f189c37186cb047e1b8c07b8143004e00c207bc627192903d6004899a8063002401880110d362652026c04d0bed00c6018869701e900c601880a881eb00244ca40ef8c160552067c031002103060ab80ce811f030404740ed85aa17ec2fb814708ba01d2072c1bd0be9038e0a98a7f01c319542b840df85f6) (ReplayFast.packedGroup 6 0x1aec0c885f10c6e014c304809d0076040c0308ba9063a20a2031c08b023a04240678509048a07c407886af020203342358bfd094202dc1d9819116ce065c01d80951039016e0848597019e047428480f1022e1abc4fb8761007a016c60d8147175e124407e810300e20e740318283001a048c040824f00e61c6c39c8797011e00fc08080cd03a21d3c3ab87bb0fae07c412280bb078e128a031c0f100e21d84045804d003e064431b85f703d605c40cb81990b4e17540914053845e02ba028c001008b033c0c88045034d01360c182ed1185011636c8aa503b6062455881bc8083009c08480cf0a1203c408180870256024a019c7b30f7e04d200dc11901a1002e02681ac800302440c880010152006c005824c803702a412680010322006c0c8800102ea00cc0d68335143500ce0ba8ca50da20042005c1750016006e0b780328017053465282db05be0cf40fc800b00be053c0bb81ae802301140bf817700bd000633c80a90d42004411180010322006c0888051194a01040bb86b880a303a4022814b125901066528041032101160b781b68023000407d80f101ae01d4084801b023a045c3578191015203d408080cd158619ec1e183c5158e133c35180850022205c40c881b157a1f5c38a8063021203c4357811701061fb451b81970f7e267c0568ac70ede01fc04580db02061a8402880fd00a60a6c092829702460114021814f01b217ea029c0830f662d8c30587ed00a6054c45d821480a701e404c83610cae15ac5d74051855a01f2008c1d90c4202ca000c6790322042400d811d022e044405480f10cf601dc56388150e7e1e7c35080530c7604f4051801b01521abc08b811d021201d40788077102a1efc40b8abd03220444029813d026e03d408088190fae029440087b316c602c435086a3010a267c056809b025e1d8c40d87150cf62b1c001820b00a21e5404580b70ede1fe425081050b2e000403381a1044e0f1c00f82e3071612540a080968003006c0528117023a042403b88190fae1abc07a819101521a8435180850222014c40a87bf0202026c097876310361c5433d8ac70006082c028876f01161fe425080f10f662d8c400813d020a04dc31d806b00c215b41df8507000202340088713143617cc59140b18b760ee404e40a382ce028c036409b827a18e408280450135029603b88150f3e1cfc33d8ac701e20644084801b023a045c08880a90a5e033403680a3027a014a051c0c503ae12ec090810280ef064403a801b022202a403b86bf0d460c5404286a100a618ec31c800b020a026e16d82e1194a17cc0b7801080ef064400d811d022202a429785350d46014c042808d02ee05bc65280418082017a03ac01b015204440c8861100a71a84351808517ea014a031c325064602ca029c1c302ee0c0c35c4051900200a428987f4808307e4076403d8a2209c200dc01b0152064412686a10dd6055401988e2803719e4054824d0152064400d86a1007900d6555828880430604020401b815209340c880a50d5e045c08480f1020202f433d8ac700a2205440b881b0ede1fb455e871500c6035c07d8599146e1c6461183b3032e01fc045801b158e045c14d82a9024a03f4091804300ea036453885fa80371abc08087ed01f61c6408b8ac70ede308c03f808b021228dc0cb859907661f8430587bf0ec60f942b48053172e02cc0108247049e048c01a82bb008601d400d81e0806b0404093803480c7028c0c84057822e0aa40968125016203f2029c32304920454305802080a32b1c0788109022e1abc0c880a50d42015c06b80fb00c60a6c154812d024a03f409184e10086032402884470a8a308c1e2804500161fc448a873503f9014605281910d420a6c09684e100860324029812500ae035c0aa83e50ad201443f58599146e0ecc0cb807514e206ac0b1892c80a30764350876100a1014e0aa822500ee1882028c29d0536014c03080b30e9a1eac02882ef014211c413c817b02fa06a451b87ed0ffa195c123835703c21afc0d880778a5e002400540638d42015c07d81d90d5e15a435680630a8a308c1e28c830fd61fc456189f70ec21cd4261860b095618245cb802b00ee1ce405d81f701360902031c6af0d42015c07d83e50ad21ab4069876d0f021fac3fd8599146e1c6403f806306460924113811505da0082031c1d90d42018406a86bf062a2ca403187e70ed202fa031c0610f5605541f2856901660144087847100be195c23e80e9088a093c1cc806302da163a06ac0610d7a127401d8b9713fa044a069c1d90d4227dc3b0860b172e02cc124862100421ff43f685990e3212743048077175e0262010c18d004102fe5cb803a817b04240c88615014603ea058c00d0245029633c80a5008f02a40c886a10d46021401ec155007a011c0ae817f0012052418081f9020a002c08382d904863582052c103020213040788087021202a435785690d5a029407d86150d421ccc3f5860b0c1227dc248811b092902960548191049a028e350805782aa015a04ac73700c20c7405d405780ae18ec31c808d02ca002a010c0210cad023631d863900bb002c082817e80b70e84286404782ba011a02bcbf5008e05940b18252808f05540d580e90292329402f81a301fe050201ec15d035500d605880fc803b042c4ee801c806703a40ba80108037))) (q (q (ReplayFast.packedGroup 5 0x1fb438a800f0166185c2cc8b110c120f040098025092d003e3b08b970e92142429b831f14fe0a24143803b0ca604e405a81a500ca16641c684f0801b033c56386a90ec22e5c00e860b0e92142400680b300d6111c29986170ae2050c00a860900761d14007401582a22b1c171835b06aa2c2c32b80690ffa04c43b781ff05e60b740568b1d01cd003e461827502fa013c009841509e1003609b81bd169e0704034400b8212132c08180f1022e015c00b83d3024602040c0824f000e1d440e5819716ce0642003c18101d50016000800701e2003400080cf00a2047428481170cf62b1c35d86ad0212035c00c8609000a0a6c09282a9024603f4005879d0f7a1f443f5800f0266040c23780670ae9003e08e8509048a07c407d86090d5e040406684c5031e133c2b7810302a2064401985f10f96182c017804b01321ea45d986a901b9002e000867b158e045c00282a901fa0a6c06780f100a204740068109003214244fb860b007a2ebc248801f032205ac3548085067e0a4c0618aad037a02e400540058002033c33d8ac7022e03c4028811d001a042406b80190a12008c3a887810f7a1f443fd802900c6047408480cf0a12091408b81f101f6182435780790c16003c016802b01fa1c74002809d027e00fc099812303020742007c50902b2027c00a803700aa08440c0800e805304740678509048a07c43578101019a1aa461f84cf17fa23d404280fd015a11b419f8293053201e415d8197024606040e540238002033c33d8ac7022e03c4028811d001a042400c850913ee1d8401e8baf092201c40c8827305c60b940428a31180e012401180e4803303ec28486af0116000c00e806300321f440f8824501650066031801d0d5e27dc35280a70c162ebc24882e50076007c038875b034a07bc0b8400d8002014408e81170cf62b1c00c8003024a0aa409180fd01960034020819080330004028867b158e006400380008033033c08e850901e2045c084805b0e7a1d443b687810f7a1f443fd8029011e040406684cf18c630fc00c810301fa00340404019823a04242848245022e07c43578101019a318c61f88f50ade040c07e846d01820034091818103a200640e5803f00c2089c38d82ed005500a60848597019e047428480f1022e018c02985af025202042dd8029002e03f4036852f033500a608e85090116018c12281f10d5e0404066846b11ea2ff425080fd08ce11b405b83b30086102c1cc8af30f5e1ee43a38769009a00b401487990e8a0f1c354838d01e613c2031c0a105de2e72029c08b023a04240678509048a07c4029806280cf0e7c055846f01dd014e2cb80f10d5e) (ReplayFast.packedGroup 3 0xa002c155037d000e58b80018cf2000433d80cf00a2001400180270329000e08e84cb020603d409d84bd01e2045c56381090016035c0038751000604cc0638123024a060412781cb032e01ea001c7d10f0203ec0678509158e022c001800d02ae02841778b9706c61d9c08f84ef01c10036305801d0ff61fac3e8876d019e1424357800d00d602cc29986170ae2166432b8359076600d2006c7d10f02142429b80e2800f03ec08e84cb020603d409d8117158e1f7c00381330042048a003c0fb158e182c3b089f70996040c25e80cf0a121abc04580030d4a00740868007172e1aa40918085008600343e987db0ede)) (q (ReplayFast.packedGroup 2 0xc35080070445000e350800500060932005c00b008a011a005c00100161b6c04481908017064405486a1000e0932004c26d0001001e00082fb000e0b5400481670232062c00581c48013002402e400b80020bec02c80ff035e00440a7801a800f00040bb816f00be07e401c400380021bbc0378b290a4e) (ReplayFast.packedGroup 0 0xc40c8800b0002000c05480cf0012037c0d340038d76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h42 h54 h58 h59 h60 h61 h64 h106 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,Z1839,(R u54 Z2755 54)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3968,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1316 u89 89),Z2051,(R u122 Z3089 122)⟩,⟨⟨Z618,(R Z4060 u60 60),Z618,Z618⟩,Z1516,(R Z2326 u125 125),Z3317⟩,⟨⟨Z860,(R Z4155 u60 60),Z860,Z860⟩,Z1635,Z2484,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3901,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),Z1884,Z2824⟩,⟨⟨(R u42 Z440 42),Z3985,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1378,(R (R Z2191 u41 41) u59 59),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u70 Z661 70),Z4085,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1541,Z2363,Z3373⟩,⟨Z909,(R u42 Z1710 42),Z2626,Z3656⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,(R u71 Z1155 71),(R u70 Z1946 70),Z2849⟩,⟨⟨Z504,(R Z4009 u60 60),Z504,Z504⟩,Z1414,(R u42 Z2225 42),Z3245⟩,⟨⟨(R u71 Z720 71),Z4111,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1575,Z2392,Z3437⟩,⟨Z947,Z1758,Z2666,Z3721⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3950,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1202,(R u71 Z2003 71),Z2902⟩,⟨⟨Z566,Z4032,Z566,Z566⟩,(R (R Z1480 u89 89) u125 125),Z2267,Z3297⟩,⟨⟨Z784,Z4138,Z784,Z784⟩,(R Z1612 u64 64),Z2425,Z3564⟩,⟨Z998,Z1797,Z2691,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1063 6),Z1847,(R u54 Z2765 54)⟩,⟨⟨Z368,Z3972,Z368,Z368⟩,(R (R Z1345 u25 25) u59 59),Z2061,(R u122 Z3093 122)⟩,⟨⟨(R Z627 u69 69),Z4070,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1520,(R u42 Z2330 42),Z3321⟩,⟨⟨Z882,(R Z4159 u60 60),Z882,Z882⟩,Z1639,Z2541,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),Z1892,Z2835⟩,⟨⟨(R Z472 u106 106),Z3991,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1387,(R Z2195 u59 59),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u70 Z670 70),Z4089,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1561,(R Z2377 u106 106),Z3380⟩,⟨Z919,(R Z1741 u106 106),(R Z2643 u113 113),Z3670⟩⟩,⟨⟨⟨Z190,(R Z3933 u60 60),Z190,Z190⟩,Z1172,(R u7 Z1965 7),Z2855⟩,⟨⟨Z516,Z4013,Z516,Z516⟩,Z1421,Z2232,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4125,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1581,Z2409,Z3479⟩,⟨Z972,Z1773,Z2677,Z3735⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3954,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1212,Z2019,(R Z2907 u118 118)⟩,⟨⟨Z576,Z4043,Z576,Z576⟩,Z1487,(R Z2271 u106 106),Z3303⟩,⟨⟨Z790,Z4143,Z790,Z790⟩,Z1616,Z2435,Z3570⟩,⟨Z1003,Z1823,Z2695,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),Z1851,Z2806⟩,⟨⟨(R u65 Z396 65),Z3976,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1370 u89 89) u123 123),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3097⟩,⟨⟨(R u6 Z638 6),Z4076,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1532,(R u42 Z2336 42),Z3335⟩,⟨⟨Z895,Z4163,Z895,Z895⟩,(R u65 Z1670 65),(R u122 Z2581 122),Z3625⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1139 71),(R u54 (R u6 Z1921 6) 54),Z2839⟩,⟨⟨Z481,Z4000,Z481,Z481⟩,Z1403,Z2214,(R u61 (R u54 Z3167 54) 61)⟩,⟨⟨(R u70 Z677 70),Z4100,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1565,Z2383,Z3388⟩,⟨Z929,(R Z1745 u106 106),Z2648,Z3708⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3938,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1184,(R u71 Z1988 71),(R u54 Z2862 54)⟩,⟨⟨Z526,Z4020,Z526,Z526⟩,(R Z1449 u25 25),Z2241,(R Z3262 u123 123)⟩,⟨⟨Z739,Z4130,Z739,Z739⟩,Z1587,Z2414,Z3509⟩,⟨Z977,Z1778,Z2681,Z3759⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3960,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1283,Z2033,(R Z2911 u118 118)⟩,⟨⟨Z580,Z4048,Z580,Z580⟩,Z1494,(R Z2298 u41 41),Z3307⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4147,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1622,(R Z2459 u64 64),Z3577⟩,⟨Z1032,Z1828,Z2700,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3885,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1089 70),(R Z1876 u5 5),Z2813⟩,⟨⟨Z421,Z3980,Z421,Z421⟩,(R (R Z1374 u89 89) u123 123),(R (R u42 Z2143 42) u58 58),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u6 Z650 6),Z4081,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1536,Z2353,Z3351⟩,⟨⟨Z900,Z4167,Z900,Z900⟩,Z1693,(R (R Z2615 u49 49) u59 59),Z3645⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2844⟩,⟨⟨Z493,Z4005,Z493,Z493⟩,Z1408,(R Z2221 u123 123),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4105,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1570,Z2387,Z3424⟩,⟨Z937,Z1751,Z2654,Z3715⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3946,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1194,(R u71 Z1997 71),Z2890⟩,⟨⟨Z553,Z4028,Z553,Z553⟩,(R (R Z1476 u89 89) u125 125),Z2257,Z3293⟩,⟨⟨Z758,Z4134,Z758,Z758⟩,Z1595,Z2420,Z3515⟩,⟨Z984,Z1786,Z2685,Z3763⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3964,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1294 u25 25) u58 58),Z2043,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z610,Z4056,Z610,Z610⟩,Z1510,Z2317,Z3311⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4151,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1628,Z2477,Z3598⟩,⟨Z1039,Z1832,(R (R Z2750 u118 118) u125 125),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),Z1841,(R u54 Z2758 54)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3969,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1322,Z2054,(R u122 Z3090 122)⟩,⟨⟨Z619,Z4061,Z619,Z619⟩,Z1517,(R (R Z2327 u105 105) u125 125),Z3318⟩,⟨⟨Z863,Z4156,Z863,Z863⟩,Z1636,Z2485,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3902,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1105 u118 118),Z1886,Z2832⟩,⟨⟨Z448,Z3986,Z448,Z448⟩,Z1380,(R Z2192 u41 41),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u70 Z664 70),Z4086,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1543,Z2365,Z3375⟩,⟨Z911,Z1720,Z2639,Z3658⟩⟩,⟨⟨⟨Z187,Z3929,Z187,Z187⟩,(R u71 Z1156 71),(R u70 Z1949 70),Z2850⟩,⟨⟨Z506,(R Z4010 u60 60),Z506,Z506⟩,Z1418,(R u42 Z2227 42),Z3246⟩,⟨⟨(R u71 Z721 71),Z4112,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1576,Z2394,Z3439⟩,⟨Z949,Z1760,Z2674,Z3722⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3951,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1204,(R u71 Z2004 71),Z2903⟩,⟨⟨Z570,Z4034,Z570,Z570⟩,Z1481,Z2268,Z3298⟩,⟨⟨Z786,Z4139,Z786,Z786⟩,(R Z1613 u64 64),Z2427,Z3566⟩,⟨Z999,Z1798,Z2692,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1069 6),Z1848,(R u54 Z2766 54)⟩,⟨⟨(R u1 Z373 1),(R Z3973 u60 60),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1346 u25 25) u59 59),Z2062,(R u122 Z3094 122)⟩,⟨⟨(R Z628 u69 69),Z4073,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1522,Z2332,Z3328⟩,⟨⟨Z884,Z4160,Z884,Z884⟩,Z1640,(R u54 Z2553 54),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),Z1895,Z2836⟩,⟨⟨(R Z473 u106 106),Z3997,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1389,(R (R Z2196 u41 41) u59 59),(R u61 Z3129 61)⟩,⟨⟨(R u70 Z673 70),Z4093,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1562,(R Z2380 u106 106),Z3382⟩,⟨Z925,Z1742,(R (R Z2644 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3934 u60 60),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1176,(R u7 Z1976 7),Z2856⟩,⟨⟨Z519,Z4014,Z519,Z519⟩,Z1423,(R u42 Z2234 42),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4127,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1584,Z2410,Z3501⟩,⟨Z973,Z1774,Z2678,Z3737⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3955,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1213,Z2022,(R Z2908 u118 118)⟩,⟨⟨Z577,(R Z4045 u60 60),Z577,Z577⟩,Z1488,(R Z2275 u106 106),Z3304⟩,⟨⟨Z792,(R Z4144 u60 60),Z792,Z792⟩,Z1618,Z2450,Z3572⟩,⟨Z1004,Z1825,Z2696,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u54 (R u6 Z1076 6) 54),Z1852,Z2807⟩,⟨⟨(R u65 Z399 65),Z3977,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1371 u89 89) u123 123),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3098⟩,⟨⟨(R u6 Z644 6),Z4077,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1533,(R u42 Z2340 42),Z3337⟩,⟨⟨Z896,Z4164,Z896,Z896⟩,(R u65 Z1673 65),Z2583,Z3629⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1142 71),(R u6 Z1923 6),Z2840⟩,⟨⟨Z484,Z4001,Z484,Z484⟩,Z1405,(R (R Z2217 u105 105) u123 123),(R u122 Z3196 122)⟩,⟨⟨(R u70 Z679 70),Z4101,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1566,Z2384,Z3390⟩,⟨Z931,Z1746,Z2650,Z3710⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3943,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1190,(R u71 Z1991 71),(R u54 Z2863 54)⟩,⟨⟨Z527,Z4023,Z527,Z527⟩,Z1457,Z2254,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z749,Z4131,Z749,Z749⟩,Z1589,Z2416,Z3510⟩,⟨Z978,Z1780,Z2682,Z3760⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3961,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1291 u25 25) u58 58),Z2034,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z601 u5 5),Z4049,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1505,Z2304,Z3308⟩,⟨⟨(R u65 Z821 65),Z4148,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1623,(R Z2460 u64 64),Z3578⟩,⟨Z1034,Z1829,Z2742,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3886,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1091 70),Z1880,Z2815⟩,⟨⟨(R u42 Z431 42),Z3981,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1375,Z2170,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u6 Z651 6),Z4082,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1537,Z2357,Z3352⟩,⟨Z902,(R u42 Z1698 42),(R (R Z2616 u49 49) u59 59),Z3652⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,(R u71 Z1150 71),(R u70 Z1938 70),Z2845⟩,⟨⟨Z495,Z4006,Z495,Z495⟩,Z1409,(R (R Z2222 u105 105) u123 123),Z3211⟩,⟨⟨(R u7 Z703 7),Z4108,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1571,Z2388,Z3432⟩,⟨Z939,Z1752,Z2659,Z3716⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3947,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,(R u71 Z1999 71),Z2891⟩,⟨⟨Z554,(R Z4029 u60 60),Z554,Z554⟩,(R (R Z1477 u89 89) u125 125),Z2258,Z3294⟩,⟨⟨Z771,Z4135,Z771,Z771⟩,Z1601,Z2421,Z3517⟩,⟨Z986,Z1789,Z2687,Z3764⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3965,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1295 u58 58),Z2045,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z612,Z4057,Z612,Z612⟩,Z1511,(R (R Z2323 u105 105) u125 125),Z3314⟩,⟨⟨Z845,Z4152,Z845,Z845⟩,Z1629,Z2479,Z3602⟩,⟨Z1041,Z1833,(R (R (R Z2751 u113 113) u118 118) u125 125),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),Z1842,(R u54 Z2762 54)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3970,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1328,Z2059,(R u122 Z3091 122)⟩,⟨⟨Z622,Z4062,Z622,Z622⟩,Z1518,(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨⟨Z872,Z4157,Z872,Z872⟩,Z1637,Z2486,Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1110,Z1889,Z2833⟩,⟨⟨Z450,Z3987,Z450,Z450⟩,Z1381,(R (R Z2193 u41 41) u59 59),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u70 Z667 70),(R Z4087 u60 60),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1544,Z2369,Z3376⟩,⟨Z913,Z1722,(R (R Z2641 u113 113) u123 123),Z3660⟩⟩,⟨⟨⟨Z188,Z3930,Z188,Z188⟩,Z1158,(R Z1952 u118 118),Z2853⟩,⟨⟨Z507,Z4011,Z507,Z507⟩,Z1419,Z2228,Z3247⟩,⟨⟨(R u71 Z723 71),Z4123,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1578,Z2399,Z3441⟩,⟨Z950,Z1763,Z2675,Z3724⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3952,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1207,Z2005,Z2904⟩,⟨⟨Z574,Z4039,Z574,Z574⟩,Z1482,Z2269,Z3299⟩,⟨⟨Z787,Z4140,Z787,Z787⟩,Z1614,Z2430,Z3568⟩,⟨Z1001,Z1799,Z2693,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3870,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1071 6),Z1849,(R u54 Z2768 54)⟩,⟨⟨(R u1 Z379 1),(R Z3974 u60 60),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1354,(R u42 Z2132 42),Z3095⟩,⟨⟨(R Z630 u69 69),(R Z4074 u60 60),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1523,(R u42 Z2334 42),Z3331⟩,⟨⟨Z886,Z4161,Z886,Z886⟩,(R u1 Z1653 1),(R u54 Z2560 54),Z3621⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),(R Z1900 u69 69),Z2837⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,Z1392,Z2201,Z3158⟩,⟨⟨(R u70 Z674 70),Z4095,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1563,(R Z2381 u106 106),Z3384⟩,⟨Z926,(R Z1743 u106 106),(R (R Z2646 u113 113) u123 123),Z3696⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3935,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1178,(R u7 Z1977 7),Z2857⟩,⟨⟨Z521,Z4017,Z521,Z521⟩,Z1427,(R u42 Z2236 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4128,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1585,Z2411,Z3505⟩,⟨Z974,Z1775,Z2679,Z3749⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3956,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1214,Z2025,(R Z2909 u118 118)⟩,⟨⟨Z578,Z4046,Z578,Z578⟩,Z1492,Z2276,Z3305⟩,⟨⟨(R u1 Z795 1),Z4145,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1620,(R Z2456 u64 64),Z3574⟩,⟨(R Z1027 u5 5),Z1826,Z2697,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u54 (R u6 Z1077 6) 54),Z1863,Z2811⟩,⟨⟨(R u65 Z405 65),Z3978,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1372 u89 89) u123 123),(R (R u42 (R Z2141 u41 41) 42) u58 58),(R Z3103 u123 123)⟩,⟨⟨(R u6 Z647 6),Z4078,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1534,(R u42 Z2341 42),Z3339⟩,⟨⟨Z897,(R Z4165 u60 60),Z897,Z897⟩,(R u65 Z1679 65),(R (R Z2590 u113 113) u118 118),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1144 71),(R u54 (R u6 Z1924 6) 54),Z2841⟩,⟨⟨Z486,Z4002,Z486,Z486⟩,Z1406,(R (R Z2219 u105 105) u123 123),Z3200⟩,⟨⟨Z682,Z4103,Z682,Z682⟩,Z1567,Z2385,Z3410⟩,⟨Z933,Z1748,Z2651,Z3712⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3944,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1191,(R u71 Z1993 71),(R u54 Z2875 54)⟩,⟨⟨Z550,Z4025,Z550,Z550⟩,Z1462,Z2255,Z3291⟩,⟨⟨Z751,Z4132,Z751,Z751⟩,Z1590,Z2418,Z3512⟩,⟨Z979,Z1783,Z2683,Z3761⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3962,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1292 u25 25) u58 58),Z2038,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z602 u5 5),Z4050,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1508,Z2306,Z3309⟩,⟨⟨(R u65 Z824 65),Z4149,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1624,(R Z2461 u64 64),Z3579⟩,⟨Z1035,Z1830,(R (R (R Z2747 u113 113) u118 118) u125 125),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3897,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),Z1881,Z2817⟩,⟨⟨Z433,Z3983,Z433,Z433⟩,Z1376,Z2175,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u6 Z653 6),Z4083,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1539,Z2358,Z3353⟩,⟨Z905,(R u42 Z1701 42),(R Z2617 u49 49),Z3653⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,(R u71 Z1152 71),(R u70 Z1940 70),Z2846⟩,⟨⟨Z501,Z4007,Z501,Z501⟩,Z1410,Z2223,(R u61 Z3227 61)⟩,⟨⟨(R u71 Z714 71),Z4109,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1572,Z2389,Z3433⟩,⟨Z942,Z1754,Z2660,Z3718⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3948,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1198,(R u71 Z2000 71),Z2892⟩,⟨⟨Z557,Z4030,Z557,Z557⟩,(R Z1478 u125 125),Z2259,Z3295⟩,⟨⟨Z772,Z4136,Z772,Z772⟩,(R Z1609 u64 64),Z2422,Z3546⟩,⟨Z992,Z1794,Z2689,Z3775⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3966,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1312,Z2048,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z613,Z4058,Z613,Z613⟩,Z1512,(R Z2324 u105 105),Z3315⟩,⟨⟨Z854,Z4153,Z854,Z854⟩,Z1633,Z2482,Z3613⟩,⟨Z1043,Z1836,(R (R Z2752 u113 113) u125 125),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1056 u69 69),Z1846,(R u54 Z2764 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3971,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1344 u25 25) u59 59),Z2060,(R u122 Z3092 122)⟩,⟨⟨Z625,Z4068,Z625,Z625⟩,Z1519,Z2329,Z3320⟩,⟨⟨Z873,Z4158,Z873,Z873⟩,Z1638,Z2487,Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1116 7),Z1890,Z2834⟩,⟨⟨Z459,Z3989,Z459,Z459⟩,Z1386,(R (R Z2194 u41 41) u59 59),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u70 Z668 70),Z4088,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1552,Z2371,Z3378⟩,⟨Z916,Z1731,(R (R Z2642 u113 113) u123 123),Z3661⟩⟩,⟨⟨⟨Z189,Z3932,Z189,Z189⟩,Z1163,Z1958,Z2854⟩,⟨⟨Z510,Z4012,Z510,Z510⟩,Z1420,Z2230,Z3257⟩,⟨⟨(R u71 Z726 71),Z4124,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1579,Z2401,Z3456⟩,⟨Z951,Z1769,Z2676,Z3733⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3953,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1210,Z2011,(R Z2906 u118 118)⟩,⟨⟨Z575,Z4041,Z575,Z575⟩,Z1485,(R Z2270 u106 106),Z3300⟩,⟨⟨Z789,Z4142,Z789,Z789⟩,Z1615,Z2433,Z3569⟩,⟨Z1002,Z1820,Z2694,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u54 (R u6 Z1073 6) 54),Z1850,(R u54 Z2778 54)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3975,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1365,(R u42 Z2135 42),Z3096⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,Z1528,(R u42 Z2335 42),Z3333⟩,⟨⟨Z892,(R Z4162 u60 60),Z892,Z892⟩,(R (R Z1661 u41 41) u49 49),(R (R Z2565 u49 49) u58 58),Z3623⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3912,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1130 7),(R Z1901 u69 69),Z2838⟩,⟨⟨Z478,Z3999,Z478,Z478⟩,Z1402,Z2203,(R u61 (R u54 Z3166 54) 61)⟩,⟨⟨(R u70 Z676 70),(R Z4099 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1564,Z2382,Z3385⟩,⟨Z928,(R Z1744 u106 106),Z2647,Z3707⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3936,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1181,(R u7 Z1978 7),Z2859⟩,⟨⟨Z522,Z4019,Z522,Z522⟩,Z1428,(R u42 Z2238 42),(R Z3261 u125 125)⟩,⟨⟨(R u71 Z732 71),(R Z4129 u60 60),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1586,Z2412,Z3508⟩,⟨Z975,Z1777,Z2680,Z3756⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3959,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1269,Z2028,Z2910⟩,⟨⟨Z579,Z4047,Z579,Z579⟩,Z1493,(R u61 Z2292 61),Z3306⟩,⟨⟨(R u1 Z798 1),Z4146,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1621,(R Z2458 u64 64),Z3575⟩,⟨(R Z1028 u5 5),Z1827,Z2699,Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,(R u70 Z1086 70),(R Z1875 u5 5),Z2812⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3979,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1373 u123 123),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u6 Z648 6),Z4080,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1535,(R u42 Z2342 42),Z3341⟩,⟨⟨Z898,(R Z4166 u60 60),Z898,Z898⟩,(R (R Z1687 u105 105) u113 113),Z2594,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1146 71),(R u54 (R u6 Z1925 6) 54),Z2843⟩,⟨⟨Z490,Z4003,Z490,Z490⟩,Z1407,(R (R Z2220 u105 105) u123 123),(R u122 Z3203 122)⟩,⟨⟨Z686,Z4104,Z686,Z686⟩,Z1569,Z2386,Z3422⟩,⟨Z935,Z1749,Z2653,Z3713⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3945,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1193,(R u71 Z1994 71),(R Z2884 u64 64)⟩,⟨⟨Z551,Z4027,Z551,Z551⟩,Z1468,Z2256,Z3292⟩,⟨⟨Z755,Z4133,Z755,Z755⟩,Z1592,Z2419,Z3514⟩,⟨Z981,Z1784,Z2684,Z3762⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3963,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2042,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,Z1509,Z2311,Z3310⟩,⟨⟨(R u65 Z830 65),(R Z4150 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1627,Z2470,Z3589⟩,⟨Z1037,Z1831,(R (R (R Z2748 u113 113) u118 118) u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3898,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),Z1883,Z2823⟩,⟨⟨(R u42 Z437 42),Z3984,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1377,Z2188,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z656,Z4084,Z656,Z656⟩,Z1540,Z2359,Z3372⟩,⟨Z907,(R u42 Z1707 42),(R (R Z2618 u49 49) u59 59),Z3654⟩⟩,⟨⟨⟨Z163,Z3927,Z163,Z163⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2847⟩,⟨⟨Z503,Z4008,Z503,Z503⟩,Z1411,(R u42 Z2224 42),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),(R Z4110 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1573,Z2390,Z3434⟩,⟨Z945,Z1757,Z2663,Z3719⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3949,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1200,(R u71 Z2002 71),Z2893⟩,⟨⟨Z560,Z4031,Z560,Z560⟩,(R (R Z1479 u89 89) u125 125),Z2266,Z3296⟩,⟨⟨Z777,(R Z4137 u60 60),Z777,Z777⟩,(R Z1610 u64 64),Z2424,Z3563⟩,⟨Z996,Z1795,Z2690,Z3776⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3967,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u122 Z1315 122),Z2049,(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z616,Z4059,Z616,Z616⟩,Z1513,(R (R Z2325 u105 105) u125 125),Z3316⟩,⟨⟨Z856,Z4154,Z856,Z856⟩,Z1634,Z2483,Z3614⟩,⟨Z1045,Z1837,(R u54 Z2754 54),Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
