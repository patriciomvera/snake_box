import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 16644186232) (lf 125906229469349) (lf 125906229469349)) (lf 8412634141899923931268) (lf 6376087631)) (node (node (lf 1695889) (lf 3162439) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 117661166649416) (lf 7315234859) (lf 7315234859)) (lf 981897982156300482) (lf 130307766132933)) (node (node (lf 118207768879251) (lf 3309935) (lf 118207768879251) (lf 118207768879251)) (lf 12617949332) (lf 5704933395) (lf 61030076801067)) (node (node (lf 2214846491) (lf 16644087928) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 1794139) (lf 1153052362330144976))) (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 138548666662936) (lf 100617059377319) (lf 100617059377319)) (lf 127007486189767) (lf 1004422578034032798)) (node (node (lf 1712273) (lf 3342673) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758980293) (lf 131407277777095)) (node (node (lf 10330320810210796666888) (lf 3219847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691421737) (lf 121510599237781) (lf 13429788191944442740780)) (node (node (lf 14966579355) (lf 12483354682) (lf 14966579355) (lf 14966579355)) (lf 516143) (lf 999920078253801626) (lf 16712007896))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 109963242962996) (lf 97318121824421) (lf 97318121824421)) (lf 99135754491495030974873608) (lf 123709890961617)) (node (node (lf 29138736029715) (lf 3539291) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (lf 6375989323) (lf 66527500738601)) (node (node (lf 87421711769747) (lf 1105925) (lf 87421711769747) (lf 87421711769747)) (lf 991273) (lf 119311441649815) (lf 61030076833871)) (node (node (lf 725166411895472272) (lf 15704580202) (lf 725166411895472272) (lf 725166411895472272)) (lf 4765294659) (lf 68725718556749) (lf 17249050845))) (node (node (node (lf 1286277) (lf 3391803) (lf 1286277) (lf 1286277)) (node (lf 58827026571307) (lf 125356540198966) (lf 58827026571307) (lf 58827026571307)) (lf 7969930299079227113608) (lf 7181492323)) (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (lf 3691405331) (lf 53331750412361) (lf 136904835899593)) (node (node (lf 4093911069) (lf 13422862408) (lf 4093911069) (lf 4093911069)) (lf 12819341499) (lf 136903762043033) (lf 17248936173)) (node (node (lf 1351717) (lf 13422960712) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 139103053717709) (lf 17249018081)))) (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630279) (lf 105784551419033653416149022)) (node (node (lf 1433759) (lf 3408201) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 126457259802696) (lf 7315234853) (lf 7315234853)) (lf 1679437) (lf 129757943210148)) (node (node (lf 100615985488019) (lf 3424627) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 6107586627) (lf 13355929156955920744490)) (node (node (lf 2080595991) (lf 1187847) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 51133398278219) (lf 1153052362061512880))) (node (node (node (lf 303109) (lf 3326229) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 109962437656616) (lf 127005338427555) (lf 127005338427555)) (lf 127008023044291) (lf 1585320401457348688)) (node (node (lf 3422724115) (lf 3473749) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 128657222615126) (lf 7449468971) (lf 7449468971)) (lf 14832771277) (lf 130857454854310)) (node (node (lf 720660063086346376) (lf 3441021) (lf 720660063086346376) (lf 720660063086346376)) (lf 450585) (lf 120960776315028) (lf 15906726061)) (node (node (lf 8191210140627843104918) (lf 14228185172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 68725987057755) (lf 2072763))) (node (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 123157382692916) (lf 128104984289447) (lf 128104984289447)) (lf 114912455614661) (lf 141302345441489)) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703017) (lf 136354743648356) (lf 3288703017) (lf 3288703017)) (lf 7449862223) (lf 136904835916005)) (node (node (lf 102815008776339) (lf 1187973) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 118761685827734) (lf 7449927759)) (node (node (lf 1335331) (lf 16912539772) (lf 1335331) (lf 1335331)) (lf 6644359235) (lf 123709890978005) (lf 141304224653533))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 138550679928886) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443753096) (lf 7181459491)) (node (node (lf 7822122132367603810436) (lf 3457383) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 114912858317001) (lf 16712016041)) (node (node (lf 10805813403) (lf 14362386518) (lf 10805813403) (lf 10805813403)) (lf 4094124077) (lf 136903762026697) (lf 16040927409)) (node (node (lf 55528894308389) (lf 14362484822) (lf 55528894308389) (lf 55528894308389)) (lf 97926681079912863791333380) (lf 9298154428528259072156) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 116558433779736) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 117661971955796) (lf 11611234469) (lf 11611234469)) (lf 7315497035) (lf 1892455)) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307680279) (lf 46734814781461) (lf 68726792478821)) (node (node (lf 6375858207) (lf 10201653272) (lf 6375858207) (lf 6375858207)) (lf 1135011022429913260) (lf 50033349713947) (lf 679987))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 123156577386536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486466157489704943750) (lf 1585320401323032608)) (node (node (lf 5570224147) (lf 3408215) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (lf 15906611405) (lf 1908841)) (node (node (lf 972865490711134344) (lf 3359103) (lf 972865490711134344) (lf 972865490711134344)) (lf 8120623129) (lf 1761367) (lf 15906676909)) (node (node (lf 6509830175) (lf 14630838362) (lf 6509830175) (lf 6509830175)) (lf 105015844192414) (lf 51133398294557) (lf 138554170359994))) (node (node (node (lf 7379454313395251101828) (lf 3178801) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 792726454291169416) (lf 136351522422836) (lf 792726454291169416) (lf 792726454291169416)) (lf 119310502125705) (lf 9445746397716005191840)) (node (node (lf 83418980840616371454885892) (lf 3440993) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686313) (lf 138553901154406) (lf 11879686313) (lf 11879686313)) (lf 13893198023) (lf 15638257865)) (node (node (lf 981871590655615122) (lf 11275378728) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115755) (lf 119311441764553) (lf 16040943823)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 13624729795) (lf 121510733455565) (lf 25636487262))) (node (node (node (lf 385031) (lf 3359043) (lf 385031) (lf 385031)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (lf 58829979607107) (lf 59930430971973)) (node (node (lf 47830836387863) (lf 3441003) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834789) (lf 123709085556937) (lf 1925227)) (node (node (lf 10805813397) (lf 15033475168) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 123709622395033) (lf 15906709713)) (node (node (lf 95119098552483) (lf 15033573472) (lf 95119098552483) (lf 95119098552483)) (lf 117111747289283) (lf 6510338139) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 125354526933016) (lf 56628540203047) (lf 56628540203047)) (lf 56630687948871) (lf 1008928926708973774)) (node (node (lf 663569) (lf 3342667) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 126458065109076) (lf 15906250925) (lf 15906250925)) (lf 6241755205) (lf 13208364209916567371814)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 12282282134) (lf 1531270608053633044) (lf 68726792478765)) (node (node (lf 12819112095) (lf 12080701492) (lf 12819112095) (lf 12819112095)) (lf 4228341815) (lf 12765561280206010400794) (lf 141303956185305))) (node (node (node (lf 188423) (lf 3244315) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (lf 57729796874311) (lf 123710025179345)) (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 138553095848026) (lf 11745452199) (lf 11745452199)) (lf 5436465223) (lf 66527500755017)) (node (node (lf 50031738740763) (lf 3473791) (lf 50031738740763) (lf 50031738740763)) (lf 3557105689) (lf 1540282755446259734) (lf 139104127590573)) (node (node (lf 88521357631641) (lf 15301927012) (lf 88521357631641) (lf 88521357631641)) (lf 516129) (lf 68725987057749) (lf 208915598770236))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044931881915957384) (lf 116560447045686) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 128107668906181) (lf 6913040483)) (node (node (lf 99516339626131) (lf 3391845) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 16040714439) (lf 128108608430249)) (node (node (lf 2214830107) (lf 12214902838) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 136904298930391) (lf 131407411994831)) (node (node (lf 11208532131) (lf 12215001142) (lf 11208532131) (lf 11208532131)) (lf 55530236715075) (lf 139103322218709) (lf 210014103650366))) (node (node (node (lf 647215) (lf 3490115) (lf 647215) (lf 647215)) (node (lf 1053944578930204834) (lf 128655343566906) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113813212455107) (lf 13134568226422340206628)) (node (node (lf 84022336846697872777953286) (lf 3342701) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661720085) (lf 8265082710607389065360) (lf 59930565173323)) (node (node (lf 14832345237) (lf 15436128358) (lf 14832345237) (lf 14832345237)) (lf 8389107757) (lf 8265118743802991411352) (lf 17248886993)) (node (node (lf 125905692565667) (lf 15436226662) (lf 125905692565667) (lf 125905692565667)) (lf 125907840344261) (lf 6510338127) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 16912449553) (lf 125906229502117) (lf 125906229502117)) (lf 8412670170696942895236) (lf 6376087583)) (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 119860189937736) (lf 3288703013) (lf 3288703013)) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (lf 12148048020) (lf 6107619411) (lf 61030076604459)) (node (node (lf 2214846487) (lf 16912449541) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 52233044189267) (lf 1153052362330144944))) (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 98967321215016) (lf 127005338443943) (lf 127005338443943)) (lf 127008023060679) (lf 1843297)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 88520954929301) (lf 3375485) (lf 88520954929301) (lf 88520954929301)) (lf 3691421721) (lf 119311307415701) (lf 15906726117)) (node (node (lf 12819095703) (lf 13422362631) (lf 12819095703) (lf 12819095703)) (lf 516127) (lf 1810525) (lf 140754200363224))) (node (node (node (lf 1368199) (lf 3309861) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 116560312827956) (lf 92919941079177) (lf 92919941079177)) (lf 12101532526851584983048) (lf 141302345474265)) (node (node (lf 46730922074131) (lf 3277149) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 138553498501216) (lf 16040583343) (lf 16040583343)) (lf 7449731147) (lf 57731139051561)) (node (node (lf 120407194837147) (lf 1089543) (lf 120407194837147) (lf 120407194837147)) (lf 991257) (lf 122609976533143) (lf 61030076833839)) (node (node (lf 1008894837821505680) (lf 16643981319) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 5033730115) (lf 68725718556701) (lf 16980484317))) (node (node (node (lf 1417373) (lf 3440955) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (lf 8560226109437932765320) (lf 6913024067)) (node (node (lf 117110136316053) (lf 3359079) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 53331750395977) (lf 136904835899561)) (node (node (lf 4093878293) (lf 14227767301) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 123709622493385) (lf 16040960209)) (node (node (lf 55528088969251) (lf 14227767313) (lf 55528088969251) (lf 55528088969251)) (lf 55531042054213) (lf 139103053717661) (lf 141304157634784)))) (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 100065759117336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 43435608825923) (lf 123710025195735)) (node (node (lf 1695903) (lf 3424585) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 128656283091016) (lf 7315365933) (lf 7315365933)) (lf 5436448843) (lf 127558718357668)) (node (node (lf 118208171532435) (lf 3473779) (lf 118208171532435) (lf 118208171532435)) (lf 4228309031) (lf 6107586579) (lf 13355938164155175485482)) (node (node (lf 4228112411) (lf 1105937) (lf 4228112411) (lf 4228112411)) (lf 139100905971885) (lf 51133398278171) (lf 1153051262549885104))) (node (node (node (lf 565253) (lf 3162391) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 116559507521576) (lf 127005875298467) (lf 127005875298467)) (lf 127008023109831) (lf 1585320401457348640)) (node (node (lf 5570207763) (lf 3490133) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 136353804124246) (lf 4228243495) (lf 4228243495)) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 3473789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 991287) (lf 118761551593620) (lf 130307900350637)) (node (node (lf 1318945) (lf 14362001415) (lf 1318945) (lf 1318945)) (lf 105015911309487) (lf 53332555816989) (lf 1925339))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 125356405981236) (lf 128104447402121) (lf 128104447402121)) (lf 119310502125765) (lf 141302345441441)) (node (node (lf 46732801187861) (lf 3342687) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 138553766936676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027448519) (lf 128108608659657)) (node (node (lf 120407194820755) (lf 10200743941) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 999917878962077846) (lf 7449927727)) (node (node (lf 2617548835) (lf 10200743953) (lf 2617548835) (lf 2617548835)) (lf 97322144410151951708749891) (lf 123709890977997) (lf 141304224522429))) (node (node (node (lf 253969) (lf 3375425) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 109963645616186) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1663051) (lf 1876069)) (node (node (lf 7822230220957683957892) (lf 3506535) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094074931) (lf 123709085573321) (lf 15638012073)) (node (node (lf 10537361557) (lf 14630469637) (lf 10537361557) (lf 10537361557)) (lf 4094124061) (lf 119311307448473) (lf 17248936113)) (node (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 112713432342723) (lf 9298167940976408625308) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 117657945423896) (lf 56628540153895) (lf 56628540153895)) (lf 56630151028807) (lf 123710025162911)) (node (node (lf 139273) (lf 3195211) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 5436448837) (lf 61029942616135)) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 51132995510293) (lf 59930565189709)) (node (node (lf 86441664369572614550798358) (lf 11274616839) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1135011022429913244) (lf 12765570287955625001034) (lf 203416228479026))) (node (node (node (lf 1613957) (lf 3424537) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 125355600674856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1646665) (lf 123710025212121)) (node (node (lf 3422773267) (lf 3424599) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 8707854109071898132676) (lf 66527500755045)) (node (node (lf 972865490711117960) (lf 3383707) (lf 972865490711117960) (lf 972865490711117960)) (lf 434217) (lf 1540282755446358086) (lf 16980484301)) (node (node (lf 53328528777241) (lf 15033171975) (lf 53328528777241) (lf 53328528777241)) (lf 105015844126878) (lf 68725718605901) (lf 2072701))) (node (node (node (lf 237585) (lf 3309873) (lf 237585) (lf 237585)) (node (lf 1044931881915957412) (lf 138550545711156) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 128106595147913) (lf 9445746397716005126304)) (node (node (lf 86321931657363) (lf 3490145) (lf 86321931657363) (lf 86321931657363)) (node (lf 797232803100295312) (lf 136355146301546) (lf 797232803100295312) (lf 797232803100295312)) (lf 14966972619) (lf 15638257833)) (node (node (lf 981886983952629915) (lf 12080021509) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576115739) (lf 136903762043093) (lf 16040943791)) (node (node (lf 3422871587) (lf 12080021521) (lf 3422871587) (lf 3422871587)) (lf 111063963566275) (lf 139103053766869) (lf 25636487230))) (node (node (node (lf 647175) (lf 3391811) (lf 647175) (lf 647175)) (node (lf 837765199746654370) (lf 123157785346106) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175256455500821782594) (lf 59930430971941)) (node (node (lf 47832447000599) (lf 3457387) (lf 47832447000599) (lf 47832447000599)) (lf 33538661834773) (lf 14027432137) (lf 61030211084387)) (node (node (lf 12684894365) (lf 15301640197) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 136904298930329) (lf 15906709681)) (node (node (lf 99517145063587) (lf 15301640209) (lf 99517145063587) (lf 99517145063587)) (lf 125907840311491) (lf 53332690034719) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 126454038577176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 98531217785703672605851654) (lf 1008928926708973726)) (node (node (lf 1187977) (lf 3178833) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (lf 7315497029) (lf 13208337187768711561254)) (node (node (lf 18143619768341) (lf 3473785) (lf 18143619768341) (lf 18143619768341)) (lf 104465886920854) (lf 12544200348022960848916) (lf 68726792429645)) (node (node (lf 14966595743) (lf 12214255623) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 12765570287405265141786) (lf 140754200363224))) (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 138549740404776) (lf 2751782949) (lf 2751782949)) (lf 57729796874309) (lf 141302345490649)) (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 125359358771296) (lf 12819226795) (lf 12819226795)) (lf 6376005711) (lf 66527500754985)) (node (node (lf 50031738707987) (lf 3506559) (lf 50031738707987) (lf 50031738707987)) (lf 8120606761) (lf 12617996332616565440534) (lf 9298226494919463764140)) (node (node (lf 123705863954589) (lf 15435874311) (lf 123705863954589) (lf 123705863954589)) (lf 499745) (lf 53332555767837) (lf 208915598639164))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 1044931881915941000) (lf 117659958689846) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 119310502109321) (lf 7181475939)) (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 16040845519) (lf 16712016101)) (node (node (lf 1946378261) (lf 12482723845) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 123709622509721) (lf 131407411994799)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 46734412128323) (lf 123709890928797) (lf 210014103650366))) (node (node (node (lf 9961593105864873607174) (lf 3178821) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 136351925076026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120410282221763) (lf 13134550210374361710628)) (node (node (lf 84023517546404981246148614) (lf 3162479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 11363464594523139899412) (lf 5839167571) (lf 59930565173291)) (node (node (lf 14832607389) (lf 15704342533) (lf 14832607389) (lf 14832607389)) (lf 8389107741) (lf 9150562459341049888920) (lf 17248886961)) (node (node (lf 125906229436579) (lf 15704342545) (lf 125906229436579) (lf 125906229436579)) (lf 125908377215173) (lf 6510338079) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3211529) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 16912621692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670172895966150788) (lf 6376054863)) (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 123158724870216) (lf 7315267629) (lf 7315267629)) (lf 1053962173398221003) (lf 130307497435301)) (node (node (lf 118208171548823) (lf 3359091) (lf 118208171548823) (lf 118208171548823)) (lf 103366241058964) (lf 5839151171) (lf 13355938164705535475786)) (node (node (lf 4228128799) (lf 16912523388) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 52233044189259) (lf 1071986469257216176))) (node (node (node (lf 73733) (lf 3227925) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (lf 118211393151171) (lf 53332690051153)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 125358687682646) (lf 3154468903) (lf 3154468903)) (lf 15906480331) (lf 131407143297191)) (node (node (lf 119307280507029) (lf 3391869) (lf 119307280507029) (lf 119307280507029)) (lf 8120623157) (lf 121510330671253) (lf 16980484331)) (node (node (lf 14966579351) (lf 13422878792) (lf 14966579351) (lf 14966579351)) (lf 4228341815) (lf 53332555817045) (lf 2072811))) (node (node (node (lf 1630343) (lf 3227943) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 117659824472116) (lf 128104447402149) (lf 128104447402149)) (lf 12101532530700077023240) (lf 141302345474257)) (node (node (lf 46732801122323) (lf 3342685) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989319) (lf 66527500509225)) (node (node (lf 102814874558611) (lf 1187845) (lf 102814874558611) (lf 102814874558611)) (lf 8120508441) (lf 122060287959238) (lf 7449960527)) (node (node (lf 1008894837821472912) (lf 16644104312) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 6644342851) (lf 105180088500219139439820828) (lf 16980484285))) (node (node (node (lf 1679517) (lf 3506491) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (lf 8560262138234951729288) (lf 6913024035)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 12396576851988690042896) (lf 128108474212521)) (node (node (lf 6241361941) (lf 14228168788) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 136904298930389) (lf 16040960177)) (node (node (lf 55528894275619) (lf 14228267092) (lf 55528894275619) (lf 55528894275619)) (lf 55531042086981) (lf 8265136760400524181660) (lf 3162371)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 47833655337027) (lf 123710025195727)) (node (node (lf 1695919) (lf 3457353) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 136352864600136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5167996997) (lf 129757741613220)) (node (node (lf 118209782145171) (lf 3506547) (lf 118209782145171) (lf 118209782145171)) (lf 4228309015) (lf 1744981) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 1187975) (lf 6375596059) (lf 6375596059)) (lf 139100905971869) (lf 51133398212635) (lf 811091))) (node (node (node (lf 1122437) (lf 3211543) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 117659019165736) (lf 127005875364007) (lf 127005875364007)) (lf 7896134315035445444742) (lf 12986944728738600452128)) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 138552827412566) (lf 7449468967) (lf 7449468967)) (lf 14832738501) (lf 127558852591782)) (node (node (lf 972865490711134356) (lf 3506557) (lf 972865490711134356) (lf 972865490711134356)) (lf 3691323417) (lf 120960574849172) (lf 16980484325)) (node (node (lf 2214846489) (lf 14362402902) (lf 2214846489) (lf 2214846489)) (lf 105015911309471) (lf 51133398294605) (lf 1925307))) (node (node (node (lf 6198790635083801870468) (lf 3457325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 126455917625396) (lf 128104984289445) (lf 128104984289445)) (lf 128106595147973) (lf 9445746397716005191888)) (node (node (lf 83417800140907063963435012) (lf 3375457) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 128658296356966) (lf 11879702701) (lf 11879702701)) (lf 14966989007) (lf 128108608659625)) (node (node (lf 120409073868947) (lf 10201636888) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399003) (lf 122060220711062) (lf 13503516619794991923246)) (node (node (lf 2885984291) (lf 10201735192) (lf 2885984291) (lf 2885984291)) (lf 13356277955) (lf 139103322218715) (lf 1153060608667254972))) (node (node (node (lf 385041) (lf 3522881) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 58829979623499) (lf 59930162520133)) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (lf 3557187621) (lf 14027448521) (lf 136904835670185)) (node (node (lf 12684861595) (lf 14630821978) (lf 12684861595) (lf 12684861595)) (lf 8389107771) (lf 136903762026649) (lf 16040730801)) (node (node (lf 88253503491431971867082756) (lf 14630920282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117111478853827) (lf 1826911) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 119856968712216) (lf 56628003266595) (lf 56628003266595)) (lf 56630687899719) (lf 122610245099727)) (node (node (lf 270353) (lf 3244363) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 123159530176596) (lf 11879686309) (lf 11879686309)) (lf 6241787981) (lf 61029808365639)) (node (node (lf 7896026205551489900678) (lf 3408249) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12752183462) (lf 1531274456545771588) (lf 59930565189677)) (node (node (lf 10805829787) (lf 11275395112) (lf 10805829787) (lf 10805829787)) (lf 1135011022429847708) (lf 12765570287955625000986) (lf 2039929))) (node (node (node (lf 1105927) (lf 3162395) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447494) (lf 126455112319016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 44535120453701) (lf 123710025212113)) (node (node (lf 5570256915) (lf 3473751) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 1695823) (lf 57731273498697)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (lf 434201) (lf 1540282755446358038) (lf 16980484269)) (node (node (lf 6509830173) (lf 15033491552) (lf 6509830173) (lf 6509830173)) (lf 516157) (lf 68725718605853) (lf 68726792364093))) (node (node (node (lf 368657) (lf 3277107) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119311039013061) (lf 9445746397715736690848)) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 138554169589866) (lf 3691421747) (lf 3691421747)) (lf 16040714443) (lf 136904835915977)) (node (node (lf 981886983818403986) (lf 12080685108) (lf 981886983818403986) (lf 981886983818403986)) (lf 32439015923739) (lf 119311441764505) (lf 16040911055)) (node (node (lf 3422904355) (lf 12080783412) (lf 3422904355) (lf 3422904355)) (lf 1613893) (lf 121510733455517) (lf 25636356158))) (node (node (node (lf 385055) (lf 3424579) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 125356808634426) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175328513094859710530) (lf 59930162274341)) (node (node (lf 47832446984211) (lf 3539307) (lf 47832446984211) (lf 47832446984211)) (lf 29140480991253) (lf 15101206733) (lf 61030211084363)) (node (node (lf 14832378013) (lf 15301910628) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 136903761928345) (lf 17248919761)) (node (node (lf 125905424130211) (lf 15302008932) (lf 125905424130211) (lf 125905424130211)) (lf 125908377182403) (lf 6510338135) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 128653061865496) (lf 100616656707747) (lf 100616656707747)) (lf 127007083520195) (lf 1008928926708908190)) (node (node (lf 1319057) (lf 3211601) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 136353669906516) (lf 15906218149) (lf 15906218149)) (lf 7315628109) (lf 13208364209916567142438)) (node (node (lf 1677910037) (lf 3506553) (lf 1677910037) (lf 1677910037)) (lf 104465886920854) (lf 1531274456545656852) (lf 68726792429613)) (node (node (lf 10671579287) (lf 12214919222) (lf 10671579287) (lf 10671579287)) (lf 516155) (lf 14967087323) (lf 17181909224))) (node (node (node (lf 581639) (lf 3522847) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 100067638165556) (lf 22542605918217) (lf 22542605918217)) (lf 12101532530700077023300) (lf 123710025179297)) (node (node (lf 84672462880915) (lf 3440987) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452267) (lf 126458870415456) (lf 16040452267) (lf 16040452267)) (lf 7449747535) (lf 57731273269289)) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120606745) (lf 122610110881991) (lf 1957999)) (node (node (lf 123705863954585) (lf 15436144742) (lf 123705863954585) (lf 123705863954585)) (lf 1441185969645944864) (lf 68725987057741) (lf 1711436585126035516))) (node (node (node (lf 1417361) (lf 3178809) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (lf 128106595131529) (lf 6778806339)) (node (node (lf 117110136283283) (lf 3457381) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 8781650092566125297862) (lf 15638241481)) (node (node (lf 4093878299) (lf 12483338298) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 136903762043081) (lf 1076488969238724782)) (node (node (lf 11476983971) (lf 12483436602) (lf 11476983971) (lf 11476983971)) (lf 55531042021443) (lf 139103322218701) (lf 17249050873))) (node (node (node (lf 1302673) (lf 3195205) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 138550948364346) (lf 1417261) (lf 1417261)) (lf 129206375243971) (lf 13134568224772871192612)) (node (node (lf 87421443301523) (lf 3211631) (lf 87421443301523) (lf 87421443301523)) (lf 103915996881045) (lf 6107603027) (lf 59930564976683)) (node (node (lf 8117414157133615939732) (lf 15704563818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 9150593986187843141784) (lf 15638077617)) (node (node (lf 99517413531813) (lf 15704662122) (lf 99517413531813) (lf 99517413531813)) (lf 125908377247941) (lf 6376087639) (lf 3514795))))) (node (node (node (node (node (lf 548871) (lf 3227913) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670172896167501956) (lf 6376054815)) (node (node (lf 1695879) (lf 3375433) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 125357748158536) (lf 4094009381) (lf 4094009381)) (lf 1053962173263995074) (lf 129757943210180)) (node (node (lf 118209782161559) (lf 3391859) (lf 118209782161559) (lf 118209782161559)) (lf 103366241058964) (lf 5839151123) (lf 13355938164705535475754)) (node (node (lf 6375612447) (lf 139271) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 52233044189211) (lf 1153052362329948336))) (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 102265856147496) (lf 100617059360931) (lf 100617059360931)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 126458199326806) (lf 4228243499) (lf 4228243499)) (lf 14027432133) (lf 130857454854342)) (node (node (lf 119307817394327) (lf 3416479) (lf 119307817394327) (lf 119307817394327)) (lf 450601) (lf 120960776315076) (lf 15906726093)) (node (node (lf 14966841503) (lf 14227767303) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 53332555817037) (lf 2072795))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 119858847760436) (lf 97318121824393) (lf 97318121824393)) (lf 12101532530700077006856) (lf 141302345474209)) (node (node (lf 46731190542357) (lf 3277151) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (lf 7449731143) (lf 15638257893)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 11511308763640348606488) (lf 122060287959190) (lf 7449960495)) (node (node (lf 1008894837687255184) (lf 16912449543) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 5033746499) (lf 105181121531399715726917660) (lf 16980353213))) (node (node (node (lf 1679533) (lf 3522875) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 136351656640566) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443769480) (lf 7181459523)) (node (node (lf 6641530511650192507012) (lf 3424615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 92484965266054652776169490) (lf 12396644407632502292496) (lf 16712016073)) (node (node (lf 6241624093) (lf 14362001413) (lf 6241624093) (lf 6241624093)) (lf 4094124085) (lf 123709622493337) (lf 17248936169)) (node (node (lf 55528357437477) (lf 14362001425) (lf 55528357437477) (lf 55528357437477)) (lf 97926090784102505085681668) (lf 9298167940976811278492) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 109961363914776) (lf 56627600613411) (lf 56627600613411)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 927837191354318982) (lf 3490121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 6241755211) (lf 1062977070777794724)) (node (node (lf 118209782210711) (lf 3539315) (lf 118209782210711) (lf 118209782210711)) (lf 3691307031) (lf 51132995624981) (lf 1941613)) (node (node (lf 4228112407) (lf 10200743943) (lf 4228112407) (lf 4228112407)) (lf 851282596235411612) (lf 52232909905995) (lf 811059))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 119858042454056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8486430125394151096454) (lf 1585320401457250336)) (node (node (lf 3422740499) (lf 3359063) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 123159932829786) (lf 7449600047) (lf 7449600047)) (lf 15906480325) (lf 130857387475110)) (node (node (lf 972861642219094152) (lf 3539325) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120623145) (lf 990910679573102740) (lf 15906676941)) (node (node (lf 53328528793625) (lf 14630469639) (lf 53328528793625) (lf 53328528793625)) (lf 105015844192430) (lf 68725718605909) (lf 1794235))) (node (node (node (lf 7379382255801213173892) (lf 3522861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 128654940913716) (lf 128104447385737) (lf 128104447385737)) (lf 114912455614601) (lf 8302034753247350751392)) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702697) (lf 136354877866086) (lf 11879702697) (lf 11879702697)) (lf 16040730831) (lf 16712016103)) (node (node (lf 837756402579759250) (lf 11274616837) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064422427) (lf 123709622509781) (lf 16040943847)) (node (node (lf 3422855203) (lf 11274616849) (lf 3422855203) (lf 3422855203)) (lf 13624713411) (lf 123709890977949) (lf 7449862207))) (node (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 117660227125306) (lf 102816082649251) (lf 102816082649251)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 47830433718291) (lf 3391851) (lf 47830433718291) (lf 47830433718291)) (lf 3557187605) (lf 15101206735) (lf 9150634525732254580904)) (node (node (lf 14832345243) (lf 15033171973) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 136904298930377) (lf 17248919785)) (node (node (lf 88255274378863047984037892) (lf 15033171985) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907571876035) (lf 53332690034775) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 123155503644696) (lf 56628540137507) (lf 56628540137507)) (lf 56630687883331) (lf 122610245099679)) (node (node (lf 401425) (lf 3260747) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 7315529805) (lf 13208364209916567371846)) (node (node (lf 7896026205551422750854) (lf 3424633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12752183446) (lf 1531274456545771540) (lf 68726792478797)) (node (node (lf 10805829783) (lf 12080021511) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 12765570287955624935450) (lf 25233924200))) (node (node (node (lf 73735) (lf 3195163) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 128654135607336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729259987013) (lf 141302345490653)) (node (node (lf 10134659219) (lf 3490135) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 5436465227) (lf 57731273498665)) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (lf 991285) (lf 1540278906820018198) (lf 139104127590605)) (node (node (lf 6509830169) (lf 15301640199) (lf 6509830169) (lf 6509830169)) (lf 4228358177) (lf 53332555767885) (lf 208915598770268))) (node (node (node (lf 630801) (lf 3375413) (lf 630801) (lf 630801)) (node (lf 1044928033423917192) (lf 109963377180726) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 128107132035269) (lf 9445746396616225063072)) (node (node (lf 117108257235091) (lf 3375461) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 1286173) (lf 12214255621) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 123709622509769) (lf 16040911023)) (node (node (lf 6644129827) (lf 12214255633) (lf 6644129827) (lf 6644129827)) (lf 46734143692867) (lf 123709890928845) (lf 210014103650366))) (node (node (node (lf 647199) (lf 3457347) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 126456320278586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12175328519692063703115) (lf 13134568226422340206660)) (node (node (lf 47832447049751) (lf 3309933) (lf 47832447049751) (lf 47832447049751)) (lf 3557072917) (lf 15101206729) (lf 61030211084331)) (node (node (lf 12684861589) (lf 15435874309) (lf 12684861589) (lf 12684861589)) (lf 8389107765) (lf 9150593986187843240136) (lf 15906513073)) (node (node (lf 99517413499043) (lf 15435874321) (lf 99517413499043) (lf 99517413499043)) (lf 117111747322053) (lf 53332690001951) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 136349643374616) (lf 127004935774371) (lf 127004935774371)) (lf 118211393167559) (lf 1008928926440472734)) (node (node (lf 1450129) (lf 3260753) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 138552693194836) (lf 15906349229) (lf 15906349229)) (lf 14027432139) (lf 13208364209366475784230)) (node (node (lf 2214797335) (lf 3187075) (lf 2214797335) (lf 2214797335)) (lf 450613) (lf 121510599237829) (lf 13429720636300764741676)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 516151) (lf 14967070875) (lf 17181909208))) (node (node (node (lf 1122439) (lf 3178789) (lf 1122439) (lf 1122439)) (node (lf 7046766631) (lf 102266661453876) (lf 7046766631) (lf 7046766631)) (lf 12101424440460528091144) (lf 141302345490641)) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 128657893703776) (lf 12819226791) (lf 12819226791)) (lf 5302214727) (lf 66527500738633)) (node (node (lf 10404368998033204142098) (lf 57349) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 335897) (lf 122610110881943) (lf 7449960551)) (node (node (lf 123705863938201) (lf 15704342535) (lf 123705863938201) (lf 123705863938201)) (lf 1597507) (lf 68725987057693) (lf 1711436585126035516))) (node (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 32438747504683) (lf 123157516910646) (lf 32438747504683) (lf 32438747504683)) (lf 8560262142083443769540) (lf 6778806307)) (node (node (lf 99516339658901) (lf 3506533) (lf 99516339658901) (lf 99516339658901)) (lf 3691405347) (lf 1712209) (lf 15638241449)) (node (node (lf 6241361947) (lf 13422362629) (lf 6241361947) (lf 6241361947)) (lf 11584834533905444192282) (lf 119311441666201) (lf 16040960233)) (node (node (lf 93469629776035) (lf 13422362641) (lf 93469629776035) (lf 93469629776035)) (lf 46734412161093) (lf 139103322218653) (lf 17249050849))) (node (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 116561655005256) (lf 3020251173) (lf 3020251173)) (lf 129206509461699) (lf 13134568226422339960868)) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (lf 12617949348) (lf 5704933443) (lf 61030076801099)) (node (node (lf 1302559) (lf 16643981317) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 9150593986187708924056) (lf 17248690353)) (node (node (lf 125905692598437) (lf 16643981329) (lf 125905692598437) (lf 125905692598437)) (lf 7822338331541218279556) (lf 52232909938719) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c3aa810f011d30de00f84290d4e1ab43ab822e986b30cc5428559150130ce2ae856f154530c62568404985f1d5c3c44c2d813a02844f489f10ab21952615c05d00be028439d878a985330a454486c3146930a635a86b71451309e3d385f1156d163e3de8923100223b448287050b1e1e4a612c4210d4d308e2aa85489843108c2a44c1f8da61e2a60ec0f70f2d306e27b846698331e2c15b8780982f24543cb4c15843a0c62609c2250631304649b8c0f97421e5a446c9031119303648d879698171d543534c09872e1f52603c70f0d0d30162f7862a97e325ec388897297372d8448a48ab873e1f4a3fec8ab0cfa1ff446f400192fe0004435894b0f3a2e6c3cf4bef9722259a5d9c20d06312e6e2b6856112c62fc44b3400192fe00045d9833317352f0e60187b6976721ac4a58bef12ce1e842b6857312c625bc5e183771765300e5aa892297df21ac4a5830f8ac21e82000c97f00022fbc3cc80ed061e255c18b86e918090c3e358830f064e253c37186d7173e25cc4bb895f0cb210545a580fb97da1a6a000c97f17de21ac0768001127e300c4ab80fb062e20ac3f3885d068e08e4602c79910d6252c07689451282008c3f086e700a204c409781710332070a601c32717352fbe435894b0f4215845f7896698031b9c3d04bff8bea2ff61cf87d497f717d45df8bf9966e14ca5fbc91911652fd6583853297e724cc4574bf1972222a43fd88dd17d52fbe435894b01da2fbc3d0856d0ae6258c4b78b9117622efa5f7c397073e0c5c4ab4bed964a235a5f5c6b10d9e1b6c5e3cbc712ed2fa60d5813090d721ac1a1897e978f2d2c4b94bb784021b7c3444baf882a1a5a5cbc6f706b52e2610086df0e461a225a1c4bb175d232e01580271711207e46587f580f61fd440f486b976e03cc4ab80ed023e21ac5e34b3d86e20d62435cbe9167a0c5c18c8119067e253c1128977172e2f0c1cb8799128a25040118b4312b60db45d989630ad2013c4af841510d620044988bbe90d700ac012886b110e0ef422182c70d6a096c100897296870e5c2fa8bbf12622004466862b0b522d0a5f4c33512a52f9e5e987d0967b1e8418c8b3d067e253a59ec6b1005600945cf86d712be2cf44bb4be591c624cc4434bdf872e2efa5dbc96701da047c5db832917be255c5f0c397062d2f7e5ef855912de154c4b1879906520cd419f895712a6253c5f08318976b2ed428e4be3914a249c4674be18056009c3ee89830b72147445188a5114e20043fb87f91262233c49487d30c621eec3db873d09be0d94387878504820bfa5efc94512820ca419f8957129e0c5c18c82210a92151c26b81a7011d2f761e6842e97b71d243e84bd98e5e01a25ebc7230f092f563ea8bd396aa235a5e8c1a7057e0eca5e7cb6716452d2e015802916952f361fd868695f31ccc57c4bc78056009419f894f063208943ce89770d621bb44af8b3d978e105459e88ea976716e45d98b9097972b944534bc98cb21a5a5e3c6b1041a089437686e312ee257c4b98415178b196434d4bc38fba260a5e0c2250d512efe2fa87d4977b108c3534bbb96aa23325dcc2bf011d2ede19f8bab129d2ed645386310ff223425d9c8ab0f761ff44964bb1960a24c25d7c4bd0fa121664938858975b182c2a34bab8dd21e725d4c92711b12e9e373879a974b1cfc34f4ba387ee149a5d0c7f9122d20d648f8834973f1bb43d04b9d8faa13243e9481780f604fc40b8837924220da5cdc6e9129d2e6623c83d2972f1f844b74b918056009c5c84b958db61e6a5c9c3fd00d12e4627d8518971f0db43dd4b8d87e2149a5c5c73900d12e262dc851c970f10a42a64b858f762e0e48a8b81924e24925bfc7f7124a1eea5bec5530f412dee2a9879e965f00ac0138b2e96f31f843cf4b778d9e1e6a5bac55d0f352dce37487a096e317c43ea4b6f8c2e15325b6c20105fd2dae3fe88aa96d319ec5b3c51916cb237448188a896c722245b0c92711492d7e2ac8b2896bb1cb43444b5b8cc22d6639f869696af244c5aac93312612d4e34b8b51964a244a5a7c5a90f752d3620986969697196433d4b49911a240c48d4b47872e0c72422c91110892d1636d879c90bf200442f4b438f5e25aa5a0c533098e1f42596c42316592cfe1fd8468967b110c447c7fd111d2cee3ee879a967315a43cd4b379166246449b48839222220a59ac6610f252cce40089310fa92cc6489880112621f4a597c4fd0a312cb62a8854896571b3c594c7e10f352c9e21186d50d592c9649988e296470f8c33d4b218cb219e258fc4fd0f252c762a9854696371a2c34484af0e6201a258cc68b0d1212bc1ff421789b2085a58bc21f0dae1ab258ac65b0e221c12589c923162324cc47642178586023a07bc8d9124e245207ac0f701ea085a10cc90311d1085e10b821915d72bac0064b0f817e145a586c7fb11b92c2e1f185149613285c2ba8a84960f22bc582c80111452bee00681eb15f52c0e2af85489017205c3f5c0590fd6202a580c7e500192bfe0658afd801a2bee02c87e5123e202257acaf510292be639a806895ef224457ac91f11352bce1d287d295e30ddc3dc4aef88461512576c3e315092bae03d87e91242205a574c81700f52b9e3db8ae58ff224a2571c1070a912b8611286ac95bf038c2954add81c60c0a56dc34114492b6619583371479) (q (ReplayFast.packedGroup 6 0x30ac3c386cf0e7a2ebc4fc48ed93fa196c3af86b10d821acc4e889f910db027c04d833118c91d7e60e867886a3024404f80a1128a26244fe87e5017e3254648865b023221b465689f10f4e27b42f88cc70f52277466689e50a461f34040805f090a334446b88d910021fdc45788ed120a24c448a835113d2154c667879714010d464fe898d1292140c2998793191a102416b89d907a6275406e802119aa1d7c66b89f90e7e0d443834cd784561aba66ac0a1013e020403f87890eba334e11586ac99a3024404f80a1128a26244fe87e513e217c43d489dd199a279432d808100fe19e4358878919a21d721a8c3510fb5334666786b1023233443ce8a0099a31ac4050809f01361e54360857d13a2118c3528258999f154c2a88a010d7e2782666c65b09fa169428b88a3115220043fd88b911da237462486790e0e1ac439e8788998f017c02d8cc699972d9428e4cad995a028404e808100fa160466585210a9e18843294ccb8b0202fc6458a010cd6028404e809b010201f402f805b1292279407484fd003a2d9c20289e10aae27a431085fd0ca6168c28b88a3115220043fd88af11ba14cc33c84090d62118a645c559191627a2663c5210bc932564fe8711140a3254648c7dd192133161ce8b70992b21b438789fd0e22281408c80a1013e020403f805f00b6252462b87870f9a1d743d385210da21b3c35085e501d215ec31980b70a9921b64368c91868628025b3cc5f07c62d9a436c0bf0fca27f432d886d13d215642a98c8913e22794648867d11ba1fec45485190a3a13f42dc89ed0f4e2812648cc9513f921b61b28cc510da1c3c648486d817e1f944fe865b198e322c4f847ff8ffe21b2663c365198a1f743f289fd0cb6331c498880111ae19e4664c6b10f39331e3f289fd0cb6331c358867911ae200447186e713c22d665ac86cf13f12d66358841516b1331e050809f198333043c44cc5817e1f944fe865b0cd6028404f805f00ba281439d8711191627c46558923125220043fc893111b619e43588cc38f0a330639e8cbd8bea1f42645c56f0aca27844f284fb07c631ce5b3867c8fcb27f40f087e5140231cc4e881e913aa322c18182ff017e0d941c28cbd140a27a43888cbb0ada15cc2ba89e513e2278427d83e30b7214645e587bc9917196c0f08c7313a207a44ea805d00b6277465c80bf197a27a465f89cd0ada15d409289e513c213ec1f18519114620044828c8d13b20bfc18b8c8b072932fe19f89d0997b158465dc33f139932e60f08302960b13f458f8519160a2412572cae511b5328e04f809b04b51f963f287f7122a078465189f9196f1acc3cb4ca386560d0465189d8996b027c04d86b10d82096c4e84ca393a2027c04d822504a132761f0867699330f64206844298df141458047e583c231bc4e881e913aa1f9456e8c9d1399324e3d386208fcb324c5008ca318de274436081e913aa078c0f3890711b222940f089fd13ca326c3f289f119320f8c4f0857119670d144e647e593ca13ec0f087e5192e145a3f2c65b09f626244a280910b7216ec502805910121f9c3f28c9905fe0f741c2800d13ba0b943c94ca3994627a2658c5b90f6d32be3ef87cc995b1e9c4f64cab8e221ee2654c7110f720d9417f4ca78abe15544f08c5f13c9328e63789d11926280436081e913aa078c0f388d9114a07844fe8989128a024465189cd0abe15542ad89e113ca27c41f18c9b060602fc28e85190b76329627f850115f9328e63789d1193b324c1a28a009937196c38983e50ced324e63789d103d2275446c88a503c227f432d8c93193a27a42ae89e10d86326a64ecc9913ca15a44f086c3193932863678c9f8fba1e7264ec9fd0cb6326e33b8c958e1e1c4464a4c9989f6146464bc0bf0605315e050809f18ad324e33a8c6f13a207a44ea892503c219ac02f805d19261cec3e282fe992b32445024c9385fe0d9464887b914093246050809f010201fc3ee878b191f1e1c367875c991b0b743c94c8b80fe01f41c283b2991315742a989e107c62792643c7f9126e1f4a637cc6f13f2078404f809b0da6096a3f4c9210fd132160da880b901601ea640c0f30a6d31f639d878498df07844fe8c7d190231ba641c70b0e0e124423948ab8e7e22aa640c65b013e026c128825b041a1e645008797122620044718c718e7e1a62637c6910142027c040807f18fa31c43878c6e98ff2004489879698fb078404f809b18f31ac412d4c7191b207844fe865b0cee31c44f083e313ca31cc5008c7918f70cdc4ea4c798606038c63bc343139931d619589d898e7027c04d86e904b531c604f809b0dd6096a637c75d0f0d31b6112831c98d7202402c4c698142027c358878a98cf1d743c24ae795ce245a632c259044a2762631c4fb18c3032428b4c5f8d7e0f8c33b4c5d96ce19da62dc3d508c52c063f38b0098b310542994c578e1e1e2a62ac3770f75314e1f1867718a32b9c46d4c4f87c619dc626cb650a29312e03d874d103a23244804c4984c6099c2ca8593026e04ec238846d15f92c0e0838b029123247c4484393879e128420243918726018c1c84c4783b20c0a622c6590cb62b3c3a78ad298871eec491880112622bca620c22504b130fe25584a70d0d30f63ab82290d51302e2158c0a987712c403485df0e7530e625683fe986f10a461b86a70a9a) (ReplayFast.packedGroup 6 0x188c3218c6513d230b42ad8d2e9a9b0804366868a9a970f5428a4d49873a1f4a66dc72d0142027c3c34c6591d227b402d805f0b46140c66d8a010aca15cc2b789e50bd227344f08c6513ea0f8c28a88a3126622bc49885fd198627e46798c578e7a315a632ccdb1402017c02d88e90aca17a42b989e513da190c2fe8c64992b0ca44ec4c65939a168c3ce8c950f8e3192476c8ed0d4d336e4f685fd19b5351e32d86789a8b15c44f04819903201ea573cae70f2d350e20a853696a72d4c3cb4d4197061e5a69fc6c70d0d336e47489ed0b4634fc2ec89e5068627342b889e10a06350448c893719b5350645388b3122e145429984370f2d34fe474805b00be17a4698c56718ed331e076812891d327b404e809b00b6017c4f885e50bce331c698812911d134ee21c862891d327c4050809f1a7628042b4855313c227a428185ef0fba23a436787c30f1523a63ee80a1013e27e420a8533116a22dc48188d511d224ec47687c90f0e1b6c39289f513fa19645ac4d3d8a0617bc46e4d3b939a27c42d185f119ce234c46a893b0be234dc48c89170fa21cf466c87c89a731b7c4e84d378b4623446734d3181da34c42f885a30aaa27a42818535115e22dc49988d5119a24ec69ac62b07722efa698c5f101da168c4e68d3113d2140c29a88af126623346734d338e7a1e1a698c5531a5f31dc5004d2d977618aa695c34510da2742694c6b913f1349e67389cc9a4b23544694d2380fa263407180dd0221118623089e08d430fd434386a107a5348604e809b0ada345268fc0ed0a7134760db88dd1a0f341c3154c8b86560d0c65689d9139a03fc0718c8a8fef1fdc4928c549a131ae43cb4d0797e62332400c8e31002248c3db4cd98d621e5a65accb519b2341c6848b7b1401342668489d91a2e3362687c0a1013e343a68dc3771a21341e040807d0c6e341a68cc0a101361ac4360846907f627d268bc09d01360c9419889d5139a155468ac0e30265342666c8d091a2733ec5004d1198061eea687c78b0f121c3c39e8d0d8f6e342e60187d0991f028404d86b10d7e323a684ccd90aa633fc4e687a10dd232fa683c59d0c3934163158d038f7634065c088ce99ff027404d8ccc99fb198434b4cfb813a026c195834313b2273408385550261308e0838c2299f30edc3154cf783d22c8266cc05f00b633642ce85e499eb15843cf47c98142027c3c487c90f0933ce050809f0fba1b3c3c44cf18a7e0c72677c70f0ced33b628a8b25114533ae050809b08461b542ae846699d315743d04ce7836e18aa672c2130d313366319863719b21e7c5004ce3926e338648c88e699bf24ec5b5851499bb1c943ae4cdb8faa0e743d489dc99b332d43198cd5865627641a18cad020e2732668c80112622ff2667c0bf0a3533360838130999722c449389068ff31ac43fc4cc389f61054583c3e30a662c1c28a4cc18142026c040898d00be2524218840508c532d6040807d0b3a1882656c09d01360d0c09889cc994f0d943dd4c9589f61b8436489e113f210545facbf51921323e23489e09917027404d807d131a04cc0894c8997e6244a632c0bf01920c044ea48dd81e614d23fdc46713c10d4640088af0a690c463fc87e513fa196c1a889f10ade15944f089e509f60f8c59188d711ba20043fd88af120a24c445487930a2a168c1884c578a6a1f6c07680f318570e5c61543118142027c04e87e10f12194c39e85ed0fb614d41cb831101da30ae18b89d886a327f43fc87e50cb619ac050809f0bea0d4433c88d7100224c466080a1013e017c02e87dd0fa21cec39e87848ff31f944fe865b0dce1fe44f0867911ae20044718b58983b13ec28a4b67813e026c62048ed8e7a1f4246ccbd30cf11fe64fe80a1013e020403f870f06a21e6464743518e222364502430d8fca27f432d80bf06a227343fc8a0511da279418685610aea27a44f084fb07c6146445487fb11ba19f459186b111b31f7462b430d93fa1f941a889cd11da279405f865b14020c344f8855b0ae227a44f084fb0d7e0f8c5e7430d940227f43f28351139a23b44f2865b061a27a42af89e10fcf1afc60e8b22861b188c5008351139a23b42988577086627f43f28351139a23b44f284fb017e19ac050809f0136263402e89490fce1ac436086b3196a27444fc825903b2089410489d90bea0354010841d08c60f5428c88a3100222bc4988535061a2efa3f3c9e509f6196c4c4894501221e5c489891510021fdc4578931114a236464885190cf2326c2dd83dd0e2a016440487e7110217d43e885330e8a1cfc20d48ed8ada038c3fecc7b14011fe632d87110ff227942b6856b1402278435f875e8ff31ff450087f913e2156c2b889e913c213ec5b347f98b721edc49487f9114e236c6488ca713d11ff66458c890aea27c44f489e10b720f8c3fe8c9086a302fc3f2866b00be017464a8351140a1cec4768a01185627f432d87e5191227a43588c8b13e2028404f87850e7a06dc6324c9189f6145a644cc8b13e2154c64489e50cfa16e46654c6593fa1f9432d85f50fa224c440088cd11ae18ac317867d0b7210ec4f2856913c130ae4fe865b0fca322c4f88a0500be0174335873b0142027c33c88d711b620043fc88e3126224a43db85b913ca15a42a989e113d230ac3cc8cc29857017c02e866b0e7627f432d80a1013e))) (q (ReplayFast.packedGroup 6 0x313e32c8c4e9b33241c3c94d97886a18a26cac1f50d112ee60218bb89adf29b45358a711a1f13f45854cdd8aba2e9a665c1e9191f0f8c4004c8d8db61a3a63fc2d705aa2952615c5530a512c7e1f18b1f0cee2c344854b65834615325acc6590cb62b32498cc8d1996237240ac91f102923ee1e7848291a72adc2b48a8291671a5c5f68676914f00bc0bb8af890db1e4c6658532901327e44748a050ff228044fa8c2d0bca168c40489f10b92279427d88b30d621afc36089e113a235ac3db89291232229c28a83d510da323c2b889cc91671e5c6a9891507c6249c4f089250f6e1b446b5480991d228143fc8a0113ea30b404889450b46188c2fa88b30f2e245448b89271232249446889370f761edc314862b197a2efc0b0828b0e221c6c5a182af00b21d34404891f11f522ce50286b10fc6343a457c07b01f2206c47f8830914b31fc45748018a2a2d9433d47f98bca20042e989e51aaa27d43ee8c2d0b9a27c43fc89f90b4633742fa86e719862782400c5e5114a17244f88c2d0ff227e42d188010ada15a44e689e1082a17d40db862b11a2234c48c88d5116624ec29c8bbf17fa03b461548018b46179461687f9114a17244f888010db627e42988d8f13c2105450280a1013e027404d85f516b21e1439e8cbd126e24c434389191266149445988cd0a7218ac07681b71add2d66387872313fa1cfc5e18cbc900314c46c789e1140a27e4050809f00fe0174040805f13ea19643d589fd0e761d74388878510022d626c7c6e71b0135fe38887b691c7083434d44618142026c204841508c1229661687f9196a028404e805b00be168c4f285eb0fc219542b9856f139a27844fc84fb082a22945a289f4914b028404f865907c61ad428a88a3114a24cc49388e311121a5c221873d008e274437487888ff317943d587f89acb1d3c3534bd78142027c3a78bd69a4f15a46b24c959796145259dc919114d1fe636787f9185a179402d805f0b462cec502879b0fc227c42f585f5192a24d44988927126624944668c5513aa34846934c958fc227c464a8bbe8ff330b43fc88e9185a179402d805f0b461e7432189f10bd615b44e685f5036e18ac46988d5127635a63ea8c95873a31ea46dc91911b51fe636487f913e930b62f287a7185920ce48c88328f931f2449c4c2d985a35fc50089e900b6017c2a985590bd530b661689d9192a0c7c4ea4c959ad235fc5008c2d1a4232544e64d69996a35fc50080a1013a016c02f8d690bd530b66bf8a01196a363c31187e11859363e4f48d7f1402179465a805b00be17ac2a98b1d0a8a04346c74d918db61e826c7c55300fe01f44c680811b221e8437486e7085e007c1188d8e9b271ebc1d94d9180fe01f44a4898d085200841158d8f8f5e36361d98314911724644454d7f93d2016c02f88e918ea35fc67d85ea9b1715445774d7f996a028404e8d7f0caa156c63b4d7f996a190c2a3810718ed35de36989d09a6f168c48a8927124a17945c78c7a9a2f028404f870f0f0e1e2c3a786c713fa1c444fa4cad82c218aa645c6610e7e339263dc7af13b923a63d385e48ff72cc43cb47c984321a5a2f2ccb50142027402d805f11d21f242f28d570bd11f2665689f51aee280464585d913e223a44f68cb51292017c6bf87c90be227a42a285470852108c2008c8f0f2e245c48c8d37139a041c68b89d88f9335dc5008c8b0bb227c44f688e9013a026c28185ef0f921ac43cb8917122624644998d37115e273429a80ed0256038c63d47c99aee280464585d913e227b42f78503195a27d447480a101361f2439e87d1126e246445989170a661e5c20486bf0ff5362620a8d878a661a5c6c2c21911693606050809b131a0204233846907da10c26bfcd811afd360e5ab87d09b031f046454d7f9aee28044fc8cad13ea1acc64585d913e227b42f88d7b1afb30443e84d7b8142027c39e873f0f0e1c944fe4d79926e2ff26bbcd7711d21e7a66ec0a1013e01fc04087c919ba1e2a6bbc7dd191535d667187d0991723a465a80a1013a016c02f85e70caa1f84500833719f6322a6b9c7b7125235c648c88b30a6535be09589cc9ad7028404f870f0e221e143a789fc99b7087c3544cad91d2336c02d805f0bce17a46568cb51ad6344a6afc6b10d72357a6b6c365170935ae050809d1ad31f8432a4d678e7a1f4a6b1c3970629358636486a8995b32d405088e9013a016c02f8cdb0bce19546a788e913da27a428185fd1ac224dc48c88b30a6a03b46564d6180b6017c66d88e90bd227b44f485030bfa35844f087d50fa20e7439e89dd1ace246445989171ac5359e66d8a0513da27a428185fd0b4622f449485930f6e1bd43d689fc9acb1b8459f4d638f2e14cc35886b908121a9c4fc4d618dba2cfa6afcb3f13c1353e3f08a0099b71f046a78cda9abb08044ea4b3f8142026c59f4d5b881214ca6a9c79717361452645cc8b13a9353e39e88e913da32d4050809d00b6017c3968d4f0e9e27e46aa8a011aae27c46a985e49ab31b745e64d578fbe19526aac72d0142027c3ee86db0f15354e2f887d1126e246448b87970d621ae434383fb13c1353e396873d11d227b4050809f013a026c02d805f0b46353c36386870f161f7c4f885e50be214943e889311266233431581b71aa304cc4e64d4f80fe02043ae4c6588121512474ccb511d2) (q (ReplayFast.packedGroup 6 0x19641f18a3514521b543ce4e23926a26b2710c9911c3f22dc49a4e1d8f4a2afa70dc03d097e106c00688849c330ccc5174e178b6e38561f285149c2711d43f688949c23382c51c833314a1383e41b8ae890472ba441180cc9c1b140c29a4e0b86820cdc5114e099c120cbc19d8a3c9c13288c1928a249c0f381455785fd154538162f885f51541309e6138ac09c07133426b84669c0303cc29c4331866228941a28a0a86630cc41978a069bff29943888a609b33020403e861c98e32f6403489c987fa1a324e2c2bd0582077a114c2290d5d270636e8686937b1b4435349b9808a01042a449b58cc231c24ccc9ad133126c651b833f143926b61ce87d493530c344fa49a596b226863888676933b0db4655499997fa29524cac65b0ced26461d287d4931b022430f461b806200bc18146198c36022c30c498b810e020c30f4985834a044a028c09b00a125f64be8a250652281a4bec33f064e282a4b6cabb0b522ac24b2c52b02f2149a4b0c10d062d252600d894892bb01940a7494d808a010c357494981ba251e181830112870a6c10349418ad224ce36a87a0924f15a4490c6e10f41247e0f38b20804325a4010491992ca2482488c959123d243e4c28918921b25c4488490b9302243a484c97d121924164b0890a9207255448448ff929a241246ac979120523264ba88fe917f254446a48bb92ba232245cc96d117d21a64a488ba811f251c45c403f805a00fa01ac9430069008e011886880a300b4028404d805a0132027c02d009d012604980370091006600c808e802f005c0474015802a023a010c9ad004124864d48020923f2674010491993920082488c9b50041243e4e28020921b2704010490b934a0082484c999004124164c88020920726f401048ff9372008246ac995004123264d08020917f26c401048bb931a008245cc98b0041021604280208107020c0104045808a0082021c043004100fe01f8020806b00d4010486992820082043c08700410106020802080b321a402c400d90d20032414c869105101ee464807a8fe323243f8480f91fe203a3f9c8ff0fe51fbe47f87ee913f23fc44f489791fe225a3f6c9110fd921064888840905f2444417482592222092403c911100d224e49088929093248442448239242208a423c91f108d20ae48f882a90e32464438483d923220f245bc9271b312136493884c90f3249c45d4861924e218242ac93310a9206e499881a90df24cc45c428d90de0a320c9c86f0325219e4378866903b235440e487791aa22fa43ac8d5116d0f2e48183ca9027240c4094793921e1e4a439c90d0f2521c6484879290ab24143c9484f92161e4a1e5c8770795213643983ca907b21d41e5481d90f20f2a40dc87107950b9e42a82e6851b213c1464813909a0a320c9c83d032501ee40e807a901f206c03d405990260162406c80d00b11fce4078058801b1fcc00647f18fe200323f7c7ef00191fb63f6800c98af13ec62b4b1f8cb62c7a459c6591165313e35a8c4e986f006461b40f5807203d26d3c0451b4d363e2b48d8e974b19845d24cf78d6e33da165c0970595033e01380ce81a3009c06841ed805207b20f7c02903dd03e601c80f8843700ec10d441b807a106a1f4c02b07d10f9e01583e68093009402444e78132139a272c09909c9033601380cc9bfb1b8467444ab814212aa67fc56119fd2f5e3638bd697bb01145ee4c39806630e26fdc6d716cd30c60198c3088630114218442d808a10b2217c045085d100e019840280a300fc02844f9814213e2073c02f01cd03a601780e881d700bc07542d3813e0b4a0e0c09d0381071604e81c4809b00fc02641c7813a071a027c03f009d085e02282168223010408841138082044a08ac041022908d60218234845f010c11741178082045a1ffc03307fd082e018820a838702740e14233808608ca11bc043046d08c60218230880b00cc202440180661002203c033080d08260188208840f00c410342058062081247dc4a111f50e4e01983929bf31b8c3d04b3588561aba483c927120e2cd26fbc783099e1e2a48bc9371232245c65b4df58096119a6f9cbbb0c5d23ce48188f29be3090c2314def8aae15126f6c04b0265216e48c885a9bd7140c5fc4de98bfa2a4a477c92711dd379e1fc868e924b249448a4de58a062a42394c7270e5201a26f1c42b09b9205640a807a99fb105467e4de18b7e0dfc3dd4ddf8bf61f52408c059119220426eec5fd0a0614ca6edc1790c9d37662d48a929baf0b1c12d4dd58cb22a5a3f4c7e90019374e20487d10bda153243ec89d124221f26e8c6ed0aea1e8a6e7c73d08121a9a6e6c04b0aea04c26e5c5a90f6d37260798a109b8f2cdc46e4dc5809611a2492c927124a1ee26e1c5750f4137063768b749b7f1cfc3e84af589ca2bd403d4dbd8be235f26ddc1ab0c5d36e6371879c88ff11fc1e94db78a062a4a6dac3f90d0d2f663988bd89103247c4404db3844a0c526d8c2dd074a0d626d7c22b063936b621086ac8763068c0d38b1c875f0ec404483ae9b571ae420a8797191214e2656c92911a216fc65687ba9b53181c3ea4c878f1e1f243e948e7990e239a6d3c42d099613643c24da58bc617840344da38bba177c0344da180ca019c1c74d9f834e0eca6cec30305fe05dc0744d9b86da29e258ccb1900661a2a255c4ab09f1) (ReplayFast.packedGroup 6 0x196c5274ead87c6110a755c6d117790f6e63583db0fd13aa632f865d0fd13a9e2fa8e889d4b1cfc55f4ea386722882750c4ff0a021fa274fc1dd04e53a763f68189107204fa74dce990456153430a8e669843157c6104e99845610ac7334e9787c6146274ac3e30d8614543c68b229d0720545748c6b1d060f9428e43db89fe0f6c28a4e939742218a748cb430c5133fe4ec89cd19fe27a221ac4350c5d3a3e32d8aa89d1b0f8c28e4e8b89fe199c4384e8989f614d2737c5bb1cdd3a1627d88709ccf006400a80429c971c1c248870a9c8f1a2c34381d91ccd1cae395868c9c83011c2234e398d8e1a22717c65b0e8e391a709c1590f4e38ba40bc15b0552205a1a9ce8706b105660ac8e391c82288c5298e1314a20d4c3cb86bb0d8a38241a28a4d14822824581c42316050d4e5218a49148e169427e85f1122a244c43c8b550b2a164c3ea87d106a622dc3d286ff149d384e5218a49148e169427e8e131496392c5248cc5148d392e49b8b3b0a2a0f5436d8e4a9c2717c44cb89531c2626b417282e30b4a13f449b893512762cec43c8d250a2a164c31483dd07ca0f8c25b8b011c9b226c2724e138be2265c4a989ad0b4a13f449b893512762cec43888791a4a145432e865f0cb616542c9862907ca04ec25b8e129c8339045188e851c9938562d68e149d0b39045188e8502b13a1e433893c9d0b0ce43cf8561142d390671c815906663902741c5bb0b6e1faa288c78d0a2219ea740c3e31676145273fc4ff0a022c0273ec5b71cd52c2e27e85a5161539065158a2f09fa16942f88e411472331449b893b16762e8469285170a2a1e5c19e86290c5602fc21d8e09140e06ac514855f020e04b2720c33519ea281a71cc1591c82288c5bd8e388a17142c3f64e418666056419a8a070aaa1e7c7204e7b96f628e273cc9f71376202a73bc6c5150d39d62aa8e73820e151a738c211041e2baa737c1b50c5539b62d38e6b89c618a2734c68b0d0e399e14e82049ccb1cb43c04e63987e13e25cac107062d21ee4488c6a82b305645ca887a9c4f13ec49b893b16762fdc713887090f72d1443d8aab145a0cec522487b968a21ec7274e398682294243dce07168a38e443d8e4d146138e671c8a2e9cc31cf4353487b85ae19ac4d68503126e24ec59d8bf710e23494299803d1cc20cec515894f10f5398601e8a9d12fe21ea72fcbe30a293976692862890f7169443d4e118192169428b4b9582b22e547084e5b866a28825cace07172a29245238a450a060e745df893717ee14cc3ce86c90dc2293420a8a40972b2e5471e4e598db61a225cace071cb20cd4509856d1729396670c82d70a060ccc4a78993073a0d9c5df8937126a2fdc43888610a6614d41ab8359066a0f240eb813902761fbc418831f01f1395e330873f116e395649a87d09ca713642164e518d921a9a727ce0b14a1393619d8ac09c971cb43434e4987ea0f4a71fc6c70d4d38e619d8ab682b3056444aca330666292a0acc34902b2225471c8e3f1c55391e33c8ae90e261faa71fce071c86288c5248953132e274c5288a470d82140c71f87971b7a24544898879116e2fcc5aa82e305ca14cc29a87d5098e063c1d383531032166c1e387ec9c8b0ea41d3880a9c870ccc720ce0b147138f61998a30912b381c44a8e2b945a0ccc52248959ade38ac72088951c73294c717c333147522561cb85031c72288c4a9899713a62efc71f8937126a24e449d8bf710e221e4692853305c60b9471787ed112a38f42c986290b2a12fc2458137101a204c23a4e3d92a6265c71787ed13a616ac2d3880d102638f2717c417081a29347178a409027079c1b482c904c6204a720c5031c72294c71f839d177e24dc5fb88710a6a0b740768317147938fe32d8e3d8f4a293a71dc13b15f938e61998e349c6f22dc7114e35866a281c719c56d0f3d38c6367879c920324043a64e2f8ad21b543cd4e2d813202543174e2b94620ccc524489f9076227c2724e2995762a942f78ab093db27b400c8015002e22e2713cd250a6621ee43d86289c4b0fa4006887e90f70f2425c85170a2a031421a849310f5383e16b88b69adf28bc246c333148d05660ac8e10878b21bc5888c490e0d056670383c514e629b44ad899f13b629d451f8a7114de169427e815916c221e46b78515192216542c9843307ba032c062848d10ea2fcc49d88cd0faa1f44315818509860abc707813c891b14cc29a848d031222dc09e82d911031fb441c415994da29cc53884fd0b4a276c4cf88b1119e24d429985350c5218ac3ea87d10972060c15787f5101e228441d81590b2a22f459d8d6f0a2a10cc1f284e482b3060c05681590279204e38a8812878b381c1e28a43144629245258953132e274c5238a450b4a13f47118b6110f214542ca859307c60f941ee8139026e04ec440853310ea24ec3ea87d1074e0d4c2618ae9116e197c3f44881975212fc24688b705c61fb470d8895101a1adc23a8715123d123632c865f1c350f161e2833314550f1616b8e071c4a25cc4db89f315762a9455885a50a06388c5b08879116e145464885950b260f1406480c50272123471485331c4e12fc43dc3e910f622045808665083538a643a893b1359389e2998535097e10d431488cd16aa1f544c883a7115d389616b8e071c3213f41998a310b4a388c5b088b70a2a)))) (q (q (ReplayFast.packedGroup 6 0x3e864968d2519cd3e7e34d80f11ce13e761f283dd15f93e6e42a89229f33040c0944f978bea26627cac71d06f21efa6a3c54f0a5107ae0f58d469f27038c1804f9180ca018c39d4f8f8a6e3e366c2869a97cb2f942224f8b8dce11a27c4c41708322baa7c3c38b071a01a27c2c537116e22c2708c4fd1c213e0e1e68430854b0a940e882689f0308043444f7f833607027bec319062a02dc1d681129ef73bbc33b4f7993e2005c00a890c9eef197c7bac2d910e12bee0f28afa9ac708346b1437d86fa1c743dc4f738cbe0b6445b4f71807a1fac7b7c4c503222ba27b6c22504ad2e4e294852b02f62e4a771c3f71dc53dae00b801900813c2620684111e113da63008bda9ecf1d3c3544f65805e00cc2974f6389ae2f727b0c3d50a4d3d7e1fe8d3e9ebb0264049844713bd3d6e30087d09eb317f45524d339a661f427abc4fd0b293d5605b80e69ea7073413f826a9ea3057c71a4f4f90c624dc1ab86f70fa53d364918f4b90de164a7a4c867125d3d1e28c8f4596d621ca7a1c4fb14553d0622683cd08013cfe2e485289e7b032474b481f903e182279dcce117ee3ce279ac6130c22399a777cb0d109d2e2e39b8b8a996b3bbc04e80a1196a195a798c5d90a513bbe04e80a10ca93ae601e80390a6d393e02c88a086df0b5c1b78eb895df158c2e48ec68477155c57740d19c7a288c52480d11c9e08ec2f685f5148a0cfc5048eb71de908ee1ce836d1492288c3ea8937126a236c6708b81171e1ee42d185b90b521c3c5218a471e62290419f8a090ada149c29483d501ae03847778f351e6629343d086db0476292a79cc4151e6f1a5c3c685329e6b27544aa86b10d86292c34483f507fa240c0fc80689ddf28242b68f33149a1cfc7774f338d9e1e82798c93517022e3c2d48a470b72290c2d1836d1e22292c6558eee8477196473d823b0d313cbe2df83750f753cb64688cad1cd631aa08dcbf716763a2408d8c9081a338f40688a530fba393a795c2e506b1393e71e8e4e9e53157c739420f8cca083c34c4f27879e12842004f25900e2032791c4fd0a293c862068f1e9e3b06d40b2862a9dc715442934e438aaa14a271ece431c793b360eb8ecc9db715d44904e439c863c741998edb145616e462a892316aa0e743ea8bbf0bda28b419a831f140e3adc5124edb86663c74721839d1dc63c843ea8335140e3b6c18f8a249e4328bc1b8893517020cd4503856d0f421b6c5198cab0f5628da3e4c74908261f245ed4f1f8a0a14ca78ec33301a2390c3ee8a3a9e3713ec2994f1982120c5a499c57512653c5e083856102613c562ae8aee9e2721bc4664321864229a2788c5691d8d3c3e26884829e1b1c8c3434f0b904a033a784c7e91e093c1e75d835896bb1b1c5ae4f018b563c02781cad30cb62b22780c1370b293bfe02384429df318bc24a862a9def08b43574ef3844e0c52774c16b0172039a5e4c6cb177920ce1b383588ce70c8453341598f4e2b5a068c67302b23bcc5218a4914463bdc77f8937126a24f4419888b17ee33845c08ee90b7a16fc77c80d082430dcc3dc828106ad034652189d3132e254c7198a090f3a1e7c35885530ad2291452080471e023c0c3f5880d104a3c145e48ae901e206bc0c981211d8a03425e4c6b10db61b3c5258a4d082a1d2c5e44f0587520e9c5744f0386e61ee438e86db14953c06270841108893bfe33981591dee3bcc5218a491df226b277ec71d123d3be62fa8b7b14893bde33981591de6290c5118a511df224dc49a8ba117023bdc2d18efd068a282277eca5114461e5c36086c51df93bde5288a230f6e1c3c77b87969df319cc52881591df20d145114efd9496290477dc56b1d8d3be65048a511de6290c52489ad0bda17d45228e751c113bde35886c10d8a292c5e68a409de7288c19f8e0b1492288c7798ef5864e28f2779ca0914a216e41ce8ef31dd224d2779cbbf0faa29142f68eb69de3275400a8019002e240a777c7ab149d3bb62dc8b8e9dd72454774cb81171d19ce339815906663ba26ecc5b91bb13ba65188a2f073a3b8a773c9371ae310546b84ee582ea04ca771c5a90be2261e62a8c030fa9003623a889900b2261c0064ebb831202b409f4e7b8cb21adc33d46738ce638f271ac5c50fe6230a339cebb05ae05641b8839d066628ac4e7894f1cf61f5449b893510b62e845c0886118aa37843dc835906ae16f4140880d104a21043398e35147119ce19e86730f2d3b8600b88be8ce70a0477080cf05f607343394ee18012029c17d86738ce607ba73dc5f5145a39ec704833d1db6281a76fc01712153b465338ed1143d39ae2de8e6a9dbb14e429980b101f13b6e2f685f51cea28b276ccae50f713b5e05285070a693b5639f8ace9da713843174ed18bda17d473a8aaa9d9f154c2b68a129d9b1bec1354ecb94b2284475b8a909d930fec3474ec787f6149a762c507015a14d2761c3f50a4d3b0641d813e9d7f06143154ebb82b20e7475d8e3c9d7b1eac55f4ebb8b7231544918b550faa17e42fd87d306e20b5c42f835705520d64494885b167616044658eb50666273c4c9880f15d220ec09f80cb05f6145c0e68ea09d73032c17d4eb78ac239ca75ac501018a145a759c219109d2d063028b409d23131c2994bf98c0a2fe45ed4e138bf23a421edc81507b62ba20acc1591c263ac63d38a529d5f) (q (ReplayFast.packedGroup 6 0x13ec2e68a050b4618143038989012225143cb8d53122a0f545b08b8108c2145c3db87bb02c6126c14587eb15d21d2c34e82ab0fa53d864fa8d3713e217d44fa8d3713e232dc4898bf31236086448a8b6117521acc82789cd209a19647b0867b208e27c432c86910a6207940f489d120a210544f086eb1b0141465f98b55131202444a285330a721a6c79b85070a0a0ab43a48bbf0fda063c40c4d379a6e32d2827c9f5196e244c5f9891516c227c48268f61196e2474692891316aa24545d48ba10d6619644c4809100fe01f44a280810cee19ec144904f13da1e9c5028cbd195a1c6c4bc8bbf0e9601643f588a115d2063c0c28dab09ca18ba827ccb712262fcc5aa89150d6619644c48091128a140c016890b1b7a22dc29982af01e203bc0e78f88a09b01fc03e808113ca13ec299846107aa1454825c5b90b4a28143d389eca09317d44c48091128a32dc48a8913123a2e845c08b551a4a32b43db8cbd12f22efc38e871b0e963afc405504793aa35a607185289a6f1acc3cb87df140a34dc4898b550a62028404e807d0102193c2f68d690c4141162338f8308d1410e1b68a54a08329546458a78a07f0c647f98316a07b05e461c903b803a03a2819c30305fe05dc819503985fe40de1c0838300d140d618182ff0d121a2c0bb84af20670a7c03444c78bea1f4429984c708353e7e5928bf31e6e14cc29c87490f1a14142838f9e9e6f2c945f98f36a06321dc49d502f8aa6149a816c4b102f601a2285c5090a1540ae2d087af032a05a40a74ea990f2164c7ab87d50986062c053815b055e203c40c8ae910761fb4754813d05c622da57ac5f10f2e2454489891d1b7a354c43c8b551a4a0f941f18f570faa384c314818b055e2bd2814c4f70ac61932813c54f0a8940963698c9d84461aa2270c71b1939058673586290c5613840b0880aa047276400b80150032244247ac65b0e2a098c384835b10ce23d2810c5c91a8d407e01580290cfd40764a589cb1021406e35486a7083a08ac022501980b223e438f5017819639bc5f18c90912f11d444b883a91ff273400b8019002a23fa80ac1a302253e1e1f18c5c9e3f0f0478f400f801e3e1a79ac00f1e693dae0078f6a9717003c5c54b93801e2e4a74cc00f1d31399e0078e669d37003c74d4c71801e31c2042c00f0109262e007898a8107003c0414041801e0102043c00f010d010e00780429373003c4dc4045801e01124a6c00f129936960078da497b3003c5ec4da3801e368a394c00f0e5136760078d9c9877003c61d4af9801e2be258dc00f163501a60078068a02717f43e850118ad604aa807c4a1090140360b6814e84e70a44139500b8bea18a23dfc3770f7d2bee1f283dd15f5402627b86d108c5247e590891f03c62bf25cdcb9b0a31401e37487a2a00b011c72084b90885400e38e83790f7140060ce81129fff1b4c5e04ffd8ade1e6a7fdc4151fef140c2f785329fe3185c2a34fef8a0617f462c439b85ca0d5a0c9c1390736064a7f1c6b7082a0f8c77f4fc997522c8a7d5c1071ce615342af842e9edb0dec7b2c5b50f752ece30187d493030e744b849798c0a2f6a4bac5af1aa5242e281890a92e31cfc3e94969825203b4753495581da2eca4a8c20d04ad242e2fe853492072d0c273461b90060122030c5b9183a00ce59d8fc8806303b45f0402f8746202a016c5fd0fa9004e2f8862a8023140c2f78534801f004c008800f006224640168fef121500b60098011001e186c4818fab00c200bc0168e330ada04cc0978f65032e191c0e1403192e224a45fb8ba112ea26044a8803100652546008800f0026186c7d589028063004400780130c36240c4aa8061005e00b419989511eda00c2019c011001e004c30d890312aa0c5c076810712d20ccc4a8897911aa1ba40194031805a00c437482569fb316e460e4f6d862604a409781990ae6070a4b8c011001e004c30d890312e20ccc45f49719fe226043748f6c806713ec019802d002600440078ea70a6e25c42048415120a15bc2324f6d80260044007861b0f3a240c3f087dd1fb225c24bcc955005a00c436b8f6c92eb3f8c4ba8955005a00c465b89791fee3f8c4ba8ff98d821e5a7fbc9510da63db20c3c4fb0a6d06160c281870fa93fd6083855b17593fce15f82309fc73fc47f18980998f331c29b4ff18022003c0098fef8c363fb619b89029fd70b8428088b6897312e427344bb8c6212ec2724fe987ae2bf27d4c3e31f52317a7f3c41509c93f960798e8892b30f7428a495592b225527f1c03300621b6c3454fe18b5e1eea5bbc7dd16ed3f7e27e85af0a2d256618f89589fbb24dc5ff4fdb96aa2ffa7eccfd5121d3f5e2aa852a9fab16e462a4f259e4a01227e9c4c50d2d261e2d785fd130d104630284110a653f460cb81169f9f1b5c3d04fcd87ba1fb27e5c7d5173a207a7e4c92918a93f1e13a8fc58eae0ae43544fc38e8a20527e0c4990f6d3efe053813c9913322429b4cd9922a33627dec3c308e53afe2fb8ebe92ab186c4aa4fbb8752377a24ac493092a30727dcc16702c632427dacb811f6a1eda7dbc74f1d553ed65b088b70cda14527d9c7550d5120fe73f883f03d93ec63538faf8d5a1d5c1174fad826604bc08281c28cbb197432f8b009f570cd447f4fa98f1a14627d3c133025e065c0e14fa5836e318c7d1cbe30c55) (ReplayFast.packedGroup 6 0x1f742b08a05139a16e46734d2997ee3f72691c8cd0c5d32d63fc809f013601fc02e805f205e154c6158401003e0f342a48d230f42082436b823704a1047665a811d140132d63f08cb4823b04744f2809d01360d0c19b89cd13aa159c68a4cb5823a279465a85651a6228025ebc7d508c3063c29a431189f6354a08ec311140a04746a7855b0ae227a44f084fb17ae24545c0890316c20f7c230490386f6200e2e187ba88c32f5c08e8d4f0ab627a427d8311140a3514500891316aa118404889451006240c3f5906b13f20d0419589d120ca27625ebc11d1a9e15c44f08d4514023ed4694879692070de44c48091122a244c5c08b5516821ee440a871d0e320e844fa89fd0fa62f5c3a589f8900704746a7857113c2156c4f48d4514020464311880311360d0419589d10092276448189f920cb1b4c5b349038d7210543cb891b122622345aa890308890f7e2e083df0a29353e6a28a01006233544f44461874604746a28a011a9e1f5449b8bf7174211826a2cd4502393f8e04e809b00b604cc09880b701d535162b987e1196911867da89f908c227a42ad8cd488c3047427d846118b235127dac79706560d0435889d916ce27426a7c11d00fe01f404086070c0627a461689ed0ab64192697c3e31aa534ae364879c98f73ed41f4411d9a9e32d4050809f013a41cc32985ed023a1f4439e87891a5e1ac469589cd131202444a2856f0db61ba436789e113ea27444fc8fe3110f10547cf8886823b34ac298808100fa028404e8d4f20e6194c31085ed0622281465a84fb126e24d459d8bf717422e0429a8533081204742b789e118b227e468b8c5b98f61ee208ec4fb139a14c428680a1013628042bd8797023a1ac462d8518a0e71fe46974c7b86da31ea6a7cc771a9d41c607886070a693a462648e9096832fcc5aa8b40a0df262404883a107462ba2836c1fb060941ae4c4809112f22ba4834c3a11a671d2c3e94d2b93d231dc50087e11a5531e649b893516762e04634cc070a2926a65e58fde8cff27443cb820118f117963d789ec86a30db43dc43118fbe1794050809d013632d432985ed18d21c3c1888a01068627342ad85710ace27a44f089e509f61cb439289f50fca26a41f186bf025219fc076835111ad315e3668ae0862332d42b289e50ab227a42b989cd0ade278463480a1013a179432985ed1aaa1c944fa83e30e1e028404f89fd0fca0c4432d867d0d62235c3c48b5517e6315a634c0a1013a17943298cb500fa02046348a010ab2324a634cc690f2e244c5aa85e50142027432985ed013e34ca832c0a1013a419432745e58b9a1792833cbc113a14196305803113d1418e3ea87d118d60e841d18fc2a0c30c0c05b8d9c835f06bc315505f81aa04a282ec79701ee19ea775ceeb0f2d416e5b08c16a0b31c4433c5057813a026c09480ff18e9415638d87b6a0a716cc3db4e4f9c9e1392828c89d09c9413e2d787b6a09b086449c8cbca09313ec6c44c7d8142027c02e805f19e631f2823c1b71a593c266aa8a049b072fcc62c4d518b72314a695c55919692cfe16e8eb291d3140c70f802c90131b2c59f403188c227e447486c711d21ac423088091aa21e5c4898b5517fa276423088e90d621e5c4898b551012354469580310fa935de3f782e691d311844fc8d2b01da23a269cc42d0d4d34de1ea868691d3027404d88e89a5734dc4f0846113f214c404f809d013601f46bb8d390f2e1b1469589d1139a09640998131044a412269cd0471a72279427d8d7708c201fc03e8081122a360c5b08b810bfa17d478450479a7227946bb8d3713c211844fc8531013a026c03e873d208e1e5c3628d2b13a227345e081330262412605b8116a08f13ec03f807d010224544898b6117022fcc29a890b1d4e3c266a889ed13e2168c40485cd0a2a2814603c3d5180e1eda69ccd770142027c78485a30bca17242e989f1140a17d469c89151b062e0439e8f610f6d3c266bb846113f235447848539081234e47308d829a7334dc4f0846113f214c404f809d013601f43cb86c51a5634e44e88259139a0074112811702613c2669b89e108c227e45fb8875126e24743cb86c513a21f4439e8bc118e935de23089f90d8e1ac469b846113f201fc03e8081101235443cb891317e614e429a890b1d121e3428389ed13ca35dc230879712262d544048d510faa24545d4852713c227d44c48091128a0f5433d81e31e1231ea69bc46113f21b442308d3713f214c4050809b00be119c23483cd1a7210127b0c70f0f093546050809d0bda17d432789f09a73027c04e809b00fe01f40408d2b139a04c409980b7022e038c434822b1de2096419d89d09a6f11844fc80a1013a026c3658b3f08ce11a44f2840907aa13ec69b88b116c2146405f8d2b1aa134de27d846113f2027404d853701da23a60988d2b1399118629880a10136411c230904d1236244c10c8bf311d234dc4f0904f13ca13ec29984090dba119a69bcbf316aa2624050809f0122251420a8c590a723cdc3c685070a0a1cf439f87490faa1a6c4fe818f0e4639c469c878491d327d47b08d370b4623a44f890491409413e34885310dba3602826c531208e1e5a230c531208e1e5c2308912a08f1a44050809b01021ac435c904513c111865928b550bea27c403e807f010217f44f6809d0bda028432785c913ca))) (q (ReplayFast.packedGroup 6 0x1cf43e8893717ee23744e68d6d8ada1e8269dc11d13e227a42fa89e10f6e24a44968bf7174234943cb8d3b0a65346608e89f100fe01f404085a90bc92026659803113ea01fc03e80811a4e20241fd8a010ad635344e68d01867a3bc2660cb8115e132ce4e88cc11a02280436289e11a3215ac6594d0193a2330468089f9006227d466a8cbb93a215b465d4d6b823a27c42fa8b7d13d135460188cd513e9340601889f50d761af45008d2713c133066608a011a0227743cb891517020d42680c11d13e201fc03e80810f5e27b42d48ae699e71b1c3544cc193a2330465d4cd58d921e82660c07f00fa020469083331de132fe32c8d50996b038c2964ca386ee2496492879698fb087418a4989803603aa471c56b01c637b246cc74b061b1f4c15587fa81f735b43cb409199c2238a02fc01d01cd017668887d2806304744f880a1013e017c02e873d006202444f488d901f637ec4fc8659061a2814374878519461c3c0f086790f422c342a9892b1962279207dc9d100be0c240188091067e33fa048c09113122784018805d0e7a017c050809f013637ec4fc86590d6a10543748ca30f0a09640f0870f041a03ec33c4091812232fc4e649898a6200c44c489411b1d262608e89f1012227340db85f500be017401889e513121cf408e89f10142027c6fd86ed13f20c3450287850b721c3c3158d010f6d26264f2811d13e202444e681b70a62017c02e80310e7a19ac65a86d5131231f265ac07d0dce330400e801f13fb044c81f498989f604744f885f50daa1a9c204853317ee234431585b90f4a2812048c05d00621cf404889f9023a27c4050809f0d9e33cc3c286a7140a1c3c204843513ca25162b68f32886b17d427d85b91ae50246018811d13e217d4298805d0142026c0408691061a281404889e50b72330c4f085750dce3e2c7c18466812301fc03e80810ada34843d08ef10dd20ccc4e84031823a27c4500843513f21acc3cb891d1a4a244c5f98b5500ba1cf439f89fd196a1d2c3a4805f06122624048894513d217d40188cd51ad618bc73e81190afa10cc272889b1d06205273ec11d13e225144f485f5140210d44fc86b30f2e2474692805f061201743a4874b0e7a1cfc4fe8cb512262fcc0188cd51ad618bc5aa8e7d1d070e8c5df4e7d9312024440c87f5105e22847f38edc9ad704744f88989012206dc0d88819105e3b7420a89e10dd638ba66ac6b30f2e2474692891317e604744f8898901223be40db81b1139a20644178edd082a27842b589e509f616dc63bc3e51aa525165008c771402335402f8107023a27c4500843513f21acc3cb891d1a4a24545d4805d0e961d2432c8091128a157c2aa89e113ca1f9c62f8e8305121f3c8378e6f1cfa1faa21aca01086a27a46b58cd49d070f8c08e89f10f2e244c5aa891516c22ea44c48091128a3b4c7d4851d0a3216ec3c687d5173a2c8c2fd82891d053b4e04e809b017e04a26b5ca0100be017439e8d6b20ce1b4c717c34113a11f962fc8ed2886b2804018811d0a62017c02e873d1ad6419c36889e10afa046408e89f10bea017c02e873d1ad61e5c4898b55135a2efc4ee87ad07420e8c018811d13e217d43cb891d1a4a244c5f989151752017402f8309131202444a289fd0fca196c3a2905d0cf2206438a882f1c5e3b740da8434a0cf2804050809f0f0a32d438789fd0fca363632d875e9ad71ac4360906680bb017c02e86b11ad6280436086b313a22d9c4fc4d6b80be017435888d913d236346fd89d10d86278408e89f10bea1e7449989410fba27346b589e49b1b017c08e89f100ba23644f485f513f21adc35a89d113c2363c4f28b9f175615d43ee89cd1ad728140db85b91a5a32f246cc6b1013e026c46c8a010d821acc4e88c4113f1236635887a10aba278435a86c313f237ec4e847fb8cb21a6202ec05d073a277408e89f100fe01f404087a90f5e28144f690730be2342a02ec05d13f2196402f87d3126e24d46708b810d3208343fd87a920e628123fdc07f00fa363202ec05f00ba27446fd87fb1401017602f811d13e219ac02e82390fa624dc49a8ba117023fe450088d9140a35ac3db8af10f7216e44ea836506da279479982ff060227746908553040e07647be4d6b8d9e35aa83bc7110cb632ac33c907586ca078417f5073823a27c403f807d01021eb43d789fd13da16a46bf506b85fe0c546bdc1d9040d23663e9893717423fe446c8a0080bf276402f832713a131d61cf86590d6e084c473869896ef24dc5fb8e8891b3028404f8cf30d9e1f745bb874f0f161f944fe870f0cb623643e9430d8fba35ea02fc9d90cd604744f880a1013e01fc03e805d0102017c186873d18ea280437487890f0a1f74387873b140a3ed4832c7ab13d93ed62d48bc31a61353e04f809b04b6076412c4d318be22ff2675c3d1085d32d608e80a1013e1e243c287250fc50c364ec830d06562802186c9d9073e1f4c37489d9013e026c03f8937126a24ec5c08d251a620c7c4ea825b04b207cc11b8cb513d233ac18689e49a6304744f8807f00fa02042fa85f113d234c44f64d45863e3bc2698c6e9023a27c45d587a10fba154c3d78a0513ca3bb44ee4ceb9a420ca44e6430d97ee1ba404e809b09f623742998535139a102407687a11aca0c340944cb58dd219ac08e89f119d632d44f28bab0f42) (q (ReplayFast.packedGroup 6 0x135c03f4e838c0e1f540c7853a9cfb105473cc73f116539c61a88e67980626b271ec73f18e9312e5aa886f0faa1f442c982af0986312a717c65b1341386e2d785149bf71ad44594dd98dce15bc22f4dbd947e0b7451e4d998bde18a26c7cf9b0f6d360653a81e9144d35ce1998a249ad7018c2f54d5f8176053a6aeca3d1aab0ca45044d51806200547b54d4f949a0cd450d4d3b9bb22a542d78aae95ff13fc0f28afe9a6f04142a34d27836e3e8c6304d2184420c520e2c1c3038a05c4025812e9a332d9c2994d178062005c00c8015121d34062328467094e101267fc1a3042d33ae1ea8464998f012c12c4cbf858201f265dc10f0a8d314e19a8a1280fb00c403e4bb98d6a2ee2616c6b5197d30961748e3c934b1bc44d241eb8e2a07aa5dcc65918a52bee0148afa96cf00f47c44a05807639c2500c6b91b1127d64bb8e7893e30d244cc49e98e5e3d7a1e3c3c71c35279635b8efc93c31d5c81249dd807a3dba4ecc54f1e6127461408ecc939b0ae474f494d89a233aa139c1db04e521a623284cb08d11fe60188017002a006446a409f984a027a11bc4211379028605d9000813f00c400a8019002e253204ec1a50639026e51c8225159d020606b80bc80ff00c45dc407d802e399a02dca9f1d4e2ab2018c09b139a020403f807d00b63bc411b80a113c200c476d89f48137020403f807d00b60cd4778405b8142278401889f500b607ec36e87f880b7016c05089e1006227d443483ef1859016e02d8a01013e27441a289cd065e276404e809b01fe417a04fc0a113c200c44fa809f01360804372825a93ab0e5c3e945e586ca047605f830080b700c44fa80a113c204744f88d270dc227946fe8edb13d227340db85e511a22cec784803113ea04744f8805b0b721c3c69b8c1c8ff300c466389f48cff006c0fd8d9c8bcb04744f8807f00fa02042f2904b0c55179608e85f513e1028667f8a05023a27c42f285b913ca02844ec831f0ff22752050c03113ea33fc502811d13e217942dc89e500fa01fc04085a913da3404500867f013e028436d87850f561ebc3ae89dd0ff237ec06845e58bca24d45c08d01140233fc5028c5513aa2d9c4e8833f1a2e27322f2cd01140219fc04f80a1006227d436d87850e7a04744f8807f00fa02046a487d113ba17c42f247f99a02280401889f50cfe1b6c34481fb16ce1fe461683f510d2037465d85289a2f34045008cff140a2e0462a89d50f760d945b08c2d07aa34844f28301017e1472680ccff0cfe0474050809f0f2a340435887e30f15344e2d48b8e9a0304744f88cff140a1e5402d867f0142027c03f807d01021f8c3c38d170e7a1d746de906499ff04744f8803113ea3554500867f00fe01f404087a70f5227b44ee85f1135a24dc5d087970d621b144e88f81066e3bc2642c1b1190933ee5dd900a998f19fc3444cb38be216a43144c5b96c23072616cc2d006227d433f8686985b00c44fa8c2d0db62802616c03113ea1b7c71749f98a7225a659b8bbe9013041c18c47fd8036039a33fc03113ea1c3c396867e8f7f3674830801b207d19fe502805b823a27c43df805b13ca16e43db803113ea027c04d892917421ff450083410cfd1ff64948bf7167604744f8809d01362d9c4e8833f064e273467f8c91017e25a23dfc05b13ca04744f885b9013a026c03f807d01023bc43fe8333063e1efc19a89d113b224a44e68cff1bf62cec5fb8fe30aea13ec64889f913c202fc20a8cc6846f0cdc500405b823a27c401889f5185a280469389e11966020403f807d16ce3bc437187f9101227e402d8c2b13d2105429683f50bea353c434823701da14e462d88b08fef1fdc458405b985a2804659805b006227d4668c6e31ad9016e6598c2d14022d9c02d80e7016e08de00d811d13e2020403f807d196630b45008b671de200c44fa86e31012027c04d8df904b2154c11b89e9062e0e5c5df893518b72e043db8b1d1a3227725b3c03113ea1b8c04f809b16cd30b661689cd010201fc03e8c5b1a01328e2fc8bda985b00c44fa8c2d1966328c0fa886901ae415a651ccb3006227d404f809b0dbe096a62dc03113ea04744f88ca3101227e46af8797122a2e0403f807d01021edc2d48c5b13d9328e01889f51966080465185230605328e01889f519a232ca616ccb3006227d402d801d07ea328c2988c2d0a4e14b42aa80e719a3080436f868a994700c44fa83f50f2a32cc08e8cd10a4e14b4651820101c61a2c372857c994700c44fa83f519a214b4293801d101227e403f807d00b6020477880e70ad6278435c8ca299a300c44fa83f5101232cc66886e50d1636042b589cd067a3572668c5a3101227e44f086b915cd2c5e6688922901332cc01889f50d9a027c04d880913ba2c5c5008dfb13b235ac4c8893517022c744ea8b678402096a58ec3710f712c5e659803113ea1b3404f809b00fe01f40408b6690132024659803113ea1b3404f809b00fe01f40408b1d19f62c5c5008b6796ce276412d8201064a3bc258bc03113ea02043fc8d130a5a0fd4434842d162d344e01889f500b635442b685231a9a039a67dccb3006227d43668cfb16fa280258ec11d1a7614c461687af1b32344c61580b7163934ee00e811d13e22024659803113ea1b3403f807d010227a421685f51a321ebc4f685031a7628046fd8e5113b2) (ReplayFast.packedGroup 6 0x8a48b388fb011245f400f801b07aa10040328067094e053c2d09179231607842f683970d6245842f68c2b0dd20784358820b01c645fc8c8ca33067e28628c7ca3b067e28828bfd13922fd46364958350a31707842f687a7056a0b0c1cb86b10f0e458430587e284530b0c8c5844d0451462e8b388fb0586022400f801b08020194253814f0b4208a4216860b0d9e1e9c8c4c2b5058645128c3c8db20b1461613781dea30728cc5628ac714c225c46718c8aa3033fe4516517da2ce45f436e916722fa11341ea839322f645e43d58017058608a41cb81e10dce1ac48a5517f97aa19ea8bec01f08060ffc34184a122f345e48bdc1a7033e16828bcc01700fe0aec0ef517782d6053a8bad17501a229ea8bac79701a2244c53b8a7916aa25c28b9cad51aea2b4259ec2d716792e6e5cd8796a2e304bc098817101d51a663308698a2df2a6c3308a98a14f429c518516d94de13ec536516b803e006c2d0814f00ca0ffc8b4c459089a1512898d131152d459e3d79165811a458e04583b2a2c3458489c88db19c219ec8ae5161926e1f528afc8db19c2457489c9158a2bb2b1c5528ac5150e456e20a8b5aa2b319ec4d28a4f03d228da8abc79715a62b247178ad6a2ab45443e9515395a62b245678ad712e22f4c4d2514ba272452c8a8905d1dab3b545695151958e1cfc562514f811a451a8a6c797159d452e3e9893711b62e8433d91498f2e2b228a3c2d3228b1f8c3c35143953234d45535141842635d289fcaad0bea2b0a899d133154944f655e85f5154d44ee34e8a8b082a2aa289ccb59158e19845625137955617d4560513598221f52899c5f5157544c62dc8abaa25f196c82e512d894e0ffa79fc5c90ac613dc79f907f0c9d44ae0ce80bb022d1d0e10887430d312bfe5918eb50a3a2bfc28a51298f0e1e04158828f0dbe0b4a893cc1d0a2a13f455043eb87d6118c24f83d29edf07cc7b751258dbe42a2891c2e510a9448605f8132a23f042c2a6511d8aaa35a288dc5551fae038c29484ad1b4a003c88cc1fd060d3c960da81b71e493f5e0718fd6a22f1b343544e3b826e38ea873c42321cd44561f18c94a227005411690869e933d241ac5111820e156c2a3510f98d620d409e45518aa241e2886c2210635442e2a1831ca213040c18d510788520112882ccbf0d59440e35787550eae005a880c4290d5d43fe15a8786a1fb04342a650fb8eaa1d5c6a842998f121e0414c82d2a1f3210440650f797b21e1287ac365169d43ce214842b002a0112878c1730381008600c8015002e008225cc4430972111a877c06907fa149a876cd9d01d2018c10350eb9702372a874c6a9045a027a873c6d90d5543961698da6a1c7159c84b8528883f107c2a5464b80a204bc094864b0aed43861678784a1bf13ec4364fc38e8e3f0a86ec73f0cc22802644c4fb19121e5a86dc0df060134d62dc8d3521b61eea67cccf9177d436e2fa83b5077634b45df4d358b7217d4491892d16aa349469a50d9877218aa86bc5af0b3143563bd876f0541434e2a98544a1a31bb4867c5690f4143361a1832b1415432e1a18a1c9eff195c7bf864c9cbf16941f18e5f1b3143261498276a18f08b418a50c586be0d6c17182e506ea0dcc57e50c383ea1a2a6bac73f1aea26d2860c1f305fd42fe3548e530d5909c613880168ef31de432843898d96027a1c3c389070e01a285ec46d101527265c589c8a1770d0451650b98bfa362285bc41510d942d65268a99146a286c4718a88a1670c0c704502da05a28cc35d8ac4a05b1acc3608a34806300c48165033806240ca81cc031207140d60189034801f00c40074f3580623cd27b5c0311ed52e2e0188b8a972700c45c94e9980623a6274dc0311d3531c60188c70802f00c400b40158062005200cc031003136960188da497b300c45ec4da38062368a394c0310e51229e01888a6986f00c461b4c3b806230ea57cc03115f12c6e0188b1a809b00c4026404f8062013a10bc031042d01a601880689b5b1b446d650b1805a2ae2857c6590d6619da2e8c0310baa174403450ad82e63e4a852c0e32149416632d90589dbf00c400c8edea1571c445dc50a9806208047c0868b095e40ca853ca5f04262af266ec7e119b940de0189036a14b3e4c18190a3853642860bd8394a13f0a7c14e8306a13b18a478e8e4ea13716e46bf4ee18062006477050998062003c3968db499ff00c418c86ad19fe1aa284bc0310bae176c034509580360c6405b8946a1271f64848cce30ff5423e0188017002a006445d44b180620fec76386870d162594258829d00d1423610986bd0d3536166c28538a11713441e88480a1131b5c3545087821a0c724e2c1f51389421600e811295eb1acc2d284fd15e9357e0ce8d5ea10719443ba864ea103196462f507f82e2070283ec6cb0d5141ee3598a4ca0f3107c2a2507385a20962837c6eb08cd419e39f8a4ea0cb0b1c12c505f8dd61e2a82bc10b0105412e59d8c1ca04b16e42fa8cc309f624dc49a893b16762fdc5c08d25183a324429987b70f76402c1f2816308321c74727500181fa020a7f3c0d1147d2c5e58b87b69fc70b0c18a4fa9834a3e8e0d383169f170a3c1694f89816604f27c1cd4918060d427b7c21f04ad3d7e2ac85449bf70f8c6fd4f09845a1aa277ec3a51da722dc766c9350fb5342e6858d7e9d3f))))) (q (q (q (ReplayFast.packedGroup 6 0x246c8c6879714f547968e787bb1afe366a8f1ce5b14a547863738406a39b1b6c8e6432594c20c9452551df97da322a8eec6df0dd610028edcaa90bea2afa747ce8f154902ee3d780baa3b3068c6a840bb8f5602ea8ebca55147e0c8c5065179997a29ba15dc5cf00d102ee05d859d057545d654f84fb155942968bc8a9a9a830ad412842bba14a02ec3d382bb07ea0fbc1e68683095a0f5435886df0d8e1b6c8ba85a323ae19043218d4113fa15340d183b2a3af15146a0c397238a35048e98b8f153e0c44556517992e22a628bac5eb067643fe0bc817b0609429605d91d705761a0c35886df0d8e1b6c2e485d307f6147c292839721fe15148e291750ba6168c852830506ca45e287fc42f0116132c87f51d7857602ec8eac6dd1871474e536916d1aa50aee3d582baa3a3068c0cf80bd0105473e5c78a74a313151422c84ad080e147c2a242bb8576167405d50ffa3120eca4fec2c321fd0aee15d86e7057627f405d84ad0802007c37486cf1fe60ecc1d7915583460c628a2c0d114f229d453e871122a90aee05d82bb07aa174c2e489fd0ba214948a29163233945161cb86b10fc631164d08787052a0a5c16883051b19268639e87d3126e236c5d0879715922b4c56b8c45134136360688a7914ea29f453d8d810e2236324fec0bb095a3d0415d85d50a3e15142e985250b92023404482c3057e0ad48ce91cf003a007c1f686af228a0ebc0e186e900a204cc4fe51cf81760aec2e4808d233a12b42e984010dce46228e6c6e708014656388918d161a26928bcc797122a2e043dd834314410aee3d380bb095a101c618918b072e1ac415d81a722f2465400c51798dce0ad4161808d034e45e430f86370f0d45e615a82c30c16451215dc0bb095a0e4c8bc918b1862101c15d86d10dd647348b1875ca39b007c26e8019034640fc1d742bb817612b420386e70575455689c87b71252248c46d8b550cee455215dc0bb095a101c22c91790a8a0f542d186b10576452e54f8aad06222b5a15dc0bb095a0b0c8bc82bf0d5e0ad415d840707aa462c1cb86b10dd61e1c8a985a322961f8c0f085cf00d20a8465389291246236c5aa87d3068245444d28a3681771eac05d51c9a06e0c1205dc7af0175471e6718970985730ac2a980b70a9146fe5458a37159a2aa48e48a1ca37325c453b82d706e23d3c58e504195aa29a45688c8b147518ee53b9041144d18e625083cf07fd167e6af85a084532f742a640bb8f4e02ea105ca7b14a20b5c1ac40bb817646e41d9808d04160ad415d82c304521a0c31d83f507fa02148df85290b3e02f429f86390c3d46fe06e80db07220a84034463b84521b6c8dc83b3057e0b0c0468229072e47348e3863b0d5e46fa8e3c0bb23720ecc15a82c3011a471a8e6c0bb0bda082c8dc83b3056a0afc161808d04521a0c1cb86b1238e18ec35791cd0606035404283ef226a47128e6d1b907660afc1d786832349472e06c80bca393105477f51c78c1646748a251a5a0c20c6205dd1b90766023447d820b057e0ebc11485a101760fd48d251c595a62a345558acf12e210548e1cce316b5470652a8327144d46e604588fb22f502ee1d7822904160ecc04682bf11f6168405d91b890670b5c41951b98766023447d85a122ee0ad415f82c30d0602140a783cd07de05b4357830523721b6c1cb91bfa37a1b7c70551bd953a29ec5698aab159e294416b84fb2377198470f8970a3730ebc2a68107009e094436d91b79c16287c5288339147146ce2f691b284531ebc11451b58e7e1f6a8d9c3d522ad46c647d83cf010d08a63d382289b03360451f517f8a9e45fa8d6d1ad0b41419e8338a4ca35f2b245698ad7151a2aac5678e7d8e2239f28d6d1770a5146ae20a88b29e771cfc3ed8f3b126d455e3ea893711b62e848ab517f8a8e15146a8810d084a011231dc44d234108a611483b322fe0ad4161808d075e0e5c8d4863916f208a41d982c3056a45fc1cb83af011a46a430585ed057e46aa31cc6390c761e1a8d5c08d07aa1ac48d3913522a5469e36891a6a35317b41ea86b1233a187c8cf87870fc61b9c37486cf17ba1524083918f17ab46445ea89a5136108a60458228a2ff023447d917f0b41469e35791a1879a10b219dc0d114f6289c19d8a3ea2ff45fc04491770a520ad415f82c3011a082c1d7919f0a9e159c8d091a5810a02ee05d8318a3472b5439f8ad0a34300740898318a33f46743c387990fc5467622b84a709f145fe3d7917ea3330cdc18f8a66a32b1b9c8ca517fa2fe46648cdc19f076546668bf83931b3e16828cbc41521bd46562f6860d0faa24dc49a8ba117021e5c54e8ac915a62b5c84d8ac0a2ef02e48bb517fa2fe1e9c15f82c3056a0224046918b0726082c37386e90f0e101c4ae87e100ce45f42d083af0632081c30f82ff020e034451f9193866a28324aec403080e00744ae518b88ae129c203517f875e45e415f82c30d5e0ad41c9839707aa462c032919322fe16828c9cd5f0631462e8bc86af0f4e0e4c1ea8405080e007422c84570f0e1f8c8bf902b0c9d45fe35887a722a617b489a517d80ca019c1ca5179889a0f34201420b8f5e082a8b3c3771495082e8b38229002e0aec03f820b0d06077a8b0c53d085908a60d3819f0b421eac47d420b8f56082c37382bf0576077c11483d50d6207841cb914a8417) (q (ReplayFast.packedGroup 6 0x1b1c36e83d50d6216041c886090d06159c29480e101ae31c47f68315044e077403e90d509de183432652238c46192c90f8608918f1cfc5a88bae8c131e5c48d8913111a08645aa8f5d237e2f9c5ad89b50e7e25c401e82ab2442104c3e88191101e10544638608a4430e74535521f8ace35a290ed21d229a1e5c5698a8d153a2aac39f86612091487648a891316c22d543e8921d0e7e2b445538a991fb22af290ecad515522afc7ec8a9aa43708cc36e83ff0d8e1b7c3d5868323ae1ac490cce0b0c9547d63ea91c5a38a47f28ebd17d05fd471639f8c44a33b135c21751478c16153c8d688fb09a2151211aca77163a2932075d13d23e9020604482330dbe1b1c3d5808b11f6484c36e842f16de1ac434180eb238a08d43ae92190b42183c8ce91470fc61e1c894829703be0bfc04180d10102475a90cc089046a052c04181df21920bfc70591029de729e45398a771de629ba8e2c08b11f6484c05d83168c9729ec1ce91c481d7022c47d9213085e2dbc1ff84a701d515ee53e8a730b7229b2075c08900ce0194045875d242645f48a3860f242216840a5819505fe193c075864b0af5484e0d29212a42f17d452d5215997a29ca881ca7b22064712909c19d0b41484630792110b4145e66a4917914e548460ca8652a41f0384871520d954e237450d426b86ba0d64153826aa417295c62c8a62a4132a645488c5914fd481e71689eea40b2a8c2dc8a90a1f343e40f65201973605946a951ff85ba299a8fdc0b7008147de2dc8abca3eb29dc4c88a62a3e707c40ef4e93a2563a4a8f8c14b010547be0fe82fea3d713ec7bd51e789aa23ea8efc1f703be0a4c18242338f5608ca8eec39f14a9444e2a480b7137141ae8bb83049b7b2ab45688c59151d31fe63f8dbc9de717d46ba4be7868228d2244caa9157e47f45df42338f4e08ca202c3a514b108ce05d83d50d6208cc2f684891de6116436886eb080a47745648ad314722b5c5338acf23be2692202c3d50bda10145648ad315ae2b3c4d2873f17cd10168f5860f0c16101470589491ad2044c18b4405880a019c8be906b1c153bce119848923d617b405d83d50d62100c77991130da6479a8f4ca8f15a22ab41628baf19c61f6a889c5ed0d62444c7b5cf6b0ace0cc2889ca7b15922b4c56b8a670e2226445e989949ed70cc46b48e089de7182c306860f1de61bbc18b8d211aa13bce77980151ed601f418e4ef38eae08b48d34c318c2a185c2a489611aa23bcc4dc4489846602ec35884890da217b41ea91530f2e24544898ba916aa1f543e891fd22561cfc4d28ad0891317b41ea86b10802122461886d32226479e8fb91dd8f2e24544898ba916aa137413c87d4a2271ac418b85ed229214fc8895149a35e44e43cb89151236244c5d08ba9111a2d547ae87d50fa2454482e867700520a248d189a5137e29e45548acd157e25e46568e44a227185430b842f0a9204346908f6a98631ac41ea85ed0dde30c48ab82c504f22c3448d879714f6440e1d28a66858b29f41d28a6884f309e41d282c49863100c61885231b1a3f46181831503b2251a618c59d0a5230c46c68d6901ba26146d7898a9863185430b9113137208ac6d785432205268609989491fa204ba22bc45908ae193226eca7d15a22b5453483938e7e2bca162c2c514e909e613c8a60858b38bc53c427994ca37fc4ca4233817626848f583d50d6230c48ee8459089a115c36886eb0c9e19348a987670ef64524202839300ce168481584dd032a006c00a823304f20b128eed1eb07aa1ac479384010806168403284a7026a357c8ee91e70ace25f436991530f2e245448d891317522e04430821916aa457489792009b0329d453c8d810cb619ea8f3c5a10c9e06548d651dd8a9e2eb2618c6b107aa30c422c84570da21bac327915323f6452679f8e0aa2570e7453a4f3f8a5203746b4902b23ce3cfa622c39d14ed30c679391ef080126861ea86b123e631144d0845908ba1b4437591f723d23634198912b0b464524618512b9ad210141c9917d0b424334895830101aa40ac09849a1988a47cc35883d51e4e1004201806500ce129c256917d0b4204d44d086d323ee1e5c48a891b12262ea45c0886104322d548ae912f15863e5c556512fa27219dc6ff91e5134a1ed46d88a7893433c9c2d086b107aa0cec37791dd0a460c140f0820703b2006c0a7808b234e44bc4d051dd867646b4044914705fe26840f0912f873a47f453d912f14e9311605d8c4523ba019425091f0988b1ac41ea87e3017647d422c84570da2454c6c691ff0b4630c429285d10f2e311448a8b8123ca480e1ce8a7ca3ff0f548a991fb1ad21e5c4898b5523fe480653e8ad113022b528ffc91b043224545d483d521960c544d2820d23fd454e53d839d22a547fe4da8ac4a3fb0e7453c51fb880a0e4c8f7c06523dd47d605d8f2708021bbc0328067094e12b42d08d5f063a1a8c1169146a3e71ac41ea80bb22d23c9c200840300ca12b48be85a11abe151c29191f30aaa47d436990cd23ed47e619a8a52a3ef29ec53383a522a547d6180833aa3e745a420080651e4e47c625691ef8b42357c18b51ed83d2294a8f5c5c9186145262929148a3d32b5c51d832f14d1452689c91e51252236c5d09149134a19ec56981e12165479e04588fa9d2729d45648a4b10663a4c3cb518d961a) (ReplayFast.packedGroup 6 0x18f43cf433b8d9e182c3f086e90dce1b6c2f683d50d6248948c584070cae019c2b98207130a367418b84dd18fe0cea22cc5650f3d0cee89c833b22b2235c46f8b2510aa223c8df8e7d09f628b45538c8b14b50cee5438a97154a465c562414f8fa21cfc91f40eba45e3bb43d387ab0f5e02ec1ea86b108b203ac36e91690dd61df2075c3cf0f4e007c3d587af0b4200741e683d50d6203ac19d86d3029e484c5b7877d8efa29ec56b8ad3159244dc6c6c7111ce11df63cb8f6b122a244c5d48b55091246cc8ab8e2f2265053e0a78063040e1df46c6433b8d620f543d385a1026a0cec9098b6f225d0cee1ea8135201a45dc4ae85290676155418091530f2e24545d48e931fda26948f14fed943a0cd4527433ba35e231c3cb89151236244c5d4821916aa45744d2848881d70f3c00f87ab0f5e16841e6801d0d621a0c1fa86c70dbe0cec3be8089242608c45b7831d01d63fb23bed00d20d51166917801d079e3bb4815877908b23bb4917801d079e40ac3be801f0f561ebc1e680bb2042022c044921316de4634369916b2316194c3b391a7062e08ba8b5c7790ace45aa8dbc65b229e32aa8d9d12b1c5e480a8c6d2130b4204d43d383d5225d1de63bc864ea043168409a87a70f5e0f548bb814f12ba408403190e3022244bc369916b862e25f2897c6b122a6231c18b8797122a246c5d48b8110c20864897915c8efb48bc1e78eed0f5e168400e83cd0d061b7c3be854d0a8a484c2ad900d22ee0c148db477d817648bc00e801f079e3bb43d587af0d060fbc1fa83f30d8e1b7c3d385a1026a40ac358916b0112050c909827b046201a418e84dd1fda1df41b28797122a246c4898b8110c208645aa87b90c760e741ad8d491b621bdc532477d854243543be516b8d6240348bb830524311df63be86529ddb1e9c77650b3953a13ec5554eeda45e1ebc3d58eed0d620f548d9912b240647f432d8711231a19da776c5ed01760f54358868307de0fd436386df249a48748fa8935170242cc53d8ad7153a3bb456050b39c1645ac859524d8bda182c92589130f2e192a925cb5523e949262dc8e66a48f30448fad1f50fa149165fe8a609cfb2a7c5488a7f1cfa2a62921c4fb18b12b6e1958adaa483133426d8786a47f2ff4532523d8cc233845d7498b9372262a91ccbf3247148ee51a873f146d48e662c878d0d3548de1cf8a64a3db47b451d5235873e298a919c8ef0e0d48c60db8a1aa45f1ebc073488793f626fc5458acd12f6287451b8887237d460e530839f2305231e56b8ad1155a2b5454787970cc2231a916c5b91535489e4d28ae5195546165698ff9146d440e46c880a9e4f2a9c5168aa91c7a296a779ca9914562a6c71e8a5898630e7c5334c2ba30a005a073c7a701cd100e895918281cf020436780e68223484c08940e7a44e0204201910301760f5435886e70dd247347938065095a0444073856d0aa6167e3d58c312451039e29487ab1de6167c30a85ed085e152461580e7020e2664068922b926e338431d4ef38f563bcc7eec4dd01a2457c5398a551fba29ba779c7ab18630c5410680d11de52636046898c82231b9c8e686e9095a019c0328f2707aa45f40888523060104467c9852901ba48ac2cf86170c2a10bc2a48c31022148ae3d58f930d620bfc6bd83152453488c8bc848913321cfc89e522389ba24dc46d8ce10c7626c44d29222a44f020420192258aca2de2911ca61074a460a8fbcd7b23ad167e2cf8546a3ab28d41998a4ca29f2b9433b44038102440c3738402a2071b6c040423384662a62820d205155908ce8fb8ad0810308cc04090410ba64752820c0810b4608cc34186b10dba1b7c61c85250b92410453d8ac114722b5c7338327067e3b42733ce67171d41062e49040a14f10245ad50418b460c0c068879714fa24545c086089ed70d0451d4bad971e300c6a446098f760db462a8a3e86630db41bb8a3e84ef040c6a840818f4e08cc35887ab0dba1b1c36f827701020cc48a344dda082338c26e43318c12382c88e83308c13182488180eb8f2e246c489821916aa18ec0758e090e7e26d457987d1242e429a304cf6b2205020613b82330dbe1b1c36e80810f561a0c3588609175a451e53d8ad314722b3c533873f1916338c5794bad8c720ffc0328bad094e019c85985ed0b42357c2a6842f09b2453a859d0b314c60cbc51a50b39c121cfc6be4e09946e0cbc5324bad8c1616848bb8d5f175a156c8598a39067e287a304c6b10f5608cc36386df04ee18247048fed94f62b4c51c8acf153a299c55582dd1916198427d8eb28c1308cc36e83ff0d06475a13bc2330d8e1b7c36e80810f561a0c05d86091fda451c19d82330f56182436386df0d6209dc53d8ad314722b3c39f91df9a9224dc67089b5067e08344048a1e84ef1ac43d582330dba1b1c36f860901761a0c0408fed228e44743cb86df0d8e246c489821916aa26c413b919f946a0cfc50d42778d061ac439f8b5b136a1f44204820d0bda15142a690fd0a4601048ef81df04ee0af404682b1233d486e55e898114e53fb67f6860b067645ae5ca87be9fdb0ffc032863922d616846af854d063a10bc04682308c1308cc36386df0dba02043d580bb0d62486c304864b0f2e244c5aa848922f21cfc5f346098d621b74363864b0d620f5436e86c70dbe160491186230dbe))) (q (ReplayFast.packedGroup 6 0x17ec57487eb1f7316fc1bd87ba842308443a587fa9e53127433b4cef97022ea438d8fc1215d200e01e803b0d351de632c8915175221ec4898b551236086446c8b4b17022d843e781910ff61a5c01d84c51f72207a0c2c7ab03091a061d087d283c70dfc401418581d61bbc358913903c62b1c51b86810ef246143d3891316aa2b5456687d10e962f6c4bd89bf13f610cc48a891d17422ea45c08d2513ca02046778abf195a06146c3c5bd20a9061602c87eb11422ba427281850c5d33be2b18d8681031ac41ea8cef01011de651b8acd158e44e43cb891316aa1de44d687a914f11de63cb891316aa2a6c56a87d50fa21d2c5ed897b137e27ec48a8ba91702279443d802f920600ba340c1e3159a03ac5638e0b22721bbc3d386b10f2e24544898b5515aa17b451b86b11e521a0455f85f515520cbc1a28a651cea2872340c5630b921a043bc4fbd8f5e47f2794c91b043223645d489e517022d842f6897b137e27ec54d887b065e0d145328a1d1f7a2e747dc8f2915513ef64bd89bf13f60e5c3e78b950d2e2aa42628fb98c0e2ba43f58cd98b863ee43dd487b87ca1c6c33b41e381d61ac443d8a35158a078c66c8d7d12ee26ec4fb8ba9170241644d28d7f1956079c24c81671822418a0f1cac522721ac42c08797122a078c6bec7a715a1078e388897713ee2ea45c088ef20b226946bf8cab050e078c24c81671022016442588991afa2c54384874706da09a26bec4c11f7921ee358873f22be0d048c48d7c897f1f4449a88ef170224dc46d8d0b20b226946558b1509320a1c0b384bf10f63ef28c4d1890f2e1cfc4898b551a921ea45135189939e253c51d879722d7245448d891317522e0410c8b5520b226946bf8cab16b623644b882870932059c7b8516997522e0483b515f81d63cfe1a08a328d033cfc293467389ee155c326464b854a1c2a1c9c54f0a4d03ae3d780eb0f4e1eac34086b10dbe1b7451c8393159e1eac569873f0f5e29ec8ef864a87272b5c1c98672a067475c819514586820d0c50340eb8d621b7c8a287af0f561e5c8e2891316aa03ac5f3515994ee1cfc53c5145a28a1ebc8abc341144d454e6a48a6ca29b352451f514b91e624e207fc0ff0081452633186969c971fd44508e4aa28f0dc416b83569c97110c222849309cd38262e4921e8c770dcc1ba834b1c9639121c9d1470f2e245448d891317422e0410c8b550c760e4c7048acd14c60b741d2836d1e9e1ee2704ce0919161cfc5ad89b512e2255c4eb8a5719fa104c20783a914b6281417289070a023cec1a28fd714151a063408080872728d451b8393144945163cb891316aa3522339ca390ce62942897ca8f20d729fc2dc8a849ddb2a3c20a8aac9dd72d54599913d12e2476a5e1cbc30fa53b7e00a8ede8577172c15d4d878b92149a6b5c5270a5a038c2be49818e9620523bec73f1b0d174e0338d6a880f28c455f8c8b14bd03ae4b88341146d039e5678b5b15a502ee04086cf0176039c2e98081095a260420340e7810203ac05d84ad07aa1ac43d587af01ce0f343639189080e1724369877c880f1b4420349818d8e02063d38081017612b477680bb095a02044c080eb080e45a42d183d50d621ebc3d58eeb22a540ae1bb8a50a04317d45484981930202ec25680811dd926063d389809fbb29e453b88ab14a926063d587af0d0602ec35889811fba2b5c5688ad524062cc63cb873f16612606494892317422d543cb914d14f626045694fdd8b46182465382fe9ed728b45538aa914b6084c34c4eeb9dd6452a7a0cbad14f53bae77591d29e7728ac1098a588a3f31545274081810202ec2e485d30a4a03ac25685a307aa1ac436d86e9239a3d0400f90d30f561ebc4a39145238a147a463c659175d147e7498609180645e2040c0bb0a3e03ac25680811e763d042a24081817617242e985a307aa1ac479d87ab0f5e02041f691af118e1e5c48a891b170208643db915d0e361c448ed91489e770fd49174eed8db647826c2ccfd082a36126c0ca29064e295a5c2d2310c552dbe561859f9cce29ca2cecb8123c90cee5c2879681d7167405dc0bb245e03ac3d587a70676167a4aed177201a0c022cfc3cf003e1ebc2d083cd07aa1ac436d86e70dd21b3c2cf895d080e462c044921300ce08c45b78207063a36048be82ff1fb939f653e8a8f15a22ab45618a69153e10542fa82dd21bd36063f092108b3f1b3c37486e70db60f3c00f87af003a40ac1e683d50d62434c6c0859f0112484c118831d24523f746cec56d1ad1167e36786e90db616843589177201a46b4180856d0b3d36062b287788ecf44e43b34bd594be16e452c477ba45a2afa3b3c8db19c219dc8ae433b8f4e48bc3d587af067603ac37386e90d9e1b6c2f6801f07aa1ac43b3840700ce45f410382ff23ea034449b88db1b011d9e05d922f003a03ac3d5833b0f5e1b3c37486db07aa1ac43b3856d0aa6261418b92288ecf03ac05d922f003e0f3c3d5833b0f5e1b3c37486e70db617b41e683d50d62367473e879f1ad20c5418b87670ef608c4909808d23522f549014e7d9cfa1524749810717a93a4e0688a7c97ab2f548fa91fd17a646ca73ec63d22be24dc8fa4d9da272100c4cc84dd126e488c46d8d6922b10cee3d3922f0f5602ec07587af067518f656a8a8f15a22ab49018f3a86771f8400f801d0676) (q (ReplayFast.packedGroup 6 0x6640d18130a39b16e454c51c39de20dc4847426d870209b2654c6590b721eec49488db10f6248c42f8b3b07c62c8c61685150a3a1c743c884ff06b20d5c0ad81cd195146e61938a66a36727dc26289dea3132a44551909b155945de00b8019119145ae8b58a868ba3105c3f641f78a5a251c18181f70ba11dee3bd8ad4a2d72b1454b92431549448e53b8a6f14d645b462c499da3ca15ec898899d0ef5440e5689243153d43565658b23153d4316547912f2399427e3158fdca1030d442bd5077955a41045c78a6ea0ab04040204fdd971e29ca57dc65916422bec33b4e5589f6383c72a4f91866e29327bcc57101be06fc6f64f719ce620245ca86150c2e01fa462d09f0ba1171e02c88c50b8d3ce60b8817306013c165068b8f14413b0605580ce9c1315ac6b44ca998d6329673f9123160109b613681f721a9310e2d187ba95ff0b5c42a49dd89f629624c0c0191ef11de600d80e881cf1e9c0734773908e0a9225fd12b12e10a1e53982d71491061654085f5150903ae04c80950c61039e07586b10b0206143d582871592039c56b42878d6206143d587af248d06ce4af89df15161cfc3e884bf2385060e14387b882c310542d185d104fa06cc49b893512762fdc6708b811a4a3ce429c87bb0c561d2c0c181608367105432c87c90fa21f544c88fbb0e96192c40788b1119e20c4735862b1dba06cc722464b97522e04270830c8c7726b451f459d9e5a0e8c40a44c58132024c4f3841508891296270878d07bd0bd617a8518861b0dcc82a4235982226b20c2c0eb030a2b243d591b283970f8c32c918d0b7230b438e830d046a24a449188db1676338442f81ca861b0f8c32c8937126a236c59d8ce110c2072e59181cb0a290c2e39e8c42839720fc27f81cb039a1fec3e784c9218a063476042f987c619642fc85fb231a16e461682f90e3a24a446d8b3b15fd0be632c837d03c631ac40a874b05f2239449a830c85f30f8c5d48b6115fd09fe28e85150196329211ac5f90bf63cbc82a8c6b13021f4a0c2c0eb030a1bac11c86b10b021eac89c823513e626dc5629151150e2b1c3cb89151236244c477821916aa26d45ad8971055613144ee840f03222064449884519060744185821a846b1eac0759139030a1bac11c86b10b0208d44e38a0315a22b5454791a30f2e245448d8913175223bc10c8b55136a2d6c4b882ab098a277420781911032212444988451906074410d83a5054a1c5413f8678846b0be43d580eb030a1ac411a879686970e048f74235a27217b437586b1122a244c5d48b8116aa02041a5870f0ee63e443db85a3046a1cec25285a10f5e357c2969177033e0c5c3254235922a2e04387863b0b3a1ebc11a463b8f5e18ea1a5c915175202045c086b10f5e1de4654859d0e2208d611a891517521c4480f8b811956244c5aa88ef0e7e45ac4b887070696276a654c5d1122a2e045d486b120ee32a21b9c71d06e61ee2654c52d01c6432a3bcc6b10dd624545d480810f5e244c5aa88ef17022e84168863b0b3a1c4482c8cab03c20d94150825d0e0e419c3e791b88c7709f448a8b8103fa32a431d464b86a23f7231dc91316aa246c10c8915170227ec4df897b159a29e467788d90c76484c2fc85fb1e5e202a31dca8b159a246c10c8e090b92013c293854f155210545e2820d04a1167619b8a4e85f31eac0759139030a1bac358858105f225cc4f989b7158a45445438ac715962a5c3cb89151236244c5c088ef04322d544da8b5b19fa25c415584c5081e06444ee881f1092224c2dc8cb10f761c6438b863b08e6192a17cc0eb0f5644e40c286eb0d6216043d78797122a246c48982f9175208645aa8983138e280c5688ad5151e2a7c53e9081136a2d6c4b887e707c6326c38a8f0485f344e411c8915123648645d48b81111a0be489c89151752486443d891316aa246c10c8b8116c216748c492130bf217ec797909b1962232c4fd89bf159a1c74881459d85d224545c08ba9243244e411c86230b3a41646558d7f050e1de22cec623122a2ea490c913915161f9c62f82890b390be617c8f710b722a2c5278c5f06fa4842909cabd157e25bc4f7916a9ee31c4480f8c5f13be45ac5444f058556072c2628f7124263c122cec2e9227208e448a859d0ef2486654c8a9b13c6258c8b54779922a2ea43bc901f18be277c544916b15151de62e18915175221ec4898b551236086443087110f6a27ec4bd8acd151629e4635880d0ef22364591884710823d4c0f682e306ad484e7509200a4231c4438d89fb12f62a2c54d83e30b860cf43f58805900a227402484b885f32ea45b08b811afe1eec5458a9b149e2c8c1f182f90a39478689891ce9d831e44280883f039607343fd87cf0e960d7c1ab880f02ba3b028efc37d18d54626539895b133e276c8c48a76a3af063440f51d3971e29da8e6cb8f14d542065688a8f21022a7a486c9190b7224320c2c7a7030947166738a1e830b06143d591c481cf2b3c569873f13fe25fc25f87d119c6039a8e2c0eb159246ce56b8ad30e222b3c39f8f830f5e29ea017c3a1005d46be3a484190d2d46a62728628a34f083418a5197875a0eac76f518d8e3621ec5728cb0a31727945729002a313245448d8913170233bc10c8b55200623647e0515f81a229d2770c0151dc1418e27984b2a0ab3cbc7224fc18bf2) (ReplayFast.packedGroup 6 0xafc8b14c538f56100a3b3ce5b12b6276c5378a7d22da29d42fa90250c121f445df89290e960e8c59d8bf71eee3ad468c4431886239e43d044318b46396c73c87670af2314c4ad89db14de29f453a8a0d0bea40947d28999086218ea629c5790b46396c73e84311e8a19644f2c5eb05ae314c92945eb948a45dc52944318ba6428418082ff02f203a42f5801b003a02dc25684a9040e0c6418b8243057e118c1d9808b08611d9e2ba82790aea168c72d91a70f220b5c4f28a4514961d9c52049e58aea174c85085a3060202fc28b88a316762fcc4948f9f110f1eac4ce4799910e279435a87989cb7465453642f9a32646ac72d860912522cec4658335131e283c4e586b505f2399a929caad227e3e945104c538c1224a443884fb18a5469e8ca9253159644ac8d35253a32a494c556913f19862a3a929c39d234d49465368a7d14ea29ac855923f8f5629e28d5ca11066a290a73ed195191639f42ba91ab242b29a48f4c329144146ae4f291ab1cce46fe2fa8329142546ae4ab89d714b640947cb50498cb20f8c7594e7d9916465482482dd073a469c56586591cf9469e44389e50cb20f8c35a8eb306da13ec4b389e7135632a28caca9f22ee2a4271ecabb14622afc71e8a5e991729dc6458ad0a2ef17d473351599456426e19f8a1084f309e453a504994ae296c3b38a609f931af45194f9fa27e36f27afc10d207d3d165258f43866a2862759cf450a2939e63d381609643236c5904dfb9d662eba6c6c5c90aca149a5f2cbe50d2d36168fd8946858b0c5c07682c4996300548bb4c9783c2325a0b0c7ab02c1322e89e8e669343038c2b689a0990f15cc3cf4bfb91ae2c8a5e7c3e306020bfc05f81e1179d2b960ec804293cb44cc7334887a0d60614733479986da0e743b7896713ce26ac6548a908edf10545fd427994de29b45358a730af61d9a0e8cf431459058607386e90db61b9c35881610f321dbc05d81d114ee28d45628acd15122b441b68333244e29341f18a99067e2b7c50d41d181ce05843cc86db22721b9c35881d114fa2b5454791a31a9224dc6708b5b175e10242a28aac83a305843b780bb01ce1f843cc86db0dd21ac40e885270b4609e42e3d1e507c3248c5aa830d89121cfc8bc4279a1a610248f2892919c22d6c4d88e752461058607386db04f2171c0b08a77158a2b345688b7b227a36320b0c5c704f2039c36d91390dce1ac40b08ad5151e468c5bd913f155a47a45d78d85043203b449c8be10fb5058635880e70dce1b6c37482790b8e2b9489c858116f6322c6438a7912f626fc4fd8aa9157e17d43e4816101a2367455485f5082a28dc4fd89bf12f628744438f9f07c2235c49189e5061a3cbc5df8c6b126e2fdc6708539042203c440a4c878b021ac407386e704f21b6c2e38ae522722dec64587110e7e3e0c6434c8b830a06ca643ca6f175e086449c921497db45a44728935136a2cfe6b1897095cb2b1c3cf8553226645746718dbe8b8f09e407386db0dce1ac42e38ac5157a2b3454c8a8915a21c441f1864ba1362b944ca45c781ce1b6c13c91390dd21b9c358840303a22b545478acb2406468c26e8e9312e224dc49a88db19c22e0459188c72312078475b87be83a3039c36d86e7080644e437486b10b8e2674494892311b633845aa8beb100612fc0e88a8b244225c20e8c1d114f227ec6cd8abf23fa32a225fc4bf158d122e8248aac83a30f8c388873f134a37ec46b88df161a00f42048413081e2c94588888f125615144da8b150e0e32c42b081d1146225bc539848b142d171e2e3864b15162a1c835924f030a342a325d1390c962a948a891332091192e1f1864b15522afc3bd87678bea330a325c7110e7e1d9c8d5892920821eda2e3d139152a2a44536896313c6269c53f8a97249a17d465e87c9126a192c929427981ce09e42e485650c9a149c3b880ba84f3039c36d86e70d6209e453b8ac5159a2a645448ad107c6465213cc0e70db61ba437386b10b0209e42e388b38ab21e7a2e3c6232272100c59f8aad15aa260c5018a8f159613ec20a91a307c622cc34b87130e2a23945b085c718392cfe59f8a8b14d6322c5434b3f880644e459f8aa522a2457489584fb082a239464388b6967f100c89c83e3167e28dc55491fd24a62fb43cf85730f7e46fc0f08fc911112fb61999066967f1c4459f8a6f24aa3e0a59fc3e3134a235c592915a88072a7c5368a9b152e49345f6427981ce1b6c37486e70d6209e47af840909ce491c2018b3f151629ac645d24f17db1c447c14b3f880648c41f187111cf1139e52c8327145509e613c8a81155a2aa45488aa524aa0f8c7b58bed1349122e7208ca50916226c27342c5a34e3e3a13cd1391916456459f82c5175e239410c8ba904f2494427d83e3247e213a928c40514d9171e2e38518991744e48ac9251167f28a45458a7f14d6295c27d8b3f191548fe53082dd14e94566926924f22b21cfc27d8415146e48fc53252558e7e2aa2929d13924a3239c5d7524f8e7e2a2a926c73f1535491e51d832714d1171e0b285c681eb03d45e2523f85ba3acc8464f4985ba0db41a883991e913a167428aaaa46329941938a36a45f2afc0db8a1ca45b0804181522986562992911ca6d22da145a90ec3431411486614d816d00d1318652c8a3d18c2282a794c4991e51484e0df864ea423)))) (q (q (ReplayFast.packedGroup 6 0x29dc8548a55144e0e7c35e922b12e1375e73c817901d21e842b08dfd009e389c3d58e7d0b723a746228a1b23a60db40db833f125e28d43ff8dd69d3b39e40bc80e90f4215846fe804f1c4e1eac73e90a9136216e474e4eb7a15248c474ec73f175939f65368a99152a2844926836d073a35240db893d067e1ffc5158dd7877a08046eb4e2781d239e43d085611c4e1eac8f18e5b9a9e396c61acc35142d396e2dc860912462d547f6873f229a2eb48c94e2781d239e43d08561235531be2838c6e9aab07ec81a4ca9895a1a1a202ca53063e29a2074c40501d120c62b9879a8cff1cc434345d1863e355229bc32914190a1e14a878a81d305e40748ad1153e2b0c55684fb24061dbc54782870a6e29a2143c0e915862b445568a7d227e26b449b8bf700b603b454f84fb24061dbc547828702f239e476d8317063219fc8548ff28a6f0ca476d8a20861b0784183428781d22a7c55684fb15a22b0c4e3898314fa05e4335858114a60b5c89f9203135a24dc49a8e2717ee21c443085bb00b6198c3328833015a3a72074c2330ba21eac0748a7314de17d41868b37224503a673c81790ba20a1c3d5858101d20c243d08579023201e4654896f13de2a8c5428abf09f60c3420a873f1cfa24dc7c18bad05ca2fdc38b87190b86490c29b87f30c0e20c407c4ca98b7232a492a8bac995339e427d85b9195101e654a8a9114fe0db41ce85f5061a1dbc92589350f22248c46688611cb63cbc735812100f103a63d580e9192a2a8c52f84fb05ba39f264ac5b9192a2e3c52d83e10e460c9c7c08a2c992b16e464a8b8e850f174472a8e79050d3956539857b14de18242fa892917ee448a143c5810f4216f472a8aa3050e13ec3d58e7d861a2afc48389349cab16e4304892316aa1eac1864c9592462d544948b3b1fb20f543438723061916f61b68a951522290c72d839d0bea16fc2de8079177e39c4140893510c2451a074ca951522396c2fa85a301d239c409a870f17a7168431c868692a307ec58c45d182f239e44a88bd30ba215ec8b687ab1951322e53785f522da276c4ad8999126e24d449d8b3b17ee2e046929223183a14cc3dd900b092610641bc909c8ba339e46e18e7902f225445e98c950cfe1eac8548c8b157e40fc4b789b313de2a8c330873f243603b427d8f83175a24dc49a88b70e321c5c2e18bf705c60b9440685d10a6d32a663c830c992b39e40bc895117a62dbc645832914bd322e3d585b907c22e3a5e9cdc3215245624a8c17912a227965368a730af629bc51f85f51f4a3b6c506495182f239e46e191ab16de30d42dc8bd313ca1c8c3c6868707aa254261ac33514912f4e2dc860913ca248c3308b5509112dbe50b8a130b7245da4a8cc950c11253652c83291421232e3f08ffc907f102426f845e8ba7293451a83391435171e33a82fa897f07844a8417982f2101673c84038fc21e7217cc1211ea20d620e5caad227e39520bcc179039614c45618a7306da2af454a8abb1cf21e843d58c35157e0f8c35a9226839705e45618abd0f560c34601899c82f305e40e582f9149a0cd450d8eb7063e298a17cc1cb02f239e417c8a53066a0c3c51042f9839605e473c8c530f4216e43048929167615742b088cb1e8a0be44cb89d3147e29041ce8ca88397072c119c2331915072e0bc81cb14fa2a7c5658aad227e294c32c835389f6097e4d68e0f1269072e0bc8e790b021e8412f85b9039615d47a2865913ca1d9c51f425f94da2a5c5488e5b06da17d42df85bd1ce21c7403c417982f239e4174825f14ee25dc4dd8ad115322b141198c4523a624a4495892311b62cec4798b55177e2a9c3d087ab0aba158405c9139159a2a2450d85a10e220f8c19f846b0e1219f428a826304ce20fa12fc1791cf2097c3d0855d0ac21eac89c80b90b4225342a6906103c2100c1a98acb24062a3c56a86b512e22f4c5914353933a24a44918b3b16aa12fc20185b911960d4c53590ab14f10d4e2dc836d073a2eb44b88e7c817302e4180830322fa486213cc29b00d1097e2c0827914fa260c4e38a03153e2b2c556913f2406196427d89ad126e24d449d8b3b17ee21c44308d251c2e016c29982dd05c60b9473780ed082e1064534831706321fbc3f682bf107620341d98ebb06d205fc1ad825f103109e613c85b918a501e64b189e300b22284408885318d620d482085f5135a24f43ff893b1a4a24d4430893717ee0e741a984330aea45645088239036e18bc1de84e500f20b2a1a9d041225e482420a87911e0e14e213cc7ab0b8d072e13c91a70f221e62074c5b917aa101416e8bff06da0d4a05cc0b902d603a20bcc5d32142168c2c0817903962b0c4d989ef15762a545398b6f1fba19641b6839d175a132449489230e962cec42f8431161e0a1a218c35910e2063427d881e82f339e42d18c8b02f20c3c6a741798f42174c850855d0ac2286c0bc832914c5072e73c87a10862168c2ae9251086215842ae85a30b023e7c7a282f9235603445208a5312a6265c4e982390d6a072c7334ca986da32a27cfc5d3214210c42ae856102f23e7c8b1ca6121fb0ca450c4f9f8ba64284218855d0ac205e490a84310aba0e7462985a306da2e3c5d689290e7e2cec46587ab1cfb493c4df89fb19531ad46544b0f8f222c3c1804179860205e4074801d21fa04344b0842f0632) (q (ReplayFast.packedGroup 6 0x125654586bd146d0f2636d8f0c86a706c431742f9807a00e401d8f8e858b15d45cf425f8c4e18aa119ca91152a2a7c52c8d1b17fd06ce0d9823301d229b42f687a714ee29d432c89db12b629bc4cf8a7d110229ac9218cc30d6a22c45fb85c10f922e0449b9003005e1f520d9c1b304671f845a241b3836635f456280e90bda39c438887ab159906ce11987a701d217b40d98aad154a39c438887ab155106ce074825f0bda06cc3c786590cc22b2c4f989731cce39c41ce89ad0b82170c49a8b8110c2048480c41b384be03a4306860f0bda16043f082c50f3a321c5d586b10dce1eac3df81e11c6e18f49258bfb03650b161ce84fb0faa056449b902314d22fdc73892430e1e0be452b425f8f4e314a119ca4501d2290c307860d1de229342f68eb11ce21c3c31d82f9126e29045fb924282b30b7471040a58b722d845c08c071fb101e603c8ac104be29ec5678aab153a44dc11980a502b108ce5559137153a2b04266815880f301e43d3823280f30b14330923f058a097c03c40a58cca198c32c878d06da16e43dd8929125a2cec5fb8d251fb22e4464892431d723a2431480a5092a389203cc65901d217b44c68d9f06a61e9c03c83c90db6213418a8d55215208c2426c65907921b6c330884d1f023c1c36d8c95248d0f26565924915750d4e52187a707910b1612f82c514ee2a9c54c8abd01d217b43d384cd15a10b16074825f058a28fc1a98a6f14da29cc8b687a714fa15ec4c68d9f062e03b475387998bd622c21a9ca5514de29b4539916d0f4e29f42bd839f0ede322a162c25f058a0d4a2f5cb61170222dc6538b0e899b16e427d8b8f125224b459d8bf710e234945c88fd919223ae478f82e505c639bc3158b01036e116e41080cc858b03a43d3898d1b3e17b41e4845b062e03b40d28d51099a136c1628aad1586480c4b4805a858b0c5c0768315161213ec2f5853511622e048628415058a1ac435a87a10f3215e46aa8125245a08c22f5c4fb01da1b9c3d085750a6a418445881d9170208c41a882411ec1116e2f685eb08b624c63738dc288b70e7422d8aad15862a3c27d876e88b72c241f082dd08b517ae90a8b6f161213ec498845b97aa399a1e4ca4914a616e42f5435384be290c3d380798b020d4c54b87ab0db62a7c3d080791db6456473e820108b640cc64643538cd6314a12fd1bd03af488c2f681d70c1e18341a9825f14ee423c32c866114ea29e453683c91b99097e3d3878f0c1a183c31185ed0b02097c75d897713ee1fe456882a3188a399c73887d50b82170c49a8b8110c204848a388111096274275dc5810bda188c12f8661110237363d591fd155237345454e37a2562a945438dcd8faa306659b9242909b1c3c3918e7115a90f2639182f886a7488c2f683c915322a9c1a98a768793488c0eb860d0c1e17b41e48a6f22da423c53685810f4e0a8c4ed895b133e29f44408a6b082a490c86f8bf911622fdc16c82db16c224dc1ef87d51b7e0e8c3fa8ae911321fa423b83d7109922062b787e1174d0f263d383c887c313ec71b43c9a446075c2f682d70c46160412f835313ce259c4d58aad1cce0e741b385c10b8626b449b893510b621c45c088610a0213fc287812106ae0bec40681cd0fd90be63f086e709ee306212fc2d713c6258c54f83671cce0e7473889ad093a24d45c0886105f1075e91185ed0b02097c3c6878f07c226ec55e8a9912ee2a9c53b8367188a26b480b8937126a2fdc4308ea70a660d641ab83c91d8a3aec0eb888087c319843c687a705d237343d583e115aa3f5455f4799959644c43cc8aba9b9b29b45488a9501a246ac1ce8dcd0ede29fa2dec789095712ac3c1425fa44616f45538a9909f629dc2f6825e9cab2f2c3db4dcd8aea012c3768e030c3e06940cd8dcc9a33005400c80171209279618f8767866a282a2ded2230b7a1d9c3d38a7c8ecf488c3b385bd0bda1e9c1a98aac8ecf16f43d38a9e8b7b1ecc17485bd14e615ec72a89e50ecd16f63d585bc96131ecc8208e668b7b1ecc2f682e907c241dc4ce80d10b7a2c246fc45bd8f660f844ce82e901a216042de8df896130b5c27d8d1910da105419a8b089beb15c427b8df4a44703a48deca7b05d20e743d591bca433032c2dd8516a2c3032c28b4ea989fa3aa2792c0271e49247e35b891e9ebf006c7af4025812a009286bc6231849426636e9098918f1ad4463509d89fa435a754c0271d51189e04a86269e4b38b484e491fa03e247a72fc4fb1cbd2fe620c8bf8804b0094792503d8d66236280bc5bb202d084635b82108e8719843a14d998b4a36627cbc3491f2d3a6e1168e9a9bb313dc6ec4e99845a3a62807c4d722c10f3e292903c853f0f3c8074031853e00c268cc2d70b723e6c62a46278362189c68c45f78bee48360d8862aa34f17d46df519585960ef28bbc0a704d544be7cd8608a15729047f6c335141d3a1e1ce8d491d0e20ca74ed20d14c503a63d380e89c4f1e2c6fb84f89b9320d409f41799b922a42074ce7901d22d7c0bc44dd951e137435e8a3a97a73a7453541799c4e03a40bc8e790f4215845e98a211f3f42a46ebc33f14752f4e73c817901d237f471387ab0f4215846eb8a73157a2afc39f8bad1f06168c38780b917a53d468548f0794be0c9c5184dd79cf205e407487a10ac2389c6eb8a0d21520cfc5134e9d94f2) (ReplayFast.packedGroup 6 0xc5c05e917b01b212b403452ed97561d847c0419582e606540e152eb9a9247743e952e98b4640ba973d1ef00d14b965ee90d295bf15b456f52e38aca2ca2970c20300d14b7e00f81d9217d4b763968d588827103c2098aeaa5b734ec55c8ac30b4a2a7a229c45300a1107e308841ea5b31974333871ea5af3dcc16c871f25a719a445b4ceb881233aa127c0e30ada2b743d08245049e0c549698132a5ab1b5c9304fd1824a3f42969d21124b9325e64b85189e93296c7a48a6ea5a3112c1ff842d0a46351a457c767090522160d2861e88371fd444284fb1d1214cc457800b0835301654f8aad1572169460252cf8cb21d7a966c6b3196e2d445e252c9a5964b2428b52cb89fa13ec55052c99a76169455c43eb83e6087412b437f883a0faa178cba920b207940f58b810cb635fc6558f2905e20dfc45b880d0a1638d2963c0a902c62bf2223c0e50ada42b409942b788aa1a1c04682b7088e1e0222ac6871bee1e2c223c4551cc500964548b61111a233c22380250c614b164cc8c030c114b0e1748608a0531f7c81452c1a54e2a7295fc329143d4af610186889b8b13ac6e24d7d9aa235f295dc6cd1f014ae638b87191019242600c8015002e242295bc5710c994ad632d8f9aa567006493252b18dae1e72957c7310f0949d65c08861133a49d20eec1dd045d4ab609f835c852342a45154275852209d288bc225222d4aae0818316830f00f401c818713554aa645b8c1697370f8c5cd52a7951a0f8c5644aed952a2bb455d52a3a54629ca952c32b14b14a8e5618a5f157e2aec3888f48a5432c6c0ff8068a53f0da43f5486d8cb621b294ec6c923f94a6e01c88aea5330d445365297a4ee2a2494ac6bf158949b636c926ca5272af454a8a8524862a8a948ca9519222a8a947c04b09b94a36025904495b3466456c8a50a1871b94861467f8d9619fa945c1fb0d192c4e5898b14893312642498628a5132b5432d8acaa50f10741e94463809a118a942c2b104e54a0e3878f80a5032a8c4638abaa4ff1e441ac527d85a207f412d527b80a204a293ad27514a549e60fc8688a4ef1acc35c8a8681ef32dc07b90ae853b0b4412d829d0f0949d64198a7ca4e72b4c564871115ad49c635f86c1145149be20e845ea4db088c355526b87a21a9a934c333140d499e0e1817102ea14a256fc0d70a5523162b68d6901c623142b68adf01761e8264eca5f0652285a59cc6e116711d6e3ad8c9ca4cb10b48fe5263963239a4102806707fd49861128cff1b65497e3b383d123f943b68768946a4bb3ce40e1525b884e1a9a92ccc3d002d344668887d0a4af1c3c71c5253873e29a2928c4d709b61a9a927c2b705661aa2925ca5f24930c7c5244ebb94d22f5475d523fa3fa01fc10b86a8a2971c148a587d2a4632a4454a8bff14b148ae89f8ac3155a29a46948532a44f010c02286ac93ef2a5c4fb8aba846708cc5215223952e2a948998f1aa3fb1ab465f86a68ecf135426886a68ba317443b34cc78dda331a8ded24f15113f263f086e9106103a603c81b30c161ebc0744e1f8cc21c1a0ebc2d51c3d06ce03c87950f5e075c0d94c2998522a1c7e48ac4a3571f5460187b8a2830e7c6ff512189f637ea86ac2970f15427e00f8e689fcf0b446fb49dd93ba296a7a8c20306093ade8118ee11cfb0cb447f4905a49a2a6246ac905117e242446a89110d7a450272dc97b137e27ec4054d8192e626dc4f9880a994f15745cf4bd3820e329c5ca44dd859e088412c40798f5e03a42f680791cb61e9c7f390d51b021b6c3d5830f233e013436d8dfd17a6137473e86db1d6e16e47a84d81a37a1b9c0288d81235615844cc893b1a4a24d45c089371676491c78384e70b72473c84f83e30356448428e51bd861e46ae4a689991276349449a8b81248e3c1c782c5b91e0a06dc84f50d59fce396c3d380790f5e03a42f686e9238e42a44cc87ab126a2e044ce92149e3f2b4456586591e3d3f9e72d87a700f21ebc07486170c2a17b47f387ab235644e48de87bf03c23ac429f87a10d621b9c8fa8937126a236c5c0899d21aa43128d5c6db1aaa1e8429f903e9fcf1ba43d0853f1d61396e03c87af01d217b472d87a72356471c0688fe7063e29528e3c6e9061d46ae8f18c35133224d45c08609229316e48d5508f81a2423a72dc7af00f21eac3d38e5b0dd2452272dc7af1d2601e472d91bd8ac23dc28a4c30f23c6396e72d91aaa1bf3bcc54b4b7f86ca2dfa819c78b0f020adc1694407957a28c435e8406a02f1c445274fcd821e35427d2c76714793e3e3dd87b90ef61c448984f1f8d6a2c8a78cc5b90f6e315428f87111495053e0a792350fa93aee5348c5514793ac618c807f062d38de1cb89709c5b0eac6904e25a38e2d6a710cacd18ea28da6e6c62f1b872eec6df4db583fe1a226bec07d0631346e0838c14994f01fc18c4c958082010c18c4c8d8cb21ad45e74c8b8b7217d43ea8bb119212dde5bb8dbe98a72cec438851505c20b7c7e649f794c22b2c89989f714312fb635b8bec97f70b843f64bf5875a3c625b7c4fb17e903f606a80fd01792c263978db493ef13ec2dc8d1c92d3018c1018b1a909b1b8c854463da06e40e4180820301be01a203cc7950f5e01e2313c5f50b7213ec62a8fa51252248c4968b3b17ee2d546928eb51d723a9c5fe85f71c5a22ba266c4172291))) (q (q (ReplayFast.packedGroup 6 0x2a82384c4c9021603f429f89490d9e1e842a9894502263ac418c87550456496c021453fa5aa1322092d29d154503f62648ca10d9e46dc085853f24c24b6c3d787a10e12049418c831701fa08b48cd470992661e842b0830325be251a07ec7a10ac2410449992db0f5e168c18c8317045a08ac1cb8d9f0766251c2d080fd017e1eac235804307a21a9c39e870915862a7c8ba8c5d177e2ec428c47098ef644c4589899c8a7f46dc2648ca125b61ebc36787a1021649846c287090a7e185c74d83189b0b1b3c8db85a30992328496d87af0172498408585a10f561d9c6c28319045643b400e88af00ce47da6c2c10b0d9e02dc92c822b110f068c18a40b7928e02dc8764709931a367c18a83170456361400e8984899346dc08586cf0f423284740830f0aa64b6c95987af0af646c4264888712462d544c844c9a2624b6c3d7857b0b0214c42d185ed017216843d5846b0ef6267432d8711125623cc58a87091cbe132413289b313de475c95151b1a36e328436787a11d02154c959830f23d13a0665086cf0f4246dc08591b10ada4b6c3d7857b25664ad48ba922b227e102474052b58d9e1e848d8856d021646dc8988ca125b61ebc2bd92b305ba4bb48ee87ab0ef64ad44ce52ed99421b3c3d091b10ada46dc96d87af021616e491889351702221a959cbd514d146c665091b7021632748d88a5b14d217d42d48a5d0f5e295473887ab1bfd46c68db8ca1193a46c41948a210b521ebc50a529d955a16a43d78aa0a36346dc64e8ca102160ca45098a19144228342fa85a91ce2285438887ab143946b65aa8d309e932aa43888f48931746c44c580830f5e46b293dc01f217d412e2fa8a5b06523b3a696ca2114d22ae40db85f11a5a34c20a5c6cf02960c3c4be4e819aca4a240ac4e5f8b722532512ca9515da145225ecd7f03a31eb455f414ba36e042c0e887af1c0e1ea496d8a2502962a8c50b8a5f152a24cc5fe8aed209624da0a5ca2503a21ebc08587a9236e4b6c6db8e0702962a945488a1314b624cc5fe8a811d0224da0a5c10b03a21ebc8db8e070f52289493d899b12ae275c52c8a6114d2282c52e89330296295c5df8cbd07c6397c15783a3097a3f6440a8b3b1e5a24a4801527b97fe25f40a5c93b1a4a24d45c0893717ee2cec8db92db021636dc367893300a214d4299862b01da10240d58d65025202fc0a58d4d153e481654b8d7f153528960e887af02161ea48db92db1b6e381c5128f07836e18ac4668b551e0e479e5fe8a5a9e0f06dc08c862b119a2d544678b8111a22cec4fb8d1d1336255c4eb8a5914d22d0470b8f95005e2efa512d1b703a21ebc6db8e071546297c557839f11ba2fdc49b802c83a30744512893312f9074678381d0a3bb2a8c27d8a949e0f0c9c4ee4a25a36e042c3678ca1222a3c1c7d185f5177e24dc49a8bf7170214cc2048d65144a2674944815914f944565568aa5240a2a44540911520ed472e2fa8bbf166e3c6a8dbc6cf080543de2fe8f1a944b2894821d04314d1052e6d3814aa1e7296454881791526242c59b87d29b6f36dc9658a90a0371cf49754a2594b229845328a2514ae29a46ff86c307c646da7d1c39d23b937fe6ff8a689b4f2ac455c8711156935367ef851918bb2a3c1f18aca82972a846db8ab1152628bc55a814b15051a8627a90328297196c1f186c318b904561cf8a5c8217042c3678d5482171b3c085801d1c621f846d381150f4249840a58e5119e6406c21483cd084e08b42bc80510d0e4acc0dc8bd8829738c43f0810b0ec21a8208ac10b029610a4085814b079a0454799414b8d9e38fc976814a822b38c43f086cf02163e8c6d38579003a35343438bd90ec2037c679822f0112045c08a4db7a59636da7d1c3ef083a35340a54da782161b3c4b489e907ea01a43438c2f81ca2fd629680310601112e5098ce71545042e367810b0f390ec69278c2e82973ebc71f41159266497493d410b82161b3c913884d022a022c044814b2396042411786a90d5a1d84216868708961e820a5c1150112022c3ee810b0d9e489c426896917b201a434383f9094210b46b286ad045e2fd40a587b0822b042c3679227109a25a41d783b1022a2f64034868707f246846d38cbf811a0b4a1d8c6a91f661d5c00a43af9c7e1d5494e41158d9e489c08586a501b201943ee884d0d9e25a466a8301206e05b485080bd075e3b6c04f8115057e431a1d7c42d201e02343b385a105a61ec43918da682171b3c9138c0b075e042c8fe8015197e108c92783b117b203647998541060205b405e453d87060d8a1d8c7850f061f84731410b8d9e302c42689690112042c1698fa30a7a472c5e48e6321ed0ebe36792270d521ab439e875721e6042c18c853d23962f6434383b107aa0eba8e5c141239514f630985590a8d0ec636786870846302c187884d12d2398c81987dd1e66042c2a9853d07fe01940e381a9029202e21d7c10b061e0e5c1d783b1034e067c3d487af0a8e02f42ac92db23ce2a545618aaf09fa31e43e951e7817e1f4c49b893b1676349428e8a931422447e0db80129f47042c352822f1f46447a350c74f0d9e1a1c8f387570eaa3e044b483cd07de0fcc00c86ad00a201a411787a11e724bc43508c37021e3e8a978c10325e106e608181b925e3037c09452ef8a464742350c6a107de15e20a5c1090296) (ReplayFast.packedGroup 6 0x42c07e8f330222010c17480b9023224cc89985fb0bf217d40c289e7135641dc537911507c624a4491839d06da1e442808b3b16aa217c6a4835906ae14740ad82a9104502e665091b703a21b3c08580fd1e66044421c80430bea1b3c5098329067e296c9308a2c808717b45618a951fba29cc494892306da2cec5aa885f099216042188aa32522307405f8d4915da1cf44998c9d060602e4180829b214249842d089470036010a218cb3b073a2a544f789b30aba28943c687911a922e741ab82a90861132654a8e07155e157427e8a24887307440888ca11e6603f48db810b0f5e381c2ae87ad08722b0c2648a94887310e42cf87b71252236c59d85f115262a0c5588ab51d1a0f8c32d80bf197219f22cfc5f1157110e62f88da683a3042c65081110d9e03f48db81d108722a5454f8a91061e28440db862b119e2e045c79205097b1eb4536443983a2042c65086cf1e6603f48db8439097a30cc2cf84c9a36e042c55d811101fa1ebc3d68aaf157e13f46bf8bcb144912f6367810b236e03f47998ca10222074421c84bd16c22cec46789290c5618a43db8497099241dc1878f0489931b3c08591b701fa3ccc650811103a210e459d89290f760a2c5b088cf240e228c4378b550f5e132418787ad1b4e48bc27e859308de35fc37a89b712e600bc3eb44c9967624a455291890f5a2aa225ec6cf021646dc07e8f33194204440e88439097a2a9426487af224e4b241f180bf15020c0449983651a06112a264ce6714dd12f6367810b236e03f47998ca10222074421c830f0aba132428e84bd017e187c49a44c989921ebc58383e3143223b45584b07941e2a0c476c1b71fbe18ac05f88cf0c3f2dfc18044c989920f8c5078fa12189132650c8fa1239d12f618785150a3a13f405f87d5072e12f44cc8db3062a258462390ec897b0e5c3d78301060604541c08db312ba081a21ccac3155a0c3c2ae8a2118ba06dc31588d1119a2cec5aa8515135a13f453e87af157107460858ca102221b3c07e91b70a62074449984bd15862a7c5659175151e317460e88a311522d845aa8bf310de2c3446789ad1e3618a453e840908721ebc6b28ab925122b543e885930dea19da25ec10b236e03f4799811103a224cc25e81190a621a442648929124624b459d8bf716aa34947098cbd177e481c15783970a4248c418b8db31fa1148675f85311e363f640c38d97073e106a264c6cf021603f408881d1126613248f28d650812399c290457998b622c2290c53114ea29ac536916d160d132636780fd021604443dd8365060202fc3d6920519222dbc451840916aa23b225ec53112de26cc4f78abb152a47745768e67183a29cc4518b3b0f5e2d544378b4112522abc3ea85930f6e3e54248802e83a314c40858ca102221b3c07e91b703a213242908a5f152a399c539895d097a24a459d8bf725223a2405f80ed1826251a25ed1b702162aec07e84bc8a43042c8db80fd194204440e885310a4227747838a0a8a431b3c08591b701fa3284799811103a2132429885790a4218ac0db8a111cce28344ae861f1b6608946098e2d075a27de6d68d5092bb08ac4a1ccff0629187e05b8947062e02fc1cb8c8a8a43044408580fd119a2d544678b810f762efc1b2839705fe36cc18a831703b202da264c53114422b0c5348a9f036e18ac4688b3b17ee324402d8f1b017e03b420483030602304c669894283a314c418489f723d2074418484c906522c5c5ff8b3b142224d47ec84fb0cda17aa0e8c531142e47746e38bfc822346dc4a28111193a04447998553209604444a28ca103a248520fbc365060107468db80fd1e6625142a9811103a2042c290862b03ee24d45c08b8f036e283450c8d7f0f5a48ba0fbc999177e07dc3d7811483ef34c40fb452181fa042c46788cd17022d544cc9245177e35fc3d6923683a3296c2258bbb17f9044696a8f330aa625044a286cf194203f48db810b0222381c4be852114622aec5618aa3150a2abc3618e6714e6187c458916903a1187e2818949121614cc0768409062e334c1d68c95128e497c29183d28a433ccc2a98521145a0cfc76745218d9e042c8db80fd1e6632844a289410aa604444be8e070a4218ac0db8a191442283c50a8a070d86140c30f8929126e1c263dd83b70fa9187e31588db17ee14cc2048d971aca38bc917452191a223345fb8b550faa0e5c18b80ed12162ec2264c8d1126e18ac5ff81f7836e282a088cf33128a1b3c65080fd236e042c26481f70e7a1d543ab874f0c3e007c00c89490aa6251c29087af02223e8c8b187d3126a2e048c78d7f1361187e4a085531292489c85f822b25be1ebc90a82ff1f460d9402e41f79292154c4a081f70d521a9c572900f085a0bfc04583030f5e403429085a083ef154c00f86a70d520f3421387090c3e25240fb85210f5e25742d047099292154c044822f022214840fb44c99e66154c4a086cf099214fe93587671a7113260858f33128a32848db874f0e7a11ac3d78b1481fb46dc08586cf0b4613243d08ca101fa25142a9853f12921c2472f87af0f56044423580430e7a2c562a98b1480871aa4353822b07a2010a58ad179126a23bc4d8918f162a4642088c11122f60c5a72fc0fd0a7e251465091b7176236142d4918e9b0b28c419f8a1697632854589c33f145d1dee5518aad0b52)) (q (ReplayFast.packedGroup 6 0x1cb45db422f83b208ba14cc3b10531214607185671e6120c627e8d8e898300b459b890a838b1b94854419b809639cc0838ccd0336071210bd1170982089462b9155042d1dfe35f87968efb1f4415787d488cb140c6fd43af89fa42e2185c5fd0ef90a3e1f18a0e811f2f8c28b407d8a063472022ca1b154e2a64531808f157900fe18785610bf22024083824b08a6152a01ac5c10e2e1eda011c4990a29008636686ac80330a3c12a4015802a214476f401789ee41ba00ac019002e005401088ed1061008600b8019002a011401f80231a3222b43738d7d204601f42b48465004222e493380350f56262a01ac019002e005401f8d510a4a404419488fe8043006400b801500fa008c68c86e7007e01142b4846507f622b44c0846709be008401a8d7d204634c449b893b17ee349469e8cb311fe243c4d087a9211d01f66be90230042005c00c8015008a00fc0118d19115a260448c807d0aea023c47f407d802e006400a8919008a00fc0118d19115a26043738d7d2046340423383af09be03a44f685a519f634c201ac0231a321b9c00b8019002a011401f807d006a20c4010830b11fe15d46e88cc70efe119a418c0231a32005c00c8015008a00fc4568d5100fa2c9c2ae80e90c3a152a185c0170032005401a8919008a00fc0118d19115a26046be9023011f03cc6948ea6806b005c00c8015008a00fc0118d19115a26043738d7d204615a447684670042137c1cf85f5058a23fc0db8b331a45008e00c8017002a008c0478cb1061623fc01a8cd1117d023e04788ff061735f41949022811f19ac011856d16e6005400b8019004615b44dc8d7d204600fc4d08d448047008c6be90230dd20c9c7704023802e006400a8919004623241f18d7d2046011403e808f0fba1f8468b8981121a1fe445c80e90f5e1aac02188bb23860c2a3fcc4fd0ff1023e5d58019002e00546be8045011e22e47d880e8811f006400b80150046232448c83e31afa408c27e808f130216943fcc515235a228a047cd7d10623ada01acd7d064e408a011c0170032005448c84331afa408c02283af0db61fe407489ed09fa244477890a91dc2253468b85af13060f2448488d5004620c473e40238cc23b8435e84330032005c00a808f004600d40a5873d19ca23945b08b811fd622dc28a89030f6e0b7c1eb87ed257123566be8019002e00543f089810be223524c1c0170032005448c8045075e03a44f689111de21b6c6be90a9129a345c2d784fd20460f541ff84a7095e145403388a320662d543f08d311301253636d87dd0e5a1a1c1ff84a700ce40ca488cd7d063e408a47ac6cf1ac923b62a989b8915b15bc3738c1a90a3006400b8015065635f4488482395864b6c6964817863e294a2dec56d173d052e2de814b05311f5e082810124b20102255c3b1249e1d5c25547418a8606948fe46319d521f4230fc553088e038c7d645f99e2e2e540cc925c89c73ebc72844c998423aac08290fa8983315c21482250d9a3ecc88b9087244e36bc4e28fcc82eb193432a8175038110e626c846682c711bc3a0870480172e045b084fd1fc21edc28a828b02c6126c63587f300b2209c43f88f90982002c06682f308724b6445b400b801602a463d44c196c213f428a849b10f20f8c1eb871f0872033405480a7116e1be484e443996c2145424d8eb525ae2c02218c00b014e42747ab84c108e90da672e893a850741345d7425b8ada111c4628fd71ad207de25685e683a30cd451e414b89f2019c1694111a45e18aa05cc5f11ccd010e07e91b702161b3c7998ca10222074421c80430172381c2cf830f0be228540a58a70817302e43d586cf01fa3284088810b087246dc79981d100860c3c2ae804f099217ec2fc81f7159628845478c5d25122b549018a7d036e0a0c1b4825b0862463a12dca7d2406271c5018e8d0a2a352412d8791126a2ba4430826506ad10c645188ad16aa1ffc57983bd086229a21b4ca7d06ca0c0405f851d11462d545798368850728840db8a7d24062a3c4e38983140617e42fd87471f862ba4428825b176a147427188a9115a2c343ff918f04720a0c1de847386d64a7a141c2cb050a0a0c33e425b906e28840db8a7d2406271c4c18a030b02030c063813f04b63acc16e836994d249848c7425b91261e4427f8ea104ce0d7c4328d250c62138c3f5847306d223d20fbc10b1942044436780fd087202e43d591e512462d544948b3b236e3ccc0e88043061e157402784c904b628345358a75036e3a3405f81f725d61f4c1cb83171b660c5462380b683ef1f3c0fb87bb125e1ffc1de82c706520cfc52a8c41144d096e65084390d9e042c8db80fd1e6604440e880430bf217ec05c830f0aba013c2648581171e0e741b68929124624b459d8b5510be3494075814b131e286450783e30a2a14746a487910a020d6440b83568297042c65081110d9e03f45c7892f0ffe24b4692892316aa24a459d88db06da0e7421c91b71e660744021830f0aba013c26481b7067e0ca431883bd09be0b1c30f814b14c2295c12d83e303c214546a4878d0e7a3d8433e461f988228a45198e8d1a9202fc39e894704561aa2264ca9f14da25345088b8f073a0db40db892f067e1ffc51583bd0863089483240b98d9e042c8db80fd1e66328408881d10872010c8108439194246dc0e8913f0d9e) (ReplayFast.packedGroup 6 0x488c75fc999177e3d2489f41cb9d6a03a43d7823d0e7a3f24021875725aa072c69cc561020a3fc20e5d2eb126a2e044ce81ca977b34e45de4eb581d23a0496a85d18ba23572757c56f1655072e9448a9f14fa072c5294e81808603a270ec4290d4d0e3e0bb829b05fa0e3a4d4cd3b13523152660ccc1144135be66692691411333619a833f1445330652983391475132e21784cb011605d264fc0bf24591f762f88dbe88b311bc85e423d847a327c37487dd08b233d43cf855322b111663d4823d193e1ba43ee8459144e29b47198949867e283222cce1d047a35bc3d38c9f0d9e1ac46668459152e2a4c54c86591522330485c44e785ae21ca22ccc9f0dd2387427387dd08b20342273c7dd09ce38cc6b787a7193e1b3c37486b1199a1e7c4a485650f4a345c7039139041a467c75f8e7b882a3e3462c4e1d89ce08f43d38c9f0dce1b3c37486b1199a1f745448a7f1c6639f43cf89490aca1e9468b8e07151608346ba44e79c3a08f42738c9e9c5f1ea45364e1d9d6a39ea6c1cf3d140d261618b8315130a006c1184909824e0c6a12fcb55198908f664f86e90dce08f4514825f0ba70cfc507425f9c3a327c37387a7047a2a0c3678ccd0dd235bc3ee8a85121216943d48a8515122a1c32c8a2912be29ac4d68cf5126e24ec5408bf719c221c4692836904220b94171825e847b35bc3d38c9f0d9e1f743d4823d156637442e98cf51c3a2a843b78aae8ba71e9c64f86e9176108f6286823d0ba60f8c3d48d6f193e1b3c37486b1199a1f746c18e2f1d021e7c3df8f5f0ab2078487681d906320c5408783b30f4a44e45e788010cf61f142d288df13fa285c518888f09be3902740cd831cf538be6c1823d0ba638bc73dcc9f0dd225f2717c50d1ade327c36786e90d6233343df87a522722f3c1c58d7b212a345a6c1c5d30f5235bc3d38c9f0dce1b3c35887dd19ea360c70ec7dd190d360e7038d83157a2a8c32c8415061638726c1c50d0b4a343c4518b5517e6331489145d38f5235bc64f86cf199a1f74562912b0ba6321c67a8abb0ede2a922e9cccd193e1ba48c8423d993e1ba466688950fba08f467a8c9f0d9e1ba42e98c9f1ade1ba43ee823d19ea0f8c32c8d831446281c0648519114621543d48e2e9b071f7411e8cf506660cfc504423d9ade1e9c64f86cf0dd233343ee823d15622a845178ab3148e0f8c19c81e9142a39ec64388d71c0e360a11ec7a9193e1b3c6b786e90d6233343ee8e2b0bfa3a04643915f047a4752740c5d31e8a08f662c88b5043222344588ba9082a0f8c32c8e81178a110c591823d1c5d39761938a5c89cf1ba42734d6f993e1e9c6b786e91d5e36dc3ee8cf5067e3972486c90d15253b7e55884fd152d3abe51784fd1455397650884fd142935be6b785531d5d35be3ee8e5d1c661e9c64f86cf0dd21ac46668d6f0f3e25243d285651a2e381c1068ebf0a062ec275fcaa71aea2aa26b7c7a7193e1ba471585031add3ade0788a049cbb397475ac56d1d5f1f743cf4e5d8fba327c37487a71cba2dec52d8327145939762818e5c9d53296c2818a5c9d4328a45168c5914693a6e77a8a229d03196485b4e7d94820ccc5144e5f9ae628f23fcc5a50ff139765178a15065a297272cc08b01121d72717ca2705ae288a6e8c39d14e1371e55d8bbf1549365e51b8a2922b628b205ec0bd0105363e7578a4a808304240204d7d926e26626a8c3a5236935167ac8ab088ab0b041598782856f115415b86889a73157436a84231e2a136c4c14b098dba2c22696cb8110f21eec2ca8365026a0d8a694ca370e2228ca691c3f50d19347642a88d711462c8c17b85189a33199445b81d30d350a3e1478a109a2f0c5480a83189a1b17f44d64caf8bb232ba432c35f10ca16621b4c3691359340e2fa8a449a03037c7724cfba06216524a8c01f12a133961f98068999b1f745a242b7856e331e14a82d299831e949264cb98fbe368c81987cd09ea003a659c8f90e41036606c80828e731ce495e4c3f987e40ca224c449225932c62fe87da99434b8417f4c9d8bea03b44fc4c958e463962432c87710c9324626b81a500292f463699260853f1e043c184ef053e4a143864ae59f661ab485f91a1213d1d4e00f801b15ca1a8c34447518ea21d4c00a403f972a20245e8803e991706640cb831c98f73d343db4c5b948e28f45228a430bfa16bc58b4c47998224d2619cb550fb52cd63ac8b3483af075c5fe4c1b81c205ec2944bcb8ada038c09745e591a2233c59d8b811a9a17947f04bbb966e3fba44bc4b7112d2ed68238d3096ff291c5578d2714292d962f88d0c81b7036c0414b339352413a593d03f0112068c1188314962b13f47ef851507be031c0618fe8960f1d2c1d387d295e716a47a68dca93db1eac845870c83e30fec861401983e200648f949c59e822b5a4dcc4291317151430889838a921d042a24981a12e43ba4a6c6890d0e080c1fe8068923303942ed8528922349448fe490f8d9a42a2486c5f1152924262f88a848aff407c4b940878a9a151c211857e810b069c5b240838106021c04280148e4f1d3c03387270f0a127c3d6870d139a3d9a46ac2250da63d9a3abc75711a923fe79a854c91db17f455c48d58eaa0052464cd1115ad22fe53782dd14b5040660585450a8e04040829259220d22ee2b8804b002d22e679c81c0915b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19645358415211a23944758ba910ea3fbc5388d8d07aa1eac4d28a7881eb25246ad80f514d6470452a85bd0a6d03d601f8a6f0bea252452a8a7714ea19644ad89db0d6a10543e48d7d17ee338429c8f2101e935f601f8a6f0bea25246be40b197ee33842998539178a02c475b4949807e29bc11e8a7d14ee356c53a865912b6276c4cf89490aca15a45398a6b0bea1ad420a82830f921d2c6b18bf719c214e44aa8bc49bb30cd451f4d639252400c4c2c5f5126e3cb46d488149293252401f8a6f14ee356c3cf87e114e617d453a86b7130a29c42818de114d626363b78d631e79261611c8d5b007e1e7c3f0823d1e5223143d08161131a367c4c2403f9ab6154c6ec8b790aa600fc4a4cb73144d00fe794803f12913ca61998a3e9bb3356c6e391c09ab729b40748a7109fa37645068d5b14e616942f881b71a4e18ac51f88d1167606026adc0e914ee29c45368a75110229ac6ad8a6f1c9f15645bc4dd981d229b45388a751bb215847278b7914e61694698893716760c3c68786e714d53c9618f8a3e9c9f37642b08a550f3e24c48e387e10c3d376653b80e914da29c453a8a6f1ab624c45354dc38bde330a6adc5fd198616bc11e8a7c99bb03a463bc56d16e531a646280e8913f06646ab489191be2dac60e487d9e5231da24cc8092222088479a44318a1a010c074843114e1060628684fd0b4a14541ea851712b6276c11e8a7d008629dc2188a6b07c60f7c53a86db079229e40c09123061e28340db8dc30c5506062d284fd11622fdc5c0887911a232b43dd87b70b2a18ac14580a70302443a218c62309fa08f453e843314e616a44ad89db008629dc21888a316c22cec43788cf125232b42c986290f761edc24884b70516393a218c23d14fa13f453985a90a2a1b9c21984311122248c496886f1a4a164c3148499078612dc1f4c3e910fa1392448ca7514fa13f453985a918d110c611e8a7d09fa29cc2d485151fbe1434219895b13b6385c1ee889f1afe240c7ca8c6b106a22442188879119e24d47b48f24886313f42ca8593086204f403b8474913f29b42d784fd1252248c4968b3b17ee21bc6928fdf0a2a0f541f183e514d63e342ca8593014e056c66e8a731e0a18a409e84b7113d337666e8dd91ab629ba7c6c5f114e633742fe8a6e806b240c01a8c6b005e3f0c3e94f6199de40f44054da9874636a20d7c5fb035d002e5b0800b1fbd3d7e2af819a9e9b03845c5868707fa0fd47a680689eb3108c2ab898a9e9b49e406b4f4980823d160a080bc9e83159c2948ec301ad3cf632c8e7a88a7009c229461f8a86187a798c7b321012e4628692c8933b1ecc4ce49f98a622e42185c027258d058e2fa89f882ab198418541518cc2058a06ec5d92051020e06e8082828b051404141418282020a0a4c14901050436086808281a7034c04140d781ae020a06ac0d5010505360a680828147028c041401d803a0552089c01d02a1006e00d81129e0f284450a8fe114413c162d2920c9deb03842ed83fb0a5d3b9602581309dc329145508a1301922cca74ecab9158617bc5564d1598f21f4260cc0bf01da04ba5e5cac3036e28825c8ce9d241614d462c80f3141d077e0fd81de92c3258463e808296cb258c82d8b90828f051c0414adf89f62d024d0c3ef24dd107e2ab841e8c3f041c0288f5f0bf245c213cc5fd183200b208bc0e300a2111c08b861f13420ff47c982790605187e30f8cf4822f2f2c2b68d15032e2b7c7eb811695fb16a45b244538b2a164c0ad83c315f9070e0838ae30386114c18741c3862e04c4097921101c2070a323c6d51779187e2b08d690c3e191c68a45438ac239cc5718ee112c2150a770c56115c610ac7398ebf834e2f4a2a1d1070a8636ba75dc1a7247d38060718fa69bc315a46004d938d2245440748b730aa615a492a91bd0d6a042268bcea515792d1e0e5897b8aca16763748b2889c31ba463f81cb0e7e13849718abc89c331fc39f86e9039613845be8aa689c331fc11e91a322a21cfc63f85f50e2239c43d78a76821331fc8de823d22a2468c374913903961cfc3a4874b0212419c2708d6d1439042663f91bd082a1d2c3a4873f047a45448d186e92272072c462804f143a2d1c194900314ca13742ce869b041a345c18c83150212364a2cec5f50432338449c8cad0b39138620a85f5168e37841be859d126e236c5fb84e10a7203c472d459d92f627ec4df85f5177e167446d8bf709c214e40c78e5a968f17d4494892317ee33845aa85391c021a6c5df80ed14ca08345a34eb5957e2b3454582831551371e2a98b729a7336fc5ad85ed0812434a63fc043039625147e78569009e154c69c86d718fd34e60e58945044a174263fc25904ae49ec16882088a3f485c52f42338f76147c6859166844713b423341cb81d23ad449980e90dae072c1118bc10465088e1119088846731fc07486d7002a494407486d71d6a1ebc63f80151a72010c11e8fa30396302c35387671b8e10241194dc79f464a8c93a89351d7e371a69cc5731f9d31fe75a8fc901d23ad469c81cb0dae1ebc11e804318fe17b44cc89351702267475d928914fa45d40ac4c7f81163e8c3538409085a0f447708233826a16842d1823318fe24d45c0924b239641da63fcc7f1f4612246e389990cb644fc89789dd23ba0c7c6814ee19f464a8c93a88b1126a) (q (ReplayFast.packedGroup 6 0x1054219823322721ecc0848dd9203e3ca40588da70a063fdc2d48537116206dc2f58d7d1c523adc12780508163407c79485f5021237647188415046644e45f880e9118a35f42de89bf13f62b1c38e86b505061f243a58d93130a34a444580b1008e3262084cf8d0212405c79441099c62042435a8ac7082a17d42de41099f1a38c420a8531086608cc89c87b3202a1c4480f8f291d6a3cb408485331b4d407e7c690178fc22eaa80acf8d175638c411991390fc245441418f28a01f1f847964fad8fc2321a792c0d7025d3c6611991391c62200c5f88fcd1e663c943a18ac69d2f13dc82f4e319d2e08ce3d982331bfe38c41948d7c9c631ecc8079273128a1ecc80792731c621f8479482331bfe38a40218fad1e32369c808d1ad124538c63d9900f1c6249ca807c7b304663f4e1958dfe92eb13f41f189749f9b1c6c38b8ac69f7b043c18b42338f6608cc369848a84671ecc1198225091508ce11986a88d5f0c4c35747f78c22184c00a46ab8da608943554775821e1532119c7b30eae08cc76f810f1826122a119cfcd1f7a010c6ec87b30e7a3ca47968775197a00fc49a8b81046616a43fb4fcd9f7a1f849588f8c9f7b1ecc298873d1fa649cc7e687110d7e1e5c4898b550fa6404c7de8da6846f1d5411b500d875a0c5a7f8c75700fe1aaa7e9cfd31c091fde3d78da68a67140c2d487f70a653f4e3d98fd309153fa61a192729fa71c3c7e8c2251b5a1b446d98c13034600543ab82b509ba49b422787849f9b3f344898b550fa61f446a287af22553f363d987970d6249842454fafa4ee4a5274cc6170c2a00526fbc7831bee1d7274bcac50e222b323bad0d71d2e3b7c8e387749d2f188c7968e670b7238a43748d6d0eeb0cd46be4453823227cc4b989b70f66114c6ff8f8d1f923ca47d78e2901d244c46d387751a61114e22987b31f5e38a40748da70b5e3a648b38b730f3e24c40288c291d2e381274cd1511a2217b47398d44892b16bc0054453958a44e456387170e3227cc4db87b30ae615842b685751e5244c476f8e2901d238142fa84fb082a369c24a8e9916de22c445a80a916c221e410c8fd90b26114c37a81d30d3d3ece37a85929f5f251456291390ada38cc6b689310fc21ac43748e0522a23ca48c1828303862a927d6c0e900861ebc0e58fa181a200fa7c6c7b309153cf616f92d2922315242a2810512211f5e214842b0fad3cd60838c129e533ca455d4f339e662b1c38e8e5a9e671c643888d809e5b14c42fa91331e531c4455f4f258e221c744fd8f6115992f5e3038bd69dbf2aa43888aa49d3336dc759887307c621d424a4e2995361c4454b4e0595161c4454344959c5245aa245ce99092a4a245658a3b06820c9c19992731bfe294c021893115a201445478c291d6e2a7c0748e9d0fc22b0c2fc91a31c0a122a74eca9f19ea321c5568e9d0f334b6c66144959d3234a424a8341064e0ccc9398dff1bb2010c4989139158a01446148a871d6e03a454b8da71dbe16bc74b8cf5190e2a94714879918b13a5e56291390fc2454455d85f91b870a0c55244959a523a643888341064e0ccc9398dff1bb2010c4988acd092a01445458e97072e370c54d8eb781c615b471984470fc23e9a6e1c711159a14340748da70b5e370c3f085f904f22aa26e1ccf5190e2aa46e18abe9d2f2b3489c8315172a083455484150d3623945d48b611d2e07846bd829b16463e4c54d4e9786062b7405f81b3153636dc74b4e99a31e34a419f8d7c9bb3405c5254d7d943a1c4450c44ed8da213b43c04d5b96ae2dc2642c6290c56125c6424d07895a10025edcbdb0e923f4a66ec55b15c52d363a48b4c993f180c1d187d48a430ddc7f040fd819226a201fc0fd1e6600fa07ec0fd0aea337207ec23d14fa00fc3678c9f14da03f434889db14d6337408c85730ac229cc537916d1ab629d46838929124624b463c8b3b17ee34945df8b410bea0e842904d5b94e608f453e8c9f14da0f8c7ec8b3b1252341a66eca0d007e010c6ec4c9f993e28fc66e91929a0f08f464f8a3f01fa4b0c53e4cdd928a00fa64fc043007d2e9e18a831903464212595c1a30035255674c831c8863159459540fd8862295401f80fd1e4910c601f86cf01fa49844aa8a3e86a7076410241818bf60d4a01fc03f03023b6c2184775801624d2218c77501d229c4536823d14fa16bc0c08f8d09fa28345d38a731a4e10c451f4ba79102060230fc5610c3d2ce664f8516830300fc36d8181080629ca0c0c77501d229c4536823d14fa16bc5d385f10302228c5b08b3b16aa233c49487d5167218aa5d3ca6b0eea29b431180e914e208f453e85af007e1b6c53b8a3f0c1226a449480c917ee28347fd830f14dd2ce61db8fe0934b15644a4495b8aca252636d8b288eeb256c01f87750db61e842b6894892ab0ccc513477592aa00fc76d856916720fec370804d08d21dd45e6495ba38225564aa8a55007e1b8c53b892714d6256c5be8a6f0fc23e8c53983290ede28342818cdd14e1256e6dc803e92ab00fc6fc90d119a22526506856514e6154c53785f514ee29ac20a85bd14f21e9453e87ab14e206dc29b45bd9b7e24dc5fb8ce10a7225545d245378b5203d62f78d071ff500fe6ad80f514e615943f0900701ea29cc3f08d5b0aca289c5d38a7714ea1adc6ad894914aa00fc537823d14fa) (ReplayFast.packedGroup 6 0xb5c0908cd506e21ecc3748c6f1f9206cc6b68a5883670c3c1628d6d152e4b6c70281b298df40744c78a111432252c6fc88f718d63b3c38f82671e9e1bec63788709bff0cd418f8b810f6614347ea8dff1c523d0c50b8e318fc236e2714cfc925b62aec95980e91db6085c702cc57222e2e4c1e68e529bff0ccc1748d6f146628c42b9894899ab33544f1833713fe0ccc4e7833518ee272a6f4c6591bbf162c45b4b49969246ca6ecc91b111a3d7266acb8118aa21642dc85af13de27ac19b89ff19aa03244e58fc90666273a66ac50d01d201bc036806b00ae014c02a837105ae0bec19a89cb0ae633546c081e9139e270696a831f13ad0fbe1f789c09b8720247f98b94996b206c65a45f38be63c1232fc65f1b4f0b8c42a4d97a18e09dc18b4d93853605dc0344d7d8aea20fa6bcc39f005931466a28a1914c23f9455248e7841a3df2108c2110e960e84473487b8e36314443d4c039806413a6b0c5af0bfa399a278c4f107f211a269ccde9152120fe60e83d50c5220fc78d4b758dc22dd2694d0571e89346e4678ce69a331b6c5ec894c99770b4c03389ec9933038c5024b6396c6390264bc7ad007d320627a85d71efd17be1e3859281df03c40778aea8af315e478d407d8bde01f261ac4091bb930860768397098130065d48b61192e19ea0c9c0f10325111e2b684471c012fc61938a6297271b243434b8b8aa615642b08d3b1716452461a4b8b808601e25a3c0d901792c5664f88151f863d6a502c30304062e4c1804985819e00248bb48e39f8a3e2c3c248939cd21a2c34381d90ec2358240dcda50716369410183051b4a080c2f18b8b0a4a1a32403cc210abe108c5e486cb020a151426d91048ffb017c3fe91128933346c24c42c385864762232c2d708c91e6e2d78b148bcb1b5c5e04583a2722b148a88a871b862aea2a8c2330a67239449a8d3884672ea45c086770f6e0f5497441c38a662984532865b009225f4374823325c6297c3d085530ad2070c52d4233809208ca0e1ca5714c6070c53245338d62433c530804914ae1ad4531823380861742024c9310092295c5308a650cb6251453186b51c661f8452f873f0506296c8e381171cbd070e39f8282809315b471989450f4224c43f091390dd2014475b8e7d009215b43d086b120ce2924526828303862912024c01315e224a4670856d0f421ac41998a350386365a009c7b3009249cc1198d7d002624c470242338f66012493982331c52004c70290d1091508ce0098e050f660124939823308a7157460042338f66012493982330a1a03a46d384fd0b5e44e476f85fd08a61f8479480fd036e376431585eb119d114e3d9804924e6004c70286e70f3901263ca80131c0a38c411991390f66012448a891b12262e0410c8b5508a61ac407386eb17b6369c6948c9f1eda3c62229c7b3091614cc794834308a635f2299ce310092244c5aa9069122a2e047e68ca30a0a3ee479945058746377a229c0131c0a1ecc19583371bfe0be46ec4049809238a41a18d7d0026381411987b30f2e0cac358902d066e37fc6ec82f91e5234d47af8ede85f3012c1f584f70ae237d423483cd01aa03fc09740498026381411987970d6240b41a183371afa37642b58048855b18442a840bb8c2632ea024c8e30096038c856927d1f4e425c90f401380921ecc2198233002649cc7d78e310f2e244c5aa80bb074625c43ea86030bf6369c79484531afa3fd491440bb9c621ecc009927312262d54834843304663ebc89c891b04322d344018915170201242988fcd1e66014c1bd89030f7638a42da85bf1e52207c2a780bb029d01263d98049086608cc00992731f5e38c489c8bf11f9a3b7c3cb841505f2245448d891325522fe4446821916aa2fcc2628d19021245745ad8da91a86377457480af11261fa423b83d91035042634d82ad0d2d012611991391c621ecc009927308663ebc024879712360864401891316aa24545c08bf11f9a2d342f2906902121eec145837b1e6601ac1d187d508a617b47e08d7d22223ca2084c7b3002649cc21982331f5e01240848797122a2e043da85050c463e3c2aa84531af914163d9801324e638c421982331f5e44e40248797123608645a6891316aa160c6d385330bc9012621982330f66004c9398faf1c6244e45f88edf0f2e105428285071236244c5d0888d04322d542628803175e1a6c1569151169a36a46b18a051032392c4038343009117963d980131fa649ca299cf291fea14ca2c1cfcd0b6a160c3be87d507463cca084c7b3021237fc2f28da709fa38a405dc7b3002649cc219823306860cdc6be8dd91ce602ec7eb45e58f66004c9398f710a670d0c6be44538f66004c7f441098f66004c195927281773d8c571401380260422058c06509ea12b47bf40138f6602ec6d380b11dbe10cc2a985610ab238a46be8f291a7613f40db80fd1bb2179400941098f662dcc24540bb846603a40588edf1b8e3e32058ce31046644e43d98415016237fc0848da7228202ec49b8ce1211a34a45a38f290652364c6be88c708a502ee11980e90e1e2ffc3ea8f29201e36342b280bb0f3504263d980b11bfe042479487e10a6634a41968c871af914ce0848f290a061ecc0588dff1c6210547e48d7d19022fdc49b9141005904263d980b11bfe38c420a85f51fee2fdc6bc40b19c62))) (q (ReplayFast.packedGroup 6 0x27fc04b89cf139603ac7e489ee81d700944f383b513fe1c7c4e580eb01d227ac2fe89e30cca280c2d7806b00da0154037805300ae27d404b89cf012a02646cc80f511a2277c59d8bf70dda15d40258fd919d63c6a075c3b513fe025c63b89ce804b0ed44ff8097139e371c01289ef0e3e0ed44ff89e301d227ac2d280eb11a2233c11e8b3b1702280c7ef8fe118aa1fbe05f83650602274a012c025076a1f844ff4025876a27fc035806d00aa01bc02980570e3e025c4e78dc11b722dec4ef8d8113c603a44f5802513de1564803402587c601ac036805500de014c02b871f13ea1ad404b80990b4a0094687471f876a27fc38f804313a51c7e04b89cf076a27044ff4665876a1992337c095013217d46f98bbe8b8b206c29683fd001e0c12287c2251b661b6467f43b58656275c1da89ef00de01b40358057012a014c04c80550a1e279c2fa862f11a223345d08b550cde27d43cb86b10b8919be04b89cf0cbb30246d945c5876a27bc04a80990a1e279c2fa862f11a22e8419b89d3012e273c65b90a913e5143e19589d70686272c1da8097139e01bc036806b00ae014c02a8809044a27d428786b91ebe277a287c06b00da0154037805300ae025c4e7832b13ae0d0c4e58809044a27d41068b95072e0ed44f78c0d043226d44fd879712262d545b8865c898b0d945b643b5876a0cac4eb43b5876a0d0c4e543b5876a0cdc4e943b5812e273c24c8279098a0ed44f990a9012e273c35886cd16921e5a262c097139e1bac04b82f9139d005e2048016876b278c4ef86bf0f2e0f8c6ec427981c62b740fe90e2812f143c337806b00da0154037805300ae17144fa8239012e025419989d3067e0c9c4e589d71262277c02886bd1d6e278c07489eb04f23f84494892f11161ffc1de8397172a131213cc32713ae0cfc4e5806b00da0154037805300ae17144fa823906ca0ed417f827913ce05ae6e181d91011044e17f8301062a0c5c0ec8231164e47ec15c83630f5e05ac089467987da149a337c23d1405199611e89fe8cc70fdc29745c58b8a143a32ec7ab13d51716021833313a512863918f0d0e9e1eac38684a121163592287c34113fd12ee4d7901313550efe55c8ddd15590dc607f80bc86bb12ec315433d867a16d42d98810867b1eec3db837b0e362042192c069212e2e8a0fbc8d7124619e483a87b882cb381c41f40cf81c63e4c6b488c50a56306c0fb40ab97b21cc49074075866e2e040d98b1d06e21eec24e80ab051200a466a886105ae270c1ce9147167a07340af88110fe631ac47b88c3019e22dc2c58e7f00ea08e42e240cf851219bc37d871e816b159c2ad90b280eb02ac5c08b1d05120dc43dd849d19aa00a4408884b101a21043f9883b10c20b5c0f78cab04d602d409f807503162502060c129025a15c402840ab90b20b5c1b882fb004e33544308b81163a1eec24e8165018219ac05580cf0fe6406441d8827064a0cf445b86fb06ae0d740c580a7130a04fa192ccd517020dc43dd8b1d093a216416b82fb004e03043358165019e406405581b310c20efc53388b7074a0c921dfc1b3138633545c083710f762c7424e885905ae0bec01380c10cd60594067901918d602ac3878861073a0ccc8a38b3d237628e413380a7159e026c36f8b011fa2085c1df90be864b1bec8a340cf85ae21845c0839d024102ae42c82d706e20bec5c087bb02ca2c740d98cd510c2143c05583250e320a04090835d0316162c09f8839104a033c19e8ad30f562ada192c0ab0a1e059424e80270fe6209c192425d821a02f2060c85905ae0dc417d8b810f76059401380c10a1e02ac12e8325866a033a12ecb8106e21eec58e849d19aa218416b8821104e20d43f9828102420d741d4858b027d030642c82d706e20bec5c087bb02ca2c7424e80270366335445b825d067a03044e18ac90cba477a12ec2d7116e2e0458e80130de221641b882fb0f76059424e80270366335443082e904ba2b244db9019064a0a040908e0b11aa0d7456280a70cca198c3f787f11076209c42589d1130b3f84067425d97020dc43dd8165163a12740138cd510c20b5c1be8f730fe6204441d88271096261413585af1702078c1b887bb163a218416b850f018a22dc09f818b04b927461d383a913a24ab212ed147167a09744e849419ea6451a405c65915491dee2ad8d368e4f270c4bf8aea893f0fec296442da4a23aea12ec075027d06ce4308b8105ae2bc41ce8c550e1e451c59e825d036619ac0098c6f085a127c54c80e90cb2377c549449f97022bc40d9866b00261eac5c08c5515e21c3c430839d228e09740d9866b002610b459e849f05ae0ba470c8de923a9127e3748dc725c61ba416b8b8118aa2bc43878861073a451c12e81b30cd6004c2168b3d02be12740908cd517521ecc1748e070ef626b449b8bf719c235b48688d4f2156105435a8fef0cb2042429c87c9169626bc50a80f1101510b63d986cf0e9e3d9c6b2870d0f560f444f6876700ce1c9c24f82b30f020b4c3f092db1b8e25042164c6f97020dc42868fd5066a3f843d58b8106e21ecc70c8aaf1f923c1a2e2cb8118aa21841ce8b3d02be2bc424e82d7184a22dc311858b0b8906ce5c08af10e1e315417483331bfe06cc5158d6f146615b46c841b397023154578870f1bfe0cd418f8861073a2cf40af849d228e) (q (ReplayFast.packedGroup 6 0x17b44d785670b92193c091852e80e7000c4dd82250db201cc21080f5131e33fc6cb40f5800a0d0c4e14073800626ec36c8ae0807700144e1816100e600ec4c989a7000a270c00189bb12262fcc0c38f35076901ce01d8993000a270c00189bb0da601cc4d187970d7e26dc19b90a9132d01ce01d8993000626ec369800513860cac4cd822518264a3c6d6827680e330445b8403b800a0d044e1400d8db2108c2af8910800b000c4dd80050086265a002c0051346000c4dd83351266263a002c025007626ac0028003137610c44d9823d138e01cc0388039127e00f42fa853911622fdc5c088d1126e39ac65e800d136e010c656899706fa1fac1bb88fd19561d32006cb81047a271c00189bb021600344cb4005807626ac01b803d134e03d44c78005136e0f8c19689b3069a22d444684430d863f244c9432d934e00144db83e3007626ac01c823d138e3f644518bf31d4d00160028997134e00ec4d58003137601cc0388d2b047a1f844e38627136500ee01d8561131e03d600189bb00860cd44cb403b800626ec0218997000626ec7e780f4801b31540d985a9001a00fa002c003021626ea001c03b000a332401d8005000619645a289b680070cb407a8803087e26dc475888f0076001400189ab006e00f4227432d900610fc4db88eb111e000c4d5803b000a00dc01e832d089f37044d18b7b1d5a269a196c03b132e200c21f89b711ca2ea4002800313561a444c9832d13361e7c2278b7b0aba07844d38b2313450cb60028003135600ec67a832d131d113e67a8b7b0f7d10fe0028b450077270c01d83b483371844888403b8882066c4d186b9000a00ec01b803d0f2e246c4468219088a2e945e2869d09be26fc4db873d0e461b7c3c0419b800626ac0b0855f087e066a220c3411325066e0b080031356157c1a0819b132510fe00189ab020e001420f843f037a184c0988655089e152a21fc00317a626aa0b0c343131d02663978de6800b001404c899702c2271c21f89b713860d044568992887f00144e1803b007a4b320b0c7b3000a270c001816113550ed6195899a82c30d0c1a0832b131e264c4cd84990fc502660028081866e270a002c005136e000c4d5803b007a1f844d980810e7e26fc04c8bc50d6a1adc4d18ca71325026611e89c7000626ac34888e504322e0449c87ad133e26b46628b8f0bda26bc5c581610f41020632c803b007a1a7c10c89391a921f4401f85f1001b1ebc4d740078aa63642002c6db000626ac187898f000a0cfc4c94005800a21344cb4005800626ac371830f066a263a001c099076a26bc2818081007600e401e85fd0a7622d410c8ba5137e000c4e186bb0d66264c33289b6800700f401d83b5135e140c01c85fd0a7622d410c8ba5116221e45c08073000e0014001893f087e26cc11e89c70b52164c2ca84411b961eec38e871b02ba0032220c3b5135e140c01c803d0bfa14ec45a8219087e26cc11e89c700762e944588879170224fc2b2443f807a0ed44d78503007217f429d8bf7126e14c425d803d00760ed44d78503007217f429d88b504322e944df809901021cf43f0829f136e1ad47fe89a2853f1f8439183c9192a1eb414f4099876a26bc2818081007600dc01c893f007a02644e1843f138e17f429d88b1116a2e0443c888d04322f1434d869d136e198439e89bf0e461a1c1ea856513661f843c084df09ee11044d14565804a16a46e587bb0b261654145849102ba406221fc099047a270a04cc3b5135e140c04c43b5807200f41da89c30aca26cc2fa853910ea24743cb83b5138615944d9803d007217d429c8875123a32dc4db803b116a08645d289bf0e46020435d843f132515961da89c3010214c401d8039007a18b44d18565134e32240c386bb0d6622d44c989b704322e944df86658e4610fe7c0843e8c5b00ec01c803d0d721e5c48d891304322fcc34d878d1a8515961da89c3007600f457792cd136d10fe19b8996876b020434883b525c603a21dac03b007a0ed445a8219174a1eac4df43b5936603ae2fa8039007a14e2040c691007600e401e86b101d6270c1da89b70cb22f1447288eb175221d41a689a7087e26bc0408d8d136617d429c443f807a00ec35883b5136e2f1447588750072140c2fe853a876b03ac36d89c2869b14c40c340f58666264a075c6910f2a039c4d785030d6202664528eb8812f0b7c5fd40958b2a0d343ea409396fe2a4a037cd03149101b611e8ab680d723b45564057a2ea48aa02ac68b079a2c62029c043148d009604b89cf076a27fc38f80eb13d603a404a8565004a277c3768858804b03ac4f583b513fe1c7c07480951b1a0f542b2802513ce01ac036805500de014c02b89f5012e273c0498099082a10fc4448ba91bf21e846c086590101025638f802513ce01ac036805500de014c02b89f5012a02644f785f51b9a19bc4fd839d0f5a276a075c0eb0cca280c01289e700d601b402a806f00a6015c38f89f5076a27fc04b89cf012a02642c0888b13de17d42d4862d11a2233c07a8b3b1702277c86889e30f7638443f78b90911703ac3328a0300d601b402a806f00a6015c38f89f5004a279c1da89ff012e273c2fe888b0aca15bc4f189df0b5e10546618b6f13e6032442689d2911721641da89ff012e1ba44e74859876a2ca44ff47f181e60e7c26040eb876a) (ReplayFast.packedGroup 6 0x223c5e2843d041a189468f831887d72acc10a8335148e0464868804f0ade2bec6e38aa115d62ae420a811515621ad432c862312d61ba41f58e0701060a0c3e48ba70e9608344618ce1178908564bd8aae82cb0854523816515261ba46b68b148adf1e5454188d3173d08560b28a931b8e059454990d1150604545588aa1047a1ba44bd8043157235b45578e07156628540db83290d6a1054733862b1a0a297401f88d106ca338418088e7178906be1bd846282cb2bac55c8215155e06bc50a86e90ade2acc0218a4718aa24a44968b3b17ee34943138a830aea00340b2462795d62ae42b78ab30086291c62a8929167606bc50a811515620f8c893854315e915be3748215035e285408a8ab10ade2a0c1878aa11c0e330a2b7c1af058a28520b2c165154108560d78fc9142906be0d78aeb157106be3138a47035e010c55941af8c4e291c0d78a83173e15742b78e070a1a36dc5578115156219642f58d1a835f189c5238115156225ac5d580430fc22acc557865917721ad48c6871d035e234446788cd19c22e045aa8bdb107e00bc28287d30e9618b20d7cbb90e3a1ad432c918d036e0f8c0d78ce70fca211428e85150186031c27f844f0cde18b41d0874b042a42443e9484591462cec5aa8929101e00bc69946278192045455887950c4e2a0c74680331089189e3ca88450066318c6538aa0822b2d145758ab90c4e2c0436d87e1155e04540858a4711260f5418f8a5d1ada150c54980611541045636d8b01131e0c3c08a498f8db635b45804115968a2bac55c8b010db61f84557811515422efc49b8bf71c0e36dc76d898e822b0e5c08a8d6d061e2a4c18b8aa101da3a9c05288b09603189c5d84af5863e2972313cb0115ea2a4c3718aeb15722c546fc830f0ae62a846db8aaf25b6381c62a892316aa2d043be8626962b0cd450a4af58dc6334450a90a915e92c064268a4695f70ca452e4af5866a291a577c7ad15692bae3ca806c908b01b455c421b8caa211410d4ae98d3244ea095c1bd200204aa570c6c7094128167558d8b165a1b443aa874092ab10540aa445984ca098c22c4883a0fe06640cb83168ffb220c32a426f802a0eac77487fd01b605dc13783628ffb1ff47aa8955085d280e2a38319062e15240d38e9e93ff020c593908493f715b464c49f39262014422349ef8c3a4b923e5c0e31b4a1f2c88c49eb8c5a39324f3c1f30605278e041852893bf0234044926485fb0bf429649db84ce200a4ebc5e10e660fdc83149d381c648b24e8d0331c4e32fc27c49b387fa26ca4e7c73d222d01f650d8ab314c616a403e49c7938e2a124e5ca810d7a2a9a4e3c6bd1579270e03192af052a2c6a4e0c0e30aaa28124dfcc0b0eae3c2400a49bb8dba3b224dbc56b0a5d02661008099207126ce397868e935f004c3db493f86320c5c106893e93571c6438b844e934f3c0422c49a38b36165c28585ab0945267e82a854693373724227483fa006240c22744cf9a4a20fa21cc4cf0871265e1e48ad48017002c45849938d3a19524c7cab318b22a0a4c2ca450a06291a4a0cdd51531202e4058aa6927f0e5c849492f8cde113a0bcc1790981247e4728219170224e44818c9f122318b4227433d948a291c7f78a40812f1af46c440038006025a012c02506791c9e012872691fb009480c44958006009424a40ef8006009407748f7800600947e548ed8006009464248eb8006009458a4459804a000c22c48c3804a000c6b148b5804a000c7b0400b8006009400540358006009401a4473804a11ca209c003004a104a3cdc003004a1e6a185c003004a0c2a318c003004a18c220dc003004a106a452c003004a3e72178c02500060bc2445c02521f12166012929a903f000c62948198006329240ac02500062bea408c0250006207a017c003004a00ba407c02500063f02406c0250006392a13fc025000609fa401c003004a38ea3fac003004a3f0a3f9c02520491fbe001802518951fb6012800315e90f1600180250789142e001850a8fd70094001891e8fd300945b3478d800639fa3a6c0250006391238fc0251c690f6e001802507b51a7e00187e88d3b000c3f6466f80062c02332c003004a2ba232ac003004a2062316c025000620522b2c003004a1fd22a5c003004a203a03dc003004a01ea29cc0250fe512ee012881080b3009402c44a3804a2032231c0250fd5113e0128c6a888b000c0128c4888870ca45074441804a000c5fc85fd0b5e404c3ea8dbf0efa327c3fa889908822dbc78d857911620f743184441804a000c32c85fd0b5e1a4c20b887b08ea31ec2c9871d10ee24b4017443f882a2dba218c6bd175d0ed65f88a3486fb3cc43db434d800635da196d2711cee28ca13bd05915962a7c9448c5d0cf5061e38684a313d905f63688f5882c315c4231414186322cac18a40b18162149a091cab915962a7c27e8c5d100103d684b8d46816302c420040eb86320c546438b2a810308f45344073a3fe29ea01eca7b159e2b24533865902b100ee86d80688073069c69b403781b605040be400581ca2be2001c00513860ed400289c30882000c4dd80370d9a42a401c8996806f26dc00189bb006e304a01cc005010100de00289c300e6268c35f8161007600144e18037007200f408389ab0f2e246c489888d17e6110c22280eb0a7237741ea84df1366)))) (q (q (ReplayFast.packedGroup 6 0x2e5478b903f063204bc1d5861f02e208c4049898884ef12fc02b8043198209dc2a18aac84ef2a3c1df8a9f012e2b2c25f8a3b0d8601449448ad50642018427e8c5d14a647b4665827725b6235c46f85730adf2fcc5b5890b1832146225fc05725aa015c04b92890642018454783bf153e2b2c56891a30d6a0ebc55684bf0ac2041c73985ed127d12fe547809715962b4435a91a30ade294c1df8a9f0642018427e8c5d1442013c0648519114622a43748b25161a1fec25f8f1e8adf015c04b928915aa0efc54f832100c213f462e8a8f1596010c56891a30d6a30044728935167e1fea2b4ce37062914ee0f0812325b614be2ac8b7289d30c841a487b08643015c54783bf012e2b2c07487af007e0c8452982d7039628ec8f686c30f5613a42a18ea289d345d429741cb81d223540e54321877e3a0202bd24700ae0c8402191e28643015c1908a69077e03a427485590a762ab2274c3bf09d1015e1908a8f077e2a7c04b8acb0ae61584556913f00ae2b44074879880af0c842b98561077e025c54f8c5d0dae0efc8ba8a690086294c16a85691aca102402b4569877e2a7c04b8c7f25124b6c75943218ad20c847e78a3a8a5f2b2c56a92891dde09da190c3210a5e15a653483bf01d2018404b8a9f18ba1e7c3f087f9158514ee03087f1144114be0218a52880b0efc54f809715962b440748659160a01821dfc405077e489456143bf877e28842978aad0aa615ba297c53b15a217ec2b485311dda1894106852e8c4b0c6418a8397193914be29d8ad1012e2b2c2fd8569151e1ad42fa865922e639ec281852e8bf70efc510856f96e6375a29dc56f0a7628ea2f2c7f5089d15be96a84048a770efc51082390086333221fcb4313d5101690a83bf98ee38cc202843f0f5e0efa21fc7e11d250efe4a283bf1c6635b42b6843f09c339cc571847f820e2e5426b8319034e01fa21fc06115a21ac404b8acb155a01ac28186e7151e1f844c68ac2880b251456883bf012e23140718add00c2251c0ec880906320c54556806b01da0e5c28190b1126e2fdc29d8de11dd90efe6b68405053f1b9c08b4097812e10fc3f08d2a812f10fc4ad80970ade480c23f84e115a23bb421f80e9077e2fdc49b86db1ace0a7a04bcad1087e1384556847f151e2b548d186610fc2256c6dc917501d228ec03580968adf13843d7806b0ade24dc5688dbf15aa10fc2f280e90fa21cf436d829e8bcb256c21f456f887e1384556847f151e2fdc4ad9102887f10fc51086db1f3e478c21fc4e1155a11fc36d856f14d21e746b68a9f087e010c930889301a22b941ea8a7d04561ebc931806125b60f3460e8e5111461cf45aa9012887f13848ba8a9f155a11fc5478ac3227e2b4407491030ede2fe403092db11622fdc1ce83a3074210fc43c88d10cca165441b8f1d1f7d15be1cf881715861384556847f151e27ec8ba810b0ede2b42270c6db061e1382297c7ab157113865108dd70db62d7c56191c7144213845be8a9f01d2014c96d859f09fa339c69388d114a62cec59c44e981d2208a270d1c7042e485223fcdfd08fd133e3708bbd00f111fe23f8edb1442042c8fc447f8dc2232c76d8ad1155a2b0c5e589210ad203a454f8c0508fe23444668b3b16aa30748d383d5132d12365ec8d5888ff168c78892da83bb0ae40ee423183b208c222ec72f195110f64248664841f11742974185830a381a065c0c5019624ba0c2c1850a3e083c021831f00dd083e10786e9030a147c0748d6d087a46fc925443d841e1ebc01f884d0f56476c00984e11f05083e0c2851f064e11fa0c2c1850f56476a0c2c43d08fe1ebc01f839d06da17b42468e7901d244f46b686610e7e25c449b893519c22e0403a8cab00de44cc4938d55030a40fc59386bd08624214712820f0e86259c55180a30bf6104a246c43d0f5e00fc0218c2500dd10f621e92d500f110f621e87af007e0e741b687ab0dd235b4868804f23b6133c89e8971126a2e0403a8cab0919133e3748c410ed61792246c06f215244ca21ec43d0f3911fe51885f5145910f670385ed0d9e1ebc73c4425950a4a0455e4421884a11fa1f6c0e115f10fae07f831887230e7447442f9809634047004223905e19520b2c42104450456025811500d221a41f69073043a03fc792411587ee13a4234406d8dd60be2030c165145e12340368aaf00c24894549406180da2abc8db8ab30fc222045418061022a2ac4286879f0ab236dc646406182ca28bc72e8aeb00c201b45578165022a0e441f5838f0536251c6bd87e10f3e156407543eb80da2abc0b280938fc246dc9128c870f7d01b6311816500c200fc06880531526188c0b2809313e62852030c165145e12343ca806d1572010c5598aef02ca28bc08a8ab10e7e2fb463a8a5c80a7014c52e8165064e28ba029c6230a1a014c0308a1501270594589406182ca0c3c373861e80a7188c3ca8aa11c0e024c541806d022a2ac41f1850d0c462ae496d8cc300c2014c559421596762fdc267409395420454558896b01262acc5758ab90fe6469c5df8ab50f5a3742049c9330c4614343ca806d1c0e36dc96d8043012505963ca806d042a059480b92da842b085463b8a14842b0cd4523804315f6085419a8a470ade05942d1811515622acc32c86b51b8e2a8420a83eb0606078429683d50cf6235c46f8b2517e6) (q (ReplayFast.packedGroup 6 0x2c2dc85150db616e45c08c068003002c2f884fd021616e404a80010a2a0f541e4814e8003002c000810b012a17c427e850d0b721b243e8873d1ca21aa4204805503b205743878d4b172505762f8877d0fa21f5427e85b91b962bcc21a89291246130c43785950316199441b815d1322145c0adc0a702b604f20aec73d0d2217c427e895714ae296c70e85150fde028c1eb80430dfe1a7c7ba8a3c812b17c427e85b911462cec43789290f6e1eec145859502ba164c24887d50fa21df404a818b0dea130c01f87ad1cb5042e000800b0a1a0c8402980e9061e042c530831f0086292a187c0e914ae0c7c0218a408217002c2dc80010642014c085892d1a4a248c42f892916761ebc7d1803f061e0f8c70992eb1f76145428e87910a020db41ac835702b60aa409f88370cc90c8618785b90be249141908d0f16c22cec46789290e1218aa190cd3114ad0c3e2dc89351702042c0628060821714343dd80e90f5e010c19840c58b7217c473380c5007d000600580010a1a03a403085f1021606ce2dc8937126a24ec59d8d25165e047631581b70929042e4cc87ad029d03f63d68012818b16e449a80a5970201163d689ae802310d477040018daa011400585b90002010c00881851c564b1427d80a50f5e31e445880610fa2373c87b40118daa2dd42118bc909c61ab43b087528003191c36a80450866002c0c286910a1a16e43ca80431c56225496284fb0f5e018413b90f7002210240008d65002626bc5798c5b166624a40628f77078d011607e8045058a047207ec00b01fa1ebc0308045238e0c3a07ec0450016143401f81b3126a042c4cc85f101fa014a085c00b008a3f544948b3b0a1a06cc49a88cf11620ba437685b9030a26444ee8c611afa296a022c50d058a011407480431ab9011603082c5001616e402285f114122ed451e404580160184162810b0dda010c3d0855d09fa16e42868045064234c449b893517ee17ac32c8c50864313f44ab8a6114b61fcc220410b801614342dc8edb0642042c03085f1097e282c51e81b7098a3412085c0e90216357225fcedb0b7217c4698893512762e046928fe119ce0d945b68a088643002c286811d099e0184187c2e90b7231548088fa4823b0ba400585b918aa0cd47d289231fb6284a07ec64701d1002e00586e719d20c3c55e80fd1d4a14340748d3b030a399c64b40fd861e1434074800b1262285c2868d3b00c2061455180fd1a22404c5248365126e2cec08e9290861f0c84030850d23ba06145518043149203f41874321830a1ebc021803f06422922202c8b11e35002e0058a49080a0cd450b4405823214342028561097e297c5b9861e897f002c9244405801629242868aa3030a477418787af077f00fc190c1b31c450c3e1bb896f0a1a018469d89a9130e125468880c507460e7c1d088b11d222164485400b877e042c1df86db001621346c2400b8a1a03a469d806112de0464187800b06410efe174850d008603a455e80611a762aec54286b50cb221ec27e850d15da25bc5128c4f100241244518b3b0e3a073c5aa89291ed2327c481883f111608443164321830a4a4a10ac23d00ad075e6c18a2882372c4442a87050e0e0b8c04bc47108da098c497405780ae046c7578057064228840eb8215058a025a10ac11b00ae17b478a913e83af046c02b83bf0c8e45d204bc057064228842ba8ac3077e046c0218a530d221b9c54f80971596075c5568c2514fa1ebc03092db0429075e1908a210236010c5298057012e3edc2a1928903ae29a210ac43304ee0854809877d17ae2ff4748841a8643046c02191f88237015c44083bf153e0c8455680e91586167c96d806109fa025c56580570dce09dc08d805b177e03b45f092528643114c02b411b9276349449b8057077e2a7c10a862b0aea046c510427791622fdc5b08937183a145c1ee8630842b24dc10a893a824724d443c8937167616c428b815b0b2902b664f877d0cc901ae27e8c1d11462d545f9886f193e1df44858595015a216202bc05700d61014028812306422a3c1df8a9f012e2b2c0218ad11d3a1f8456192db0bf2167c6618aac80d7015c09180971596101402891ed00d615840838b9515c639cc18c92111d3d01ae13b8321012e0efc54f8c5d151e2b2c556806b097e4b6c661857915a2102447a44bf951e0efc54f81230642018404b8c5d0ae61f8425f87a30d9e3c7a25fc4fd11ae15bc46f440580ae4b54568812306422a3c1df8a9f012e2b2c7e48ac325b6167c66191c71559048e1df8a9f0642018427e8057012e31745478a210246294c66080c90a3222a458692d5080a0bb478f41238086015c54783bf153e0c8403084fd012e31745658ad10cb21ad46468c011162233c4728fef155a048c25f8303234a41840bb8779041a08845e2840911fe153456192db0bda2f2c31544bf82460c840308a8f077e2a7c568809715961ad462e84fd0cb230044588fef0a762ab2091c32100c22a3c1df8a9f15a2015c04b8acb0d6a317427e8659180222c47f78aad0f7e07840918e4f25b509de1df8a9f0642018427e8057012e31745478acb15aa4a242748a7d097e28ec361827715a217ec6608c01191a1efc49a83811af615a22fdc3bf153e025c944832100c22b2c54784bf14761b0c13b8ad123460ebc556805100ae13a453e8561020e) (ReplayFast.packedGroup 6 0xf1c54944b9a06e0ff417e868c878f018455b8337078d12c64bc84a1882a127e316861b101911462b38c98888319e44f143c7878e291a21ac7830c7e1e12201c7a914e10f9627b86dd0f010e2638d8462869b335c35788fe835f0d340d78389078e2a4a1e4cb8d13c50f1e0308ab706820d0c517827914290e261a683c707124494558438980c22adc1c48061156e0f2408c834d035e0f1c11c850d0c46018455b896b09322a846db806d15060f8c35f87970622480448a891b0b822e04446900308c620121e3c061078e2ada0d7c061156e06bc1e3c341145d0c362dc833a835f0d341868ab10402018455b83c70f664b6c17f8365035e42a2186c061156e0c3435886b315660d749308a5c86bb01841958ab6861b018455b8aaf078e2a4c3d992db069a25ac3cb8915123a2ea45b08b811a4a3e54573871b0f760d941bd83bb061a01641f188a106b90c3628a851d017e0c3428843c780c22adc1e383c9865629721e3c34d00c22adc1e38a83224a2ac43bf86bf122a2e048b48ab511aa2acc32c8343142a038c7c98add06ca078482e83d5188614b21e3c34d00c22adc17c8389868628521bfc65917b622d217cc56b05f238221a6c061156e0cdc52341f18556086a0a2c201022648b206dc061066e2ada018c51924020332010c6cb179a1c8c3658bcd069a2f6401883fb0e5a27a40f8867f1f8e27841c481450042107406d849f0baa1ec2010c34d0d960fec3458bcd1c7e00843b18df0828b1ebc1bf928701b6051405e81a306c50e263ab838886ff1d9c242403182ee00c424f434d8d960fec345834d078e07641bf43c78d962f345ec83fb185e39a21dbc75719e50dfe365907d0d5a10741fd8bcd096215ac228876504b20dfc4f28e9a86ff35540418bf4869b1b2c4a183fb0cfe1b2c3458bcd044a08ac1a984b10ad601345fa80e501060dfc0344321862633fa14fc74f0f0907462e285230d19070e35c8cfc8103020414f897c81030a7c505808100860742040c081038625ec52f41c3847a0c840408a690b520184374834d2152070a1a6c29f1f490c861a6829f141606dc19086230102147c52d862b11a22fdc86889f8864308f4534862301020c846e3818486430c8452d834d9b8e0202190c29f141606dc11e8a690a623aa468287af20850a7e14f834d14790a7e1908081053e1ba4190434d86421ba46b943219ada020652c800b01010c3e7a6852883871eac0e1428f87fa32d2118c83702b508163968b5d0d8e080c65c41e9953a13f448341d7a15245120d9c5570365072e250874f11c506d65ca8a908367108c3688cd3137204342a441af8d620cea0c5c6dd07f6158c27b811d08d207fc026411d8ac6425c763411381be2c6a075c46d0b5a164a063c1b51a0902de508832314b1024e59b8ddc80670ddc494893718aa1ee401985b5135500ce64f8f690c59006e601802c8017002c3f08b450036002c01987e1190e2eac8db850d018e1564089809304620c6407580b68227002c3f08c87175625f2085c0670d41031e5bc800a814b005430881748037002c3f088b30112023400580330fc2321c5d5850d02160294758801b016d0296052800b0fc2321c28691b701d201845d58113001600cc8db80a50fc22eac614850d01d2018464380c7125224dc7f08365023a3514922411d89fa04745e78659101648d4016411d89fa257c54484411501031e03085af09fa029428688db16762fdc5f585170a2a3144147866d07c61c7406180c710e2295c16f88a4822716bc27e850d209e2ccc49488db16762fdc28a8c51051e0f741f283e30186031c51487eb1511029e0de8103026100ce05287b302260474053806109fa16bc0c581af143203240198d4c835f062c05380610b5e13f400587e11756047405281af1252236c59d81d71fda07a474a41af8a4201820c5c0a700c216bc27e800b0fc22eac08e8113014a188c4a98a4b1482282451183e30d86011c28a88a9167622344948e41209e3f8424b871d097206bc44e415d87c61b0c4ca411d9f5a002a089c6db0217100c00540a7801614348db80e8814b2204005409590de3d5a008c8030699002e000800b0b72057403085f11cce00fc00880a705d217c42dc81b30faa1df464f80a5119e18ac70983b70caa3f844128094814b16e405240a7808613f42dc86db18f20ba42dc85f11cce00fc3ea877d193e0e5c05383651fc224b404a8d251042384c31640a796da044a04ac4fd1252248c4968b3b10de349428b859519ce39bc05380cc8023002c2dc815d00c217c473384fd0a1a004404a85b90be2399c01f8953018a24d449d8d25023903163e887ad20cd004600585b902ba01842f88e67002203143ea8c9f072e042c00886910002002c2dc815d00c217c427e8a4b0316339c46788cd170235fc3f7418b8be213f45048b95062e291407682771d4d00463678001001616e40ae80610be213f493080110e7a3452008c6cf0002002c2868e3f19e610241158e47079a112493189c31d563b6c1028e390e1e00420aec001001616e428680e90f5e010c01f80d1175a273c0e5410b8be213f42dc850d012b31541bb89231a222d54437877d193e164c2ca84c30cca20dc0ad89a880a71b0c66540018a1a002c00080530f5e00fc07485b9008603449628185238e1742000c001126e2cec49a84fd0216))) (q (ReplayFast.packedGroup 6 0x40bc87ad009207347938269039a000463b9225047a015c3d680030cd6004c03e817916b2012404086b5073e06d477581f6839b1eb4001807d009202040e68c7706461ad420a839f1c4a0ca450e4323839a09a663b80490102434422141cd847a015c91287ad000619ac009807d009202041da8e3c829f10f4134407da44a1eb40bc8acd000608f402b871100020124040913d157a0e7c7da91ab065201841bb8a1b118a2932001c215009202041cf814f126e2fdc001853b00fa0c7c3d6852f002501f60248081073e053c49b8bf7000614ec3d68013124e01243d68003002602041cf814f126e2fdc29d89fb109a110c3d7804901020e7c0a7893719c205e45fb80030a761eb4009895b080e27ec0008061039a01f455341cd99c205e44ad80490f5a101c4fd8bf7000202041918ffb24aa0732191cce117ee1af419184068a771eb4009800b009202041cf800102f21ebc6db8d3924121eb40bc89050f5e00040248edb21e5000e0248081073e000c0a7452f809202041938d5d19a2288a0e6c179009200043d6808113f621344938f6b0652110c0e68cfd1435053e0058179009200043d687d3214a053c8a8895b0309073656389fb1439000e49a8b8100160124040839f02f200043d687b70f72059c1bc81cd0f5e2414549896315362a448b7914b0b6611c447480030945073649a8b810f720de43db816706ca2bc4477893719c20124040839f039a3e4c18080b721f9123e4e58a2c839b168c0bc80010f5a0d248338a4d149e292c52289530cc2387c788914b1482123c20a844f0ee62e9205bc0e51a3100060bc87ad0092020400080b7047a015c00981cd22a2460c1cf86b117862d7c3d7896c876b3ed419e41cd816e1eb40bc81cd247601241938080839b0ed411e80570a5e1eb4000801302f2012405b913901020e7c63a8e2117861f4c8a5894f0b4624dc49a848f205e0c7c46d8b8111de0f543dc90030e0e19f40b381cd11150ed60bc8049016e0ed2297c7ad000208f402b800b02f2012486f80b79b8e14bc28e87af00c22a5400087ad0092020411e805700263ed2000c9a5016e37f400387af02f21eb4024823d00ae00044868a9b153228ac53f8f3b0d7a35d205bc53b000e012411e884d00ae002c05b8a428a773b6c2a8853b042915462b089488a7715846fc800b0092001c0bc8a991e7628ac53f817900162a6435e87ad15361ebc4868d74867b1ebc0304323940e34f45164179808605e20daca450646284a0bcc179128a01242e841798a3a08543d987af00c201240408179152a4b6c69889351702010c62a8a4282f30124040839f0f5a1ebc030811100861b3c4a48a4300260ddc5af8d39235504461cf8215001615642b9817915210316204809280931ebc10a80c50a7615bc03081b506121eb4024833d0aa62dcc2a885f100c2004c8758935119e16a43e89151022201842d48d7f124624b45aa8d251b7e2e122a8d13900262aec55f8abd14621adc2a8433d8026018419e8937126a33845c08dcb1a2e3784212433d830a004c03087d10faa345c1cb85a90f6e0c5c494892d01da15d2062c7ad0a7615bc03081b50db6249c0628abf150a2af43d08553030a2a8c5dd8dbe818b01842f885a90db614ec2b781b5067a44945be80c518aa0ddc4918d0507723baa19ec1b50db62df40da86db1ada15bc19e8d55207e27fc18083831a310cf60da86db1ada35ba062ca4d018a2cdc19e457597ee3494485844a8adf010c0da86cf1ada4b546b7453ba44a06d63d681b5047a1ebc29d8e4f00ae002c03092db121a002c54d845300162a5430f8a11036e34143158377119a290c5aa80430fba2a6229dc7af036a08f402b853b0ad3002c51587e1190e426a29dc057001634e46db8a9b1456018496d8a950666290c0218a99120a1f746858d11126e2a5c1b28bf70db635541809209164e40fc8fd89312109024e049802c836b08f45e880570016405c54a87af25b614ec54b896300c22a6448681b51b0e1eec7ca837b08c6150c49b893b17ee349431581b71422471c498855d9b6e48222a1cf69015906d64948923125a2fdc5aa8d250faa18ac1cb81b7062e2844076890b036914ee02b800b1c621ebc4868057001614ec37187af25b6344493087ad120914ee005836506ee2db4521451d80160852201c03f14f50d76238846d125d0a8616882a0835f118c82840db995a3be4227406180c206bc55c40618806018455b835d01b6291c0d78ab906560d041a18a5d145e28542a1851d0a76246c489821916aa26b42f68e07020e20242a68c13041a1e942048ab3174a2ad229dc30300c22adc3cb86b12152018455b8ab1196e1dfc4538ab31fa22a0a28ec061156e036c523851d00ca0804558853b196e1dfc5598a8315f23f422a1c061156e036c5238b6d156214ec3cb8cb70d624984559453b9562018455b835d1236244c10c8b55135a17b4703810710123d7c2a68c13041a2a0c2048ab31f5e2f1228ec00f21b64b9a288c00f21b63282274c22b128e2e1c06a403189462294412803089c70b6c34e44cf86e622d21aec1af06b909ce391874f19e62b8415c87ad04e638e21e3c01306a10d7655c806106ba297455b83c706820cdc1a18a2f148e2854456806d09322ac43d28a8325962ad41f186bf0f2e196c6008914897f13dc2ab8174878f) (q (ReplayFast.packedGroup 6 0x1de82a80768003000476a41e9800207a22cec00115b1160e000913680e7000403940878002021a2bec0010e4d02d600080b4807b000401e457980023c0a2bbc001138915d600088c88ae70004960456f80024a9a2b6c00124e515a600091968ac300048dc455d80023a12073c00101cd15660008c308aa700048154551800235aa29dc0012331082e000820a8a6f00048c2409b8002026a299c0011da114be0008c268a3b00042bb4507800228e2247c0011581120e000897e88db000456944598002299a229c0010fc5112e0008ad6888f00045464443800215f221ec0011555101e0008a9c877f000452843b58002287a1bbc001159d0c8e0008ac886230004377424f80022b0456b824f0be2096a127c001049e2a72162c5050efa18b20d8c4fb0b721eec6828929124606dc0d88b3b17ee2d545a085170a6a3b5c5fe82698efa2162127c5b91cce08f63d6840283ef00ac4b9897712c6259c3598310839b164c2cc818d1f1106d652985a91491061665b83371495031e1bd80c682f3383428180af1d8a21cc43b8594827f020c09f41638a5a3824200413f93c6341c2954117957a2b442d491d281e31dfc52b40e9943632dc50c40d380024712068c32b14c232dc53140cf8d7e34ba024c049223902de375928c81431bac02585712089020609b844e80f3000486692bf14cd01de06980bc802302cc238846d0021015e000897f14f62b4c09d813706b901267eb84ad1f262b7488d90372145010e19b921c807f000446e8aaa801701dc09f4007900608ca000c001007e001c08b80d1047a015c0058001007e001c0da8043148601d41ce8935066a26b45df85ed063e3b2a021c04325aa010c4a2823d00ae371c0404043847a010c0248c7700f102060038117000200fc0c28d5d03ee27c203cc117000e000402b8331007e06d45b990d10aa6061403c8953149a28245208a450c760e740db876f082a24d449d85370f22141c0b18b8110c234940788f2f02420d64735899a80f300041df4049822e001c0bc4043847a015c0da8117000200fc07492db01720182003c1b5022e000401f8043009208f4498805700f2002c07492db153229fc5c7806112522fdc7fd8a91238e001a03cc049022e111c2b6805104d2033a024c04900f2010c08b8001007e08f45b98dc700ae2e2c074800b121a399a024c0790102000401f8049047a015c42680131ce1012608b804880f308f402b8117008607340038185010225f48cf89b100f2123c2de8415141e0cfc5144079808602040e6823d00ae001c08b897d000206148fa8935126e33844d882c5233e1cfc127807915d245a4106858306320c545d380b7206a02848b28301110a428c8be84830b410b1635886db22d245720e6c1cd0086045c6f08078839b37841624081800200fc02181cd01d2018404081b5022e08f402b92db001628441b681b70be23412162c23d022e015c96d8453022e002c000803f171e24b469281b5142206dc0c2862a839b378411e8043039a371c00341cd800200fc02b836d022e06140e68935170206d413acb4f04b71eac030424f80ae06d40308043022e06148cf893b1a4a24dc5fb85a90896140c7fd85d31d4102060008043036a020463480610be2093c4cc893717ee08f412d42699c661f2c6ce425b836a010c63480610be20b1402b8b73001615842b6855c849f06d40218c6900c217c408b8001007e093c11e826900ad020608b825b0f56381c11e8117000200fc02b808104d34b6c733425b8086096a119c9a30b4e165a10ac70708b21c120e6c001135a00fa0dac1cd036a046408b8001007e08541198aa3047a015c068800b030a010c54a919f135a378449b8d71150908ce0e6823304b7114c0034233822e08f4367805716fa002c54a4215822e08f402b800b152a085455e81cd1462000401f8de1073a2a144e380071546140c20a80611c4a3af210ac1cd022e000401f804301a1073611e8117039a015c0058dc71529073608b8001007e08f402b8185039a2134524820f935a07de03a8934839b045c55d823d00ae002c54a8185000200fc1b68aa3039a2af44b790d1150a10541ce91ab135a399c049871b0e3a24dc49a871f17ee21840af927f18b1073608b8001007e08f402b8185135a24d403a8043149106d611e8117142e015c0058a95036a02040bc41b5822e285c02b800b18ee2a52040cd6d0ada045c000844701c62b7402883012146083a03ec40917c9001e11e80570102001c03e40818016045c51583270102187c84d407d847a015c0058051022e01f45158333064e290c04085f9213501f611e8051022e06d412d919f047a014408b81b504b630a403e81cd126a14cc4d887ab00c236140008cc5007d0736000803f073a2e04028811704b6154c6148001007e015c0e686f10f56280c030810f2322344c000803f0cb208cc38d8b8106e62ea45a5806110c2045c5188fdd04220db401285a30b6a212c817844f07aa27bc33d84b51ea618b40edc13906b5073600991390466464203ec11700f906d608b817980023e8208bd017244a15a410a4111882a024a03ec001007e25f408b80d08093061410a400383b609d2000c51d047a1eb4001805700fa05e454d81b50f5e018400080490102241469c8d0b25b604442ce41b580fa000c0bc87ad00921474779407d8006) (ReplayFast.packedGroup 6 0xb8c1ae4627891e17c41ce88610b2e21e41a48595091a3b4a165c46d0cd615b438a87130cb6123c241870f0f5214bc2fc8403073a0b2c3e685a31b4a189c430887911de142c2c586fd0b2e1654246835706ce0efc8f78f930a0e18c619f83b48b2f1e442c8835e8b171c2c2c982670a12001a285c7450e8e1bd42cb8139026e2442165c7a9080617e4297848f06ca1f1c269800f05961892205c1390cc90b2e1ce87150e26120c430850b089e076c16587d883b71bdc0ed87f4859724f43ff89370e2a120c389839d0a1612ec42988ef0cb6102c2238e0913ae0ed423581b70e160cfc1de82650595142e43c88611e0204dc93f440b91de21e443087150cb60f643c882e505c60d7438583550b350f6638987150946118c32d835706b21bf413282670272200c285866507b2102c41e44d388060e7438a87130cb6123c24183bf05ae134c313886106ae20cc37b858b1da5189e2018625091d134e1ce84d30c4b24d466244d385ae218443c83571066111413385091005123620182e300ad112643c844908e2164a224c879116e3d5c171880285432f8c673427b89a612020c5c6df05a249e43c1818b03fe0a820c5c2bd04f5047608e8449091904760c5811d0e6226ea0e5c8791e7a241c170835d0395188627e8f9b1fc10c9e56d8459064e141a1dbc07f076d187e36889428c3b1afc5cd461b8aae1fdc83c8014857f202415f8b94821306fc2e7864e80131a6c084821b0012216213bc7f7222107362fe827683971e440e640c78b7e031a0d6c6c70395064e0d681928c3309e417c45818b0218822f3c5810bcd185e2c087b08c2b160430e45e98b0217a200ec5810039121e2c08486890b160424244818b0212020a9c58102a5183e2c0861880c347c4030414d829a01820a3c14700c117562ea80608287050c030447b88f60182306c61700c1182e30780608c13183403045ff8c1601822e7c5cf00c117362e680608b97172c03045c98b9201822fdc61500c117e63d3806080d717f403542778a0609da0e5c723039512ae04684aa817316a405c412389fa048a08ac56b0229064e2ff81928bef140c4aa45d380ca32020aac50302a917461e692d08b8b1c4432545bda54a101a0fbc1f709050c962b183248b4f1b7c95043e989260fa2075c4fd01d5032e35992ce804f009c06540998dba02620b0c16108bd03be43580ee8b4300ac45240298052222a2afc5711b8913b68c0843c89bb1fdc8bf41658da20592268c75509d911262b58ef488731b2c4d043fb8bc23b8a1ddc6130ef50cc62198fae85772d9424142239f220dda0e1d22908d906d6865846c83570f342244185833243c20b4c04b0ae2029c0b441818eae3ffa0b4c225009606aa07bcebf172901be2d08060802f0cdc705859d068628240c28a4500de05a407b81811482012c00b81ab8db2304c26e89f6830306145228169030106161a18a091492382c2ce8f5f0b3a0614520834314122e54705859d068628240838c131f221ae41cb81ab081234244898b551c4a293c5b8825a8357382c2ce8221020e304c7c8854d1d3234246ad8060830b16741a18809141106065248e0b0b3a14c403780f7030229340c289130efe292c3ab9116830b2d54705865d0b3906066848dab122603b45aa8bdf063505a6298806f1c16167410682251f2205a452086b9082a1e5c48d8913043248e20b4ce0b0b3a08940c040f78b3a0cdc1a18a0902060c6c0b48f91066e16741d6863b126e2e8407b833703030d0c00b8a0882d3167419b83431412040c6098e0a81cf1ae4684841512262fcc79b8edd0e921d2c11140178b3a382c375928f00963e4400b80e702d2029c27b8df50fbe3bc426c84d70f02399414e864d0e4a30ea0b4c59d1c16005c7c880e70f523d7c5228a491a06012c3758a3f0c760e7449b893b17ee2e846928cb714960fec52191cb1d12102407684671dca137c6dd40e78abe29142b58a4309f615c4524806f12a60464219859d06121e945278dbf16ee395c5fc8937127602bc59d8bf71742349478d8cb71cde105c3d48a3f05c61a7c337882d104203e406685f7030214642db83e8802f005c2ce81ab147e05a431d839d00c217b40168cc5148a44445244017802e167c2ce8e0b0dd64a3c7c8893701ce2e845248f5f030a29143918d591a6a290a0d5c7ad002d05a63d5801681cf039c2ce8e0b068628247c88937126a24f45d08b810ffe3424520804b0ae2029c77884eb068628242b88e0b0096005c2cf86eb1c061eb451f83310c120e741a885a30e1e193c0d58785058e0ef2073c59d1c160d0c5048f9101ce24dc5d08d091482012c2b886eb014e10e477840e78e7a005c6a487ad147d005e1a18a091c1616740738499002d039e83380e700c206d45248a4f0b3e3e443ee85f11276344469283bb0c5503de6848a40802f039c8338a45068628247c88e0b00c226145278661202617f449b8a0117ee29040258571002e3772073ca4f0b3e0d0c5048f911c16167483385a7148a16f40738a4103862d4468440e781ce012c6fa84f70ae24114234860d09a213641ea829d05761684327816900d20fe400980f7149516f65228a49234e34d449b8a4319c22e840e1818507f629022d3c1071fea3d7c52086b90f2e246c489821916aa374c5ad43fb9ab20fec2b5896517b1167e52983370895))))) (q (q (q (ReplayFast.packedGroup 6 0x3861fa868680731b346da400780160c8c236848f01c2112c26283b5000e0ddc000828b126e2fdc67085f90f52100c01c881b0bc2178c1df85a7184900e601c8efb088d00e63308ffb087a15541878d690d620efc34b8409063e308c22c4007898a0ed4070844b00160c8c109846d0f52008438780071b4a17845ae86c7052a1f04713400788060b2c1df8367073a0084223848f090614bc2fc81ef007210f40168093126a24ec206886110f234941ab8e6d0dfa0a041338006807315547218c231cea041c76180d7085636bc01c861483df0b2c2ce41c9888e123c241843d1e4239b440140e180160c8c109848f08da120c38787190e2e07d42d187b50b5216fc251882510820f6c070414d867a100a070c50d08da0c8c24783b505060efc07083770cc20a2c49b893510b621c403a84031d820c7c17d845903c20ccc69181ef0392035c0a6837081c30ed46ac87b308a627a43638e390d0e389c1fa829513a201a412080e11c8642fa0fac46d0e2e1c6400583230a1a084c24784830e1e13141da8283077e154c62a89291246216c5aa83330a0e1b7c145837713d238e42d3868703c207d40ab83f505f6028c78584a2851725c46df839f0a650a0e6ac84470f66114c247846d13a60a2c283837700021af43308283138210f2262c00b06460f6e1ed82c488ff2edc28343db867e4494283428b80424aec71c89e90d8e0a2a179c7a90895084e10983b505e60f0619f850685430a8428a430b873a0f62017c02f12e10bce00583230e1e2edc10982d5876a0b1619a83be84d3053405e421384d2084c20382d5058a0b7e611847f1ce90b76199850685ab084c203800b06461c3c6ac42c58426101c0058323058a1ea420182d7077e0b2e1478510858b10f408c848f04d20c2410984070a66002c191879108da120c387844b08a61c6438b80c7089e0b1449182cb077e0b5c62a84030b520cf2165c9d31f262b741b28c990f760adc2d186830aa109a6109840700160c8c236870f08b201cc16a82df05c20efc4e980e30f52112c38c87171ab2111c22982cb1fae09a2165c3fd23921a0c145c20313a109a62478483087a160c5ff80c7126e128c5fb8f210d39084e2478213089609a42d285f884d3002c109844b04d20c8c14582cb11462d5429787d485971e44387851507aa34fc3c8851507aa145c05f870f05de0efc9458b0f06060e141008dc300e50a2e1cb8b950ab1084e13487910016123c23684830e1e1c6438b85b904260b6416d8c551252248c4968b3b16aa349490c85050596384c1d083da84271ecc229848f0b720c8c23683bf05160ddc00082dd0ab2084c02e84c50a0d0b765ca82f31c6d084e22c855905be084c185897085174aec3638969181640cc4038e6284d30f042c583bf0016112c2c18269126e0a164d683d884d3112c2c1843d0f222fdc29a87a9015e03b4247843d0a02112c2c1850d02320c8c20182dd073a26b42888269127a39bc3ff844b0646120c27f88ad16120a14145851d00a22fa41de458b88960b5c1ec4269887a1e4446888cd17ee2d545a08bd704d1140624b849d0936402c5f18c1c858b2d545a082c489ff016465943c18b0610f4247846d0906031c4d585b908da0bcc65e8745058909a63c8843d0b0609a429a42f38f221e3c49b893516762e042f585170f760bcc1df430b8f2224dc49a8b3b19c22e0428b8515174a1eec1e0830a85fb0ff417e8c7089d321bc7d944e78f2217c467d87d0812b025445142cb85d225c41658376801719ac2b6800b07b10f862f883a789fa395a165c7d30e7a0d52119c7f50fa5002e335856d0a5e002a0c4c26504ce15f2005c46d0e261c54335856d0466162c1a4865b0b1a165c00583bf03120b2c1b7cdb318261b4c1129165021e0b0c92c910102190b2e1ce8349091e120c0f283b50bf2169467388cf119a0b2c619427f8c1a17ec00a408f89fa16940478ce683cb2e5415f8809020e367c274418987c210f2005c5970e2a1c4c32d848f090616ec00587450e8e16ac21e84fb10e2139c4318b6b10ea486474484630e9a19940c4835e801716ec38a87130cb6120c1ce83a70c4a140427f827f0fb6079449b893510b62184477836f06be016429c88991076002c64146258cb63b4a1d3c65b091e120c1d345bb873a099c37b87150e26196c13f40539e6a141c0298b03088d16ae19a8333076a3cd4283427f891e120c76987db0f1a24dc2278b3b10b616ec1b7867504fd165e22c865b02b213f42fc458d8cd615b4241846d091e196c38a82330e26162c00085f9074f13f42d288711da622f41d383a9134e164a2c5c46d0cb61e4424784830a5e17e44d685a5089224d2284c7db1da624d4284886106b2276c1ab44d380e63bf2119c66b0ada08cc2fc44bb870a3e4a205cce7091d08ce335856d080e08cc1ecc7a908050d561df853b06663ffc2834233891e08cc312434f86ae0d7c239840a84670e74247846d0e2a1c4c2418233059721e443085f10e8a1d1c37b86f50a1616ac23186650272166c3c8835e84670b2c335856d0f8223bc43c8861073a0d2424785f108da1c54389865b09061f6449b893d0ffe1634385858b04ca099c2d5823309760d541a7885309a60f642238e09076a06dc19f91948b1b21e4430839d091e17c423687150cb6120c37e85971e02189c2c6835f05ca) (q (ReplayFast.packedGroup 6 0x24d469682bd2251076e2368007008e17b40ed82a3080e10f427d86350c6e168c241870f0b0205fc15c8da3032609f419185790e2608a43d48403073a0b941718449116224d43ed873d0e8e1d143c0857d0da20bce7908446857311b420381cb027a112a0edc5a303b50a8e00380470c6a18dc2f685a30546076e2e681da854711b41bb8661080e10f427d85ed09061c3c2c080011cb21e0435883af088e1b742b683230e261c543d48403073a112476642139b4e2062040c06700c617a2023c213008e02040c9844b087a101c2d181cb000e11b409e847f05462e3c0a642a3839611b4225813d09f6248c19e84030aee1bcc0008aff0d8e25a41df41db8896399c0a6413d89f6120c2fe8e67080615a40ed837b135620d4151893510f234b42ca85930df222dc059813d02fe005415c831485471df447541db8bfa13fc3dd84e91245064e3358407087a13ec2d1800708da120c3d985cd1b46177c3d4827d080617f41ce8193077e0d9c16b835f045203ac37d88c110ce0d5a0c9c407087a13ec23688ad0406081458d800105e502061098407008e10f427d85a3000e11b4241856d064615e42e687130e2a17f411487a908060e7422482d705ca0b8c49a87db0dee1d1c3a2850b117a230459d886703260d6c0ed8080832713ec1b584730946168433288250a36064c066422990e222f42c986f506163b4a023c2130396001c38780470ada05bc0008da30fbe15e411480bb1cb219042ab87810f0e0b441884229a222101c2e684fd0fbe168c00a84bf045215cc676422986ee0c8c22386b51b460b343ef86970812151432089fd0f163484188416f880e173427e8da30fbe0c8c2d181b3088e15cc888816f076a00543ab8515059a22a43c38783111a137c35886d31c82141a0b7c10f0366111c20385a3222202ec2a683b50c82102428a88a9111a05bc28382d1183d05be3618efe80fb10a41e940478426072c003870f008e368c03e816f0d8e06cc69f8039186e30e20b7c015021e368c3ef875d07ca05bc3c38641017505be14a82290d1901f60e580070fbe1ea4201839d1b4609f420385cd09fa11b42ee87b30cd6168c387808905460b342808377000219840b786410aae156c03e878b088e0ed43ed86b10dbe180430185070aca23e4390849709362d8c28a416f811214041bb82a30bba368c2e685a322221f7c3d48403073a09f420384fd0f6619ac241817509ee111c03e87db0c02180c2b288f90e42124424d8eb30a2a0b9417188a908260f2c2be407d880e24dc49a8b3b1c1e145c1df80bf001e3d42023c1cb0426168c003846d0e1e112c38c87170a2211fc0b780150a020ddc00085770ad214ac08383150cc20a8c2038483041a088416082b30a0e011c32186450a8a1e1420486b10d2e35d4300891e808f0acc16083b507ca1e1c22a844709be1904358804700fa1512295c31d05820acc2a386430c821e1a0b7c1cb0b46043c0b780010aee11762b4831682df072c087817f0426001c387844b0b4611b4241845d02ae06ec0b789ab03520e5c2b4840306da1fd402e445d8d8e144423f845d0bd114462d1806700c617a4288810f0176153432186410aae131436384290f1630e414a868e8a231404262c001067a15da109c5a30396001c38785c90bb2176c84b856d023a084c73a854f204e02ec26285018d8e26fa262c42f17ba348c295820300bd084e08e84c5042513fe2fe8d10842710f4223844b0bfa1f4449b893517ee2e047f78c5506ee084c1df44c58e7a0004256cd3f234238fa23fc5cb0b9e01a222bc46709b241121b8c45709aa12ca18fc4ef09b61e02179c6b10d8e1b741bb86610517362422341cb86e20cf41b882f3064e004c22c870f0396000495d831f077d072e009828b080e16bc38781cb257615642a9805c83970a2c20385af09fa0dc41a4846d06ee1c6422c84830ab201743e9837b126a26ac41a81ca87c3050c03743d187a23c3a1afc4fd09fe16c409b83e110c622f41af86fd0b310f8627e8e8b10e219a437d86f9100621921d3c863126e0e9a1b8c59d08b2100c1cc80730516101c003846d09061c3c1b8856d064615e43ef85f90e261c5427e887110aa218c49b88a3074e0d943e685a31b460c9c1edc40705a207f474b83050ae6333a1d3c35906ae04e409b86f704ca113c3ed86010c590dc6387856108fd0c3e2ff854685171674387828b176e0c9a17dc3d51a7d0ade16e83be8517001c387856d195e1164145856706520ed2145c5d90fbe14a42ce80e30503174c00741ef8b263c4c31540779fae0fd42aa8fd71ad212b42f390ff02de07ec03b400b9846467473a4007801607bc18783bf0e1e0c8c0038213840638e2003c00b042611b4003840703de0dc4387832305021b1c34383d505160adc2c182fa856f1b1c605868708a640cc15b81ab13050a2e191870f0d8e1a1c1ea83710a5e17e427e828b0a290bee21e84fb183a0bec4514371891e16e42d285f908950c3e14082dc85f72d5442a86f30fa10a2e75988a30df23d2a140c70f00160c8c0f792bb077e1b346ca86870502089462b83cd07d60a0e19a83b485030c8c38792bb0b3907d636f8d9483df0ddc003840708da084c24781ef08060f8419e41ef88da084c003840703de0ddc29783a70bf107be1a48001000e101c247844b0b7215da0a7c2a7029d) (ReplayFast.packedGroup 6 0x101c330840305ae0b141da8809224210f2020c7df0a0e0c44085800f0081017604487df0f9a13dc4fe816d0f0e0b0402e416d8fbe13dc4fe80890f9a0acc02ec05d0bf216042ab831d0cae041c87841498d6e1ad42838447059e3a5a045c1cb000e15b4191800306ee00cc38785f90286160404580dd0d6a111a0a1c7df0f9a153c4ec852702ee04f45ee832509ee113486a413d93b205dc2a787df0a9233741408f548117001c2b685f90006000423683770cc210f42c085030bfa03741454081887a404c6718430800702042b686c70316000c4b481ff056d010619983be806f01840a486168007062c3878007039602042b686c7032e022400180410066066469f808b13d201a40b681bb19a600da045c70f000e072c040856d0d8e062c0cb808b089601040448003033234fc47d803308da05b4669813d0c2e182c037814319ca018209ec40701160cf41d685af06c604f40d0819d0a9a10f20b6c08b11f61a940cf83ad02da0d8a0cfc6170c1601bc0a18d5f033e0c720edc1ab1a7d00de070803683331b1c0cb808901163ffc16987830f0a13dc32480bb0959065e3ab8fff1e1200542778cc70f09062e04092570ad905b60ce831c808302042b6870f1c7202042b681cb0066001c38786c71a7e01046058501021e184c05d854d03161742020cd3f05361b1c04f808b11f601041f983cd00d2315c356816d06a640dc30b860b00dd010614d8d3f013e03d436380411612364c034895d1e91010604592df07fe01040c5c45d22f9027e36387571ffe38fc784809f2342109c87240f58d8e04744f480e11c720a6c6c9806901ea4b7c85f89df1e92089416980150eae13bc3c241898606220c3298fa90b0105ce1c581730da635ec0a0820682e7498465c413b877e0b5c2368483064615e4389871510e20e9a04ec54f140a02ec00a87570a0208b488082bf01610206019870f000e1f7c3e681cb0d22020414d838b052e0efc199850701361b4c12940818e1e00cc00387df0f9a011c0e5808109ea01a4007817302ee0efc04e82dd1b660b0c7ff409d86320efc348809b044a030419c83b481031c3c01980070fbe072c04087870f161d5c3518c8b0ca6069c04e40818e1e001c3ef80330f9a011c0e58081059e005409d81a7034a31b209dc653032e066463640818e1e001c3ef80330f9a011c0e5903305a61da404489fd045a0174649910b1ded0176329864d121243c2023c08d09de1d543c38781052e1b4c16940338396001c38785a3008e13bc01987df0bb217346d185dd0bbe101c13e84fd00ba1d5404084d10f0e15e42b982d1052e0a54283813b087a17f47598c1d114621bc7ab85930f52123209dc08d0fee378c243819b076a40ec19c8307077d017600380330b9a176420384fd1b461f7c236804709de12d42d181cb0e1e0ddc000866100ba076c2fe8603087a0ae422387a908060e740c5836507160a5c1df878b05ae383c358887111ca218c34b883306ae103c09d818883171c3c00381cb008e00cc1bb846d0cc201742e685a31b461764203800103b617f421e87df05721ea420184fd04520c8c0c58507033618c2114c447080e0f8c35a8c8f1d66078416b82ff077d076e330827d09060f640c9c4fd073a1f6c49a887901d6112202ec46d06ee19840008007006617342ec84071b4609f402385a30bda18440c983230e26017449a830b0fb5017627e848308920f62019c007008e13bc0e5870f0ada02041bb8001006618cc304861100ba076a040c08d0eaa1b1c88b878513860b4a019c44b0ada011c046808b0396001c23684830e1e0ddc00082290c86017404085c9212e076c81384dd081249e435886171c4a2d6c13683a119c200cc1df4081800e11b40e580470ada0ddc00082290c860174223866108961c5c38c84b5011a120c203802f16762fdc670808109fa21c40a7843d05461e6c13b83b48547074c6328ba4829f17f492140818b46131202ec46d06ee1984000844b0e2e1c642b68007008e13bc25a85a309061c3c08e84070aee00bc19e85a30aee101c36e84b5011a020427e887100ba0264169878509b2119c22f804d07f218f202ec44b175a0efc2a98c5505b60b642ba805d1256180c1d088f3029e15f4238870a8453198422587170e3213bc25a808b0b46120c3878229080e15dc0178bf719c20a8c21e835f088e1b7419e808109fe40cc04c855286bf10c45d78fef0a0e1ac47f3847e8547168c04584ef045215dc15c844705460cf215cc08b083e041c25f42a3890612d422587190e2e101c01785a3057224d415184948573120c22587190e2e101c01785a312e20e5c24182a3172a0ed2017c929126e00ba151c4fd0cc22cec67088710f3614540e989b5086e2e92114c5c9023a076c73a854f02e9076e223843d0a06404c2fe8ee6808f168c0e580070e1e011c31b86330c6a076c2e485d90bae425c2b68485023a111c1148287087a17b41518580850f1b1c1438e38854711b41bb80011cb236fc3c089370d6248f2114c44b0bda11b43fb8613059a14043c3878b06ee000415e82c10d6219846df8937126a33845c0869718aa10241df8e490a92077c08641db800e011c31a86370bda168c0e5870f080e076c2ff87f70c2613f44fe82291b460b343c382c1062908a638789fd039611b42b6844b0a020ddc0008dbf0aee))) (q (ReplayFast.packedGroup 6 0x8542d8844483271164269840282eb00cc3ef818b1aa217b43394039880e13f43788579064600cc3ef8003090600e41bb800102de17b4339805682df0e743ed8193126a098c4778e1e80af101c62784468073101c37885790646000c34881b30ae600e4283809b0da63cd4027851511522c3433e81e104ad00e62b98447080e1bc4191800302dd00ce37880030b4617342ec840709fa015c1bb8039064600cc36986d10a0e111c2b9816f989a0572019c6f1007215e40ba87a90806015c1bb85cd0bb2101c27e8da30e6a168c3ef8003090600cc31a84f709de06742b9850702de0b4421e87830bfa1cf41e288a30a2900ce37880390af205d43d4840300ae0ddc6d1873504fa176420385cd0b461f7c3c587810e7a1d5401982cd0fee05ba019c483006610f20cecda30e6a17642d1863509ee13bc0c2816f087900e602b83771b461cd45ae803904060ada0bac05706ee368c39a85d90fbe05d45ae86c7007234fc0fc828703563ec20bac7a9080611641d2807300ae0ddc2e685d9080e13f46d187350b461f7c3788003064615e44388855126e235c451853b077e0e2c1ed850702ba111c36884f702fa1e0421e873d1961015e6d185d9080e17342d187df0cc21cfc0ce84f700ae1ea413e8483080601cc0c985ed0bfa10f42ab80bb1ce605d202bcda30e7e19842e685d9080e13f413e85a30de2000c438886311e2387c3d486f100061c14238848300ad067639f86610b9a176420384fd1b4609f42d186f10006120c0ce887110c623c43828e1f08e21ea402bc403073a064c133860300ad067e35a8b1e833b368c39a87a9088e1cfc33085cd0bb2101c27e8da304fa168c37880030906100c039819305ae17b42fe83bf087a0e2c8888c4f0646080c34683cf0609062e22383230d6a1cfc37880030cc237ec7bd843d07aa0e4c2b94185800611b42238323080e15cc448815c80af100c23680030e0e09943828483042a11bc02b836b1e5615f20bbc25104a61bac027416da182020a0aac5af1061052679c8bd8827710ac35340b58ab61fdc05a899e824f012c37284eb0ae237b47018dda816b156c4dc40998a06404c3be8bd7098e3a443fe4095882e19ba019c5fd032500be2d88137012a1452008d111023a153c6a380bb1d86151483f842f09de193a001c0030e1e001c0e580330082022c017846d08961c640089111076a0cd41df8bb707810046045844b06ee0c2423684830bda1fdc2ff80011b7e24dc49a8ce1170221e4005840703d213f42d785210aee3d5c2c983ab002234b40e982b1057a1a643588434801717fc30887f70c2604742a78d470a4e3b0c5ee800b2226089c30b8c2b03f609ba017c00308da1c3c00381cb00660104045844b06ee000404c8507024e02d40178406816b100c21e811d088e105435e813a805f141c21e844b0e2e1c641bb8661090605540178431088d00be2258507024e100c21e87170e320ddc24184f70dba02d4204841902c200bc1ea8b3b09f6386c19e40b586ee10f40a480b482ab0864670893912f200ba0a4c3a3074213ec2258483029226ac5fc862c8293100c22585c306f613fc19e40b592e2389449b8ce10169049e21e83770cc2120c6a48937126a33845c08431088e0474203855d12060b9417189ab0cde133420b80b5847e2e9204cc44b0e1e02d408e8407013205242014099887a02642a98126816b112c0a480b50805052636f8d49126a01d47c083be816b10f42238415016904ee0aa833c824f0cf42d784fe816b10f419e85fd1bd6404a045c46d06ee19843ef87cd0f52100c00085f9073a022c05a840709fa049c21e85fd0fb63b4c49b82d717ee0efc0a79099088d049e3ef846d0f9a00040459111076a049c32984f5001e0b12093d0f1030a3ef205ac7df0f52100c1ce8377023a02d42a7813d22223b0c26540b5888e10f42fe8bbb0fb5022e3d48403073a17e41bb85ed0fb624dc49a8bf719c2022c08e8447014e3fbc21e40a78c22050a045c7df0bf21ea420187cd080e07a416b83bf001e0e34456909909ea042c22386b1029e26d421e820d0fee20244fe8cf11efd01063878007039600cc001856d008201741df84ef00021f7c3e6836508da0c8c38a871306ee198424187a90bf2100c1ce82d70276142427e85030bda101c21e854f0c990176277808d0fbe1f343d4800f0716459402e810b05a60c4492083710f0d0176277808d062a0c5c0458df72482091402e408b89de0924120831f00bb0c0c329864d024e220a020c70f006615b400387df0f9a072c001805d002a1d74020800f071613d43c3878105a60924443831880830c8c00183770e1e001c2b687df00661f3402e81cb0eba022422386b5000211b433083bf00821ea40a184030bf2119421e408989ee1e1c3c082970dd60b4a020c0030396001c2b6805d002a000438780330fbe11b419187cd06ee111c35a80410112022c3d48da081170a5c1c38069058a05b40dd8177076a091c7cc40898e1e001c001856d00661f7c3e6804106460ddc22386b5077e072c02e875d002a000423686611bee1e1c27a838708060b140b682d7076a092c13b80a7087a02d46fd405d8006072c003856d00021c3c01987df0f9a0c8c1bb846d0112022c02e8041029208843ef800f09ea27f418a414984421c3c02e84470fbe05243d4816d877e) (q (ReplayFast.packedGroup 6 0xefc0448333066a141c1da8f5f0b3901ee03d890081231ea4044800500be17e404e8447077e0c8c201848f0b3a0ccc19a8507076a3cd42aa8ae3020e39cc1bb840909ae185466286b50cb2069c49b809106350276002805f002d023655d86bf150902263d285f90f52017c0028017038d018e5fe8a5e80bf068c2ec87df011227642a780bb00c6027402f907f0e5a1404053865080c727642ec81b302e20ab41f6814280bf1764044854f0a4e068c05d89d90fbe1e94002809d016241fc027808d003e0f3402f86570ca2111c1df832308da04f403185ed066632bc1048507048e1dc43bb8254813b153c2ec85270fbe2b8c0cd83cd013a10ba046c0050bb202242a78527034602ec4ec87df016241fc027801f079a017c32b84dd027a018c65782090ee21ddc705822104a902263d487a50346176400281a90ace0224113872d195e368460d80f50b4e382c04540898bf2159c3ef85d901ba13dc32b81bf037a2be42c08caf011a136c0444227800a1e943d485f9038e17e43d48005066e292c5208a45147e1afc2fe823483531e940d185d9000a06a43968caf01ea010c04541f9a3ea17f45378aa724aa35220e8ca4f1482291452685030bfa43720b8c7df0bb2158c0b841c7877e10f4201857905ae0e420d4c0050f521e940d483bf087a100c2bc82d7073a23a42fc41a9800a010a0b8c4f71efe195c0b88528834700142ce4195873a29ca0c4c1cf005105ce5098d0d141905b680987d10be22a8a094c91316aa1ea4041c08324362afa07cc7910b31020e2f891f480cb2dc40168aa280bb3e8c5b88d1725d5011e071805c803b0f24034400581f204a48a280470bc200140fc87a9003a0fec02785f900ca0504041839702e60f240b68737040207420b6d14502da054a0b9c1f30345020e18b8d21021e005463e83c90106148c2a08b9882db1ac4930833082a70d0c0388a1682830d0c507406580ca279c29683f1021a258405e91d102a500760fc80f90252451400280470bc205b40a0850f038a10cc03281c705d214340c4839702e60c6c886821d0106275c032847b08f2007430781a9002905ce07681730bf106268a282390686285c5098a19216a05fe2fa86b3226905ce1a18a0d14260e7426041418bc2110c0a083c882db08b422185288253011c2f0800503f22b740718f9302da07cc29683f101fe02f40ca812904860faa0b6c0470bc2038c02e80f9000a447414784bb065a0d045188a2d144e17d411a405d87ee26da023c0f9001e3e4c18082ff01ca01a40fe9144800b17643ef8047001e0c0400287cc808f176490f87a50bf21f7c0fc806500ce13d439985d3064a1f342a782fd02da0624023805c82db1f7c3e6817300ba047c3ae82c11fc5047e3c08787049a0c4207cc1f90452089c076811f15ba3e4c14d80f91af60c6207cc11f01c607e47c98add053636941c6800f09760464114822701da0c24174823903e60d1c296885d07e220ac05180bd01f205fc0a985f8823f0ed419f8507047e047c007806901ca0c0208fc3b5067e141c11f8da5023e0c04116838502d9047e0fc83b5067e141c114822701da304c08f82ff0f4a092412587a9062e0c648b28221048a09042798c668497019457c4249876a1ea40b6c16d0805047e0fc83b5067e141c11f8da50452089c07688a7023e148c60a83c8823f0e14201838f06ca01940fc83b5067e141c114822701da304c11f8da5023e05b41ce83fb087a0c942478583177e24ec49e8d250ffe18bc1de84df058e12cc37581770f0a088410e84d5010611f43ae416d84520c8c1ce816d088e07e4114822701da0cfc2838c1306ee04442fc422985960ed419f8507245a08045b680e51392003a113c229044e141c19f83b515ba038c7c9856b0536003c6d28662844f07e4114823f1b4a382411680e500d20fec21e81410106089c23d89d6845b0c0429683f7001d050610e814084530c8c114816d887a17e40fc8447045a038c1da804f067e141c11f8da50f5205b211fc38b23dd05b60fc822d01c60ed419f850701ca08fc17f87a523de05b40f081f308da000c03483c90a9e123c2f88249021e091c18a916507660b0c15a910104b20ddc8fa86b1164224da123c20d048e026a124cc1306320ddc10682478d6a35d211fc1f9045a038c1da833f0a0e003c1c7823f0a4e153c24785f10346020c1238c1306320ddc10686b51aea1e9423642478a0e043c12383151a42083404d80150d6a35d4210846c848f0c4c6a083b2834708740d18c7c847f148c1f883c912c208740d1c31904a2068c15a83b2845b0c0c180829b070a003c1c68da51c8614a429683b507e20cfc28389e712c204349778153017908a62fc8227861613020fcc079064e446c25d822708b210f420181f9073213042fc422780f20c9c428911b0976072e30c81cb042907e60768079064e446c42884bb0c32072c10a807909760c9c428911b091e10f42018f9716ae07e210ac0f10656244c52d8a5f14aa2d547cb42078b060cac28f41f980f212ec19388512236186407181cb01e211642c18bfd126a2184201830106ca003c6d885e1026a14b41f8830303e602f2078c32b01e229820e5c07913a60c9a0ddc001118e0dda0c8c19108c1025e378800309061c1404b8706833b101c27e86f10006120c42788711da623cc45e83a90e0e) (ReplayFast.packedGroup 6 0x1ea4539406b86863fe40358a1680bf17c42fe8aa30e7a1f3c02f80898656297a02fc05f0682054c035cf351461017e55d86c1011a28c411290e68073123c20385a5087a13ec69381cd08360f8c03540339eae08c4056402f8ab21f4a007c7a5012611b40198003000a101c24180c50fbe1ea4201800f06ee00042fc80270bda17f421e8673088e00bc191872d011500be27e86610d6a067c1f18c4f0cee0b942d8811b11ad009e27e846d0cc20e74001848302de3b4c3ed85b105c60b9449a88ef012d003e04987a9080611b406285f9001e16ac049836705ae001420384fd073a00cc06287df087a17f401783230e5a2d7469f87cd05360f540cc873d033a1f6c3348667126e24d459d886110f214641ab80eb04c6009a017c2d7073a196c199886d1da6017c283400f8f5217e4049840308da000c00284070906031431183bf02860c8c5e88507001e06cc0f28039088e15bc1da85b10b5a1b0c0ae88df11c2223c802889d08c611cc13181e705920a32007c093018a0efc5e8850702860c8c2bc8005080e1ea42fc84fd080611b4019800309061f7c21e85fd01e21f34007810b0d621b44223856f163e05747c3802f05c60b9446b88df02362fcc04487450e8e242c10980ef08b503c62fe8bd10a0e050c1918579000a101c27e839d08da000c3ef862315f21f140ab90db076a03c444488b1126a377483887db08121fd439e889b137a1a9c223856f030a1ac42d6900481e3141c27e8ba911de22dc0ae82e305ca111c04b84f70da21cf414c40e997522d8445b82f50cf9033e3598a1881271e9404940a58ab61382049c7df01261cb42fc80c5014a1ea406780e901e20cdc11181c70d722902078c79712262d540788d49066e419a078c337147d03a60fc893717421e5c70586b100860cdc10581d0819f031404980a50f5222b42fc80cf0d621e5c4898b5523ea07e42f691112289033e456872d019d02960a1813881271ea42fc8093000a029407c80e9066e085a074c4fd22721e5c954891517522f1c11180e9149e0b5c53c40e98f2e244c5aa891516c22ea439f8971229a07a489540a58f5217e404980c50fbe00140c580e901e240b494b849909ee155c05d88b9014a195c69087c313f903c689c83090f2e244c5aa91f50bda180488881b50c46074c39f8b5301e210246f741d38686286a078c79712262d5464f891b0432223448a8ba909fa4aa439f89b520d225c46a481d311d644ac9108a0d0436226c43e80f081d307e449b8ba106861e5c816929700da03a20c5ca97120a454c49b8ba11ff228ac1a18a11093201b40c541e9993e07a40f587f50d01081655286b3154d07ae47581e983d2029c0f5844e83d313f42d8916083172a6c54b8a99152229fc35985f6826f1acc7124093818a024c09b818b1c15064e380835683173cd40214137818a024c3d48bd103ca451207cc3371485024e0628bd11e7e1ea45e88093073a455a078c3e32009024e00287a90bf22f440ba80f10bfa13040499135228a03b420486b1065a0c5c27b82370ae23fc4216889e81e313f44b38aa91d1e28b453780f10d82245448d8913175221e445b881316aa197c64d82e51a92327c5ce87470fea1954227869d026e16c423880f882eb0d0451541398086382c6098103030103163d28205018a11b422c8005080e15e409c837700021ea42018073031610f42fc84fd03d224d40ba418b80e600cc22c87df09f60ca40c9818b076a17b427b92b6827303142bc846d0ab2001420387a900e604e421e85f90af211b420384fd10aa235c191800302fa111c58f815d0d62141c60589e1002a0eec03c413980e613ec3c9887310ce21dc2fc84fb00e6100c24185fd032603ac3a28747069e098c38184450b3616c409c85e4818b1e9410280c4819f1ce465c40c5818a1ea47d1832b14c2299453186b3166103163d48fa3018a08142ce85f9000a05f41958a6114b2299452a8a5709fa196c35f87e7019e187489a879703c2161c05f891512260c145d4886116aa0d9462f8b9725d5085e83d8a4a818b1e94062420b89ee0f94025857108ad031606282058b3a22b41934143915a0812098c59d21520c9a078c4ed1549031619380f10f523e8c09891390bf200140a187d3126e16f427e887100f222fc06288ba828717e48a881c90d66050c92a413189ee1f7c36882370762005403c83270ae2012c0de88bb026232446ab40f18bf21ea47d180f1039249dc3cb9135122617f45aa8a5b11562aa20e4c32b14c503c607886b10da644d42fe8a5b065e28b2078c1c90e7a1f4c49b8ba101e108261958a570d7e29820e4c6a70812024c1958a5a838f010c07bc1072222107c07b41a9866a0ccc1da84990a0d068e02184991c15066e2ff854482e301e47bc8326828717f489a413d87ba264a07ac3ab0ad21d64215834d166903761a08343065628cc50c849914c102c631188f6814f13f470a409d94561264508408987ae11c4206881c80bf1cf420486aa800b022496e87a5013a00141df800308da1ea420182d7073a017c1bb80011a921984743914b126e21c42c885f880bf027400283bf0112017c2ce8333042e141a02fc09d0f52100c1ce8005077e0d9c16b846d00be123c21e8583177e24dc49a893b17ee2184692820b06ae098c13381c90bf1024616c84e28113024402f8005013a)))) (q (q (ReplayFast.packedGroup 6 0x1964203879105da0bbc5b4407d806a00cc1bb8407077e0c8c2ce807d010613ec27e843d0aae17fc73982828107167420383bf0106001432c88551246112c35b850701663d1c3388af0816702fc06483b50ae2012c45d80f7025e102421e80ed1f09020e002844b080e196442a88571246235c1df80831e8e154c2e387b88107001432c844b05ee19ec2898c5480fb001427b83770cb2101c225879105ae0b6416d82ed05de0bac20180b30d621adc283807d0e3a31cc1ea8335076a15c407b855f016d01f600283770cb2112c041807d12521ef42e185a118e501f646d8b3b0cfa01f428b40b3800a0bac17782ed05b60b643c88659080e112c5b480b30b421c7476c8814816700143c882ef0896170c28b8b3b1252078a056c5c110f5029e5ad89b512e20aac3f4408f8c0e44d40c78daa806700cc54b80351532290c0028a9f0d66258c311808f0f2d028e2d781f700b9022e002859e80670cdc5258035042e293401980898346167202ec08b0f2d014e82e90af05120622019c00514a6254c52280330f2e2fe448a891b12262d845c0821916aa2fcc66c8bd7116a1c740c180ca806b00d41df808900a6167479a82dc80a700d41df80530b3a235416e4053806a101c21e84fb077e0c8c04480030af2167405384470ae603a449a80a30a0e1b0c02e8052814f05a416e40a3844a06047ff91090e7a275201ac0f9066e00d2049c74f0da61d6c66d80b4806b00145298953006a022408c8093122a125412d4035866e00d2045c495122900d60448093122a2ea45c0808b148a00cc01a409394961e5c7fc86bf144629040b4859c806b00145298a4f1496254c48a891317022d545f98adf17ae400c01a408b800a294c009808b209e29042ff823a811f24541788075097a2a6a045c0051496294c0098d8f18bd022602182d481071eb4001407d8b86168202ec2ef1f0d014e19184070ae647aa01cca7514da317c5354033948613ec522402789fa3792007c4fd0be21694007839d198a0da489a8033126a124c21d88790b260f0c25b847515ee1392007c5a50be213f40078937126a24ec59d88791a4a008c28b85150b263d5c2f986290786225c0ad400f8b4a17c427e8c9f16e21df43e88053077201ec26181ee800f1d3c67940058f4a00e400780050bf2001c203848f0be201741bb8001004e0f6202ec40709fa123c2d2872d1a7e1ea41ea84030a2a097c45140238b6e008a01cc7a90bf2001c396800f000a017401c85a500fa1e5c00b86b10cd60d0404181b5028a28da041c5a50be2029a03ec4fd122a244c5b08b550a2a0bec0414039801e001c01c879706861ac400b8341142e05145184039801e1ea40ca8a73157e17e400280070072017427e872d122a244c5b08b550106352464f80650d8e34fc39e87f507aa2f043548e1d10420cdc28a8519146208ac05185b1068a033202eca9514da17c41ce91350d62005c1a0829080a716942f88b710a86327c41b8053119e4362029c4fd16c2024a01cc5f9000e1cb400780050f523e8c33592a50072017449a893b10f234940e184fd011217c42d28033011644d201ccd3f07aa0224019c4fd16e2169466f4007801e00cc2478005080e17e423683230af2001c01c805280d7123c20385a509fa06dc047840b054207bc05f88cf07aa15cc235887900fa1b442118f5719a604d412e40538b4a13f42f8846d09060ddc00087dd1cae313c2738937126a24ec09180b3167623bc6928e170a2a054470f85f30c520f740d781d504c215f201cc005001e123c203832300d60c242d284fd0be2120c34880ad077e349c1da8053087a073478d8179007224dc49a8b3b1eee21e458585ee8073123c2f885050fa21df43a28038815b003c2478005080e169427e85f106460ba41428937126a24ec0918b3b10e221e46928e171616145c2c9840b018901ae2d284fd0be2120c2ac84590faa056449b893512762cec40f88791a4a145c41c8f570be6056a02fc4c91e6a111c0ae8506806700cc2fc805f001e00140358abb152e2b1c2d28797014f13f40568937126a24ec59d88791a4a1454045c5930c520f0c237843b07d101ae01985f900be003c002808b00d62afc29b87ed0efe2b340e1850f151501ae019800500be17e4045834309fa196c03585a50efe0cdc0568937126a24ec0918b3b10e221e46928517014e164c062c629015211bc27280cd10522282056c5a509fa1f443ea8c9f135a1d141dc80ad0c5620dc46888cf1676024e43c851702b63d5a035c033001e17e47fc809314620cac52f822500d60c6418a8c211545022e7fc80c514561dfc1958a7f0a1e2962019c5f9001e017c4898b550fa2245443c8b61000a327c4d6808b15762a5c56385a509fa1d1401985168117244c5aa85f9001e327c02f800501162a6c55f84fd0b4a1fb43f7408b801e244c5aa877d0fa2245443c8dbf11d61d1444d80ef01d603c40458abc81e32474692891516c2169458591a88117003c4898b5517fa022c52f40ef92262d544d680051c5d02be28288b7087e02bc31781b710b1031654d8a971532245c6df409786562982046c43f0c5d022e0078abb01163fe43cb8a310a1e0232045c00f12262d544d6808a80bf003c2fc85f100be04a4049cabb196e2af202fc5f90be2003c2fe8aa31576017c1958a5f00d6244c5aa8d490117) (q (ReplayFast.packedGroup 6 0x82c1a18a1b141a286450b8a13073a05fa105c00b05f23e4c94b83650f2e24545c0825b00261ee20ffc25b002601240da83431436283439f8f828093012400541fd8f2e24544898b6117e6032402e8a9915223fbc53f41fba26a028c2fe8a9081972e0455d8a7303ce032a0fccfbb17023cbc50d894b1432328c26740cb81962af20efca1b14321fb450840078016001c36381e513d201a407285d50a5a0fd405e822b20da30f486481de83eb108c306877483e3113c3a6823282cb05943db403780161b1c4a88d3f0c721b1c0f2847f1c7234fc0cb860b02de01bc03483f3006d06960a98c3f13a1051e0a989d0817b051c05e88af00de49443a081a524c9001e36381e515c22734003403980262ea45c087b91b360db453a865b007107be062837900b502ae89886bf20d500ce2da85b3089e02ac01941eb94d629b44ba8a74806b29fc01a8a9081b3002c394874f0da627846058cdb1c3a005406c8d2883b716bc0ed41e98bda420a03fc00b172a2024115807f01aa47420f2c9690015020e27b86d10e9e0a7c6b28083249e32ea0d8c00b09ee15c40e2804b24fa11a425780f082cb16bc94c412b801613dc3688571009622ec7b78165083a06c406a812a836f002c84b804700d106c63ab90e1002905be23f860b07c1005e5c18016829f002c01082f901c625744a3413d84021b7c08983028273002c56e8f9301c607ec0cc903f0a5a0fd407f4127a24a002a08ac05d1421039e00580e315ba3e4c14d90e281c3107c03f40dba152002a06bcbb7001503265f78962815f02bc54486c5146902de32f80a081570b9433740a7893a23f2050c6b30cb208648d782e517ae21f458380a7027a032204dc37d14e605bc40788ec81232af48e691d2803b002c0fe81f3212e0072045cba9178e2e0453b8a7314ea283446c8cef2006328c28281b7101e18b406d4089816a0d4203ac2e9001500ce2d985b5089e200c0194043884e03fa019c84704d5005e6e587b70b5e2a52005c59d00161a440458017077e0d5419983350e7a1d3c3ab809b076a000c88483ad1f06100a00bc59d0272002e02183bf05060224021843d06ee0efc0a180170b3a0c2419985530a0e002c0938447082a00cc20384fb17f201d423680030cc22bc4494892317ee33842ae8b551d062e9416c81f112e101d6203844700ea22c40a7825a80eb120c0a1807503620532019c0330122172405540338dbe1c8c07081f50d12035c0ff90e28017010c1df83330a0e022421e83770906050c00b86230b3a00cc191850d0016111c35a80a108da06ec17888e48143010c1bb8089087a0efc191823d0cb20e7416b88e904b5010e02183370112291452680170c46167418481191c160d0405081271482105435c8d09011e039c48d89130c0a22345aa9069093d02861a08e0b02320cdc0448a45149a005c311859d061200cc5258217001629043cb8415011e039c48d89130c0a223410c8b55207a127a005c56701421bac08a85db0015005e04480170b0610f42478377077e050c10780b7080506a60c080f90246042c073c08f01cd02262ce81e5011206a41df4089811207920f3c3751ec9079600b83bf0506005c2ce848f02860b7c20385b90346000c0008bc3072e2e520f1cb811e5e3eec1bf41db8b522a520e8c75721d1054636381db0f0902461bb8483028611b400180010cc22bc4495892311e62d5470f81510e0a327c6df8971054e11c42c286550122163a0e6cc030fa1049e36e84f70ae2028445d804b09b213c414e8069037e049a008c10f201900162a7852707fa3b0c6a380110c2200145ee84810e461d4438682712225071e2ad898b0fae0c3a050c4f7014102be35d86b9145102ae05581f51e8101f603e840680b726ac829844e8047328c5b080f90302063c02d8bff1e36490c3e880230d2a02ba0d8cb610b5e318c24a40b78f5a11b40018c47234d002e27b86eb009602dc08a8e0324250016002800a806f001401b4077800a01da0d7c0050c2d068e002824e822f001408b419f800a3bb20cec0050915066600290a2832b00149294191800a15da0c7c00522e9062e0029042824b00140924189800a4aca0c1c00521410606002913e82f300146de416f800a15ea0b4c0052405056e002917c80b7001402d4159800a2b520a9c00508a505160028a6882870014225412f800a2882094c005153d048e0028ad082370014561410b800a2a3a07cc005155903de002839481e3001439d40ef800a2b2a076c005147503ae6df8d75126a0a9491940e98e3a0e22065cb8106e61acc32c8bdb19de22d43a68bb281931e441728bd70fd215943328ddd11321a7c23b83ca80f72fcc5aa85030bfa404c5a08bd70efa01ea059cbf316aa140c05981910059031664f87f50d0223aa05ac25b002502ce5aa80350fea404a041c4f70da2238a01acbf316aa140c016901317ae1044157807a8067001401a8033091e112c1df84070b7231544948335076a248c5aa88db049e11b4001832301060ddc0008c2d19ee469c01784470a0e3d7c21e4083800a00d4019848f08960efc20385b918aa24a419a83b511b6093c23680030aa60c8c03e805f0b3901f6002848f0896160c0d8843c806b005c019c033064600d41bb8659080e0efc03e84470ae61ad4041859d1a3a13ec27e843d0bfe444414140838d6a) (ReplayFast.packedGroup 6 0xd201cc00b15b601e404486d3011e156c0498085121e00e449a89990bda0402044c00b0da63de40958729036100c6005801f011e3e8c56d800902a602ac0188207011208544cc92bb126a1c3c5c0837c8063002c0558adb011e01e4018890f01621cf43a78013013902c600586d31c3a336c06a80b102b60c02058c6d301621e243c082d101b203c2058c13b09f102ae0058adb011e01e41a1800d05f207141038999126e24d459d8b810192267412d80a1892a4a9204ec7d3178624dc0558c0e8123002c06a9001025901fe00584a9094e1542028cb470015010e08287d70eae1a9a00fc00b00122f448a2801f00fe1b1c0f28d55012201440218d97076e0c840de81b901822f6403480d507e634fa021c00b0d8e35543aa91651c7e010c18b409180161b1c6aa84f70ae2074421c81bd02060354096407f801201fc5e8801f228a039c04d811901220cb401ac0350f2e245412d80388123002c36884f70ae208dc0e8895d1b2e06f408181a7072e04b432780d50b4610743538d650e7a06745e1401f8016002403f8bd1228a007c36381e5206a024402881a517b2052434280df02662fd428e40918d8e026c8a290bb029e02da00fc00b00fe00245e8809b2176451405b80e31f262b744a3815b0332007c115861f0802154203fc00906de451402dcb95057e45946cf803b820e2e1c03f403580121a440f58797122a244c5b08b810192079c24a8a9114fe2a5c01a80b306e6016a004c00915b63e8c01d8091013a049c19580d114aa298c4ab8a5b14c2277452c89151236244c32c865f175222dc5aa8bf301410276005807904f22b6a048c00b011e3e8c56d8207133244d449a86b117020224048928306f90226005807903962b6a01dc00b011e01e456d803b0ab6022436f82011f0225a4089830716361c3c1b28183037e07a48d5408980762b6c03c808f010a0d0c19580d114aa255c52c891517021254044408584f2002a01dc08f0062021401d408f86560512042c12715b500ee195818b14c629840c486b3067500c603c804915b500260428009228a029485d80e70136002c5f391450062023c35880af0d7635544b484f70ae22c2451380690076037c0df817b0182193c07f85ed07de1c3c738408fa28a00c45f3811905761e5c48d8913111a2d544bc834120d228ac09c805d1452002c36e84f70ae22c2412d896923ea01a4029c5ed021100c65f3902d05761e5c48a891316aa2e045b08979068236a48348a27145628cc332835119b203a2004c00b010a0c2411c803102460d0c097827900da12640938129031e042c07c819f01de4a5c3cb8bf9011e322432c891b04320022018c0ed013a00c40e980530d66049c07b40538f2e245448d891304322d54093834316c203245c08a0d142628645088373022900c6005809d01da08e4042811900da049c94b803103fa014a018c0750f2e24545b080c912262d544308b81175229dc5628a8915322a9c622836d1a920dcc25284fb15be33646d489f50cbe00c4154839a80a71e5c48a891316aa246c10c888d20d2014c54b8aa5150e2b7c09c405380ea41a44308b81175219646778bdb01ba0e741b689ad022e04e454880b112060f8c0c6805306b104e63118da90941045e5c0900316c2032453f8a81022b33646d4837e81bb002c536916d14d60f8c600409d824e021424c81d3022e021424c80ed013a1e5c48a8ba9178e0d0c08a409d80ea12640e985310472188c3cb89151236244c5d48b611702218410c8b55027205041a180dd20d2283404e865907c612944d6839d06da240c5a68053102206341ac413984b6155c0da90a7033503b6005808504f244940e980ed022f1acc07bc343143103b6005808504f2074c04580ed0f2e244c5aa834302e503b6005808b04f208e42e480cf02821e5c4898b5512362234311834320d2284c6d484b0819f002c13c85630882246410e81f3064a0b440bb408b801609e42a780bb1232007417f80f705a205dc10e822109b90216042808b01370d04076408b810a022c85d809b016f0d045188d351455026e8a28139001645147c98add0332056c0718947003e058a045d1451b860afc5ca801f22ca367c7d540858016022c091811b02d20d0c04d8129010a03e40c091cb226a067c35981c501dd02160458343025e048c7af82bf10122e54085820d07661ae468480851236102410c8bc5024e03ba04dc00b025e0c24892804905f24a5c0d4408b813602dc005817f224a022c94b82f901970d0c0678a1a8117002c3cb89151236244c48e8ba117522e0410c8b551a4a2f1c04580cb21ea3e4a04dc17f03ae049c04d92971ebe0d0c0ef8a168137076c3cb89151236244c48e8ba9170208645aa8d25178e045c0b291e11fba1c7438d8f6911b2078c04d41d782fe01241a18a0d0172285a0bfc17f03ae02de05b812701230244494892317ee2d548bc81f922862af20fcc6b30d26488a048c0910d66478205bc00b0f2e24544898b8116aa02448bc80b70e7e47845c48488816f1e5c48a8b8106fa2d84064891d1a4a244c5f98b55123608645d486590e3a1c6c46c8bdb0136078c5518a9523ba02dc95441d782fe07fc0eb83431436283450c8a1714220db4359830c83af002c36f81d681170d0c04581f9142d07fe0bf8f5f024e096c94b8039182d05fe005912503fe))) (q (q (ReplayFast.packedGroup 6 0x24ac49185650aba197c44c82e50fd215f423b83dd079500ce004803100c60ddc35b8659015a10f4108918b0b86118c01986070c0a1992019c0310012018c21e83770cb226b47388e67126e1c7438d85c317ee15742278f1b05ca0b8c04a402d80120ddc191802d018a00c4004840708060db432c86210b5e13f47f082e505c6064473389290e921d2c3018b3b12b215f2016c0630062002405c8403015e1bc41ce836d06ee0c8c32c80cb011610f428185fd11d200b47388e67007a0b8c49b89350e3a168c5fb8861019e0bcc019408b81720214045807881970024062c0c5080502e601880090806123c05c80c584b602be0048031000600047c140578012015a04dc009080e4124223408d801200c423680011a15018e00484828063050c004c009019900366d487f48013003403c803100121ac49304031801a451400486b101b600c2027c06317b2026a018c009001a032a008c0110a010026004800d024e451200fc0c10d8e1d3c0d68f0d03561a9a00cc54f013a007a009c00f0dbe035c4d98bd900c6024a004c00d00120d0c09740098012004c00c8797124a24544898ba917022d542bf89af02ce02342d985af06f22a6c062844e803300348a28009002600c4348800d011a034406c804f00321e5c48a8913124a2ea45c0857f135e16d42d98379089e2d54062807b15510066369854f13720274057801d043e336c61e801904aa1fdc84b876b0eda193206cc00d01ab143c03c40d1811a00240098797124a24544898ba917022d542bf89af1b9616d40f78abe819b00348a24031819a002489c8031001a03da066c01300131eb400440c980fe0d846d9400b82e2002a060c90f001502ce31e800a80ef01dc00540af827e002a055cb890015028e17c800a81432b74005409d9232002a04dc94d001502664a8800a80eb14f4005402980ea00a204bc34b0015024e8e4800a811f0bfc005407f9f26002a038d039001501b66aa800a80cb01d4173406381ca002a02ec07503d9012e182800a808f0c04005404380ea033201ac381001500ae1c1800a802f080c005400f8402002a006c00d0056026c00b8009001a00ac01a80af001e002c00680090056005c01a86b103ca010a01ac009001a00ac01a8047001f2b6c00586c70c7a40d4397800f032d011e005800d006a1b1c4b48017001200ac021c1a50e5e18f201ac00d00562b6c0058035011a005c004800d0056046422881fd02d62e541b082fe806b023400b800d00562b6c00580090056046431e872f006a07f47c983650972168c19d4035801601dc0b581db008d00ae09e800a802f0024006800b161218f2006c00d013600d400b800d011a039c1968119008600aa023c0fb05fd010e0738042806b003456d808d002e00340048023006a011c8168119008607dc02e8797067607ec54b8a99122a246c489837907460dec10c8b5506fd011e4048b95020e004407040438b5e05d201ac00b15ba3e4c14d8383036d009e38780830025005e0068009004e0cb4046803501fa005a01ac00d004e002c19680091f260d943d680131249009e006808d15b60024013803500471b44011403583b60464816802b805605d2013c00b0012038c56e8f93128e0d9481b81d9008e187c2d1902d0675008e0e8800f875a4aaa006c08d001a03bc007802302161afc3cb891317e6023c0058279025213f424c8bd101f217f40bc40238012003c00680ef01921eb40ac400f801a03bc04681190236003c08586bf00e20e5c0ca839f1b662e540d4400f801a03bc011808e801b02340068027001e02ac104400f801609e408c80350f2e244c5aa800f008616bc015404380161b4c13c8a59073e2ff401685ed01822a4201ac00b04f2046424c8bd103f9009e006808d004e002c37584f70ae2012c23483d5011201b413c80350b5e3c8c5b0891501a1009e0058279011201b4007c1190f2e24545d48bc701410036007800d04120034046800f004e00243d680b2804f002c0248f9306ca082400487970676244c2d4812516aa17f4031400f801a054c046811917a202ac00781db00560272007c00b015600245e88add1f2601241b29037124a01fc3cb833b0e1e246c2d4811f04321cf4212400d811a009c21981190086024c27e80970d66019400680a30be2003c00990eb15e6070c458893508e202648f340a392de2a8c52f84950bfa24d45fe400f8de2003a032c6b30391010e00582f903b60464049802b89fa00aa013c00b011a0be40ed843302320c245e88f5f008607dc0518495040a22c449a802700ca05b42fe8bd71d220abc0fc841a8193002c0368089117606540918409026d008e005811b05f204a45e88f5f024606043598cb7226a2454489891d07422d545f98d250045031e36981c68183156c08040b789ea193a059c797122a2e044d7832b17a902ae3589261252d027694b8797122a2ea45e3891316aa246c10c8b81152e29fc54a89411532400c6c38b4d0a0a236445a880f018d024e00582f92549023619e800880872a5c54a803515222a643cb85f5122a244c48e913519de2d5469283b907460e8404640398016387402180d504d100d654c86b3152d00ae6a9802b00b9005e00b87968063002c49290750ebd007e2a789808013002c004801f15b6243c00f8009006200e456d8079011e021404483430412) (ReplayFast.packedGroup 6 0xc40048001000a101c00385af00823edc2b98f23167624a45c7823c801b00c40048005080e001c2d7800d003215cc72a8f22803300340038019004300c4004843d0002143c3688005080e16bc3db8929124624b459d8bf716aa349460e83d5004213dc61a81608043001400b40198012000428786d1000e001458181b308460ed4669806b0bda021c61b810c801b00c40048005080e001c2d7832300021a44020871111aa068c28380270ae600f40068009172a03d402d40138ae63c8a006c43d183a01ec4514007800e01e40048007076a004c1e040078012001408c8019087a001c2b9802104b60024018855908b2101c27d832308da000c2bc80250b82170c01190031252248c59d887116aa1464170800d1042010a011c00900c6116420384fb0946113c412800d126e24d459d8feb00861462010c0090062018c00c843d000a101c00384470ae613ec08c832304b611b400185790026141c361818502ba3dec0568f870b862c3405480431256209c8018538800f00c40048005080e006421e84fb000e00040448027003a008419e8022804b002401880630af211b420384fb064626bc5e18b1712521d1c3a28607103e1952006c009001a00ba011c009006215e420180731f360f1a010c00900620004044857109ee0cf404184030e52014c738401d801200c400086d10ae2008c4ae81d1080606f40488f83083a398200cc009000e0c8c00280010992031c22385730a0e1b0c12d80030af2022c0a64007806200241918005080e000424781a30b7211b400189af1252248c49688db16aa349400b80070032111c0ae850717a201e200cc0310012123c00281a3080e16e44d7892316aa24b46928017000e0ed41e080d50001005e0188009080e123c2dc843d0b0633e403e40078062002400281a3080e123c2dc89af12462d5449488db000611b40a983230002132402f84470ae600bc0ae85c50e7a141c3588cdb007202c2002c009000a000436381e5000e006421e80170a06013c2fe801d08b235e449b8bf7007e438c1da401d802e001400086c703ca001c84b801913d201a402780210a5a0fd485f822b1e92027c3918685012606ba00bc00500021b1c0f28007212e27a4034804f0042005c29683f500da02f2003c007000200143638130802f00041398004800f00c4004848f000a000436381e513d2008406081470e1e1c8c00385a90be206bc87580b3119e034a003c001000a008419e8006800b002400283b50782001403c801397a20002002c0e7006200242478017003a16a42f8800508b2004c58b4005801200c4247801d0b52005c002850706460004050802303c2111c02287ad0d8624a48c3846c803b0cf400bc005064e00240188403091e046418485331cce39c42d480b4800b0214018800900020014064807f009215641b285832356004e3d68040800b002401880a3091e100c1b68005126a2e0413a83c6800b0024201839d02a6123c0008bbf087a0dbc80d80b0800300240188025000a004c2038001087a17f43d680168003002401880250026101c2d7800506920ddc014846d0006000433081cd209e2f0c0aa86030c0224a449583970ab20e7c1d08b3b11e62e542a58707076a075403280c31fbd005e00180010399004e0188009000a009400e83770026141c014846d000600043308afd091e047422380810062002400e80250052000c0008afd091e001400c8035002e023a014c7ad000b00240188025003a100c00284070b5e02bc73380ab034617f4283843d0ac2029431840058012100c00e837700660e746a48937126a33845c08861015e00a421e8009004a007405585070ac200b42a7800501761d42019c0090806009400e837700021c8c6ac8447073a00cc088843c80670024000801d0156141c391873d004a00b42a7801900ce005c691808f05261c344f68032800b00743918019002e348c39580670a9e356401280bb000a14940258293030e1c34019c27b0a8900b600480770c6100a6004803100c60db433586f10e4602ac6ac8507088e10c43c78b8f06a204841ac815f014d009619e80ca803b00c400480250646007421e80330bfa101c2d780c4804b00240188063003a10f401985fd0a0600b41a483770646196428687ad08da000c000808d1b7e395c2da85b3126e24d446d8ce1170223bc0dd9003004a1c1c38280591086212c0ea847110fe03ac1f386b700ba19f200ec009012a0ed41e080090062018c01980b9012a00b41bb83230cb200a400e84590ab21eb42368003000225c45e1914b126e24d42da858910e22e0479e82e120060d7200ec54f013a007405d80971c5a01c40e090970fee02da014c239005201e42ab80bb1c5a186a014c0090062101c2d784fd06461964223857300ae026c35a8f23191e1c7438d8b3b039e24a44818028818b02343d6802c812b00240168377064602e40628507014a0252062c03100c6002405c8119005a0ddc0428499080e156419e87ad092a11b449a8970817300c4004802d0646123c01985a90be21eb404640958f5a11640008c7480670cf4016c00900660ed401683c0811700c48a78350807b00243184033801200c401685070172100c1918327014a10f407384071ac200c40318009087a13ec1bb86b70cb202b41088403015e1bc401981911cce2e3c3a486071252)) (q (ReplayFast.packedGroup 4 0x1b1c0f2800d161201a4008800a8027003400380010e4602ac04140118012001c00086c703ca2c24034800d000a030400f81d1046e000c0b7801d07a223ec0269008801f00240188001000e1b1c0028407002600442ac801509fa16bc63c87d30e7a33cc71f8055001e08bc0ee924f15c2000c0d78b3302a202fc5ec802b008d00560068001000e1b1c0e380788023001400080070d8e004c04c800d0182007c0088501021e184c0d78c37006e01840288bd8802700340be8000801b00c400480050346000c203848f0b721edc4968d2512462d5400380010d8e07940a980171816003404c84ab1f8e005400c873d005e030400981a504fe069c0d08bd900ea06ba00cc0310012000400386c702a600140d18003080e123c2dc87b712462d544968d25002e00342558c0b1cc633cc71f87890296090402a40138062002400080070d8e00140d18003080e123c2dc87b712462d544968d25002e302c0a9800d09560054087803b010d003601880090002001c36380050346000c203848f0b721edc4918b55125a349400b8c0b08463aac8fe873d005e2c0c0fa911f0769001e004803100c6003422c8007000a101c2ac8013087a35e4260893501e61252009c031001200342ac8005080e001c2d7800100321edc5e189290e7a3aac59d80128033) (ReplayFast.packedGroup 3 0x48031000e000436381e5000a101c007843d09f6002c2d785fd1cce100c001809918f21f5480983970e7a007c7e38e3f1a5a102420240038062002400284070016003c21e80130006006c010855880170cf40048031001a000c236800b0ab20014203800f087a13ec201807306da0d447c18929124621c442f8192801b00041398006801700240188063001e10f400284070016111c00380010d8e0794006847f09f6007c19e803708da000c2018bd906da0e741a88e711f06055c49489230bda181c302873d16762d5442f853f07be07c40378263026a0d6a005c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h58 h59 h61 h63 h64 h120 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z886,Z4010,Z886,Z886⟩,Z1742,(R u63 Z2396 63)⟩,⟨⟨(R u71 Z303 71),Z3642,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4103,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1900 u69 69),Z2579⟩,⟨⟨Z504,Z3824,Z504,Z504⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u57 Z2074 57),Z2713⟩,⟨⟨(R u7 Z688 7),Z3934,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,Z2276,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z4030,Z929,Z929⟩,Z1778,(R Z2434 u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3696,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4123,Z1105,Z1105⟩,(R u70 Z1938 70),Z2626⟩,⟨⟨(R Z549 u44 44),Z3868,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u28 Z1377 28),Z2156,(R Z2779 u56 56)⟩,⟨⟨(R u71 Z727 71),Z3952,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u63 (R u32 Z1543 32) 63),(R Z2324 u105 105),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z4051,Z978,Z978⟩,Z1822,Z2472⟩,⟨⟨Z424,Z3741,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4144,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1973 7),Z2662⟩,⟨⟨Z607,Z3896,Z607,Z607⟩,(R u32 (R u28 Z1393 28) 32),Z2205,Z2818⟩,⟨⟨(R Z786 u96 96),Z3970,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u1 Z1644 1),Z2346,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3591,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1008,Z4070,Z1008,Z1008⟩,Z1847,(R u57 Z2499 57)⟩,⟨⟨Z460,Z3783,Z460,Z460⟩,(R u57 Z1232 57),Z2016,Z2687⟩,⟨⟨(R u6 Z647 6),Z3916,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u125 Z1458 125),Z2259,(R u120 Z2887 120)⟩,⟨⟨Z845,Z3992,Z845,Z845⟩,Z1705,Z2372,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z4016,Z896,Z896⟩,Z1746,Z2404⟩,⟨⟨(R u71 Z311 71),Z3653,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4107,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1905,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,Z1322,(R u57 Z2081 57),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3940,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,Z2281,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3420,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z4036,Z937,Z937⟩,Z1786,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3712,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1126 7),Z4127,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1946 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z574 u92 92),Z3876,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 (R u28 Z1381 28) 32),(R (R Z2166 u105 105) u122 122),(R u120 Z2783 120)⟩,⟨⟨Z735,Z3958,Z735,Z735⟩,(R u63 Z1550 63),Z2332,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨Z162,Z3519,Z162,Z162⟩,⟨Z984,Z4055,Z984,Z984⟩,Z1826,Z2478⟩,⟨⟨Z437,Z3756,Z437,Z437⟩,⟨(R u32 Z1174 32),Z4150,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1978 7),Z2675⟩,⟨⟨Z618,Z3902,Z618,Z618⟩,Z1428,(R (R Z2220 u105 105) u123 123),(R u63 Z2823 63)⟩,⟨⟨Z792,Z3976,Z792,Z792⟩,(R u1 Z1656 1),Z2356,Z3198⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3613,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4075,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1851,(R u57 Z2506 57)⟩,⟨⟨Z469,Z3789,Z469,Z469⟩,Z1269,Z2038,(R u120 Z2691 120)⟩,⟨⟨(R u70 Z661 70),Z3920,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1483 32),Z2263,(R u120 Z2892 120)⟩,⟨⟨Z860,Z3996,Z860,Z860⟩,Z1716,Z2380,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4021,Z905,Z905⟩,Z1751,Z2413⟩,⟨⟨Z315,Z3661,Z315,Z315⟩,⟨(R u70 Z1089 70),Z4113,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1915 6),Z2594⟩,⟨⟨Z521,Z3854,Z521,Z521⟩,Z1334,Z2126,Z2758⟩,⟨⟨(R u7 Z706 7),Z3944,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1529 u96 96),Z2294,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3427,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z4040,Z947,Z947⟩,Z1798,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3718,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1139 71),Z4133,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1951 70),Z2647⟩,⟨⟨(R Z578 u92 92),Z3880,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u28 Z1385 28),Z2170,(R u120 Z2792 120)⟩,⟨⟨(R u32 Z749 32),Z3962,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1583 u96 96) u127 127),Z2336,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨Z190,Z3545,Z190,Z190⟩,⟨(R Z998 u92 92),Z4060,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1834,Z2484⟩,⟨⟨Z446,Z3760,Z446,Z446⟩,⟨(R u120 Z1202 120),Z4156,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u71 Z1997 71),(R u120 Z2679 120)⟩,⟨⟨(R Z628 u69 69),Z3906,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1439,Z2251,(R u120 Z2835 120)⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1679 65),Z2360,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3621,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1043,Z4081,Z1043,Z1043⟩,Z1869,Z2553⟩,⟨⟨Z481,Z3805,Z481,Z481⟩,Z1274,Z2048,Z2700⟩,⟨⟨(R u70 Z670 70),Z3924,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2267,(R u120 Z2897 120)⟩,⟨⟨Z872,Z4000,Z872,Z872⟩,Z1724,(R u63 Z2385 63),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z4025,Z916,Z916⟩,Z1763,(R Z2429 u127 127)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3670,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4117,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1923 6),(R Z2616 u59 59)⟩,⟨⟨Z527,Z3861,Z527,Z527⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R Z2141 u44 44) u58 58),Z2762⟩,⟨⟨(R u71 Z720 71),Z3948,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1535 32),(R Z2301 u61 61),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3445,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4045,Z951,Z951⟩,Z1805,Z2466⟩,⟨⟨(R u65 Z399 65),Z3733,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4138,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1965 7),Z2655⟩,⟨⟨Z596,Z3884,Z596,Z596⟩,(R u28 Z1389 28),(R (R Z2195 u44 44) u59 59),Z2797⟩,⟨⟨Z766,Z3966,Z766,Z766⟩,(R u32 (R u28 Z1593 28) 32),Z2341,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1002 u92 92),Z4066,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1839,(R u57 Z2490 57)⟩,⟨⟨Z453,Z3776,Z453,Z453⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2683⟩,⟨⟨(R u6 Z635 6),Z3910,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),Z2255,Z2844⟩,⟨⟨(R u65 Z821 65),Z3986,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1696,Z2367,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3629,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1055 u69 69),Z4085,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1879,(R Z2563 u58 58)⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,Z1286,Z2059,Z2706⟩,⟨⟨(R u70 Z677 70),Z3928,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1496 32),Z2271,(R u120 Z2902 120)⟩,⟨⟨Z878,Z4004,Z878,Z878⟩,Z1731,(R u63 Z2390 63),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z4011,Z889,Z889⟩,Z1743,(R u63 Z2398 63)⟩,⟨⟨(R u71 Z308 71),Z3645,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4104,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1901 u69 69),Z2583⟩,⟨⟨Z506,Z3830,Z506,Z506⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u57 Z2076 57),Z2716⟩,⟨⟨(R u7 Z691 7),Z3935,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,Z2277,(R u120 Z2907 120)⟩⟩,⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨Z931,Z4032,Z931,Z931⟩,Z1780,Z2435⟩,⟨⟨Z368,Z3707,Z368,Z368⟩,⟨Z1110,Z4124,Z1110,Z1110⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨Z554,Z3873,Z554,Z554⟩,(R u28 Z1378 28),Z2158,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z729 71),Z3955,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u63 (R u32 Z1544 32) 63),Z2329,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z4052,Z980,Z980⟩,(R Z1823 u44 44),Z2473⟩,⟨⟨Z425,Z3746,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4145,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1974 7),Z2663⟩,⟨⟨Z610,Z3897,Z610,Z610⟩,(R u32 (R u28 Z1394 28) 32),Z2214,Z2819⟩,⟨⟨(R Z789 u96 96),Z3973,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u1 Z1647 1),Z2348,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3593,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z4071,Z1013,Z1013⟩,Z1848,(R u57 Z2502 57)⟩,⟨⟨Z463,Z3784,Z463,Z463⟩,(R u57 Z1234 57),Z2022,Z2688⟩,⟨⟨(R u6 Z650 6),Z3917,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1475 u89 89),Z2260,(R u120 Z2888 120)⟩,⟨⟨Z849,Z3993,Z849,Z849⟩,Z1707,Z2374,(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z4017,Z897,Z897⟩,Z1747,Z2409⟩,⟨⟨(R u71 Z312 71),Z3654,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4108,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1909 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z513,Z3839,Z513,Z513⟩,(R u28 Z1327 28),(R u57 Z2083 57),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3941,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1525,Z2283,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3422,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,Z4037,Z939,Z939⟩,Z1789,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3713,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1127 7),Z4129,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1947 70),(R Z2643 u113 113)⟩,⟨⟨Z575,Z3877,Z575,Z575⟩,(R u32 (R u28 Z1382 28) 32),(R (R Z2167 u105 105) u122 122),Z2786⟩,⟨⟨Z739,Z3959,Z739,Z739⟩,Z1571,Z2333,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨Z187,Z3524,Z187,Z187⟩,⟨Z987,Z4056,Z987,Z987⟩,Z1827,Z2480⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,⟨(R Z1186 u56 56),Z4151,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u71 Z1991 71),Z2676⟩,⟨⟨Z619,Z3903,Z619,Z619⟩,Z1430,(R Z2221 u123 123),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z795 1),Z3979,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1661,Z2357,Z3200⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3614,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4078,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1852,Z2541⟩,⟨⟨Z472,Z3791,Z472,Z472⟩,(R u28 Z1270 28),Z2042,(R u120 Z2692 120)⟩,⟨⟨(R u70 Z664 70),Z3921,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1484 32),Z2264,(R u120 Z2894 120)⟩,⟨⟨Z863,Z3997,Z863,Z863⟩,Z1720,Z2381,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z4022,Z907,Z907⟩,Z1752,Z2415⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3663,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1918 6),Z2600⟩,⟨⟨Z522,Z3858,Z522,Z522⟩,Z1365,Z2135,Z2759⟩,⟨⟨Z709,Z3945,Z709,Z709⟩,(R Z1530 u96 96),(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3434,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z948,Z4041,Z948,Z948⟩,Z1799,Z2462⟩,⟨⟨(R u1 Z385 1),Z3719,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1952,Z2649⟩,⟨⟨(R Z579 u92 92),Z3881,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 (R u28 Z1386 28) 32),(R (R Z2191 u44 44) u59 59),(R u120 Z2793 120)⟩,⟨⟨Z752,Z3963,Z752,Z752⟩,(R (R Z1584 u96 96) u127 127),Z2337,Z3158⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3550,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z999 u92 92),Z4061,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1835,Z2485⟩,⟨⟨Z448,Z3762,Z448,Z448⟩,⟨(R Z1210 u96 96),Z4159,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z1999 71),(R u120 Z2680 120)⟩,⟨⟨(R Z630 u69 69),Z3907,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1440,Z2252,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z806 1),Z3983,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1687 u105 105) u113 113),Z2361,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3623,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1051 u69 69),Z4082,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1874 u5 5),Z2554⟩,⟨⟨Z484,Z3806,Z484,Z484⟩,Z1275,(R u120 Z2049 120),Z2701⟩,⟨⟨(R u70 Z673 70),Z3925,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2268,(R u120 Z2898 120)⟩,⟨⟨Z873,Z4001,Z873,Z873⟩,Z1725,Z2386,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z4026,Z919,Z919⟩,Z1769,(R Z2431 u127 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3689,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4118,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1924 6),(R Z2618 u59 59)⟩,⟨⟨Z528,Z3862,Z528,Z528⟩,(R (R Z1373 u92 92) u123 123),(R Z2142 u58 58),Z2770⟩,⟨⟨(R u71 Z721 71),Z3949,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1537 32),(R Z2302 u61 61),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z953 28),Z4046,(R u28 Z953 28),(R u28 Z953 28)⟩,Z1811,Z2467⟩,⟨⟨(R u65 Z405 65),Z3735,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),Z4140,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1967 7),Z2656⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,(R u28 Z1390 28),(R Z2196 u59 59),Z2804⟩,⟨⟨Z769,Z3967,Z769,Z769⟩,(R u32 (R u28 Z1599 28) 32),Z2342,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1003 u92 92),Z4067,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1840,(R u57 Z2493 57)⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,(R u57 Z1226 57),(R u71 Z2004 71),(R u120 Z2684 120)⟩,⟨⟨(R u6 Z638 6),Z3911,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),Z2256,Z2845⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1698,Z2368,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3632,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z4087,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1883,(R Z2565 u58 58)⟩,⟨⟨Z498,Z3818,Z498,Z498⟩,(R Z1294 u58 58),(R u57 Z2067 57),Z2707⟩,⟨⟨(R u70 Z679 70),Z3929,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1497 32),Z2273,(R u120 Z2903 120)⟩,⟨⟨Z880,Z4005,Z880,Z880⟩,Z1733,(R u63 Z2392 63),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z4012,Z892,Z892⟩,Z1744,(R u63 Z2399 63)⟩,⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4105,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1902 u69 69),Z2586⟩,⟨⟨Z507,Z3833,Z507,Z507⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2078 57),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3936,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,Z2278,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3415,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z4033,Z933,Z933⟩,Z1783,Z2437⟩,⟨⟨(R u1 Z370 1),Z3708,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z4125,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1941 70),Z2639⟩,⟨⟨Z557,Z3874,Z557,Z557⟩,(R u28 Z1379 28),Z2161,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z730 71),Z3956,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 Z1547 63),Z2330,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3501,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z4053,Z981,Z981⟩,(R Z1824 u44 44),Z2475⟩,⟨⟨Z431,Z3749,Z431,Z431⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,(R u7 Z1976 7),Z2667⟩,⟨⟨Z612,Z3900,Z612,Z612⟩,(R u28 Z1395 28),(R (R Z2217 u105 105) u123 123),(R u63 Z2820 63)⟩,⟨⟨(R Z790 u96 96),Z3974,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u1 Z1650 1),Z2351,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3595,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4072,Z1019,Z1019⟩,Z1849,(R u57 Z2503 57)⟩,⟨⟨Z466,Z3786,Z466,Z466⟩,(R u57 Z1235 57),(R Z2034 u56 56),Z2689⟩,⟨⟨(R u6 Z651 6),Z3918,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,Z2261,(R u120 Z2889 120)⟩,⟨⟨Z854,Z3994,Z854,Z854⟩,Z1710,Z2377,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4018,Z898,Z898⟩,Z1748,Z2410⟩,⟨⟨(R u71 Z313 71),Z3656,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1079,Z4110,Z1079,Z1079⟩,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z516,Z3840,Z516,Z516⟩,(R u28 Z1328 28),Z2117,(R Z2749 u113 113)⟩,⟨⟨(R u7 Z701 7),Z3942,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1526,Z2285,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3424,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,Z4038,Z942,Z942⟩,Z1794,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z379 1),Z3715,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z4130,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1949 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z576 u92 92),Z3878,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u28 Z1383 28),(R (R Z2168 u105 105) u122 122),(R u120 Z2790 120)⟩,⟨⟨(R u32 Z745 32),Z3960,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1572,Z2334,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨Z188,Z3531,Z188,Z188⟩,⟨Z990,Z4057,Z990,Z990⟩,Z1828,Z2482⟩,⟨⟨Z442,Z3758,Z442,Z442⟩,⟨(R u120 Z1193 120),Z4153,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u71 Z1993 71),Z2677⟩,⟨⟨Z625,Z3904,Z625,Z625⟩,Z1431,(R (R Z2222 u105 105) u123 123),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z798 1),Z3980,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1670 65),Z2358,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3619,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4079,Z1035,Z1035⟩,Z1860,Z2547⟩,⟨⟨Z474,Z3801,Z474,Z474⟩,(R u28 Z1271 28),(R u120 Z2043 120),Z2693⟩,⟨⟨(R u70 Z667 70),Z3922,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1485 32),Z2265,(R u120 Z2895 120)⟩,⟨⟨Z866,Z3998,Z866,Z866⟩,Z1721,Z2382,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z4023,Z911,Z911⟩,Z1754,Z2419⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3665,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4115,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1920 6),Z2606⟩,⟨⟨Z525,Z3859,Z525,Z525⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R Z2138 u44 44) u58 58),Z2760⟩,⟨⟨(R u71 Z714 71),Z3946,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1531 u96 96),(R Z2299 u61 61),Z3052⟩⟩,⟨⟨⟨Z88,Z3441,Z88,Z88⟩,⟨Z949,Z4042,Z949,Z949⟩,Z1800,Z2463⟩,⟨⟨(R u1 Z386 1),Z3721,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1958,Z2650⟩,⟨⟨Z580,Z3882,Z580,Z580⟩,(R u32 (R u28 Z1387 28) 32),(R (R Z2193 u44 44) u59 59),(R u120 Z2794 120)⟩,⟨⟨(R u32 Z755 32),Z3964,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 (R u28 Z1588 28) 32),Z2339,Z3178⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3559,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,Z1836,Z2486⟩,⟨⟨Z450,Z3763,Z450,Z450⟩,⟨(R u57 Z1220 57),Z4160,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z2000 71),Z2681⟩,⟨⟨(R Z631 u69 69),Z3908,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1445,Z2253,(R u120 Z2838 120)⟩,⟨⟨(R u1 Z809 1),Z3984,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1693,Z2362,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3625,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4083,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1875 u5 5),Z2560⟩,⟨⟨Z490,Z3809,Z490,Z490⟩,Z1277,(R u120 Z2051 120),Z2703⟩,⟨⟨(R u70 Z674 70),Z3926,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2269,(R u120 Z2899 120)⟩,⟨⟨Z875,Z4002,Z875,Z875⟩,Z1727,(R u63 Z2388 63),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4027,Z926,Z926⟩,Z1775,(R Z2432 u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3690,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4120,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1925 6),(R Z2619 u59 59)⟩,⟨⟨(R u28 Z530 28),Z3863,(R u28 Z530 28),(R u28 Z530 28)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2143 u44 44) u58 58),Z2771⟩,⟨⟨(R u71 Z723 71),Z3950,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u63 (R u32 Z1538 32) 63),(R u125 Z2305 125),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3467,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z4048,Z954,Z954⟩,(R Z1820 u44 44),Z2468⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3737,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1152 71),Z4141,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1968 7),Z2657⟩,⟨⟨(R Z601 u5 5),Z3886,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u28 Z1391 28),Z2201,Z2806⟩,⟨⟨Z772,Z3968,Z772,Z772⟩,(R (R u32 Z1611 32) u64 64),Z2343,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3581,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4068,Z1004,Z1004⟩,Z1841,(R u57 Z2496 57)⟩,⟨⟨Z457,Z3780,Z457,Z457⟩,(R u57 Z1229 57),Z2005,(R u120 Z2685 120)⟩,⟨⟨(R u6 Z641 6),Z3912,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),Z2257,(R Z2858 u127 127)⟩,⟨⟨(R u65 Z830 65),Z3988,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1701,Z2369,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3633,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4088,Z1057,Z1057⟩,Z1884,(R Z2566 u58 58)⟩,⟨⟨Z501,Z3820,Z501,Z501⟩,Z1312,(R u57 Z2070 57),Z2710⟩,⟨⟨Z682,Z3930,Z682,Z682⟩,Z1499,Z2274,(R u120 Z2904 120)⟩,⟨⟨Z882,Z4006,Z882,Z882⟩,Z1736,(R u63 Z2394 63),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,Z4015,Z894,Z894⟩,Z1745,(R u63 Z2401 63)⟩,⟨⟨(R u71 Z310 71),Z3652,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4106,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1903 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z510,Z3835,Z510,Z510⟩,(R (R Z1321 u92 92) u122 122),(R u57 Z2080 57),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3939,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,Z2280,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3417,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z4034,Z935,Z935⟩,Z1784,Z2444⟩,⟨⟨(R u1 Z373 1),Z3710,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4126,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1944 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,(R u32 (R u28 Z1380 28) 32),(R (R Z2164 u105 105) u122 122),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z732 71),Z3957,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 Z1549 63),Z2331,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z161,Z3517,Z161,Z161⟩,⟨Z983,Z4054,Z983,Z983⟩,(R Z1825 u44 44),Z2477⟩,⟨⟨Z434,Z3754,Z434,Z434⟩,⟨Z1163,Z4148,Z1163,Z1163⟩,(R u7 Z1977 7),(R u120 Z2674 120)⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,(R u28 Z1399 28),(R (R Z2219 u105 105) u123 123),(R u63 Z2821 63)⟩,⟨⟨(R Z791 u96 96),Z3975,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u1 Z1653 1),Z2353,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3596,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4074,Z1022,Z1022⟩,Z1850,(R u57 Z2505 57)⟩,⟨⟨Z468,Z3787,Z468,Z468⟩,Z1237,(R Z2035 u56 56),(R u120 Z2690 120)⟩,⟨⟨(R u6 Z653 6),Z3919,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1482 32),Z2262,(R u120 Z2890 120)⟩,⟨⟨Z858,Z3995,Z858,Z858⟩,Z1715,Z2379,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z4020,Z902,Z902⟩,Z1749,Z2412⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3658,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4111,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1914 6),(R Z2593 u122 122)⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,(R u28 Z1330 28),Z2124,Z2753⟩,⟨⟨(R u7 Z703 7),Z3943,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1528 u96 96),Z2287,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3425,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,Z4039,Z945,Z945⟩,Z1795,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3716,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1130 7),Z4132,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1950 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z577 u92 92),Z3879,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u28 Z1384 28),(R Z2169 u122 122),(R u120 Z2791 120)⟩,⟨⟨Z746,Z3961,Z746,Z746⟩,(R (R Z1582 u96 96) u127 127),Z2335,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨Z189,Z3534,Z189,Z189⟩,⟨Z993,Z4058,Z993,Z993⟩,Z1832,Z2483⟩,⟨⟨Z443,Z3759,Z443,Z443⟩,⟨(R u120 Z1196 120),Z4155,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u71 Z1994 71),(R u120 Z2678 120)⟩,⟨⟨(R Z627 u69 69),Z3905,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1436,Z2250,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z800 1),Z3981,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1673 65),Z2359,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3620,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4080,Z1041,Z1041⟩,Z1866,Z2548⟩,⟨⟨Z478,Z3803,Z478,Z478⟩,(R u28 Z1272 28),(R u120 Z2045 120),Z2697⟩,⟨⟨(R u70 Z668 70),Z3923,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2266,(R u120 Z2896 120)⟩,⟨⟨Z868,Z3999,Z868,Z868⟩,Z1722,Z2383,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z4024,Z913,Z913⟩,Z1760,Z2421⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3666,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1921 6),(R Z2615 u59 59)⟩,⟨⟨Z526,Z3860,Z526,Z526⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R Z2140 u44 44) u58 58),Z2761⟩,⟨⟨(R u71 Z717 71),Z3947,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,(R Z2300 u61 61),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z4043,Z950,Z950⟩,Z1802,Z2464⟩,⟨⟨(R u65 Z396 65),Z3722,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1962 7),Z2651⟩,⟨⟨Z590,Z3883,Z590,Z590⟩,(R u32 (R u28 Z1388 28) 32),(R (R Z2194 u44 44) u59 59),Z2796⟩,⟨⟨(R u32 Z758 32),Z3965,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1590 32),Z2340,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3563,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1001 u92 92),Z4065,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1837,Z2487⟩,⟨⟨Z451,Z3775,Z451,Z451⟩,⟨(R u57 Z1223 57),Z4165,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨Z633,Z3909,Z633,Z633⟩,(R Z1450 u61 61),Z2254,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z811 1),Z3985,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1695,Z2366,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3627,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1054 u69 69),Z4084,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1876 u5 5),(R Z2562 u58 58)⟩,⟨⟨Z493,Z3816,Z493,Z493⟩,(R u28 Z1283 28),(R u120 Z2054 120),Z2704⟩,⟨⟨(R u70 Z676 70),Z3927,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1494 32),Z2270,(R u120 Z2901 120)⟩,⟨⟨Z876,Z4003,Z876,Z876⟩,Z1730,Z2389,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z4029,Z928,Z928⟩,Z1777,(R Z2433 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3692,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4121,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1935 70),(R Z2620 u59 59)⟩,⟨⟨(R u28 Z533 28),Z3866,(R u28 Z533 28),(R u28 Z533 28)⟩,(R u32 (R u28 Z1376 28) 32),Z2154,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 (R u32 Z1541 32) 63),(R u125 Z2318 125),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3488,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z960 28),Z4049,(R u28 Z960 28),(R u28 Z960 28)⟩,(R Z1821 u44 44),Z2469⟩,⟨⟨Z421,Z3739,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4142,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1971 7),Z2661⟩,⟨⟨(R Z602 u5 5),Z3895,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u28 Z1392 28) 32),Z2203,(R u63 Z2817 63)⟩,⟨⟨Z778,Z3969,Z778,Z778⟩,Z1640,Z2345,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3589,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1006,Z4069,Z1006,Z1006⟩,Z1846,(R u57 Z2497 57)⟩,⟨⟨Z459,Z3782,Z459,Z459⟩,(R u57 Z1231 57),Z2011,(R u120 Z2686 120)⟩,⟨⟨(R u6 Z642 6),Z3915,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1454 u61 61),Z2258,(R u120 Z2886 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3991,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1704,Z2371,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3641,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4102,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1890,(R Z2567 u58 58)⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u57 Z2072 57),Z2712⟩,⟨⟨Z686,Z3933,Z686,Z686⟩,Z1500,Z2275,(R u120 Z2905 120)⟩,⟨⟨Z884,Z4009,Z884,Z884⟩,Z1741,Z2395,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
