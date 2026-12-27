import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1847690 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 132507057856721) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 3408255) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557187757) (lf 16913350780) (lf 106115557187757) (lf 106115557187757)) (lf 1794139)) (node (node (lf 270353) (lf 140754603065566) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 14630838362) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779502624) (lf 140202699612319)) (node (node (lf 101715094446217) (lf 3178789) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497287824) (lf 98967321215016) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1035941177349128326) (lf 128108608413863)) (node (node (lf 12819095703) (lf 3342675) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542169) (lf 126456722931776) (lf 35737953542169) (lf 35737953542169)) (lf 62127843434569) (lf 132507057873101))) (node (node (node (lf 73733) (lf 1666398938913718322) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 12214902838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401697964) (lf 999920078253867162)) (node (node (lf 10403094675) (lf 1157564758855909568) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 10200743953) (lf 12684992677) (lf 12684992677)) (lf 9445602263833815416992) (lf 6778806307)) (node (node (lf 120407060603027) (lf 3457325) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 100067638165556) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 66528037642341)) (node (node (lf 864779649611399312) (lf 3408225) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115288703145) (lf 17046683720) (lf 106115288703145) (lf 106115288703145)) (lf 5839151171) (lf 8855504637150434525356))) (node (node (node (lf 1630343) (lf 8523833435) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 15301910628) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705567) (lf 68725987057693)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 14630469649) (lf 11879702695) (lf 11879702695)) (lf 15235375299) (lf 55531981545509)) (node (node (lf 4093911069) (lf 3178809) (lf 4093911069) (lf 4093911069)) (node (lf 828761849185206420) (lf 105565330604086) (lf 828761849185206420) (lf 828761849185206420)) (lf 100344827939109294114947140) (lf 132506789388457)) (node (node (lf 12013887651) (lf 3309933) (lf 12013887651) (lf 12013887651)) (node (lf 94905178115550791936065562) (lf 16107044950) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51132995510293) (lf 140203907735783))) (node (node (node (lf 1679517) (lf 140754468831452) (lf 1679517) (lf 1679517)) (node (lf 1342097980676988962) (lf 11274616839) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 140200551866551) (lf 53332690034775)) (node (node (lf 47832446984211) (lf 3490067) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446957) (lf 98966247473176) (lf 62126769446957) (lf 62126769446957)) (lf 954875284410613892) (lf 1044961022799544484)) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (node (lf 855785096552530070) (lf 12482953274) (lf 855785096552530070) (lf 855785096552530070)) (lf 5302214727) (lf 1071986469458690218)) (node (node (lf 125905692565667) (lf 3424633) (lf 125905692565667) (lf 125905692565667)) (node (lf 1548349) (lf 16643981408) (lf 1548349) (lf 1548349)) (lf 8120885333) (lf 9372022478413690945710)))) (node (node (node (node (lf 9518817198302440767492) (lf 132506789224625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120685952352403462) (lf 3539327) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103916399665309) (lf 139654083887216) (lf 103916399665309) (lf 103916399665309)) (lf 104576584825608357357961290)) (node (node (lf 1319057) (lf 140203706269886) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 15301927012) (lf 7315267629) (lf 7315267629)) (lf 106115691421857) (lf 139652943691934)) (node (node (lf 828746454143238280) (lf 3162407) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3557187619) (lf 11274879016) (lf 3557187619) (lf 3557187619)) (lf 40136939708425) (lf 1071984270166769830)) (node (node (lf 1318945) (lf 3424599) (lf 1318945) (lf 1318945)) (node (lf 35737953443865) (lf 138551351017536) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192777) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 15168323762) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 12885991488) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808193998979228) (lf 1810525)) (node (node (lf 12013723795) (lf 3195139) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 6644342851) (lf 15504023779)) (node (node (lf 120409073901723) (lf 3309873) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782372) (lf 116560312827956) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509461699) (lf 57731139051561)) (node (node (lf 3422855203) (lf 3228003) (lf 3422855203) (lf 3422855203)) (node (lf 136901614280857) (lf 125358553464916) (lf 136901614280857) (lf 136901614280857)) (lf 102157552558725185994768402) (lf 69826572574823))) (node (node (node (lf 756683911430455428) (lf 68727732019261) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402121) (lf 1917061) (lf 128104447402121) (lf 128104447402121)) (lf 96114251527134608856825886) (lf 105181121531399715324264476)) (node (node (lf 117110136283283) (lf 3195149) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 15301640209) (lf 12819226795) (lf 12819226795)) (lf 55530505150531) (lf 13134568226422339960868)) (node (node (lf 6241624093) (lf 3522875) (lf 6241624093) (lf 6241624093)) (node (lf 93694038668630720082395158) (lf 119858981978166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15906480331) (lf 1080992019110461608)) (node (node (lf 29139809902627) (lf 3408241) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399648939) (lf 14630518874) (lf 103916399648939) (lf 103916399648939)) (lf 121510330671253) (lf 140203773485287))) (node (node (node (lf 647215) (lf 2089087) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 12214919222) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833759) (lf 69825498701911)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 10201137176) (lf 97318524526761) (lf 97318524526761)) (lf 1026937276964839556) (lf 61029942616163)) (node (node (lf 2080595991) (lf 3211591) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 1941613)) (node (node (lf 125906229469349) (lf 3539321) (lf 125906229469349) (lf 125906229469349)) (node (lf 33539064504349) (lf 15705342052) (lf 33539064504349) (lf 33539064504349)) (lf 6510272537) (lf 62129856913489)))) (node (node (node (node (lf 1204359) (lf 9445818464107209818288) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1106053) (lf 100617059377319) (lf 100617059377319)) (lf 106115557138605) (lf 104576584825607806998102042)) (node (node (lf 1543675923) (lf 141304358969585) (lf 1543675923) (lf 1543675923)) (node (lf 90673421238059478307651620) (lf 16107044871) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115557171361) (lf 6510338081)) (node (node (lf 50031738724379) (lf 3424553) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 11275075624) (lf 3691405331) (lf 3691405331)) (lf 99135754491495030974873608) (lf 66527500755045)) (node (node (lf 53330676293657) (lf 3391835) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719541) (lf 14630469704) (lf 106115288719541) (lf 106115288719541)) (lf 114912791199888) (lf 132507057823949))) (node (node (node (lf 1105927) (lf 17181909224) (lf 1105927) (lf 1105927)) (node (lf 31339370061861) (lf 14228168788) (lf 31339370061861) (lf 31339370061861)) (lf 35738356244511) (lf 53332555816989)) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 12885426193) (lf 7449485359) (lf 7449485359)) (lf 13356277955) (lf 15772475619)) (node (node (lf 981886983818403986) (lf 3473717) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608667668) (lf 125356405981236) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 6644129827) (lf 3424613) (lf 6644129827) (lf 6644129827)) (node (lf 136901614182553) (lf 136353669906516) (lf 136901614182553) (lf 136901614182553)) (lf 14698569923) (lf 69826572574767))) (node (node (node (lf 630813) (lf 1711436586065559612) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 16644087928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405471) (lf 139103053766861)) (node (node (lf 117110136348821) (lf 3326221) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 1917073) (lf 16040583343) (lf 16040583343)) (lf 55531042086981) (lf 130307497681093)) (node (node (lf 14832345243) (lf 3350935) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835849238) (lf 15704965174) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738501) (lf 130307900334283)) (node (node (lf 55528357437477) (lf 3359091) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911276699) (lf 131956025983066) (lf 105015911276699) (lf 105015911276699)) (lf 990909030104334484) (lf 140203773485231))) (node (node (node (lf 1302663) (lf 1720444884831944766) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 12886007872) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751483038) (lf 69825364451415)) (node (node (lf 819742003801809030) (lf 3277079) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 132504104607919) (lf 10201333784) (lf 132504104607919) (lf 132504104607919)) (lf 56630151028807) (lf 13208364209916567371814)) (node (node (lf 6375858207) (lf 3162443) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (lf 16040730831) (lf 68727060930637)) (node (node (lf 8412526037914533249156) (lf 3391869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221977629) (lf 139653278580836) (lf 35738221977629) (lf 35738221977629)) (lf 6510256201) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597587) (lf 1007667) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 10201636888) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472861) (lf 121510733373595)) (node (node (lf 1812127763) (lf 141304224751809) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545776) (lf 12986944728738600452128)) (node (node (lf 10404368998033204142098) (lf 3195179) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170899) (lf 131952670539816) (lf 12148170899) (lf 12148170899)) (lf 50032947060803) (lf 62129454243913)) (node (node (lf 106113677910169) (lf 3277149) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719513) (lf 1917000) (lf 106115288719513) (lf 106115288719513)) (lf 6107603027) (lf 139104127590605))) (node (node (node (lf 581639) (lf 140754200363192) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 14630821978) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823350956087) (lf 53332555767885)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 14227767313) (lf 4228243495) (lf 4228243495)) (lf 13624729795) (lf 15772442787)) (node (node (lf 1946378261) (lf 3408183) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447573) (lf 136351522422836) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 15235063971) (lf 3408231) (lf 15235063971) (lf 15235063971)) (node (lf 1531963) (lf 786518) (lf 1531963) (lf 1531963)) (lf 5704933397) (lf 132507192090855))) (node (node (node (lf 1417361) (lf 141304224653533) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 139271) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117039) (lf 995415378645057692)) (node (node (lf 1237015) (lf 3260687) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 16912449553) (lf 62125695688745) (lf 62125695688745)) (lf 117111747289283) (lf 128108474179749)) (node (node (lf 12684861589) (lf 3473729) (lf 12684861589) (lf 12684861589)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (lf 1695823) (lf 131407411962027)) (node (node (lf 88255274378863047984037892) (lf 3539315) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295844221082) (lf 15301640288) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232641372183) (lf 9372026984762366017710))) (node (node (node (lf 1695903) (lf 141304358887647) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 14228185172) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 35738356260921) (lf 69825364418639)) (node (node (lf 13745439023113) (lf 3277083) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607913) (lf 131951596797976) (lf 132504104607913) (lf 132504104607913)) (lf 98530627489893313900199942) (lf 131407277777123)) (node (node (lf 14966595743) (lf 3457359) (lf 14966595743) (lf 14966595743)) (node (lf 31339772715033) (lf 12885606464) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 13429734148748914294828)) (node (node (lf 56627600613411) (lf 3506557) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723570810925) (lf 138553901154406) (lf 68723570810925) (lf 68723570810925)) (lf 8120967241) (lf 132507192107185))))) (node (node (node (node (node (lf 286739) (lf 132507057856689) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 3441023) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557187741) (lf 17047568510) (lf 106115557187741) (lf 106115557187741)) (lf 52233044189211)) (node (node (lf 401425) (lf 140754603065534) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 786439) (lf 7315234859) (lf 7315234859)) (lf 11806208975238511067168) (lf 139652943790286)) (node (node (lf 6789122479188201341064) (lf 3195173) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 100066832859176) (lf 1466419) (lf 1466419)) (lf 126457193447558) (lf 1071984270166999238)) (node (node (lf 14966579351) (lf 3424597) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023605) (lf 15705047104) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192783) (lf 132507057873069))) (node (node (node (lf 172037) (lf 1859795) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 12482723845) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808194401697948) (lf 999920078253801626)) (node (node (lf 12013707411) (lf 1157563659344281792) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 10201735192) (lf 15906218149) (lf 15906218149)) (lf 1597507) (lf 6913024067)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 102266661453876) (lf 12550824083) (lf 12550824083)) (lf 129206375243971) (lf 62129454227529)) (node (node (lf 1335331) (lf 3490145) (lf 1335331) (lf 1335331)) (node (lf 136902151184565) (lf 14227783764) (lf 136902151184565) (lf 136902151184565)) (lf 5839151123) (lf 9298240007368015970476))) (node (node (node (lf 40134926082057) (lf 8523833403) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 15435874309) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672815) (lf 68725718556749)) (node (node (lf 99516071190675) (lf 3178761) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 14630920282) (lf 12819243183) (lf 12819243183)) (lf 8338874188302428700867) (lf 13134568226422340206660)) (node (node (lf 6241394717) (lf 3359035) (lf 6241394717) (lf 6241394717)) (node (lf 846776247694688404) (lf 12214403126) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432139) (lf 136904835899561)) (node (node (lf 15235113123) (lf 3285391) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559987) (lf 16643981398) (lf 105016045559987) (lf 105016045559987)) (lf 12544200348022960848916) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 140754468831420) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 11275395112) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866543) (lf 53332690034767)) (node (node (lf 47832447049751) (lf 3178773) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446953) (lf 100065759117336) (lf 62126769446953) (lf 62126769446953)) (lf 1026932878448541828) (lf 1062975421309026468)) (node (node (lf 2214846491) (lf 3195205) (lf 2214846491) (lf 2214846491)) (node (lf 828762948696850582) (lf 119859250413626) (lf 828762948696850582) (lf 828762948696850582)) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 125906229436579) (lf 3449251) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738222026805) (lf 16912449632) (lf 35738222026805) (lf 35738222026805)) (lf 5839167513) (lf 1974385)))) (node (node (node (node (lf 1204357) (lf 9445818464107210014928) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 57349) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100906021045) (lf 138555109113976) (lf 139100906021045) (lf 139100906021045)) (lf 104575551798932480008470554)) (node (node (lf 1450129) (lf 141304359002361) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 15435874311) (lf 4094009381) (lf 4094009381)) (lf 141300197744829) (lf 6510338141)) (node (node (lf 828750302635278472) (lf 3211559) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557187603) (lf 116559507521576) (lf 3557187603) (lf 3557187603)) (lf 5436416071) (lf 1071983720075411622)) (node (node (lf 53330676293663) (lf 3178841) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524816023593) (lf 139650862661696) (lf 66524816023593) (lf 66524816023593)) (lf 101553310987325458780586000) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 2039929) (lf 1220741) (lf 1220741)) (node (lf 31338833174565) (lf 589829) (lf 31338833174565) (lf 31338833174565)) (lf 1564735) (lf 53332555817045)) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 12214255633) (lf 3288719403) (lf 3288719403)) (lf 5570617411) (lf 15772459235)) (node (node (lf 120409073868947) (lf 3375413) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782356) (lf 12080300084) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314800843) (lf 66528037642313)) (node (node (lf 6644080675) (lf 3260771) (lf 6644080675) (lf 6644080675)) (node (lf 106115288604825) (lf 126458065109076) (lf 106115288604825) (lf 106115288604825)) (lf 14698586323) (lf 62129856897103))) (node (node (node (lf 630801) (lf 68726792364093) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 16107044869) (lf 128104984289445) (lf 128104984289445)) (lf 96114251522628260181950494) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 3244301) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 15302008932) (lf 16040452267) (lf 16040452267)) (lf 55531042021443) (lf 130307766132963)) (node (node (lf 10805813403) (lf 3178813) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947558) (lf 12214599734) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432133) (lf 1117024664621465768)) (node (node (lf 29140078338083) (lf 3441009) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399648923) (lf 125358956118106) (lf 103916399648923) (lf 103916399648923)) (lf 120960574963908) (lf 131407411994831))) (node (node (node (lf 9961593105864873607174) (lf 69826438225983) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 12482723847) (lf 129205167038635) (lf 129205167038635)) (lf 7084410014100092207262) (lf 69825498701903)) (node (node (lf 100615985488019) (lf 3162391) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 116558433779736) (lf 106114751783085) (lf 106114751783085)) (lf 1630279) (lf 61029808365607)) (node (node (lf 4228112411) (lf 3227975) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558581) (lf 15704997946) (lf 35737953558581) (lf 35737953558581)) (lf 100949364644900102929465414) (lf 68727060930661)) (node (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860085) (lf 131956697071716) (lf 68723570860085) (lf 68723570860085)) (lf 8120885321) (lf 13577312605488510992464)))) (node (node (node (node (lf 1335431) (lf 9445818464106941382832) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 1089553) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138589) (lf 122610379350227)) (node (node (lf 1812111379) (lf 141304358969537) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 16107233392) (lf 11879686315) (lf 11879686315)) (lf 141300197728433) (lf 53332689952801)) (node (node (lf 50031738740763) (lf 3457321) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282405043) (lf 125355600674856) (lf 12282405043) (lf 12282405043)) (lf 1663051) (lf 57731273498697)) (node (node (lf 87045020344130017658339344) (lf 3440987) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 101717107974313) (lf 786504) (lf 101717107974313) (lf 101717107974313)) (lf 131955422757008) (lf 132507057823917))) (node (node (node (lf 73735) (lf 140754200363192) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 704517) (lf 57727649128485) (lf 57727649128485)) (lf 69823350956091) (lf 68725718605909)) (node (node (lf 1220629) (lf 3293443) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 12886089792) (lf 3154468903) (lf 3154468903)) (lf 13624713411) (lf 15504007363)) (node (node (lf 981886983952621714) (lf 3506485) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973740197) (lf 126455917625396) (lf 101716973740197) (lf 101716973740197)) (lf 1053962173263995074) (lf 132506789404901)) (node (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (node (lf 7084382990303170461848) (lf 138552693194836) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14698569875) (lf 69826438291535))) (node (node (node (lf 630829) (lf 14020088513050138345532) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117051) (lf 139103053766813)) (node (node (lf 6641530511650192507012) (lf 3162383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 16107044881) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 97926090784102505085681668) (lf 125909316706469)) (node (node (lf 10805813397) (lf 3375425) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579116744491030) (lf 131953610063926) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906480325) (lf 130307900334251)) (node (node (lf 55528894308389) (lf 3391859) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (lf 120960574849172) (lf 140203773452495))) (node (node (node (lf 1433735) (lf 14093884496544365527102) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 589831) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588483047582) (lf 52232909938719)) (node (node (lf 819742003734659206) (lf 3162395) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751766697) (lf 125354526933016) (lf 106114751766697) (lf 106114751766697)) (lf 56630687899719) (lf 108202919607636519910162470)) (node (node (lf 10805829787) (lf 3195211) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558569) (lf 139650460008506) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 68727060930605)) (node (node (lf 8412526040113556504708) (lf 3416479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723839311925) (lf 15705358438) (lf 68723839311925) (lf 68723839311925)) (lf 8120967253) (lf 13577312604388730732592)))) (node (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 11274616837) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971885) (lf 122610245066955)) (node (node (lf 5570256915) (lf 141304224686273) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595545760) (lf 1859683)) (node (node (lf 102815008792731) (lf 3244331) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550856883) (lf 136350717116456) (lf 12550856883) (lf 12550856883)) (lf 50033081278531) (lf 62129454243881)) (node (node (lf 725166411895472272) (lf 3342685) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 136902151184567) (lf 16107044936) (lf 136902151184567) (lf 136902151184567)) (lf 5704933443) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 8523849851) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 786437) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956063) (lf 68725987057749)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 14228267092) (lf 7449468967) (lf 7449468967)) (lf 14161600707) (lf 8634112179769926238370)) (node (node (lf 4093878299) (lf 3424567) (lf 4093878299) (lf 4093878299)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (lf 6241787981) (lf 132506789404841)) (node (node (lf 11476983971) (lf 3424615) (lf 11476983971) (lf 11476983971)) (node (lf 94905178124558541550665770) (lf 15301640278) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51132995624981) (lf 140203907735787))) (node (node (node (lf 1286277) (lf 141304224653501) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 1105937) (lf 1400875) (lf 1400875)) (lf 140200686117023) (lf 1135028616763637916)) (node (node (lf 47830433718291) (lf 3293455) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446959) (lf 17046683665) (lf 62126769446959) (lf 62126769446959)) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 14832345237) (lf 3522881) (lf 14832345237) (lf 14832345237)) (node (lf 105015642841255) (lf 105565599039546) (lf 105015642841255) (lf 105015642841255)) (lf 5436465227) (lf 131407411765419)) (node (node (lf 88255274414894044026257412) (lf 3252619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 855787295844155546) (lf 15435874400) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996332616565440534) (lf 8855513644349823500462))) (node (node (node (lf 1695919) (lf 141304358887615) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 704519) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738356260913) (lf 69825364418591)) (node (node (lf 1677910037) (lf 3178785) (lf 1677910037) (lf 1677910037)) (node (lf 7084346957107568115856) (lf 136349643374616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 98531217785703672605851654) (lf 128108608643239)) (node (node (lf 10671579287) (lf 3178833) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136297) (lf 119859653066816) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 13429788191944442740780)) (node (node (lf 30239724216359) (lf 3539325) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570810909) (lf 139653412798566) (lf 68723570810909) (lf 68723570810909)) (lf 6510157849) (lf 141303419363561))))) (node (node (node (node (node (lf 548883) (lf 141303419347153) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 3473791) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139101174472891) (lf 136355548954736) (lf 139101174472891) (lf 139101174472891)) (lf 51133398278171)) (node (node (lf 663569) (lf 140754602934462) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 1106016) (lf 3288703013) (lf 3288703013)) (lf 11806208974138999439392) (lf 122610177917086)) (node (node (lf 720660063086346376) (lf 3227941) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691421747) (lf 102265856147496) (lf 3691421747) (lf 3691421747)) (lf 126457663250566) (lf 1071984270166999206)) (node (node (lf 14966841503) (lf 3359063) (lf 14966841503) (lf 14966841503)) (node (lf 31339638497305) (lf 131954281152576) (lf 31339638497305) (lf 31339638497305)) (lf 62127843418185) (lf 139104127639781))) (node (node (node (lf 303109) (lf 1859763) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 12483338298) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401632412) (lf 990912328639266970)) (node (node (lf 14161191059) (lf 3162371) (lf 14161191059) (lf 14161191059)) (node (lf 15906349229) (lf 11274616849) (lf 15906349229) (lf 15906349229)) (lf 4765294659) (lf 6913024035)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (node (lf 6863008549520194945170) (lf 105565196386356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314784459) (lf 62129454227497)) (node (node (lf 2617548835) (lf 3514795) (lf 2617548835) (lf 2617548835)) (node (lf 101716973658265) (lf 119860995244116) (lf 101716973658265) (lf 101716973658265)) (lf 6107586627) (lf 9298240007367613317292))) (node (node (node (lf 79791760533807327459983364) (lf 8255135803) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289447) (lf 15436128358) (lf 128104984289447) (lf 128104984289447)) (lf 69823216672799) (lf 68725718556701)) (node (node (lf 117108257235091) (lf 3227913) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 786449) (lf 16040468655) (lf 16040468655)) (lf 1613893) (lf 13134568226422340206628)) (node (node (lf 4093878293) (lf 3391803) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 116560447045686) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 136905372803241)) (node (node (lf 8338730055520019054755) (lf 3342703) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559979) (lf 16912449622) (lf 105016045559979) (lf 105016045559979)) (lf 121510330785989) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 140754468700348) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 84022336846697872777953286) (lf 3195157) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91880723694654925561987088) (lf 102264782405656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1026937276495052932) (lf 1062977070777794724)) (node (node (lf 4228128799) (lf 3227973) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552431766) (lf 12483035194) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 1062978719843958954)) (node (node (lf 99517413531813) (lf 3473785) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311931) (lf 17046683744) (lf 68723839311931) (lf 68723839311931)) (lf 6510272585) (lf 62129856946257)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014896) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 1105925) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100906021037) (lf 139654620758136) (lf 139100906021037) (lf 139100906021037)) (lf 104576584825608357357961242)) (node (node (lf 1712273) (lf 141304359002353) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 15436144742) (lf 7315234853) (lf 7315234853)) (lf 106115691389105) (lf 53332690051153)) (node (node (lf 828750302635262088) (lf 3227943) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959873587) (lf 11274993704) (lf 3959873587) (lf 3959873587)) (lf 5436416069) (lf 1908841)) (node (node (lf 35736342732825) (lf 3277145) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023577) (lf 14227767368) (lf 66524816023577) (lf 66524816023577)) (lf 101553901283135817486237712) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 206716307046456) (lf 1351813) (lf 1351813)) (node (lf 57727112241189) (lf 1089608) (lf 57727112241189) (lf 57727112241189)) (lf 35738356244535) (lf 53332555817037)) (node (node (lf 12013756563) (lf 3227907) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 12215001142) (lf 3288719399) (lf 3288719399)) (lf 6644392003) (lf 15369789635)) (node (node (lf 837756402579759250) (lf 3391797) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 119858847760436) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314768067) (lf 66528037642281)) (node (node (lf 3422871587) (lf 3375461) (lf 3422871587) (lf 3422871587)) (node (lf 136902151184553) (lf 15705210964) (lf 136902151184553) (lf 136902151184553)) (lf 14295916739) (lf 62129856897071))) (node (node (node (lf 237573) (lf 1711436586065690716) (lf 237573) (lf 237573)) (node (lf 128104447385737) (lf 16107217008) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405495) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 3260685) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 15435874321) (lf 12819226791) (lf 12819226791)) (lf 55530505183301) (lf 128108474425541)) (node (node (lf 10537361557) (lf 3309885) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947542) (lf 125356540198966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832771277) (lf 131407546245323)) (node (node (lf 55528894275619) (lf 3457393) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (lf 120960574963860) (lf 131407411994799))) (node (node (node (lf 1302673) (lf 1720444884832075870) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 12483354682) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548590) (lf 69825498701855)) (node (node (lf 711652314142883974) (lf 3211543) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 10201251864) (lf 106114751783081) (lf 106114751783081)) (lf 43435608825923) (lf 56631493189671)) (node (node (lf 6375596059) (lf 3342663) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813353) (lf 131953878499386) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 62129722662989)) (node (node (lf 6641602578041397330052) (lf 3219847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860077) (lf 136354743648356) (lf 68723570860077) (lf 68723570860077)) (lf 5839069209) (lf 13577312605488510992432)))) (node (node (node (node (lf 1597575) (lf 1007715) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 1187973) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472885) (lf 122610379350219)) (node (node (lf 3422724115) (lf 141304358904001) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 16643981319) (lf 11611234469) (lf 11611234469)) (lf 141300197728417) (lf 6510321745)) (node (node (lf 50031738707987) (lf 3522857) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550840499) (lf 126455112319016) (lf 12550840499) (lf 12550840499)) (lf 43435877294147) (lf 57731273498665)) (node (node (lf 87046200935750735069642768) (lf 3490139) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101717107974297) (lf 15301640264) (lf 101717107974297) (lf 101717107974297)) (lf 1728595) (lf 139104396091597))) (node (node (node (lf 188423) (lf 17181909176) (lf 188423) (lf 188423)) (node (lf 57728185999397) (lf 1089622) (lf 57728185999397) (lf 57728185999397)) (lf 35738356211759) (lf 68725718605901)) (node (node (lf 29138736029715) (lf 3326211) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 589841) (lf 4228243499) (lf 4228243499)) (lf 14161584323) (lf 15504007331)) (node (node (lf 1286173) (lf 3522869) (lf 1286173) (lf 1286173)) (node (lf 101716973740181) (lf 15704948788) (lf 101716973740181) (lf 101716973740181)) (lf 1679437) (lf 136904835916005)) (node (node (lf 11476967587) (lf 3539301) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405433594024) (lf 139652204838996) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 981901281160872082) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 14020088513050138345532) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 17046683653) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691372703) (lf 139103053717709)) (node (node (lf 7822122132367603810436) (lf 3211535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 16643981329) (lf 1450033) (lf 1450033)) (lf 97926681079912863791333380) (lf 130307766132933)) (node (node (lf 12684894365) (lf 3408193) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091763) (lf 136351656640566) (lf 105015777091763) (lf 105015777091763)) (lf 15906611405) (lf 130307900137643)) (node (node (lf 55528894341157) (lf 3424627) (lf 55528894341157) (lf 55528894341157)) (node (lf 102816351084699) (lf 138553095848026) (lf 102816351084699) (lf 102816351084699)) (lf 6376054855) (lf 140203773452463))) (node (node (node (lf 1695879) (lf 1720444884026638398) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 1105992) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371806279240076607646) (lf 69825364451407)) (node (node (lf 1253401) (lf 3195163) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 126454038577176) (lf 132503030833321) (lf 132503030833321)) (lf 56630687883331) (lf 13208337187768711561254)) (node (node (lf 10805829783) (lf 3342667) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558553) (lf 12885491776) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 68726792429645)) (node (node (lf 8412526040113757855876) (lf 3441021) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723839311917) (lf 131956831289446) (lf 68723839311917) (lf 68723839311917)) (lf 6510256153) (lf 132507192107241)))) (node (node (node (node (lf 873787397950718084) (lf 811059) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 11275378728) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971869) (lf 122610245001371)) (node (node (lf 82814444134824463330082835) (lf 141303956250817) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 17046683655) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595480224) (lf 6913040483)) (node (node (lf 120407194837147) (lf 3260715) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388643) (lf 138549740404776) (lf 12282388643) (lf 12282388643)) (lf 1486230763086635074) (lf 66527500754985)) (node (node (lf 864779649745649808) (lf 3318163) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136901614297257) (lf 16643981384) (lf 136901614297257) (lf 136901614297257)) (lf 5704933395) (lf 9298240007368016167116))) (node (node (node (lf 1237127) (lf 8389615707) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 1089632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705591) (lf 53332555767837)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 704529) (lf 7449600047) (lf 7449600047)) (lf 15235342531) (lf 1876069)) (node (node (lf 6241361947) (lf 3473719) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571364) (lf 139650057355316) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755205) (lf 136904835915945)) (node (node (lf 12013854883) (lf 3457383) (lf 12013854883) (lf 12013854883)) (node (lf 94905178124558541550665754) (lf 15435874390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6241820741) (lf 132507192090831))) (node (node (node (lf 1679493) (lf 141304224522429) (lf 1679493) (lf 1679493)) (node (lf 32438747504683) (lf 10200743943) (lf 32438747504683) (lf 32438747504683)) (lf 105015911309487) (lf 1135028616360984732)) (node (node (lf 30238650343447) (lf 3326223) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416605737) (lf 17046839422) (lf 35737416605737) (lf 35737416605737)) (lf 125908377182403) (lf 1062977070778040516)) (node (node (lf 14832607389) (lf 3547567) (lf 14832607389) (lf 14832607389)) (node (lf 105015642742935) (lf 12482838586) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 129207851638955)) (node (node (lf 99517145063587) (lf 3375481) (lf 99517145063587) (lf 99517145063587)) (node (lf 846779546229620890) (lf 1917024) (lf 846779546229620890) (lf 846779546229620890)) (lf 6510272597) (lf 9372026984762365821102))) (node (node (node (lf 927837191354318982) (lf 141304358756543) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 1106006) (lf 1417261) (lf 1417261)) (lf 11806208975238779568176) (lf 105784551419033653416149022)) (node (node (lf 2214797335) (lf 3211553) (lf 2214797335) (lf 2214797335)) (node (lf 8855234388183685070992) (lf 138548666662936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127007486173379) (lf 131407277777095)) (node (node (lf 12819095707) (lf 3211601) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136281) (lf 12885688384) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 132507057873125)) (node (node (lf 56628003282983) (lf 3359103) (lf 56628003282983) (lf 56628003282983)) (node (lf 95509714830349899919622172) (lf 16108044400) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8120967193) (lf 132507192074417))))) (node (node (node (node (node (lf 548899) (lf 141303419314353) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 3506559) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103916399665325) (lf 138554572243056) (lf 103916399665325) (lf 103916399665325)) (lf 51133398212635)) (node (node (lf 1187977) (lf 1153061708313116862) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 15301640199) (lf 4094042157) (lf 4094042157)) (lf 106115691421881) (lf 139652943790238)) (node (node (lf 828750302635278484) (lf 3309861) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959857203) (lf 105564391079976) (lf 3959857203) (lf 3959857203)) (lf 44535120453701) (lf 1044962122311188646)) (node (node (lf 8191210140627843104918) (lf 3408215) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119913) (lf 136352327729216) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192781) (lf 130307900350669))) (node (node (node (lf 565253) (lf 1728691) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 12885426181) (lf 1384489) (lf 1384489)) (lf 9298010295745849426076) (lf 999919527894007962)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 11275477032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570601027) (lf 13060754226330580041762)) (node (node (lf 120407194820755) (lf 3260721) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 12080185396) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 2885984291) (lf 3195235) (lf 2885984291) (lf 2885984291)) (node (lf 136901614280873) (lf 14227865684) (lf 136901614280873) (lf 136901614280873)) (lf 6107586579) (lf 1957999))) (node (node (node (lf 684626317392527492) (lf 2072701) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521160359) (lf 1916933) (lf 128105521160359) (lf 128105521160359)) (lf 96111964126363120197550110) (lf 105180088500219139439820828)) (node (node (lf 117108525670547) (lf 3178765) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 1187936) (lf 11745452199) (lf 11745452199)) (lf 55530236715075) (lf 13134550210374361710628)) (node (node (lf 6241361941) (lf 3440955) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 12214517814) (lf 1499191) (lf 1499191)) (lf 14832738507) (lf 1117024664621465828)) (node (node (lf 1351717) (lf 3375473) (lf 1351717) (lf 1351717)) (node (lf 105016045559963) (lf 17046683734) (lf 105016045559963) (lf 105016045559963)) (lf 117112149942421) (lf 140203907735727))) (node (node (node (lf 385055) (lf 139104060407996) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 12214255623) (lf 102815948431523) (lf 102815948431523)) (lf 140200551833775) (lf 53332690034719)) (node (node (lf 84023517438318590189256710) (lf 3227925) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494582086001678942224) (lf 105563317338136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 6375612447) (lf 3342661) (lf 6375612447) (lf 6375612447)) (node (lf 855784546461073558) (lf 125356808634426) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449731143) (lf 1071985919098699946)) (node (node (lf 125905692598437) (lf 3506553) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504365) (lf 126459138850916) (lf 33539064504365) (lf 33539064504365)) (lf 8120967255) (lf 62129856946225)))) (node (node (node (node (lf 1597573) (lf 8892402629997261095088) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 1089543) (lf 127004935774371) (lf 127004935774371)) (node (lf 139100906021021) (lf 139654889193596) (lf 139100906021021) (lf 139100906021021)) (lf 104576584825608357357895706)) (node (node (lf 1204243) (lf 141304359002305) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 1917063) (lf 7315365933) (lf 7315365933)) (lf 141300197744801) (lf 6510338129)) (node (node (lf 1269787) (lf 3375401) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 119858042454056) (lf 3691405347) (lf 3691405347)) (lf 44535120437257) (lf 62129454243941)) (node (node (lf 53330676293661) (lf 3359067) (lf 53330676293661) (lf 53330676293661)) (node (lf 94300641436780481776779288) (lf 704584) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 132505178595533) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 141303956185273) (lf 1613957) (lf 1613957)) (node (lf 31339370061863) (lf 14227767301) (lf 31339370061863) (lf 31339370061863)) (lf 35738356244527) (lf 68725987057755)) (node (node (lf 14161240211) (lf 3260675) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 12483436602) (lf 4228259887) (lf 4228259887)) (lf 97322144410151951708749891) (lf 15369789603)) (node (node (lf 981871590655615122) (lf 3424565) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464594523139899412) (lf 12080382004) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 981897982156300482) (lf 62129453998121)) (node (node (lf 3422904355) (lf 3391845) (lf 3422904355) (lf 3422904355)) (node (lf 136902151184537) (lf 131955623329876) (lf 136902151184537) (lf 136902151184537)) (lf 14295916691) (lf 69826572574799))) (node (node (node (lf 368669) (lf 1711436586065690684) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 16643981317) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 3293453) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 1916945) (lf 16040452263) (lf 16040452263)) (lf 55531042054213) (lf 128108474425509)) (node (node (lf 12684861595) (lf 3277119) (lf 12684861595) (lf 12684861595)) (node (lf 11437233557518980268054) (lf 126456051843126) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906513101) (lf 131407546245291)) (node (node (lf 29140078370853) (lf 3482023) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911276715) (lf 15705260122) (lf 105015911276715) (lf 105015911276715)) (lf 117112082825364) (lf 140203773485263))) (node (node (node (lf 1695889) (lf 1720444884832075838) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 12885426183) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751548574) (lf 52232909938767)) (node (node (lf 819738705199775878) (lf 3227927) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132503030849705) (lf 119856968712216) (lf 132503030849705) (lf 132503030849705)) (lf 47834058006599) (lf 13208364209916567371846)) (node (node (lf 4228112407) (lf 3424585) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (lf 14966989007) (lf 62129722662957)) (node (node (lf 8412490009117514285188) (lf 3375485) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221977645) (lf 138553766936676) (lf 35738221977645) (lf 35738221977645)) (lf 8120885273) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335443) (lf 1007699) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 10200743941) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472877) (lf 122610379350171)) (node (node (lf 5570207763) (lf 141304224751857) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 7121298999747529801888) (lf 53332555735073)) (node (node (lf 10404224882845128286226) (lf 3162411) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170915) (lf 15704850472) (lf 12148170915) (lf 12148170915)) (lf 50033081294923) (lf 66528037642343)) (node (node (lf 88521357631641) (lf 3178845) (lf 88521357631641) (lf 88521357631641)) (node (lf 136901614297269) (lf 15435874376) (lf 136901614297269) (lf 136901614297269)) (lf 5839167571) (lf 139104396091565))) (node (node (node (lf 319495) (lf 16712007864) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 14630469637) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356211743) (lf 68725718605853)) (node (node (lf 29139004465171) (lf 3350935) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468971) (lf 1187912) (lf 7449468971) (lf 7449468971)) (lf 15235326147) (lf 15772442819)) (node (node (lf 2214830107) (lf 3359031) (lf 2214830107) (lf 2214830107)) (node (lf 99517816152213) (lf 131953475846196) (lf 99517816152213) (lf 99517816152213)) (lf 5436448843) (lf 128108608659625)) (node (node (lf 12013838499) (lf 3359079) (lf 12013838499) (lf 12013838499)) (node (lf 9150449853405433594008) (lf 14630469718) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1744981) (lf 13503584176538181550126))) (node (node (node (lf 1286289) (lf 1711436585126035516) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 17046741118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117047) (lf 139103053717661)) (node (node (lf 7822230220957683957892) (lf 3244303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 16644186232) (lf 35737416622121) (lf 35737416622121)) (lf 97926681115943859833552900) (lf 130307766132901)) (node (node (lf 14832378013) (lf 3440961) (lf 14832378013) (lf 14832378013)) (node (lf 101717107957927) (lf 138550679928886) (lf 101717107957927) (lf 101717107957927)) (lf 8707854109071898132676) (lf 131407411962059)) (node (node (lf 88253503491431971867082756) (lf 3473779) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295844221098) (lf 139652607492186) (lf 855787295844221098) (lf 855787295844221098)) (lf 52232641470535) (lf 9372026984762366017742))) (node (node (node (lf 1433759) (lf 14093884496544365527102) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 14227767303) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1581121) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 3244315) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 15704719384) (lf 132504104607917) (lf 132504104607917)) (lf 56630687948871) (lf 13208364209916567142438)) (node (node (lf 12819112095) (lf 3391821) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023607) (lf 116561118134336) (lf 66524816023607) (lf 66524816023607)) (lf 16040714443) (lf 68726792429613)) (node (node (lf 1368103) (lf 3473789) (lf 1368103) (lf 1368103)) (node (lf 68723839311901) (lf 136354877866086) (lf 68723839311901) (lf 68723839311901)) (lf 5704851481) (lf 141303419363565)))) (node (node (node (node (lf 1089541) (lf 679987) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 12080685108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084401006900703232156) (lf 999920078253867210)) (node (node (lf 10134659219) (lf 1157564759124345024) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 17046757502) (lf 15906250925) (lf 15906250925)) (lf 9445602264933327044768) (lf 6778806339)) (node (node (lf 102814874558611) (lf 3309867) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388627) (lf 139649252048936) (lf 12282388627) (lf 12282388627)) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 864779649745617040) (lf 3342687) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 136901614297241) (lf 16912449608) (lf 136901614297241) (lf 136901614297241)) (lf 6107619411) (lf 9298240007368016167084))) (node (node (node (lf 1368199) (lf 8389615675) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 15301640197) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705583) (lf 68725987057741)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 1187926) (lf 11879702699) (lf 11879702699)) (lf 14161633475) (lf 59930162520101)) (node (node (lf 2214830101) (lf 3522871) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571348) (lf 102266795671606) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315628109) (lf 136905372803301)) (node (node (lf 15235080355) (lf 3539303) (lf 15235080355) (lf 15235080355)) (node (lf 94905178124558541550600218) (lf 1917014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5704818709) (lf 132507192090799))) (node (node (node (lf 1417373) (lf 139104127525053) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 10201653272) (lf 32438613270563) (lf 32438613270563)) (lf 105015911309471) (lf 1826911)) (node (node (lf 47832447000599) (lf 3358995) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 92369177608216) (lf 62125695672361) (lf 62125695672361)) (lf 125908377247941) (lf 1062977070778040484)) (node (node (lf 8117414157133615939732) (lf 3359043) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552530086) (lf 116560715481146) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449747535) (lf 1071986469458690250)) (node (node (lf 125905424130211) (lf 3408249) (lf 125905424130211) (lf 125905424130211)) (node (lf 855786745484361882) (lf 16107044960) (lf 855786745484361882) (lf 855786745484361882)) (lf 5839167561) (lf 9372026984762097385646))) (node (node (node (lf 139273) (lf 140203773386943) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 14630469639) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779568160) (lf 140202699612367)) (node (node (lf 2214797333) (lf 3277089) (lf 2214797333) (lf 2214797333)) (node (lf 8855301943827497320592) (lf 139648178307096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113263053914246) (lf 131407277777063)) (node (node (lf 14966579355) (lf 3342673) (lf 14966579355) (lf 14966579355)) (node (lf 35737953542185) (lf 125357211287616) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297862) (lf 139104396091627)) (node (node (lf 56628540153895) (lf 3383707) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115557187765) (lf 16644915320) (lf 106115557187765) (lf 106115557187765)) (lf 12691900401952093700120) (lf 141303419347177))))))
set_option maxRecDepth 524288 in
private def p1847690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b145418a3b11162f843958717070627744ef88c1117226dc49686f10dde0ca419581f709ee13d40d28c49003a023c055800906ce22a45a588ab040630ca624c1c710462b145418a3b0b5a12d45d386e3017e02e45ec800903aa31224afc4af079a09cc1358ac7150a28f441d884117c62f2420780651193194431285d98b6616c400e44af958e28f425785d9104620941ee88c912be2f9441d884117c62f24207840d0c4a3156328806492bf232425785d9104a0f741ef8823158e2a1451e846508c623f403e876318a62f8c41e8bc90cfe189a464c4af0bb220941ee83df158e2a1451e88a517ca1194231807d0a4214ac4af45d9895e2b1c5428a3d0bb22f9462a88fd0ece23241ee83db06420c8c632801c91932a1456385d917ca315447e87670ec212bc51e8c53182a2f8c41e8bc90a5601f423188c907bd31562ec8be5095e2b1c5428a3d08ca0f6c1ef882706420c8c00e8c150eca314c5f1883d17921a043134c53881e310260acac7147a14b4291895f979220f45f1840f081a01922ecc4af158e2a1451e883b10822f8c5e485d90a5a22941ee88c986420c8c00e48a590762f8c2078c5c8bb31d94620840f0ca60f744138624895f2b1c5428a3d095e053c2ec81290256313430588fd17ca20ec62e8be31882316a305c7610ece0a942a480648bb312bc0a78ac7147a2f24464883d18a512be0878819102e20545638a85147a2b145418a3b114a023c0958323015e047c050812517920f5c420883d0856317c5f28be308c2118c2298c41169601f45be8c5b0ec2156429085130d62219c4318bdb177218a432c888d11162f7c5f083770e562774460893712be263c1a5834d0c16080410180e30bb201ac46a88ab1152002425788df898a173a452cac7150a28f462688a50252048c62a801d06420f5c62f87610ece31042958be300fa20ec63148a598c22f8451e8a85189a206440a8bc9108220f45f28be3114a007419083d70856317c23084530ec22d2c5be87690efe1e141bb8bdf17b21c8461589dd13be230445c8937135e0d2c60a86c4914b31a40978151029a04d45e4883d17c631845f08a3d150a313408788a507ae317c6328766914b128c40c8817102a2b145418a3b104e0c6c18a886716962cbc3b4877f0f0a0dc45ef8bd90e4230ac4ee89df118222e446f89af0d8a1b0c0e681d5098a17445d384d100aa231c45388a5001202e404e80e1177131a65e4883d17c621045f28c6117c228f45428c4d021e206440b8815158e2b145418a3b02c2046c2328c4107ae316c3b0882706360c8418a85130f4e1eec3e48867169600745978bdf17b618a42a384a309660dc438b8659105a2ee44ee88c111be263c4db860b0de21bbc33785d90402080c03588d5115622a4004809d18cf02cc2e74c61947a2a146268c6906420f4400e8c551792319c420883d02fe2f946308be298ab2b1c5428a3d0252048c627852d18821d9c5f1883b18a931a651e8a85189a2b1c1eb817d18be1d843b3854918ca007463381230a56019403e82a3059a0712633cbc9025e210441e815117ca2f8c445886498cb2b1c542852d0a522f2403e884118c7118c5f24c5f82fa2b1c5428a3d05a201f43e7857717ca316c41d884117c62f240918c4091932f2441e8be310822f9462d8ac7150a28f41f083c7029e0f2c202840d08162df40328b2f0a46151c29088c9024a05fc00e86b90ec21e9c3dd87c917be2f6c62f8be118c3222c4424c5f903220541c18717105a27744ef88c1117226dc49686f1065230560fb81c7038923265e4883d17c621045f28819158e2a1403e812f0fa202bc3b086ab0d6221845ec888d11162f7c60a8be1070630ac4ee89df13c2230445c88bb126e26dc496895706520cac0e981d511922c4262ecac7147a20ec4208be317921034292806498b72b1c5428a3d0eca1d8c35b86b9003a04ac0928bc91082315647e8be4919328f45638bc9107a2f8c5ee8c4110822f94542812f014e3154464876311fb1f443e7807c919302cc29a8ac7150a2b1451d85470a42151403e87d105a60b542e8836708fa12145d38b4b086e04fc05e8055032a23244f688fc98ab02cc29a8819102a2b1c5428ac5150628ec0fb8c550a8e14842a2807d0552084c1088bdb16961bc41a585d10f5610dc5d3806b017e316646a8c5780aa22ac4644c55902a1d943b186b10f4e1bc45ed4c5398822f8a628c8a50011313e35b852d0ec9313635b86b90039312e0048c4980aa22944f588c6988f27fc49b4c458e421b12621c9b70ddd31063c6878b00c930fe18a83ff07b130f621e886e98771dac61cc3f3109d30de1008203186b002403588a913da2352619c8d500d530c645d89f4985f12dc259875e985b1c5c4164c2b8e4220b2613c4dd0b9d1cae613872b150a28f41b4838b071a0e0c5888af1165e2ec441385ad0b5e033c00e8c2983ba0d02613c72b06d20ddc1c6838316962bc459783131762033c2e6885d067d1cae416872b1725309606785ce9847307c5dc8c218bf22e3a60fc5e7183b17ac5c94c1b968617ac5a34c19982e2d041c18b20982f0dc41bb8b24982b30545f68bf70e1e301260acc1517ce1c5c5f54c158e221c845fa4c139776179c5ec4bb1976217cc5d185e7174d17ce2f985e117712ec65d88bc30bba2f82608c02b01420534096806d00c9) (ReplayFast.packedGroup 6 0x347e1d488349a3b28cc51d85e51455346e63d89ac888f01ac2238d1991b2270c4a74d1789e61bba68ac6ab1051344e064812b016133862ae8ce0995b0e846564d11917e27a2687c31507fe0cf246ec99f116f01ac45b88dc9a1b0fac1de4d0b904a1d82684c397106d33be6778a329a0f102c4334d0582560f7a48ac8bf1229340e3d9886c9223278c4884d0199fa214267fc66b10e9324e0138025192533763ca8cdc99fb30c44974cfb8f5233e634e86ee99ef1a743d4870f0de133362268ccc99eb08543824cf3863611841ec4cf18cd221c2677c5ed145533b63e9888099d70b3403e4ce98e7e20c2673c739106133961cb883499c724b44aa4ce18abe21b24a5c94b07f9337e1d18834925b27cc49649af93e626ba66ec79700c9336e623890e99b324dc4ff895293c322ec4f048f393d623ca66bc8710ad221ba46ac06b0232235447ac9ed11e933563b5870f18ed3346668892a99a732744384cd1918227f44384ccf882a0e4424d4ccd86360d82665c4df00c93326189839706c1244e1f28850917b22f44894cc7904224ac4ff89d0998b14ac3134cc38f360192660c73d197f0eb44194cbd8caa218265dc9df197327cc4f848b9917227c44284cb7874620ca65ac891106132ce45c89b8996319944384caf86260e441b04cad85f21282655c52d0c4d32a645f8934994f105c0324ca593be27cc496832c9947226441a4ca1874e20da64fc8fd126132764ee8c9b93fe27f264cc8b10231325e3178850992b13c43774c938d3a1b1a648c8a7122e0982486c9db1219323e1cd8832991b0eec4a1c8c11285322e1838c89804a008c1964c87873620d2642c7351061320e3c2886292d70e8c44e8832923b276c4b548ab80d62354455891904c12236446892c916323e4458891d04c13206189839706c531fe4e1891c98fb0c1c1f5832898f727fc4db4c798aa2019263bc69d0d8931d60ae865b0a8e15543b24c7388220192631c54718c503de18289fd1406230445d892b12a624ec195847f01ee0d323c9c6e10dbe154c3c9806498e31b8436f855309c131ae2bd8c6a98df09cc3b34c6d841e1cf43834c6b85a201f2634c891110112be2578bdc98cb27fc4874c638a922182630c8270796188262ec6af105130564d7888d93e6277a40bcaf1017a2cba390c93d0e2f273c4de45d9838e1b8a257c5d917ca2b1c54284af04e2223403e84650e2e1d6c60a88170e422f8a446c81717c630542ec8be5095e1c5c3aa826b158e28f42908065081e2232626c0a91051305640b8be30e2e12bc1358ac7147a30542a3865700c9305640b8be3095e1c5c3ae875504e62a1451e8867182a0f2400e88a58b5e20a22ecc81717c61c5c257827104e609ac5638a85147a21044528bc90a5a14ac29285d9003a01f4032812b0646194c4d947218e42220a40bc717095e09c4139826b158e2a1451e883b107a2f945e4852d0a5614942ec801d00fa019440b812b06461194616c15d07b126ce1ec81850c41205e38b84af04e209cc5638a85147a20ec41e8be5179214b440b801d119304ac3104717895e09cc5428a3d0e2e2ee4464801d0b5e316a47ec8bd136523265dc85ad18b5223e06f834c8e5707fc1a54717895e09c41358ac7150a28f438b872b17ca20ec4208be3179204a4095812300fa313462080650ebe19442be861e8e571c5c257827104d62b1c5428a3d0e562f8c41e8bc9025204ac091881711fa3134032861f0aaa1d7a395c4af0e2e0f5439588c90e2e12bc1358ac7147a0544032865518821cac446c8630e43222c5d847178e2e12bc39587210c4e2f244208be5107a2f8c62e888d10b22202446c717150a2b1c257872b0e42189c5e4884117ca20f45f18c5d04d6206451e875f10c620943588c4d111e2234445888917b62df45ef8be1085611845a58377185a27744608937069a0364058815b00ca19545d84717950a2b1c257872b0e42189c5e4884117ca20f45f18c5d04e609ac40a8a3d0f4e1d643a788fd0f761f242328bdf17b60f6418d83150646218c5a58b2f003a223c4458b7d17c20dac38b8c2d13ba23044db86ef09d6130c2a880650cae2ec262ecc5d10ce1d3c4444c5d879e2326433875310511c8639584af04e209cc13588c91792210441e8be517c631846318c5d0e4221f44324721895e09ac139827111922f2441e8be30e5621045f28c6118c61d7c3bf8bdf0f0a2f643b48c5d102a0f64441831b062a223c4458b4b165e2df45f0836b0e4230ac4ef88b9135e1b0c26285cb1761318e3a7887910c53186412875310c621f41ec4c5d8ebe2164441895f879e20a2464cac7150a28f4312881717ca20ec5f188c90ca60192395c4af04e209cc5638a85147a0f344af8be50e562f8c41e8bc90bb2189c40bc6810cfe01f2395c95f17ca12bc1e283cd07920f84139826b158e28f420784050816314c0328b7d165e1cac62e8bdf18be2f6c40b888b10521d644414c5f8d6220a262ec88d130b1eec441481797c20e0c1f08819102e2a1451e8717105a27744ef88c1117226144db892d065602cc62f87a70ebe313462e88890162197c06c85db1771317e40a86ef18bb2ee42798b928e5714d45978ac7150a208c3af8bb90f4e23f43dd87c902c22f7c5ed872b10c2195462dcba70bbe2e4a624c6e30dba1d0c0f6472b947a2a145dc8819102a)) (q (ReplayFast.packedGroup 6 0x3ade40e830f03ae1b1275ac31b1c913ace0c8838108fd3ac603184289d5f14ac3b24ead913a397a755cba31d5317945c64ea78a561d7a752c57d0ade204a283c5070fd53a8e29586b10f961d7a750c73d106d3a7e6788ba29d3b14ac2bf4e9b8cd22e8a74cc743106d3a5e1b7888e925f278c4974e9583ce1b7a749c14b09353a463c3875f0a8a1b72747c70d106d3a360bf83d89d171e043c180649d1331044314e8784d60f5a469c8d300d53a1614c827687f719041fd88509d070af415d834a9d03111473fc66d10e139f605d83fb065539ee0a3832a919f01544ce88ce9cf318bc5d24dc38b12370c7074e7782f2127a729ce530fd539d641d884e915322a40044d0b9a160f5a4b2c9db12c9258e4f689629ce710144314e71837a06ec1eb4e6f907a18bc4264e6d81be2baa4f8c9f313e2213a735c29507ad39a63d388889a33080435286f088931eac3d6806b1a321122733c26b07b5399613983d69cc70c541eb4e6182e6052c0cd4e5f8e8a20ca72ec7431065396e3b58e549b831fac4dbcdc1136d39662f68b8c9caf167c5d24e558fda394e4278e5199722722727c3df07ae053c305479f8f0a1d823cec79d00c61e7a6d6c0af1b5939365d587c91759392e36286c90d3e134a724c21506bd26ee4f189bb0de1391e3928d889c8b30f44378e4388662d02720c21b06cd38fe030805f0f41372e2d5864d10ca3534237c61f054a053c631806488db11bc03b846c937b1bdc4dd89bd13c6273c501893d1b9621ba71ecb1117be2f945b282e3086611f26c5c31b10520f5c1ee845f1b1538ee32b865500c938e60308063083d38de1a0833d02b2035271ac45501d20d82719cb6b07ca2e0a638cc71005e1b822a7c54f0b2138c61b98e2f861a10b41a54e2d8e8a35f24e9c9d3104138ae4488ce699d700fc6754e298f8e389e23188829c4b00ac01785ce9c4717c45ba4e218e7e1b9270fc487106938761838305167d327e0e98c9f1a45386e34e8bf291a727ac4694c9f993e0ca270cc4b30a61346e3778d1b0d85385e015815919b923c6015802f0ba1039603580e511b2270c4784e15860e0ca2709c46106cd384644588809c1f20ec6bc4e0d90762132705c2e30fe5382638786c29307278c4c14e0787aa20a2702c7c9110126c64f189b09bef37dc5024e03912620d2700c89d19cd37fe1d988369bfb227466f4dfb8eba189a6fcc3051aa60dac6fc4dc78e7e20da67dc83b0ed633ec6e3884c92df278c4b74df993ea24ec1a6493f92ba24fa6fbc7170ddd37d63ae83de9be707a41274df1815a04b26f7c313105137b618d8828993b32744364d83864a20a2557c08b011210ac5578d83093d2abe0458089155d32ee65d882c9bd710ac1af4de9862a34526f3c7350e09379664e882c939b273c4e64de3862a20a26f0c3191051377e219886e95a31e1456845b5802e006c2da4ddd903a0d2a46bc8d700d525c639986dc918f015446389eb12e214724d1c9a51345376e00c812b196122ee4fa88bb125e319c1954dd9904e14b462783d50c4d375e40a86f49bab2afc55b85e5158d374e3b486de9ba30e6c24f4dcf907e0fac4284dcd8b5620a2489c83f1225372e40c834a98cb208411d8c6513a101be037806d0d1137266cd86f69ac71a746b14dc798f627ba6e2c5890f5221b46e1c7eb13fb27f46e0c9ff138d36fe3ef875e9b7b0c541ec4dbb819e04326dccd2910a136de4268d2910d931be35c8c6e9b6b0c141944db3821e183246fc0b311bd36c621587ed0f4e220a6d7c0c9068536b66ca88289a47074c63b49379a4624da6d5c75907bd36a611487ec9b4f1cd43ef4da58ed21b0a6d1c1ff0de132ce0ff88210de232cc4e94da1887234846cfc34b1b3b280c49dc9e31275366e5018d9993c626ea6cbc6b10ebd365600b80190d75364e18986a9105136461f088509b1f074c1984d8d85c608f26c5c0af025d362617187ec9b0f0e746a44d858f4e22026c1c39b155936061ce83629aff0f844334d7d874e20ca60acc150d8935ee10d870a996314c4313495b886632c245fc8bf12b535e6334886c9aef0c341a64c31986226c26bac39706260cf26b9c5890fd535c62c487f2955f10ac21e849d080a2aba6b7c34b045211f26b6c4cd0d8535ae2d088a69ad3037c6b3c42d069935963b488669ac707fc37a48a993da22a26b0c1910909316662c806a988713cc2c487eb138e27fc6214d5f860a0d326aec18b086e120a6adc0bb065535661f1847e9aaf07dc3784d5587060c1c1f1832898a3231c02a48a7914e31426a9c3f310a1354605e832a9a9f327c3624873886621ca211c4b30a8a139a210c42300be10826a6c5ab0c4132f644d8d4b194e1e5465e4d4b90ca218c32b8cdc9a93085412b4ca78832329a6a3c7c304321c126a2cc630a5d35062a884e69a7734ec6a08b090e4a2e526a0c72f0e462c4a69dcd3b17d534f669e87990f3635026a1c6a90dc11e5e69e87970f2a350662a80651a7f10644324d3d90c2218c20b8c549a772e6c3948b189a7334e45cb8729162934e63898715161131563298c549a6f115c4424d1193ca20b249ac9351a2220b269ac8411a4134ce25885ca9a6310f46784d2f8d621c0a696c369106934ae4268d29993627ba693c7bb18d1230646089fd19e134963348d209a4727fc4d64d21887221c24c4c9e31311) (q (ReplayFast.packedGroup 6 0x393a795c82d18261c9c7914f298b0e160c62c4f2796d62e0c21683bc9e4b0344209833e9e472c44790c5f916113c7e5a18efb16b93c765f2862f17ad3c6e0bc819a9e3308643854f179d161d7a78ac07b0aea3c4e3b38a2504e93c4641f8b6a9e1f15e42ba84c29e1b064434c4f0b95f2382c56f4f0397ba18bc5e74e439c863c0a784c433087a2d02721c8711df6390a783cefb16a13c160bf812c9e072d6c6908b3e9dbb3b745fe4f01801e1aac53e8eda9dff2d2c77ecae30bf62d0a77dc43d10e13be65b28ef796ba17ec5724ef58bf62e826b1cbf1163e2fec6b18b589de715f43ef80770d113bc6016802b06813bbe35c8687862e20a2341c68700f21a0a776c07500e21a22775c7fb0ffe1d7a774c83f10762dca773c5ad0d6e20a2762c18301d93ae67628eb89dcb060c0794ee38d661c0a770c317105206e419e4087867e0d1418b81ee8093021c0244edf9dbe2c0c1ba8ade9dbf0e241b98ae29dbb1dac5f44edb8b561aac26e852d0ba21d7c51286250f0e3042765cebb1d961dac76ccbd90c5e2f2a76bcb4d15122c8276acbb70c5e2ee2762cec5177217bc5784ed38036070429787669d931adc35c801c93e73b1c4f98ec910993b46766865b0b953b3e01784dd193d3b362e7815b0b95229618c88a494fb37543258a7c9d973aec764c84f07d62cbc3178b2c9d8f20f441f8b629d8b179c2fe8aec9d87274c760c5e713c53afe4c7862f13a53af625984d9152529e600b831914f13aee41f8dcf109a1dac5984eb997c22f0c2f48afa9d6f2cbc59585e716713a461f5883f0ed62a2467e884e993f0c9401e803f06c92a7e3128a93153701840964a97808200fc3854a938ebe28943d24a8f96aa27440dd835e951b1b8c508c1b514212a260e98c7c950b1c3c58a4a81969a0e7c5794a7d8c2a193c512806494f3032453ac341067e0a840f74a718b5614b4292861509c6172a4f9c9f316c620f44264a6d860e0dfc534c1d306512996216837308f9298e5a1831d063e26aa52fc6ab0b56137452dc52d098528963af82990ecd28560c883890909284614a81ec941b0c34216837303fe0d2c4ffccd908f927ce5b2862f16c527b61828eb693d71c5464f401d949a00724f1ca3513d5276e51889e293b328a44ed49d7944227624eaca5313ad274e51e89d493a329444e949cf94ae27424e1ca49139d26ae51689c29353287c4d549a7943226a24d2ca45134d267652089a4932b28744ce4991944a26524c7ca39132101f650a807c92a3284c4c7403b805200ea018ca0f006101fe00f8950809300a402440478052011a022c07f0066011203eca1100f9005600a807c8027004c03e4011802201f200eca93003927ae53e801c93c729e400e49db94e200724ecca690039275e54d801c93ab2a1400e49d3952e00724e8ca9f0039273e547801c938729d400e49ab94ca00724d4ca5f0039269e546801c934b2a2400e499d94c600724caca6d00392646540801c931f296c00e407380e60072038c07100390106020801c807f00fc00e403b80760072018c03100392546506801c80eb01d400e403d807a007202ac95100a900264a8800880d7267403548b3933a22ca46cc9c311b123364e188cc916b270c45a48af938622ba493c9c3124d23464ed88d0915b276c456490593b62412477c9db11dd239e4ed88e6918b276c46246a793da1a9a4b9c9ed12e524664f68918920727b448148e593da239248bc9eb122d24264f5890891d727ac475492193c624824c0c9f313a515064f9854092f327cc4c8494593e62512470c9ff11c125764ff898e929325744a4409d934a02724bbc9a5132915ae4e7856a8523273c148482193b22082490c9d5104123864e8882091b7275c41046a7934e1a9a46cc9ab0d4d23464d486a68b5326042d4456b92f215aa2a0c9770a810a464908290813b238404e406b91b601aa466c8d900d5015646880549197232c02a48b5919a0152004c8b5001122ce4598008915f22bc00448ad915a002267dc70f19f503de1b780f688931ea42244d1b8d3a346a61bc037186d36b60568dac9bb716cc6ed479791361e5a739c6ab1d2121ce42188729a63210c6984cbf8e8632fa720c31d1c8138d61cc8e349a471c546914d478d6a351a073c03501cd0b9e04182e6832702040c9419581020652060c023018130f64218c3c85cb020c17241db804a076a0ebc02503ad076601281d8840f00dc1034205806e0812104c037041113e601c84f889f700e427d44d5804e1352269c02709a5135e01384d68b1702142c54c6d8d6a31b2022c02100891636042858c9a8320ec61c4d0f907621ba2c9c8991ce5153e1d18d0e811b02342a74591805e350227fc04109fd140e02085028a0b0104282450180821402272c02f09c9012601d8048860302342c942fd811a1642069c02b01a5035601580d481af00ac06b408b81160bf217dc08b05f5067e0458300811302240cf41a181120682023c03b008d066e044819a98d7010463540ed807a03b2078c03d01e103be01e80ee844700fc111421f807e087a079c03d01e5138601784e085ff022c17f41f5805a07d20cec0890339089601f8224844300fc11044e7805e139a271c02f09c513a601784e883e700b40f941ef805a07ba0f8c02d03e107b601681ec9cc302247304e198a8a3862211c02f0845) (ReplayFast.packedGroup 6 0x56431285d10aea386202bc64d10ca218415283e10772015c55f806f083e3534557810f19e23f841de4dcb8c9a219443082a50b5623c46e58fe502b2019463186251fcf02847824fe58b5619342e64fe38f721c0a7f0c94914113f7e39a873f1fbb2f6c3d48bde8c7b18f431c8c569fb70e1c7e1c3071f85135618f8828895312a426a4fd9906220d47bf8fd7075e2bcc57187351c9a2bd27ebcfd51c9a2d027eacb7f0e6a2e027e9c5a711593f465668a8b18b13f3e4d7892d0d8e237c1964d558dbe35545be4fcd8b4a26027e5c1fd03f230d26aac1c71aa9327664e882c9f933554119847c9f8f1b8436e81ed854607b27e2c2e308f93f0e1f38fc1839e0ca27dfc2e3142935163c28d451c7621827cccfbd0b123e645a94fbd96ea0e6c5a14fbb97fa16245cc4d458f361aac43182a1052e1b8c3b0876509ba15dc6a248c79242182430686a30a6e156c08888c684ff09fc7544f6d97662f8c79dc5dd17893aa64608f6d174535be1b4830707720e7c1d78b4916f63cec78483e314062824497893b117e35bc70a4c5b8d561e1443088630dba154460fc15d0cb1230662d85dd1d5109fe4608c1f04fe3ee65f18f819f022f127dbccf11d663ed645f8a089c9b3bec21e836d03fe393213fc27f1f672f945e385e5174109fe13f8fb1965e3e9e7b98b2a9c9b3674799427f9e6a3d841dc830704fe2c445e48bb90b3e39345be843307c60dfc4388a03141224bc49088bf1c2a1a6c71e81c71ee31e3c7b2c73f0dbd39365638a3d1ec909fe79a8f6104fe2c347268a09117e3dc45bc843307c60dfc23e82e31f4d3ebe7bf8b4684ff17942f48b91060e16dc7b0859f1f2e2dd421983e319e2280c5008a09125e24844a288bf07760ef40d88111022a3ebc41c836908fa0cac155827f1f293ebe39f8b9b16123eb6171837f08f93eae39a8b969f530ebc41c4fa799d22f027b8cabf146a3dc27d2c36d0e553e8e5018a01141224bc4a288bf1f430cac1de8eb308fe04dc04981631f3f046406088e711ed3e7621e834c9f3715ec27f4f9987362e127cbcb99145a2adc7ae4eb78d521cd43814c1f9f1e3adc60f8f91981a2f947c4c5e7178d3e161718d70983f307c795cc231785393655f8a3510e210cc7c24c1f9f123cd47b08e4d183e3cac7c84c1f983e2f82795c5e7141222fc7958945125a0c1c2db8f6f08660dfc1f18eb306560ef41dd8e1508fa044408a81a7039e0b5c7cac0c11922238a7c9c5ad09ba130a726cf611c993e267c48b109f23179c5e94f2b940239364388433183e3dba540c6a90db9230679a86831ec20ee472688c117de2c4c5ec8b3117e20c1c7958bed1f22280c504892f127622fc7c98b7f08660dfc1f18eb31c2a11f4114834b150220d27c9ca4114732b2c51c4f9194822b2c7c84f2b94822c4c5658f2b13ba326c7c8c87108662dfc51ccf5d17d1230634183b91c9a28e44608f8f97c63e366058f878bce2f12460cf351ec2230451a8f87178d23064608eb69f17110421f8c589f13179c58d4f6f95ae2e1a795c3871e5523067b78f351ec223042f38c0c91833e245538a1d16362c5c7ae8f3f160e3cac21988c113b93e266688f890bce2e1a7c4c5e715af294456b8f5d17fd3dbe79a8f611edd28e679a8f61147228d45e38bc51f0f2c3455f8b2b19a23e165bc8f719eba2efa561cbc107363e0c5de4a399ec23dc45eb8a39161e2b0c5968bd519a22dec7ae8bce915f030445788e89f071ce44194f719ee22f8c7c0c5e5173d3dc67b88f75965e3dce2f28b269ee3167c7b083071ede17942f48f73163e3dd44c08a0110e23dc42198f7e9ee72e847b08cd11ee62dd27b8cf611ee221c27bfc83507360e7c5734f6f97ca28f45638f6f16213df6456891b04c13dee1cf88349ee73d447b94f79822a312a7bbc87108662c1c7ae8b169eeb298450e8a1b154e0c1c2db869f0d422c5c7ae8b0708660f8c6788a03140228244978945117e0ef47598111022a229c471883501820da41954f7395ee2a8c50c8f5c9ee310f47848b5114422ab47ae4f6f99a22df47b2cbdd1ebb3d7c32b86551ea7310465388629c9b3d4c7268f649e972f645dd86611795393672688451e962e92726cbb11c9a3d745d44e4d9ed22c2c5d38ba517462ca45d985e90b3e0c1c7088aeb106a39341d788e116ee24ac5364f699ed23db65dc85f1171d3dae1718a0c9ed3177c2ee8b929c9b1a747264f539eca3d4c5d84f67860e26027b2cb6516be17745b04f539ec23d4c5948f63965e17745954f61908621145eb4f539e6a3d4c5da8ba916162e9c5d18cd116ee17a47a88aea9ebf2184432841918813d4e7a98f5d97b217745dd4f5b8d4a13ea072c43f01c93d6647788d69ea73d4c5888f578bba2c327aac31d04413d4e79a8f53178e2ee466885f516f23d445764f538bc617745788be519a22df47a8c3af10693d3e77d8f4d930228027a5cbc90bba2eda7a4c69d13013d1e596866116553d165df87c9177933462198cd114d93d0e47a8c329e8325cc28e4f3f9e7e0e2c1c18b009e7f2c1c1c38b249e7b3cf41bd838716413cf6580837116053cee79d8e4294db0f8c5364f3b908621045b14f399086390a79acf351e6e2f243388bb89e6f19943348bb69e6b2f945e3866117ad3cce186834a9e6309943b14f2f97c218bc5e94f2d960e1c945c24e4f84e6)))) (q (q (ReplayFast.packedGroup 6 0x1e9c18386011e860cac05c8bbb155e2f0417187b108fa25544a283bd19320eea557c73f10192a1e1dc8e4310e210cc20c8833073e17d4573441996fe3f5439f87a9170901be0e98a8700de110420c4a87950e29265248aaf15a22b2a557cd3f1a7a4012543c5dd152101be3008a870cd619a40374a87941222fc50089451406074c6968b7f2002074c5bf81c7060e403c5a08fd71c9a1b7c3548b80845b0b9c1168669201a400c4378c3d085610cc80a8aaf200e2a1c3b49019126223f44e68d23203a002c006800f1442291464787390e1a29346b989aaa03b2a1c80dcd3f18822efa80cc3071c2a0cb41f080bd10ca405c24c829f2023404462a5017875e0e6c5714a8790c6218420b8a86a007280c4978e1507c20f8c43288631baa3fac8018a03125e38541f088630ed20f8c4328dd513623fac18385bf8b7e0cb2806c2e703a640344378c3d202a2abc803cc87200d405643784331c8a404e2fa8f7ea01b0b9c0e9822d0cd219ac336806f146a2afc8064d3f8ca634fa806cd3d17752a464318861082e3754543ca3518a901be037823388662de2037ca03125e3d0c0e9860104662de450488bf07c611fc23e808105c601bc543878f152108ce501892f1e8628044a2893b039e0724183860110c60f8419583bd077602e405e811911ee23e44778c7f01ce0d3411990099efe2d02119ca09117e11f416b8260845b0b9c183886d140628244d8892f117e3f0c11684410a8208cc70a832d07c221944318dd50ed23fac2df85dd20072eec51a8d3c8b7f40342df4233888221b450488bf0a82280c49783071402251449d81d3083208cc801886507c20cac1de80bd02d20d347bf8aad200d32466488c50a007074c6ea86532012400c69e5009948240166208be88467110450488bf0a8228044a28a0312760c1c43183e11baa0ef411990128833074c50488bf0a822dfc20c90018f0a2e0a20cca09117e15045008945140624ec1838863201e0f845a083bd046705a41a6422d8c020b9c4368a031402251450488bf1a5a24bc7a18307191208b421e8233155e106470a832d07c22194431865320121c348068c8f200d10664368a03125e322450289cd03a6404c8038c8f0e1a40144328419200229265208785149140163299004a027280c497886310c20f8420b832b18aa02f4808cf7f144108ce21f860110da280c5008945141222fc696892f1e860c1c5598f09046638541f088651fd6218a119ca6f1562280c4978c89140a27340e98b7f201e1da43c78b851e521fac11987eea01f280c497886307c20cac05e8f7e845b1804173886d140628044a28a09117e34b44978f43060e40441f08e1506560ef405c80bd023223dc7118417083237540e98a03125e3d0c1838c89140a2734116900f202508b60e481d3038e280c4978307191200bc5078a41115a166c490822d0d361b8a809d00118aa2182808c60105ce21b45018a01128a282445f8d2d125e3d0c1838c8910ca218c6ea86531fd608b419680bd20121c34647900d201e00b40178a411442350c7268a44a01f1c3469e8fa915e5403635e87151a761e5c805cce7148940263b48a03136240142dfc5bf0d9108b6501892f1e860c1c644893b03a64014386822d191e3ccc803cb4d144234f2802ca05139a4004801c5f1145940063b48cdd1a7a2a1c5648beb05b31fb43f582d91e513fae3298f8d945231045c14d2d925e3d0c183843307c611f470a832b077a0eec16b82dd039202e464c42e785ce249e3348b0c8c73310428ac6b904d21d82173c639160e10cc4388d2d141222fc5008945140624bc1f1843314c2286c55286011c2a150428a82e68c7328745538f8c8a830f8c0c5847e8a2b0f9c50e8aa7060e07541408b13077634f42198b0685cf280c4978f43141222fc5008945060e10cc1f1806f08fa0ef41dd8e15065601a404981a7023223dc47c8905115a249c45a81d909960b9c31c85150eda161c2a04f8d9ea62c5a7a1c30707d22b7605f832a80df282445f8a01128a280c497830708660f8c1de83bb065611f4049811905563d0a02bc27f0772015c4218add1fd6303a02bc27f00ae01bc7c64fff802a004401f4ffd865604e41de4ffb808608f20f6c6e10dba06cc0f64ff991ea246413083c10126046255dc6ab0f121b8a51cc6a90e661b7a037c3b91472295c56e8b1f176a30342d5864d070e2194430846f07c20a9449a8bf11a7a1e14037841e947328e455d4f778eda161c3f54f6f83261a6251ccf7714720e1c1bf8f6e95af1e1470c4a399eee193443283e110c216ac47883b91ff22b5c49a8a3915a234f251cc5ab0c9a23c451c493583a61c9c49a8e149ff319344328861054a16ac20f8ff782b217327fac1d30d913fce7f88a029eef193443283e110c216ac478830707722a9c58d846f1eee280c7f88f3f1fcf10646538c630aa618947f385d09eef19342d588f1154e11bc32f8f769fe324bc7f7c32b1fdb02cc2e6405784fe015c7c04fa1941222fc5008945140624bc183843307c63e8202bc3b900ae2b747f5cdcb1769015e02b8abb96163a6c55d4fe9856e23527d1c39b093111be432886108de188255dca3115760c1c3008fe9175234f45bb843307c60dfc7d188709f3f024c7cf4fe994622aec6688b77175a3d4e7af86510ca63d4a02bc3070772015c6e5406f829e) (q (ReplayFast.packedGroup 6 0x39f42f485fb01fe2e8c2d585cd0c52373c4f789f91286326c4d18a731ebe1a646708f2a8dd310cc21e860107723dc4374809713de326c7bf8faf0bca3c7a468cf7f1689025e1f5892f1c2a0724544830706563f0c644843f0882373c1fd863f055222d44658c5111d2245c46980c1000a025c4908261078225245048d0311a11ba621e84330cd23eba353c601128e27d45018d3f1b9e24c4495868b117a1ba42f48cef14f621b4219843d0c021a9c68187af15872b0c7eb46e988661ba421e84331ee221b430086a71a061ebc7bf8fd796a6339c5a74fa383920982561cac316f11a9e21f8441119a30cc47c86a69ee329bc7a88a5c8dd3285c7a88a268d4f373c31f83eb109e0fec220830718ae073c141877705120f0408c809b0006001447086a70dd21bac11b4d3f93ea0c1c6448d3e973b2e742f28bc29ebf10fc220830707d619ac795cff918653ae62d585cc9c9b17e455a4e3581ea3ae269fc9471b9e18fc1fd843f08820c1c1f58e151f860aa40e488cf1ee20f02648cc911e5534f62f38a949923179c2f28b9c8f6b38547e181c918951e5e26e85ca85530c1c7e1832b116a024c47c8118845b08b412ec79717c908b6183805707d60ee47748d3d1c9a28ec562822d00ce2ee42cb867b192221c2116c22d16222b1c5628a3b0c020c1c1f58f5f055234fc1b4836d06fe0e145a58b7d15e22ee42cb87b510de280c50089211972251434d8dcf109e0ef41dd86430c8a1da412d825d116a2f7462788f90ec204643b2808f0aee274c18e8e3500251ed63d887b517be3e0c5ed4d3f958a28ec18383eb1ba634fc4374dd3860e0fac3d887b5056e2f7c5ee8bdb07761ac439c8947129224bc4fd8e151512213c0e38dd317b13d7e1168b11158a28ec300830707d62ee42cb8f5f1923280c5008921197225146e7884f0776190c32281b1050632427b8c91f04c13d7e5418a3b158a3d7c1bf8b7d06da2d2c1f5886f19ae233403588d311f2247c7b18dcf109e190c3228c510eee2f647ef8c8e9ec70c1c4fa89ef125e24844a183bd077606c4130804f039e046405c832e9ebf0c1c1f58f5919ae34fe5018a01125e32e44a28f431f86373c1de86431a7e23cc6284f59860e0fac46688d311f23d646e7884f0c8619146288c8d9f860a0c646892a9eb30c1c4fa89ef125e250c69f83bc9c9b0c1c1f5863b1b9e27bc4a18c9b077a0eec437887119e219b411685f5161a27d430083eb1c9a0db41bf8fae9c9b0adc4978e4c9e0f02fc1974e4d9c2a3f0c458cd3f039222c269fc3071e860cac05c81189a7b015c21e8433045a34f469f8b4a91b71c5c46d4d3f990e2df269ec433087a34f48098b029a7b34fc1c28433087a34f269fc63b1b9e27d44978433087a0c1c1f5832b017a34f62ee8fae84ff09841e04057877209fc02b8aa916763d8c6e58b289a5b193443088650b563f9c2374acb966e1ea45994aaf90ca218c3cd8c5480df1a8434f88a880af09fc1dc805717c62b1c0378dcb174d01be5f2884316222b1454183070c020ee40378b7d08660f8c1bf822d133e29b470a8bd9038e2ee42cb8aaf10de280c5048921117e1a6c7b88e3c955f3f7c54886df0f0a2f72548c6ab17b9267e1bf83e30866210c183892b125a250c64d8955077a0eec437887108fe05b415b8569026e234c45b88fb133e06542f1867c80df2b1c51e8f5317b9015e02b806f1e75166e2cd859d11512a1e35586de949306ec13a40e588820392037c05704fe01bc421879680df01bc3cb4a2d8b2e2f1a3cbc5dd178d16fe5c5842d16b1133e18e831f139d10660878620882f0ac415d823680df01bc11642e7869a3a0c7ac80e6845b16dc5d8406f85ce01bc1b6837f070a4024173838506fe0db41168f7f155908b6173838506fe0db411685dd0b7d08b64318861082e4042037c2e7045a01bc20c84cf0cd22a4455f85bf946a406a267ca87149237541738a870ed20c1c2df8efb155e21941f08e1513d624c43cb88fd099e3d7c52687251a7a28b2267cf07191e1c3436484cf17312abe1738a870b7e177451a885f10e210ac69f8c5518820a7c7d18f068f2f1e5c5228a210e72323a2dfc769060e280c4d8892f0b7d2a1e431886107c2105c6ea8e1518aa24ac64d8efb190e288220cc2e7045a01bc6ea84190cbe19a44358aaf150e255c565886507c22de4348847e95972b2c3b483070ca63e341f189eb1c9a402c66e4aaf87721e9c183886310c20f8471c86531c2a107c495892d053a0a5c4a18955077a043c7eb8aaf1a5a2eea7ebc7a71c9a2e143d48b8317023cb635887609c9b11f41718bc09a5b2034408873905fa15b431387630b2a386c47044199baa0b9c0378419150e280c43884331f1a194c696900116fd34b643283e11c2a24c447e82e7150e280c43884330ed20c1c4f58d2d170134f626786c89a5b1da46738f2d0d92133c5ba4a87925e38541f083e31fd6219220cc3b910c60f8470a892b1936390c4388433202501be0e381d300de29244318861082e375462a802f14821b947108735149a1ea4522406f80de074c54386690cda1064565cbbb0f0a2efa20cc1d3038e1e9c1dc886310c2194c20f829d15962dfc20c8aaf0dbe2e143548ad18f522e02565c863053a0f84435866903a61e9c565892d12aa11f45dd82e3155e2f02565c863053a0f840e781c903a6) (ReplayFast.packedGroup 6 0x401407246e996923dec57740e580960dfc1b68387070a015c11686e9087e110418383b91dd22f4c7978a4f152a2b546e789f513de26244ae8c9b10da2f0c2cf85e5124218243068563095a045461988d701ca22a448e8f5b0bb51cc631d8e78809708b402b83b91dd2012c5888b0f203610f42198b03160e3c8c803404b845a0c1c02b83eb07723ba40258bc90e6224d44958ca91286326c4fd83bd10e2180c6e749358e62231c1f583b91dd238547e18a89038e07245ec8ac311b32f245628a3b15060c1c1f583b91dd227cc6e787690a7e18dc4658f35177221c42cf8a03140224844a2869b077a1b7c08a8735115a1a8c5ed48c797920c1c1f583b91dd22f8449a8bd917622b0c6e788d91256250c4634ac393de326c548cf3510e123661f58307065602cc70a81c7077227cc6e787690c522364416870d151f173441186de91b3277c4ee8945118f326c1de860310e11cc61dc8ee9087a10cc5a58b7d190e0e665f088d917c21cc41f58fc317c224d45e4843f08822b1451d8a83077227cc6e7853f0c6e315c4678c33138219d43bc872d0f5e327207fca910dbd012e11683b900ae3ba40258ffd203628dc53f8ac1203a2f4c07f892b1952326c4fd900910e103fe80d8ac114fe28dc7fe830707d60ee470a8fc3039203fc577900b10e2280465c894513e6373c1de83bb0a7e405207fd01b01fe27bc64d8cf1176d03fe80d8ac114fe28dc7fe90091ade20d2025c43d0866012c07f8ca913f6373c317839881ff012c219843f087a110418383eb191238547e1832b03922a3c31786651b9e27d44f789f912ba326c4d18afb201a02d42f485fb01fe29cc34c808519c23ca46198ac3115216944634afb95123f62547c433087a0e665a48c8716f5012e219843d0856012c18383eb108e407c3178dcf13ea27bc497895d19360cac0598c211c6a2e1c5aa866510da1e9c57d83992042208c2ca88270b5e16b43048a8f0a261d9c5ff50218b9a173c2a8865b0092055c0864c218bce308280fcbd3203b179c5db404b860e0fac025901b146e29fc5608ba50c76373c4f7894319360eec437887119ae0adc3368f58a03718bc3328dcf203334a4438404b887a10cc5d8804b174a2d145bb862f0cca373c4fa89ef125e326c544886d1752323c39a873f17561ea45d7404b886610fc220830707d618ec6e789f513de27e4497895d1936268c6448e151e863f0c1958a89039202e405e90190cca166443686091242158c256804b0a3a25d402a8a590011012e02585370d3217740c988fb14f6234a80cc0bd0c76373c4f78943086629fc5608f5f1fb13fc61b68387070a2d646068f7b15fd3fa60b4809902313bd619580b31b9e18a42e6422d845a3eca4ccc9991ef62d642168f511715266677a8afe932f1a7438a86c68d4f05ac15442b5856a0982116c22d0c020ee402b8ee90d4e2c445d385ab132e23541c3837f070a2f844cc8b7c91ab2b1451d8a83060e0fac7f48be1191a27d44f7892f1286326c19583bd10de21c466b81390126374c0b688d4991b0c1c1f58dcf109e14fc6468647027a051c1de832b125e251a7f4cba7158a28ec18383eb11a23fa44f7894319360ef40b688709fd30c1c1f58dcf109e18a429f8c8d1fe2191c4a3813d0779265e2198b7d132e0e1c1c28be113333d44578499788662df421e8b4b088223446438be08c8f191c45a899891a32344398c9f513c21cc2468cba707d624d45628a3b060e373c42786291fe2251c46881470656236665489e90e6320b43988b9291a314fc18383eb0c8e265c4cd899911e601547e18283125632a41e089e9023220b4001800501361c7446c88e08d4f08b4300805707723ba435388d11fd20da47908b1b906a2c6a808c01313293fa650d8aa5060e0fac7fe8fe910e2280c500892f1972251470a832b1b9e0ef41dd8281034e024c31f88cf116a247c47c901102313fa67fe8a61154a0c1c1f5866d0cd6403c4fa89ef125e250c64d832b077a0eec43780931fd123461dc8ee911a20da41c388351739404e197809301813ebe00989d08dd319a47d786e891a323442d58601060e0fac7fe90131fe70c1c1f58dcf0c52403c7f98870a02b233c80a4ffd860e0fac7fe50158552247c808501393ea27bc4978943193638547e1832b077a0eec43788710392024c15b866d193140460338260a01f1a2c6e748d19762403c1b6837f070a2342807c30707d6403c5a290111ffb0fec4fa89ef125e250c7fe5011957228bc300830707d63a6c4388a03140224bc49d8cb9128a0d346e783bd02d218fc154500f8c023a7c7d08c8716ed40361fd8cfd1cf9402e335866d060e0fac80489f513de24bc4a18c9b06560ef41dd886f016a3fa2804c66b0cda0c1c1f58dcf109e18fc6468c57119e30cc4e0900910de280c500892f128a0aa41de5009860e0fac15b87b107761de44a3892f151132361838c8c8d4f10f421986a716062c1c7909007990e2c6a78fc1a705020982353c433087a08b41dc80571dd21a9c1c28f1f200b3dfc801cb47200317945a14feb9862213a7f3c73f191d3c7e02b83b91dd208b478f86a69faf1dac7254f718d561b8a78fc387173934fe7f6832e99df073c19746e98cd22f0a353c433087a32443538ab1190e2aaa353cc91087e1104300830707d61a9c4978e151f860cac0e480b30dd2))) (q (ReplayFast.packedGroup 6 0xe1452a8fc318ad0fa62db83990096226444b83e914a6280c5008a09125e22fc548895b15af10cc559c3e31f592a464a28843060e2e1421983e306fe11fc23e832b1c2a0ef41dd8fc3031e0b5c0498f2294a7210c52984331521294e025839912b72264468cb79114317945ba463990862f444ad8b848a3310cc43843e980960e6444c83e9141222fc7908a9e87d30e1444b889907d2210c183887110de335c332866d14fe2b045bd8bd107c63c845e987b112ae233449788f914aa0cac05a811887d32264036c433153d01667c083e90b5618041cc85b710860c1c0258899112e193402c886f1406281473d89b1125e24ec4e68b8514a601b457385cd0b9602cc28c8b4106da0d2c196832b04520f846b287ec8a3313141cf883716362d5419783e110ce1da436a8ff516fd01b618383b9070a03d432685ab0b9a172c03680b31cf20cb4195862503a60f842ba8b7f15ae219a02cc64d00960e6444b88990b5618042db8843060e0ee43d388d10a3201645018e7b125e2acc5738b4106da173405980cd06563e346bf40598b56193447888710cbe187c6a685cd0b9615142598e79019a0314608812d00b201e403886391c31146630085b710860ee428c8e7b11412f8678286248a3319342d5887119e2197c30f8d4d0b9a172c73c80cd018a12cc1cf812d13c605f40bd851891a3012c1cc889911a22a7e2fd8b7491a3193430085b7108639ec5e98871021e197c6a648a191422e121f4c399009623445018a05125e273454f8f81086611042d583070772226444b864d144e3c245588a6f170a294c2e680b311420f9c5aa832f07c20fa4433876905b12d5611887f10b122dd21f3c30707ce33ba54fc04b0732234450289cd140624bc7c08433088216ac1838899112e19347848b85153e2b9c1cf85cd0b9620dc0598b1b86560cb41f081d310ce1b545bf4a9f8b5619345298a6f15623f0c1838c890772295445082d90ed2219c1f08fee94a71cbc5ba48a1945219342d587a711412346219843d10860ee4468866916f222645e248d18b5621b43d388d10c963754327864d14a62e245ab8065113a301c3d48c0117f21ac44148a25063e0c7429689d491a321b43d385ab11e223445c48e43112e2e14450c7a917062e043588b5510520c7c18e88a113b123463d385ab113a22646038b570f5230045fc86b110520c7c18e89d5118f3b6c2968a9f0c5b18b430f45f38efa1b721ccc39909f732445f0439989f630845888387073223442f9439990860e6446348d18b6e0e1c42186010b56235422088d0913733c458644fb809613ec501892f13c22c6c5f18b1117c20e1c416870d0e4e1c743968bd917b62f7c354878f11363552508c6e314221d927adca110dbd2e762d984d496372c6c5ce4f2383923e522fcc6310bf1146e62b8c511866229c3d7851b0ad53c862198b8787c63aca58dcf871e4213ec50189e1141222fc497804b070e20b42f3872d070e2c6c5c383e31f9139ee421837f1f4113ee27d8c2317c1393618e8e358d7220a26b7ce790b9934f618e8c5c8bf3044430644fb8bf22e72002c0c1000a024427d85da99170c1c4968979065e030400281150a3a18425e1c9790c212d5635885ab0c9a20a430f831f063a14b454b45f99f0e17e479048a19e2a14b4344862d82fe18922fccbb1009618b45aa87e3114217e43414ab79e523dba2fcc3870e5a20b44ef892d060e16ac32688f10bce17e42e585cd01660cac19683e103a6219c5dd8553156d2d560258b551c69064e0c98abf919a23fa4f3c21d0e1518b64218b5510e22ec40258bc30bfa35bc1c38d3d0e5a20b44ef89e7125a25e44d18fdb1c9a322c421886d0f521ebc3d38871086610fc2208999119a23fc2f38abf177e2ef45db8a350d6218b409a86310222310430785130ebd18b67948c57032618b434c4ca7842e0d7a55bcab71732329c5614e79829a02840694bc3870e0c1c1dc8bc31c6934f669e8a7a9c6b210c4388d6f8bce2e1a5e1c72d105a277c496806c96ab19a45aa8bc29ab705342e84bd3860e0f8c75983bd128a25525aac66917622f14334804b161a197c421838716aa20b43968b871e6a0c1c1dc85ab0c9a01b44788d4d0c3e172c2e6892b021e15140a68943077a30441f0805910ce33745e04b8788662c6a5aac65f060e0ee44ef892d1e6a01b62d5864d11e2172c2e68d4d0c3e02cc0a680a1025a12cc2a2832b00f201b41f085311882219a58dcbc111362de2554c30715512bee7d183c08be72f842f98ba695871e144334aa987d239ea54ac53f18ad295618383e91ab5293e12d87608097012c7d843ed87da213c14183ba9333110421f8c32926b17a459546e9861a3e722a1c43301f5146618e8360845b150c17e40fb87ca03960c8847e80af2aa40088015002626a2025c057045a012c58f8ff1163e0fac78e8dcf13de250c1dc8ee9060e1ba45eb83bd0222045412e89fb117e25744fa893b125e2f9470a8fc306562a240e48bf11f12303479a851901ca2d6407d834c8a332b6c54e8a550182238c4748bc7114e22d42cf85190c111ba65f28f8913323032072cc87171628541718ce91811012e025836901ca3c8c58d40e5809608b402b836d070e0e14072893507723ba480d86e917a503960258385070e0db4072893596962f847bd8af081cb012c1c2837f06da) (q (ReplayFast.packedGroup 6 0x2a24195886d017a2d145d78ba907361ea45d582338e6a20da026c843060e0e14806843f07d6373c427863f0c7618bc5178ab914ee2ebc3b98f8b119e1ebc48f886d14062804497894518fa1a9c57d400180b20fac423839910860c1c02585b70002227c02686650cda19a4119898b0d1626347fe8ff313ea27bc497894306563e7c1de498d86fe2de2345c843070a1a2c7f9498b8b563cd2345c843060e0e14806866507d627d44fd892f117e296407d8ab114de402a026c5b707d6210c183804d0d16406c4388a03140239ec4978cb916f6373c2d586291fe617341b480b3065e074c41b873f16fd1a2e1f58843060e110421f84331e12289c5588a6f15ce0e7c41b870d0e7e1ce45bf8b8116ea074c34e806d11a62f4c4fa89b1125e2484363832f098a02cc2ca85ce80db1ecc2788df71a0501362db8843070a01b480d8871140239ec65c8b7b0b563fca000c39900b2012c0008f35113a26344c5804d0cd219ac336866507d6210c1838abd14f61a2c6e789f513de24bc4a18c9b077a0eec43787b100d6233448f88f9151a0464027813904c207241974a8d8006024c1f38260931719a42d583b9085610f44359017178229ec4c58dcf13ee273454787690ed616ac5a38bbf17761aac414831f063a278c7678a8d189d2a3e3348e8f0fd616245c74a7f85be1dcc3f64a5980460094197498b8cd228cc34686410c7e2af4435866b13323e2c4c58d54931b19b4332889d07d6210c1838385201a01344c6900f13ea27bc4978943065631f47e183bd077602d40e4811911f231fc64d886f0f6209824c6c38510860c1c80683eb0d16373c4fa89ef125e250c1958c7d1f8607244c685fb14e52636334866510862af47af498b85be1dcc49889cd0fdd25960e48f5e809b19a45e0400180b200040268a011972262c6e745118bca2e42026c0590002013401c803514fe18bc53d8dcf0b3e27d44c485da809b1444421886d0f5e21c421f844107320164000804b009a11dc2db83eb10560c1c4b289f513de27e4497894312ba268c4c58a0b149617fe4668999131a24644b985ff1dea064a2ffc6990b12161c2ff859f12421824256851c94970214040869894172e442f28bb6931718bc5c8896f8bca3b524b2c8430772373c1fd89f30c7e18bc3b98a3715823e2a288c04b07322274608404d913a0e1455b804d0a22280465c8dcf0bd23b52288c3851d22210c43687a91635135e3178dce809b11dc1f58843060e0ee4417804d140628044978cb9065631f46e789f31d9602cc0e386290ed22a3a026c8431df617ec7de40018732012c44e85b700b20fac42185ab16aa262c5018a01140a26c4497896f131232e44a289cd1b9e0fec42786290c7e292c3b9876b1922013401c8a0b14b2000401988cb12ca29cc26b85890e5e1442026c84307d6213c3b987691b9e18fc31483fb0b560c1c0268ff307761734059832f046a08c456687a919dd2b362d586290b9a02cc19781c9004a2b34677c6950fe12b3612d87a70f62098448f88cf159e3cb4566404d90860fac42787730b56373c31483fb060e110421f804d1466173471180b306560cbc11a82310fe21ebc3d48cee809b10fc22085ab07d60c1c2e680b306560cbc01282311c4608d43f887af0f520132711c0851e5132464218369202e10f47f94a4b860e292c56985cd01660f9c19788cf03a61de64e087789317262c53985e514f5262e4218efb202e21c421f844110da16ac44e8477105630443d787a9192233bc4fa89ef13f224bc4a189a3157a10fc22085b707d6210c4cc88d31232262c76d86411c463bd60278307027e04dc57d832e9db7234c4c585b703263554711c6990b1217fa6aac6290c7e173451980b307ce315a677c83707d6373c1fd884f0c7e1dcc3b58a331fa21cd45dd4c9190863bec80b889d182221c443687af0f5232444c4892f136201362db88370e1a35544cc8cef12c6013402885e51f562e540e98fd69aab179455a4cef906e1c3421f84410b6e0fac1838999116e23944b685e51f562e540e9876b065e1b1440d80049923210c43687a90f5e21c421f844107d627d46e783fb109e18fc3b9876b106e324451f8735148532467e88735184317945ca4c11978217945cd4bd387d6373c1fd884f0c7e1ddc6284b558b5601641f58307070a2d545018a01125e32e477a4b5587320164025889d0bd2210c77d8b47108621b455b87a9070a3a441cd8b1b8bf620dc7d58b94956f17ec5cd4a919eae2c2a02cc05914a72c2431cc5e5161901661cc804b00b218e479d8bb2916316243d487ea8c73210c1838899112e22c431c8a5508660f8c1bf82e308fa255c4aa8953125e251464d832b1c2a3f0c1de887110de335c09c81c902da19943d88a7f15823caa31cc843060e2ebc5e88b850c7219942cc862b08660f8c5008cd1130225144bc8beb0d360eec304825b17fa144c3c28764916318045298a03140228244a288bf11622b5c52a463d9866233431e88ff156d22c64978843060e2ebc5c2843307c60dfc2a0847d1c2a0ef41dd8fc305ae22c2529c60110860c1c5298a910cda19a45bc843307c60dfc171886f08fa1ec44ab8955125e25147e1832b1c2a0ef41dd80930272072464c4a91908621c42198a559c462dda529c843170a10cc6788bc087d30c7c18e89d880b301641f48f8092b7) (ReplayFast.packedGroup 6 0x247c4ba86ab124206c413088a700d21a8c5ed87350dbe071c63e83851915013602680b6845719e45dc40b7800223045dc404d80960e640008005113e10f45a5839b087e2f7c5f183eb16222b145418843060e0134435898b0462373c4fa89f713de26c44978d99139a250c74788371e6a2ee453f86010cf2266405b822b17b2074c3b58ff511be0cba115c91914762a0c183873517262f6c27986ef0dee1a8c352822b115209841978093078102de53f844107d62b1451d8a83060e3a441958c7d17b2072439a8b9317b6097c27986ef0dee02dc3518fca84bf10fc22088430d4d08c64c5886b087a2d2c21583eb10860c1c1dc862904be2bc474785cd1e6a02cc11a884f1caa27d4497832b04620cba11ac76b17ba08d45ec425f972601662f68bb8809b0e642db804b0002001444f843d16960e6c21f842b17be2f8c1f58b11158a28ec5418843060e0ee40268a03140228144978cb9128a373c42786290ee21dcc3b58bdd17b22e4c397805915e220dc7ef873517b608d45e4863717723e2c62884ef0b0201b448b856b0d4a181c13f42358d5616ac2e685cb1052031418e8ece80b310fc22083eb060e0e144ad8e7d18fa0cac4cc86471196072405a8581115a13b428d404d87d62c445628a8310860c1c43687af133225cc5c9872f106e3f7c5ec81d30ed6213c4fa89ef136224bc4ae8ff50d8a0cbc26284c7099a206c05985d30b9e147431485ab0c122f22002cb11158a2a0c42183070772226444b8b7d08660f8c1bf8e3d12ae25544a9892f128a326c7e18e15077a0eec4388cd710de07240b682b7115500060008a910002016442383991086012c1dc80052036013458c889d0842226c44e8b07161e16ac2db8a1d154e0fac4218307140628047d0892f197225141b483811b9e213c1de83bb15be18a43b4810f04b617342e5883701660334403832f038e0a9c032822f8a8a1892026c8432036226c58785ab14362a941f58307140628044978cb9128a373c1fd884f077a0eec1f686290c7e1da43b5810f04b6232c45a8b171626241447c86ab0ec235343128577009a0464001809303b20cba026c1610d1100161cc800114c22a9402c83eb1056210c0258441087a10fc2198b03160e0e6c44e8b19009a249c41b80050e1a373c4fa89f713de24bc4e68c9b10da1ebc3d488d3162a248c4a08735071e2c245898c7d0b121dac0ea82e50fe5013600085fb1611001658c843d160610cc21f84410856298450d8aa5108e210c1dc86290c7e19043178b0f0b5600145008a051972273442787730ed63e2c71188cf162e2c4c3d789290d560b9441487f1063e0c74767870d1f8d00162d58b19143a21b43d387a9162e2c543588829063e0c744638c9e800301641f5839910860c1c0258001000a406c026889d045e18ec6e789ef1286326c1de887119e2335c437816d04bd08be421901b16ee0dfc7d08e9e809b210c80d83eb009a08bc336866b0cd208d431d8dcf13de326c437825f94f62af411cc30713de250c1dd82b7077a27d44978a5900d62334619891f11f23d8c2ce859b023207247834235809a3a6c117c3eb10860c1c4388a031402281c4978cb9128a268c52c8dcf07f6213c1de83bb07da263431f863b0e621da412d88cb175e239c3b58bad17521aac62787650a4a02fc0e39012817f1384371404d9086406c1f58307017e21c4026863b012e073e67e8dce809b0e140268843060e403480d8a2f14ee402a05fc385009a0c1c80683eb140628044978cb9128a296463e8fc31b9e0ef41dd81c90c7e4052002c433000a295204bc3851aa1001644e80050cd2025c5d18abd14f619a45e0830707d6373c4fa892f13de250c4fb89cd10d6073c11780bf0ee60b7c34787ee817f0c1c6e789ef1286210c1f58441017e19ac4cc88f50cca02e408c83c113ea3d7c0d885b9124108be197823504621a3c2f887f11735073e18383eb0cca210c63e832b1f863d0c4b240978c762e8a029ccfd065501362fa8ab8800b10f41f5804d202e025c4fc89a3131a00143178a27108627bc64d886d060e27d44978a5913f2268c4ae8943086610fc220882b039e16642f885f91242182431e868b095a014c7a08998839f210c436892f086610fc2208307175e1ebc2ff4005944e025c4fc89a3131a210c4f78c9b10da250c4fa8989125e2444219843f087a11041f58307045e013c02981cf07ce12a400280b90bba17c42e18999116e235c0c988f512fe23144868699023201142c683c10f520b7c3f4825f041208e22e1c7af17810016219843f08822ebc3d787a9133222dc0c988e512da1a6406085891746168c00244a9887e110431d8baf0f5e1ea44cc88b711ca25b40608ba30b461794002422f812e27e44d1898d108627bc64d886d060e0fac4fa892f14b208bc7558a4b00a202fc19781c903a617c4254868b133112a64c189630b36248425485c29497210c436830707d624bc52c8433087e11042f8863d8d1618f45cd422f8c8208ba513ca770be229ca4c6cab90c76292a353cff913311a2e3d78b9a845f18fc31d8f8b0f5e2eba04bc43f08820fac4218dcf07f6213c31f863b0c5e28bc55c8a77175e1dcc3b58e231f162ea43d7886d140628146cc8097139a3a3c41b87f10e6a2e341178bab09e21bda026c43d07d6210c1838385009a27d44f7892f1936))))) (q (q (q (ReplayFast.packedGroup 6 0x199442088710c1a10ac08783d8833328f40cc85e913c5066650c802b0052002c1d7810d0212066407948f1801e0034005863b11e216ac4ed4c918682121c1a14c8d927e0d3a522cd431489322e1d7810298ff36441a14c7987fe0f5a2a0c4310a8131ce3d78cfe81fb03f423f41418906050423e4c4b84e21d82478c00f001a002c314863b11e2276a61ac9a7182b037c4f140fd83120364015802901fa041450c4bd388720d2a5aac8431bbd2c6e2e0832c95f720ec6a94acd8e4e074c60a882c958f06140bf83da944f267c513819c8f871c0c38387c3043d2afe34f86a1114d2ade1d88834954f20ec3d48e54952307fc6eb4a6585c62992547c1d30e4a0b8c46e895708f92a360868109151305d40ce4a2f946a28f45178a6e94ef114c449888494df177451844d18ed60072265c4d10996312a530c8e113dd2966413819d02e6267c3104a4b8aea1892517c8271c49289e0bb8884933f05e40ce49998f121e1c032498d83fe1a8c1a780e11159260e1d4897f819e0cfa4bac4f509ee30d220dc41b083a01924b9c86310c2106c20e8c7892e324fc410496d9b9619344328861081a103c2a9806492c7258c5e34969824618924b2c5e315fd258e57f85ed1741256e2cf892092830f6414b83de92530c14387869d1a4627ac0ff89ad07e631ec62386f1069e11261a5816f0891249e1f28f6a924b36f41ee82c91d09248e0f486de922f0fcc1bf81d311b919e634d88230cf21b0a46fc9af139103fe2c580ff12f922ae1a688ab086e234a46ec9b1125e1b1446ac81d06511dde23083d68b7b20fc29cc4af16c9143656380130022274a285c6a106122482283c46901d90abe3588fe285530fe43bb884e851720ec3b5869d0e1e1ea4154886d055e1bbc68d8cfb13723664013853d135e32e44e58c77109e14743f5814905160154670868d12fe14342c542af8f5220ec154886d0e1e1a743b585070aca0abc4e589c9136232e4361884d094a142c4b485d509f1142e29e89630b7a134a172c39706bd0abe41d87a9055221b42b28507007221bc15781710e1e1a743b5851d0fd6234c45b897b12da0b9436188fd13ee213429d868d0b150b962b284a50a7213e4334858a85531ea4387869d10761dac5018a01140a26c46cc8cb9139a31dc3618c9319ee0aa4426884f0a3a1fb414581a50a7a0ab40a48c57119e249448382e51a82075a283c7a90e1e1a7441d876b0a1621b45018a051362273428386c28a1713cc55e87a90e1e1dac46a850b0fd5235601c87a90e1e1a7441d876b139627244e389b11972326c63b86c319262134427886f051613340a482af18ae2352157c7a90e1e1dac15c82af19ee26dc3f648d98d661ad44e148d58aca231e0b88c3291570d3415c834e913708541ce8254911b02d4185832a81770fcc1c0892f13620cc419480bb016a207418486c50d8e1dd43bb84c7189520ae44e8fe68fd317342e7815d19951de67928c728d4f2094789468f8e4e20b2345c013002a00f233ac6751a0519f63dc87048cf700ac01785d28cf313142e5464789be25c2322c2f71021190e446832a835706ac0ec46418ed61faa31ec8cf0ef1181e4798fe88bff27bc4ae86088b87373c2dcc94913f51676152841e8b3712c4271456b91ba19f22a1c86d0f522fca28ec08501061fc228dc799198513be5e285eb173d13b65368bca895b17bc5e244a98e7220da21fc3890a850f9e3b8884c87330c74653438f8ee6213a154ccf70ed636a463b406980d23ec213fc5e51655097e3148d7e84730e240c88482846b07fc79941f98d4a07e43784231896608ae2a284e281ff258c62b81d11c95039673c85d0812f10cc072406980023eca026c64d0b95012e08783c0800b02440734001860e012c421839900022a0c51d8ac5162200145f183eb009a22745be843306fe01a45d3822b10e2335c4378dd3012e03fc4fa89ef13f624bc4a188bf1e860ef423f816d157e065207fc843158a0dfc1f58a831b9e213c3198769133e29b463e8bd9038e1cfc07f422b86fe0fac1838a03140228244978cb9128a22fc7a18dcf077a11fc319864302c60aa2034c37f0866210c2db80691316097a034c5b706fe10cc5628a3b108621c46688a0314022f644978cb918fa3f0c64681c70392180446c404d8002012c1cc800517c60fac5888ac51506210c183889f17be01340348ba7045621c466b886f046a27bc4a183bd02da08c411c423597ba1ea45ed86b10f4e0fac421884f0ed21dac5ec87611fbe3d6a04bc3eb060e0e1404b892b1952250c4fd83bd1b9e05b43198f5884572e9c1f58ac514760c1c5018a01125e32e44a28dcf109e0ef41dd83ed0c66190c32287690ed6096c5e488b5119e2f745ec88f9123e1aac62787650a4a02fc0e3832f017216ec08c892100ce06c60d8826080d30fac5628a3b1506210c18380690cbe262c13f8369070a0db45788b4b045620dc7478f35177219ec11a89f513de26c4497894319360ef41dd886f0f623f7c6198bd91232074c3b58a8d00de1b1211ac3eb0772373c4278629046a173422a80c5019a04b46a6427f80d2262c2db884304bf2354118c6011e6902de497832a80d316dc1f58ac514762a0c421830710e2280c500892f197225146e7884f07da0ef41dd87690ee21dac09e86471196233c02a8bdd17b2314408a860511ce) (ReplayFast.packedGroup 6 0x3cae18b86af06820cf436f86e102b2154c4e2c2a500c922de45b89c49e530c8419189d69e471cf46504a0792ee281a790c6af0dc53c5e2d985b113ad3c4e2aa815d00c916962d28fd29e0f0c544bf4ef590ca21842078cdc9adb310420e88648eeb1dd46b64cd788b62212556c89319810ac65568013002200544eb416590de335c0b282b118651cee39d87a49de3009c01286c89ddb1afc46a4edb819203440974a4b8b56292c6a64aa39546004c00a8011134d3b56182836b06953b3e413835f06c606040764ecb82b2034a761cbc116c22acc5bc4ec1846a0d2c1a681ff01be2bd275fcb0116662c8459b8b251ed62c8a11acbbd046a2d824b9c2e118b1002e005897292db002c4b6477980161de220dc00b08351a2e005868a8a37002c28d499980162662744c00b1d113aae0058f5c8fd3002c3f4446f801611ba557c00b155d3a7e0058f529d37002c7ff4d2d801634b26a2c00b1a89393e0058e4e80e7002c0394e8f80163c5a53ec00b14f901c60058070807b002c01e4075801601d201fc00b007d01060058040952f002c54b4e3b801638ea745c00b1d1538de0058e369a97002c6a54cdd8016337265ec00b197931560058c548f27002c3c94c4980163122032c00b00c9182e005860a9883002c6204c538016314a73ec15d02a20f6a494c36d125139ee2a984e29cbf2104338886c9c7b274c4f18df78bca26aa6f9c5450a5d36460058eec9987053c0964c7f84f60a9a625c29504e930d620a815710c930560a9849c94a3055c0cd4a4582a204ba51ec3a11be5231e2ae88c6946b1ac43854a19867e0d0c1d381ee93b717d44ed41cf9356278c2f689a680530fcc42b401f83fa105c378400f839a0c24196400d873a397a005ca45001e003400589db001e00340058ec3146a00a400f8a5080bb073c63e4029801e00340058ec300ba294200fc01f147a17a450c839f005129be35887cd1895295e3e48882949b213c40a86c4948305ec0764a3187de07541984a2f87c60c1c4f54a298516007202dc221059e37da015c2d508f900a602d802b00522a32510c81910d9287e420867110e1017600f8c871132017250ec8931065226e39e889a93a3187c4c7c57d0ebd059e3e7867f111105960b2816710e123c644487fb11091c7616682208cf726dc3f845ef85c60fcc72a42b988fa213c0d6ccb912a9066641f884e80fb17ac4f1402d857200b2017c1ad034a0ca2016c2ad08f9007e005800d001e007c50f8a21005e0c344c8802d13aa23c403e402d945e00ac01680fd88160d0a03ec00f001a002c423867b147a002c007800d0e3a007c50f8a2f005600b403e89f513c217bc528898f068101f60178819003e287c517802b005a31fa017c01f143e06645148a21145e00bc015800f001a002c01680fd085610b421c899114ae0d0c1f0840b13aa23c44e8885700fa1da45208f711385274600f8a1f0016003c0068a21033228a407e842d132228bc015802d0686102c02e8a31147a0d0438e89f513c217bc528898f875217d44d3407d87c228bc007800d0016214442b8ccb107a1da452689c3131e1eec44486810cfe01f46eb82710c3a1d8a07ec0fd0e3b007c50f8a2f06d23bc207ec01f143e06645148a2f0056003c006800b005a03f449d893f12ae27a42f78a5106820d0c1d483e1134e11fc0c88a3c8bdf28bc015802d003e287c1a0800f001a002c416871d143a0e942f789a681fb2884007800d00160d3407e895713c229bc4e8801f143e28bc015800f001a002c0168341182a28641d28995105a1c76393871d14813056510800f001a002c60a4a6f94420d3400f8a1f145e00ac007800d001600b41a083a91869289e319883d10a1179e44b8ce681fb28841a6801f143e06645148a2f005600b41a183e101f9007e0cc8a291442179c52b8439003e29bc50488bf144d29be5108a35033228a42f38a57147a003c006800b1a4a20ec4208a6f13a9007e51a8a3d0bce295c0cc8a29144210e4182836b001e0034005893b003e280c4ea8d25108229be4c78cc314dd33fe17185890fe1289e5108cff14320c140cc8a2906d6016c0158029069a036451381049aab0fbc7e04a27831206740bb81731aa9179e005800f001a29144ed8a35147a289c2f389d0944f33fc50c819900b600ac014800b00ba222c5138d909aab06645148a2106d628bc007800d001611fc6ac83e11aa9389639d8704942709c41ef4a0f92aa32e46a9401f90760fcc5098a0f003e24e449d8cb9125a255c5018d4115f60ca46d4847f10e221bc66b828d0a7e050c158816718b137de16387609bbf0b442394dd784e2118c1ef4dd387e610e4182836b14062824497893b117e0ca41a58229845236a61f9847c9b2304140798ee503022212071c30506d610dc071834c95bb0fc456e4d5986d610b46ac4d5587b226426a8c17501e5350e1d88ea099ff002c007800d13c617a451e4cfb8e8a0eca677c83510621d0c1d94ccb8ed6215a0ccc00f001a002c665819914a119ee4ed805d80b600bc015805d0b9e19ec2d5865a948b28d42ee8a3c92c3014c42748c3843e1c2a38ec02f005a1c3438e8a44817b25844618045017a134a1c7c3f9071d334622280dd069917be2f789e291e3003c006800b147a23c475f4ccb947a003c006800b1d81330e017802b0c9a329e2d585d0993f)) (q (ReplayFast.packedGroup 6 0x25b66ea896c8ef337543bc441b9baa106a28dcdd50a3526666ea89989d1337547444eab9baa3aaa3f4cdd50fd111be6ea846e955f37545574dcb9baa372a696cdd51a5935166ea8d449c9f37547274e8f9baa3a3a009cdd5002500466ea8010802b375400a4e3b9baa38ea745cdd51d15385e6ea8e169a9737546a54cdd9baa337265ecdd5197931566ea8c548f2737543c940479baa011a635cdd518d501966ea80648c1737543054c419baa3102629cdd518a529161ee83d702fa2912867cdd51d36004400a801300821c22866cdd50c9e192c03250cb819e05540ab897f104e1732864cdd50836218c15183429f5f375400a8faea18f220c8248366a18b208c2a985550ba1430e6ea81e912461b842a989c4a18317845e350bf981210e45c250bd969607fc5ed4f2d9baa3cb285dc2a505460d1285cc1ad1f5942de35986b51329413e6ea8c410ec140466ea801520213a3631d8b10929737541b18707209e1c1223dce510fd50a1e0a8907082df118c1eb82cb111105160c28e8c803f0db40ff87150d3a074c36389ad136a31ec623891519523fbc37a834b069e007c11b8329065a159c0b7828708f60514469894a9dc720943838ee3059e087a85ac64b0c4942ce21c8874a16342c4607883d17ad42c641d884117a942be603883b181142b63b2875f059609d2855cdd50026004400a8990a14f1d7c8538762a15337543dd8e8f0ec6220c853c6b9214b0b2413a4d6d9baa35b44304e9f9baa226474f50a38bca2cba850c1ff0e3e1bd2756c3ad1d59427e2b984b90a5d42763ea8888a0e305ec838509b838e0a9a399c7330e09426609183dca12f2424480509588d2119c02b509383fe08040eb509187ea0b8423e48b383ae22cc483508f8f8a22022b6c56d0459423621e830d06a536de41d8db69c1b20ec7068d291a41422e1458b36835f06bc13050899a521462843c39b06bd421627987131a35420e591830d164142062a385309acf0dac6b3507f94c2213283ecb6703a62c1276bced7160541ee1b5837f160541e65928b2307ca3afa83bc18108d541d6313861f02a204b2839cb6d0ed62d9a838c0a7025941be5928b2115c22c8c836c375085a03ea835c7130e1e2e6a345cdd500221a2a834c69d20d1382634e8e08a0d31bbc38a870f16311cc63988ba70c662f22833c21106bd41960ac8428a0c70e741ef81bb044141860c19048a0bf119c82c505d88b611945c483e316e1416e3e78880a0b31f44441505785a21f6a82acdd50026005400889d4a0a71da43af8edca0a30b0c12b504f830231aa826c7cf177d412e5dd8b7917822c341f9876b06fe27aa824c2cf1d35411e2fa8aec9d37375474d4001864e00027d1c3751f451f666ea814d00c91f5e3eb807b0fb103fe04280fe951f0dfc547504590d201a24bac03912e9408e193806887db20fc1f6501b907e406a000c86900012b361c38acc832702040c94ebd896e3af2769c8251da53f465218fd09e730ee479c4e459086391228cc8430a3128be1bf8a2e9aab0dfc6aa46478f22191a2fcc8450bf13c562be8f149f2720fc81148c7810a231a33ac8410ce93c6635a8f189df7210c77d4f418d723d0251ac7c914691dde18d877683630a0c0d84f5d8d5a3e4a524c2c714911b463688f5c989706d462548d98d622362821cdd50026004400a89a4a08337540098011002a2762520c0a7148140fe6ea8011002a004c54b4ceb9baa33aa74dc0131d3540f62028864a0770e4422b835ea07310f47994e37802e078c71b503787e636d61b58db4a06b10e40ff8ed4a0670c84414503191322182817c89319bd40b60218389047d12fe25f852e8a030c4c71b8501002e3d0a815c73f196940a641f83eb12c1409e1f28a649a0719ac6815025819e0e941a0502387d6213a810c4391da9407e0de821ea02f32344df4fa9913a3ea280ac8931ea1404e0da81ee9a2309cc3b04a4d87e6074c48b89f5149a23f4688500f841a0d7a6bbc42d1aed24a63b58928a01b114c441500b874e20d2804c305069d401e4458830916f1a840d286c48f6f22dc3db50058ba617342d684e29fff0d3c66d823a9d2f0c1474b4ffd9ea2337c0694ff98032034a7f9cdb910dd3fc648582089fdf1a743784fe783ea07127f1c31305c93f7e1cb84a88d1f0e2c3474fdb8ede31424ddc1ff137534d63328d349fb31dfc43045d98ed217627ebc3f31fa70c141954ebd89ba3af27e5c7df0ec1374e6e98d209f930e7c41b497385b625ca7e1c77305c21fb27aac3611eaa0d927e0c5b1105123262d988c89f7b20ec4364fad907e0f944274fab8aba15a43f54fa38872223a7d0c52d0c3d36c66d8847c9f3f0b8c24244b5896a20a2280c341013e38da25ec4bd0a011f9e3b487e710ce0f8423e4f9d82560f727cac3f306553dbe3b58f6f0d853e366cc86ee9f1706b423f4f89896e139a7c3c7191ae53dc609586249edf23f44fb884c9ec712dc2714f5f874e1d227aec4b71cf53d6e4c08939111d287e2cf8f4d143d31360558c4c8f2f16b43cb4f59821a042c04f80f29eaf033c2e64f5389721d7a6a7c44d1a9e053461f4d4f87220cfa39dc31506262d041f28b3e8e6f1cdc39d47298e52074c6a78a6c9cc7102c731422b985e08aa7a1c3630e3a0d827a0c2730ec927161a0833d02b2271279dc315067a3cb6203840900c9) (q (ReplayFast.packedGroup 6 0x4a40c286231c321494270516b86420b34136c26d038945a623184650025457e76e8c0086ef0ddc4165141a282457a8b3cb1f0d1e2e2a8acc01f22b14596774884316e1458e438886f10ea1ea4451516185a20b243b042fb980621c417d8a02a2bf453c607515d9936150c6014faf993621c47d751598036139427086af0db201842a2915922b706140be8622a2b3005c0098ceb025a0b2431288270389455e23484670025454e2e6914d829a04b213cc05f04f1308e3a18e3689f701a45b84427984613ea00fc427003e01e400b8a4b025a053475c50c1860e343228fc70b037a20a2213c01b1cb21abc36c84270a3e02fa2f0cbad17fe17845df4a9997b62da45c08b33170e2bd2213ce590db21abc00f807b00f2006c00b8a9908ea11c418e8bb1017e0e6c0308063025a188c2be875f04f207141ae90310e860124213833d1c6f01a45b5474787220cf2244c7470c45109e2138489021638da54cc01f00f2006c00b80d70e8f04b403084e08a9f219c245886081af19fc311401f864243042d58c5d2182292c1e388670b56035c00d842b098a1c3454c873909c6018c2a2854b1e821d1c30f865f003e071c601914f22ae386c17dc9b12299007e2d5861f0e7215f432f8f410e8a292c1e3886706420ee4215870d05f611342a7801f2282454c6015157940621c217dc7390e8a01ec215870d05f62044417833d22ab300c8a7915390e2280c8a8c9b117d2386c3638b3521c3074c58b4a99953215d48704f3d9e7a20b28a7c83b18012a6654c90c0a29b1b1c5f450c181ae006c5d8873f09c93ebe8608bb495b33acc57b47478cfe3eba06bc32101ae16ac62e832101ae16ac3808a4b078e219c3a384c515b2197c2ba8f410e1a452e8a18c00a1df0e9c87751439c363b748a08bfd1806450c2a1513f874e0cf256cc0d7153316ac00d913f0c3d007e5f78a9915b22fe458e8b5716760c1400f5149981e2f143348be2a28f228c1459047a08e2eea451cbdb0cd22ef243acc09178219a45ef47018d6a20a206bc8a30e8e0c8400d842b0e1a396435786d90e6a138438080610a8a197c7a080d710ce0f140e281f717fa2fcc60187a910ea280c6cc86f7173213cc5df40d78e86012400b80d70bc545165fa84f31735386e70d8be881af01ec03c914508e63b942a783af01ae04228a2c44d113e3dea8a1ca03227b26c489e51419076300a451c32111464502380c6d90d5e1d1c190801b09c21c042a28f410c461f5c1e986ff0389450600d90e1227f147c27150e19e82308c5ff50478cd22f623a3c32100f6006c230867f21c21d1c82386af0db21cd43a18829044616ac0e284e107a6151431150478cfe0c8472c85ab0c3e20a428f8f629cb3006c27245e3a08e178c72c8aea8bc717742f18af0a08f2ee48238ba2a1c344fc28f90e0a27f188c1e388668e8f0c843a388a38d5e37345d847018db21abc190801b09c215142a586230afe0f4c281870103891d1e33f88a319da1d1a89ec6c317d13ebe30f85ab09c9228e22988a280fb01d403e8faea277048c0ac83dc945328a44ce513980ca14947475099862a1d843c08e8b1e5a426289bc18102f60f7a89ac2cd08e544ce0bd80a701e544c65fc86331799109e0308063084d44be0868e99009144b60e9837f04753e862d88fa0a21b004c88640fd862a03f2895c5ab14963864312480b8c9a16ac55788610f0a146c0a781591496189470c85d08e83204440582bf05261d0417d51298f9222227e2c1e506893de60888f7887170e2c7e25127859a087a892c31f063a38f20a2c17f06360f7c0a2829704ed448e01f8366a24316e41de511f863a01c288ec46708d2005288dc5cf1d9a034a712c7c11c49446600a89c2a21f0fcc23f510ba216443a88bc44d07b1445617b8f1b0939444e1618810a223144c304510f830a15f4168910d802200544e7510b8afa06141688012a21314b4856510785c63952882c0150022004c4f1510392260ef43148418a1e70f9407d90f312a90bfe12b825505360bfa880c7cf111143fe65c8e6ea1fb0a6c04550fb83c60d02159c21d08ce0d7a140c1eb138a1b8a103c461111106960d282b30502081a87cc1bd036e094a84bc5551132425c24e849902ae0ebc03282991cc20f6a84bc555053e01940a88e7d07b20afc190808b0efe09da743c3ad0932126c179815700c91ffe40387ff054d1046209841100c92a5654a86209b5316ac6a68a958c3e048c2928064840f081c84b81d882cb0fcc41d895713ea280c6d4847f1a82354c144816502862a52524c8230ece28945244ce388fa338c194438d881a3a1a1bec39d106d0dde1be8ae706ee2b8a1bec38d06fa2d023cacd4b0f2a218c4308655083543de6b88e511f593aae44c8eaaa1eb1e1c39a8eb70e0a427c0dd8766a1e732e464b50f185c608e2877c1dd06791e563ca841a998f29b434e8cc69f371c147cd8706a1db09bc00950eb8faa220a874c3dd02fa04ba873c82701a20d0a872c40308020192871c8230dc6137c2e290e190ce437e20790dd881a019286dc86510c2103c28d479f90461e7a86cc0b30ba5435e226835ea1ab04bc032817d081a099c1eb50d391062214165857d002143461e990a4992f18047638c969e2703142e64dd59baa3c4a4e2cdd513893cee6ea8f3a9deb375477a4f2b9baa3caa005cdd50015) (ReplayFast.packedGroup 6 0x188e4af87608c3716ac6a683d11a29138627081850456030c11786cd22c2153c30d801f23522a6c2be801513561de403e461b845e1b3411580c309c221fc54d87610c360f3c68a44e18456030c11786cd0db23e842708525017d108e7968342845f08ac21185ab0c46219c206840f078e08bc03246239836108c11586231b4e030c00f870d22e6153c32f85ab085608c454d86250f4e15f488583d3002a415441d876513561a6c358904310ee280c6cc8d172209306e1158623018621fc60d4da78456030c1688c1b84622a6a5ffc83b1ba5188e21185ab0462187a211c22b0186007c211915b020613843118a9b0afa00542724a9b8ebe1d8c41183d30c49188e1688c2f00e5138630f862310460f4c3b2407d802201f2115c4e122e6030c11586cd22c2007c26e8a3d1e2a00444d589e30bca14323bcc73f1b4d1386061822b0d9a458400f8779030a3c5400a84e08ef3030c11586cd003e3e8427044e782fa01c42d9862089c346a43bc84e0845708ac00f80c309ce45cc2d58a9b002246345254a9b803e030c27391730b5608c4312812d00c2017c7b190ac947b16ac8c686208457030c168822b01ad139e211915b01ae139c8be861f1e2a15f47c48063214d139e2118a9b002a189427388230ef3018c85640d785a23cc485340c3803e035c061877909ba44ac09589c28ef3007c06b80c30d9a46a408189c30b6245da3a5c8c92346187a2a7c0110aea040e2d98f708187040c2a791a7232e030a280cc0d233a20b226acbf30f522ff2244c41107430c646d742fb86260e443bc833c8187135408180d70db2007c28080c30e8638dc8d3847500f638648aa83a32362122c66f40c389aa140406b801f08560bec32f80c322b21c3459a8c0310e2280c4f08bff233620b2061c01f01ae040c26a850105f6469c23a807b1c320b3416891af0912455416182cd0db21d2c1d08a3d2362011c20884db00e60c640618c90891313548d3850108ea01ec70c801f22aa040c06b86d908561c3460d91b106d2456424451b1868a453431251af8d9a463c38542fba34e11d48aa86cd05f5140608184d501ae1b645d887350e86308c1cd8313067a14042458f7aa35b0c042bf425d84ba2ed28d4c545096613828bdcb6f181a000459c44d58206035c00f84590d9a46a426a4235968e08d458644d5a34e0bec33f917a8207469c06b86cd003e040c236847100f6455470c91ad10ce18940a784d5025946b68d3810308e2007c8aa82c30592035c36c8e8d09ba137c03985cd1f5f03240638421054e0192782cb6100022caa746cbad1732177c5df44898cbe2ffc4168faf13b9040e8d380d70d9a007c215848909ba16ac895810f229a0bec43e867f101620a48ac8303015a04b403989d913aa00ec01e899113a6052c23583e51bde0d541de90950206251455189551d6512268d380d70db21b3400f842b091221f433f887f10c23864675918f22b21c2c5d88743235220a43128303015a043c8a68f0500c2053c05f911d064a0d141b483a918022eb47468ef8a35717b45724e8d97060f941de8947129224ec4fd8b5112263b0474651a98b6216cc4e151a780f238648ad5189860e0f8c1de517f80d22dca244c01f091245fc2d885b322aa01c4235517f8c42187c0be8e19226b01ec235448981ae1b3400f846905f616c42d991a309110bee41486210c3e02b48d140d7803e035c2d59189225604ac1e891a30c3e0bec22991a485f7035c2d59189003e44ac09591a30c3e197c1e3886707a2048c1e99173085613148d3917f08e6377c89a82c300e612c426c84b700ca0a9c38581c722821c3417d517f88c645fc88c51a788c216ac8d2c829096e36428d1ce19096601d28d0c3130681467e83e8b22a33b2d641b88b3c9a3713cc68d519b86e22d428ccc89d190d465e2d585cd229a44aa8cacb9917ba464e2fd8af6a3232d9c5bf8bf116262f64579916da2da14628c7c4b109fd46368a685cca317152c17e518981ae44ac0be914d1d71461e0f882a6a30b12bc8c1cb990bca2efa8c0d1810c4a04ac6c848c38e7a230a06bc0d7084613942d884b722ef189472cc3d11051035e00f91770846456c06b8e590846189431185b1230316cc6c840d7884645fc54d80d6a2ff19fc30f917d8b6216cc03a40d781ae45ea54dc01500222a6c273517b802a45e600889c2a2ef01dc211801f22aa3964312514d814245328accf11180145562d885b300e53b7676e884ea2a701dc03d86889cb3139427480191535306e16182d10822122c2a58810982f01840318424803f007c72c91730026454c60d9159182d306e35786d922d5305e8a9801f1cb245cc009846322560f1c43385ab1c32187c32f8321089e0b0c168842b098a305c3808c1b1c36450438691550e8a300476e8c0310e2280c50089b119721b0c427917596fe0fcc5984c1b8e02006c60d8cd321de1d22669c8110a96138a60dc82f1dc1305e8a98e5922560f1c43385ab003e386430f865f22e6004c22e8463089e10ac3868bff19a63d5c3868bff2282197c60188711406306c4f08c171059334e8a08c0319a60dda8a9c01f1cb245cc8a98012a2e706140be8d4ca2e30b8c5bf516f913e20d217dce1b05f545b67da843ea2a7454c8acc6b922c1454e03b8e590b56005c8a9912a9cb3007c00d91591cb21abc36c916b0026)))) (q (q (ReplayFast.packedGroup 6 0x1c270ece1d2105257e5df8bdd12be33c2837c43d168939660bf914c9aa3366c43b421d843a0d9a645cb71087a2d5a609c10d14f235440844a558462138c2a8861e92bf2dac2198b8285e30bc440848078d024062267c0110259100630f8a3d00f238621adc6bb0386004c0df87c71106201c16942fb885a2dfa117d06f165d007e00f855105f6109c26785b1096612dc8ce8c05045e1b6426e87431bda304c1ad805f080211cc2c9865c8ef32e6c5e085ed15f115c626a886f140a27343f88bfc880318a4215880907c20f1c20686272282197c600877910a10d6e02485b1003218a42158c5500ca4504091815b02ae189c2118c030cbe21c45008cb917ba300459a8d5314aa03cc64585e2845f0bec267919d0b62301425b84b10966006c213801f0c521314386895f0c9a0d6c8af8c132282100400a822f1bda230c414857d237910068a0915f0e1a0b44166870b045d0d6e17d8427099e16c425b801f12be37b486685c9233a301425884b300361d142b88e5908e610041ad905d03e21ffe1d1833e86b7007c4af90cd05f6109c26785b1096e37b48ce8c05096612c42b88e5908e60bdc00d801906b646943ff4e598e8a0b0c414905d06b515c623190a722ee31a42b88014982716c48bb8e58899f109c17d801f0aa246a48df8c130d9a1b6439a8743017e16ac86691b9099d46fe00f855105f6304c36686d9237e02fa8e1c5e5161146fe2d591bf1051470600989c2a37f0c8c19089c2a37b0f4431351b988c6114c0cf835b105146c670d822aa0bb0c5482e51a98e7e138a404c2c905860a9a3ffc5b10c4e0f4c1e382a710121ffa8cec4b7096616c43b29161185e0f4c3138185236145de231867f0029396672c8626a29709ac3b247ff8ffe0a9c88987fd0afe0052853c46308ca005433f87c50afd13868a084e0a0f319a45ee4c05830a301282ec32103e13a7641286b9229536be5e28b3b16ae3a5c57e4bb18cfe1f3c74e4423862a108a267d16104d61d843b284758a561f7a1adc3cf07860a9a17dc01f0aa20d6c36686d905f645845d88daf084e1d0c05f85ab0b9243342678475091a3d7e0348eaf96ca383e5ae8bed8bca2d82267c5ab0e8645848d48def10523abc2678bed063e264400080569b5f006c03e8f15030a0052611ce0f16c12ec617d835b0d9a458436c801f0aa218a4611807d084e1cfc39a8743017e01242d5864f0b9219348668829060636bc6e98f5f08b63abc5d84f5f885611ac83b8421033e05dc153810504b637c483c8f5f20ba442a83ccb65167e2db45828b5b15ca0db47608cd921e13d7e41f919b233a373a6f8d0791675374e246902f08d536be215846908ae37bc5f6831d063e0fa48559055233626a400e8995156620fc63fc1ad10a1308e30a887f0ebd2ec61928df1198a004203ec5b100f912364148eef063201c203ec0190a5a01f217dc35b0d9a007c17d8613176212340c286891ebe37bc61145e18bf62baa246c35b091a13742f04bb186b6123426e801b00320bec00f86130db21b342a8887d0cfe20a488e8325001619740ad815d068a2ec41d485e2891b0bec0c2801f06b61b646e985c9091a109c3448c231ebe0e5c8d0448d803e374c86685c90c9e0d6c17d81850c261b64366887d0cfe109c3a18835009236bc22c8487091a004c63f4daf90520d540c2899f214e11aa6d3c07308d50bee00f82fb003216c46d74c9182b605741a142fb86b61b6400f85511ba617243268da72372109c17d846d1922308a17dc6d918460bec8bb4f5f80f23d7a8ddc393234146e61ad873f084d369e00f8dd30c9e0d6c2d586cd180a369c21388291be2189c70c857700f62204449846aa36f2cd46e78b6aa3670b444404da788ce369a6e9c35b0db21b348d9801e992332446e98317138546d60e28072a367154405f4da79b4e2fb44144dd3863232421adc01f06b6374c0c2861501ae304c61791b18afa00528d7c83f1edd46a672691a89d5f09a400986b91d5d46a60c0817d00e20c7c05851a787c6442a8cec5b90775466e1f583e51649452e05880708c472d9c4898b7e89df154431184e886b7007c2a8859b0e1a257c2d5864d219a13bc6e9865f030a109c344807b0ade15f42388475227a13147b1882906b61c2c8a5519788220d12889c2d1222545de236889f19c9188e2d582310c46138a117c22f180144f644e86449ee319a45df4f5f80f611d2277c01f12be19348ac85ab0aa218a4262870d1ba6061443e887f0cfe463c675918b1ee213bc7af801509c53d7e41a82c308ce20442718019003612dc414870b1ebe0c92885cb7116ae2e245fc8c071ed62c72853c8292216229405490a6a21701cc0798317214f04141d944ef8cfe21fc43e818509de406600a8f89802645e2277c2c3102213ba7b8c69b0e16386a6e9c95f0b56007c60980191b5f12cc03e4c13803e15442714bed863a0c7c03a44efa2be2fb460986c311fa27dc42684ee9b4f301470c801100f9301603c817d1c32189a5f6cbed18163dbc6024c1b9132321a54dc41b1b05257e00f855109d11de680c8c028c47006403ec07d0c4d186e719885089c330048af822f9c362134115d13d13e9030e4268c0080fb05440be812c803f007c061822b045e1b348b084e109ba16ac8b987790c36153c03a89ab00fa1cfc39a87df0c451de62d5861b10fe) (q (ReplayFast.packedGroup 6 0x73e13983de8387122400f83151d52070c2a885c9219a3cb473584228387122475485ab062a173406481c310521c0435889c283873aa42d585cd019212248cb801f046229540e18d9109123aa42d591971eae08c47a09194838716ac31685cd01923d5c18a867f1052073c68383150e1a3d040e1835b07ae30048af83e117d219e447e89f7230a3b728cbc31522bb1b34414514796a210e45c1514396a234845c149bd980613545c18b9917e62c5c5df8b5109e60dcc4de426d84da004a7eac7bb2271257e3af91e10fbd1646601859112bd12267ea8489245942366018c0117fa451c8a14a2980e601d40388a28a10748dc6075031a3ca3d0a7eac48909c914566008bfd1dba45744f744898152109c35e86cd0e7e1cd43a1804909123aa42d5864d1016219c26f8829206220bc1f0841b0606173470c8159014627440328a591c7a034c841810b063a145431080d91d7e465c3d3865f1faa2c145b48b5b167e07fc85984391b3a3b527eacf091c8a280c504893b117e48fc8468d6724823f5291fd23f16a549060ff8d67160d48fe5818ab31681465e5b98bfb18122c7c5c58f6b16b1122621387430e6a1cfc36c86cd01523aa426f84890b92465c7af52259c3a2dc45fc8c07163a2cec5ab8c8b03fe1ea461e836d1b3d465e91283a3232d489644f8ce51a3e489491c49bd887226f2244c4270e8602a42448f5ea4132c046d18b209c3316ac853912b1c3201e48a644899d52137c21386d924120e8c2448411068a0cf40678317039d48f62f489d2a4772e0c5a88bf31ed62c5a6dfd1e113a236fa904c42701521b3439f87351d5248242d58743244a3d5c91ccc01246e13542c88c22a46f2dcc5fd8c09163e2e2c4938b58a44b16ac4528eef244948262d58dee8b23482450440a9884e164405487350462138c2728551233b16ac8ce4591884e222c6e5886110c615442c88c5505421b3405f40a99d5202a4916523597c648ce5e285e915f948c63ab8828a45b16ac11884e30aa24672911cbe7162a2e045368b32986330c43614ec396262dfc4938b4c94eb0c4c1cb91a1105206e453a40a9884e3aa4054889319be007c44188850cfe1a0480a85ab0d9a20a46438ec3219a18549119194a4572e6c5ef85e51781489e2f28bbca44747848d28011064948665cc91eb8bca47162fd8aec9d8716ac2e690a7014647ac19288a18fa2004a054c4271d5216ac36688290e861cfc36c801f244e108445086290c9e172486691c51d5e02a459d9219234d02a69118421245637c46e789f513f624ec45f8049245a0c9405680a90c4e1a0433f899f002204148e98ec316a148b60248017038246941538b51033e01dc079819d020a3b0e91692311d862c32918c5e51d2e2ba2915c347063a0c7c91551c58c2a22248e287d10eb6067c15348a1884e3aa42d586cd0e7e1d0c4149227114148b69168b6aa45f2e042168b4ea45b2d442168b82914316ac2e688a11d5d2fb65f68b649143028c4508b3b13aa0c748d348a1814602cc181919b11422fd458c8b85003a2cdc1bf831d06562d4c8e1c92b188e38c2450d19b014602cc18188a1162a2e044d28b3306fe0c741958b4f125a255453250018022004c19248a1a336488c91688a1161a2de47b58b469143470c4508f6b200148b60518347063a48ae53192298bca278a911cbdb17be488c18e831f13a5489e6f788a5062e48964ca8991003a275c4ec89a5124e27528d3d1a71711488e5f18b1116fa2d2c8cd8f6aa3c7478c5fc522186860cf41d480d4a1134224489521f9dd2214290ec9131a522d5290dc7a916a938c60ff8e30a4330c7418f89d4a42f21448cd8b231aa62d6a90ad19b23e62c8a909d1590c363002908c851102a20fc5ae8b691a2e2d82907cfb516a948368928828a417210c28c8ad110d9482645f8b6b18022f745c18b17087e2bda903cb5d08662dd2902ce9b0d160d92901cf93166548065b68001166d47fe053803c8b7f16fc5b94a2d945a2ed28eed1dd10d91d063a08760984735e45aa8b7118462d928fec15f00c9274629589d085d70bac15351b5a1da46d24c7c52b131d0e0e59e838317152b465688b84a107420c8a6439386260e4c19e51b58ec241248da87dea3f741241b251f98c42189433f8e18a3ef2f6c68b8b928f6b1a8c3da42898fe20a243f551f597023e7c58a42b587820ad41de51bd907e46f28f9c3f316b53a4e0a78e92a3e321e424e423596c22d1c5bc842d046947be413821706cd47b606f8af0982b056460a51eb9c32471433f8886a3d32e142168b528d931b248f3c7ed22e345c458946438c8620b28f2c09f0079478e31d8bdaa3c31d7c1658764a3bf2d9c61e8b4ca3bb476c3d48b531df62db28edcb691df62d3a514c01120aa410c0098a292219082e132820b00e52ce67c98b38a3b31f44798420b84160712841c0770fbe420a8ebc0770fbd475642b8851107e41ca8e9c7d104ca1d828e8c12700e1447e18f911ea39f1dac7c94ea3a2521ac47518a570d0221e451a8761058e40fa8e6c889238a187a8e5c1e5067947261458b84a38f0bb424c4e599f262cba200c401225639642e651c58aee38628dfcb5b08722cfa8dec3eb078146e635c90ed0ec1469635c82690ec9467685385cca1070474093908300c935e65c58b7916fa45946bc50a78c3e396431250838a2a) (ReplayFast.packedGroup 6 0x91c1158c550c9a222c431840d0152006400d84b715363dec2f1422b9d52091c33f918f0d02007c2138cd30386185c30985510c5213143868e3704561cf475184e31ec6005474688290faa224c38589e7058e090c8ac8fb90c362d444fd8b1717fa2dac5c188bf204d090e8af831507b60f8412188fd13ee215c7dc4ee5972a30c67798bba8457334c1238e37038643342e484270d0219fc00f86170c2a184c2a88629098a1c3477280a90032006c25b801510521d248ec822b074e079461883448457457c70d8325073a380c11592129de717945ec4ee5928220948a584c50e1a138c00a826307b630c61f0915f1c3630045f48c3110ad38de0e190cd003e185c309915d09ba122410c8bad864638f24c7cbad0bba2efa123c1c3048e136e3268ea8848f070c2a88f9f09d2454c0e185511f3e166c66984270c2617248668ee5003612dc779873d131e091c46184db14ea38da4c7c1c3219a3b942138ef30e7a012425b85c91f3e334c32f8629003e30bc627898f0f4e09ac14b82930d12060c0bc810520ba3e067d98c23140232e48b28fbd1f02464442690730ed642245c2505d893a20bc24b4ef3838643346698ef320ba1392772c1c30c2e007c772505d83861854617876304d612227cfcea90386185c00f84dd219a3b96244821912820c8c6c84cd3884e070c2a8801f2352334c6dfc8911b7d334e0e184270e7e1544274864d219a172432791a900321d140248f630e72185c309801f098a1c347cf905d1c6e29d47728dfd133e0414669505d8cbe37b44a0831518062a5444e90e51ea244527cfc1c3084e1cfc2a884e90c9a43342e4874500923d8c8d487390c2a184c32f8629003e30bc627898f1dd61e9c3fe826b052e0a54344818302f2041424e8f9f14ea0d141b48fb31ffb308c501893b046a3f542f28fbc9fab2d745848b97168638c45ba4fbd97c62d948448b7c9f3f01a477c4e8d8cfe1a048758014939f0b1c4e74be1922e27d210cc32104ce0f7a0e1c1c3003216c425984b717c2086430f4e078e9238dc66488c2998704b48a68cc300be28625f0c8670c4a18b441483cb1985086610c81c3096612dc28a8e8d0b621002123c57d0fb908660e184b30b621894091862d17c212dc28a8427048e086433f80151d5212dc25884c50e1a137426c915f1bda20a4032831507960f544c282e90e7a0a9c70d81c718022fa436189b519522cd45a890371705136e25b84b10036131438684dd1bda381a123c1c3096616c431281230c5a2f84213801f043219fc449801521d6136c754889311060b2c26c90150e924394730824684333aa40e184b30b621894091862d17c2197c25b8515084e12c400d801f098a1c3426e82191bda00542be8e0791864232630c9b104872fa46308b34843312dc25884dd09b201944c2873d05d21f5c12183e104312616131874910520f2c82e82a7058a2612630cff5162d136e36c84db05d74394175806497c3070c2598c61084e16c400c8be09b7f19fc34088830f8e0052669d1590b212f8639f919d09d201845f04c61884e318444b886098c33aa40e184b30b62189409184b7084e37b43168dbf0a2a006426285cd18c2334c6014dbf8cfe0f3400a4cd38e721d1439f865f0e1a378c54ad14f1529318644e8ffc952b45445019142848f091c17691f085f70bec5b34a59997238cc427424785da125c12382d293b72ca40e98b0a93a3219c26c90dc939f0b0415349a59e5a0f5a175c26305d5090e1318243054d2616160870a8a9f087c8c245158b6218b44e891e10029070e0e184e597322efc2f28bdc879b22447144219a28214520e1c4271f3e122400f81c309ca232430f8621152a48dc6308129079a0a8410c9231111108662a291a90a5612242a786b9043246d22a7c545235214ac0398cd30ec21b344e744e58386109c244801f1faa1394207840d10c2019444585452301139600f84891faa13940e1854f003e12247ea8f9f130a2694081923f139f1ac451449a58462261600f84891faa109c7cf86cd0e6a27447e58d1489cb070c2138f9f09121cfc11884e50c4a0f343b187bb0ff625b44d241c3884e3e7c24481c3003e39944c28867139e232430f8621152a01cc038803b00ea048c13583d71a160c6c6698a77110a274c52c882f1eb2034c4d385cd13b5334e3ef87350461273e00f84891cca273c2a7c54f1c79273e4c2801f091239947cf89cf0462040c3128a290d622ffe7038764939f261400f84891cca109c7cf86cd0e6a27446df861d07b20c8c0388688930b007c2448e65084e219c4d2889113092696213873f091208c4081899d0e8a265439c89a5098a070c4d481d3132e26d448a89ad1936275403a8073007a00fc7cf8a550cbe18b48d4806300c2007c38689cf10763ef443688250f4e0d9c4eb8bff03fe0db444e823705aa334a7eacf410c3a073a6fac8250c3a37d27decfd5227244343d38fbc9ccb0c847324fcb86460f240398fca9fef3fdc032523f8c4a0f343b241cf8642073a2a7c681064604ac6eb854e912b135443642f18f8e225417852379f3e122454a922d881a219a8cbc32310512ffe32f854f00ae4434158905520222ffc82051858af215f438550bf8d6a40ca10cc6b504da08640094f9f8b563aa2121c24305a539ae85f8b528cf32e0421c8b4e86b72ff45c18f9f162d))) (q (ReplayFast.packedGroup 6 0x14526fdc823025637ec3fe473b80be1cea8cbc883130a455a854d0a900c9221e22d8681110d296e2d88a5a9e533ca45cf518b97722f145b080fb16f146164cf8f58a1531494854518196fa244c5b250d190fa43443134eb9819a3ae2156c717139a1eb47f782ad0fd9106e32685ab10ca2184205841b0aa615248aed0a7194d194e620865322a7314c43251518ca2437c431514f825601d27b3c8431ecd44f63288860a27314b4039511785420a7412751158a4a437a886cc4110cd44265128da8a20f42ec86650dd9f3e4332857c28b17bd423e13981c4a11b301c5c4921b16e141e60a98155067d41c65728ae712262bf2818cbc105162f12116c811045a1d8a809d12b186d3c9e3c08f26a0230c841ee4e1785920f62131c26307ad33763268d4b1fb2218466e8e17029e44ac653450d802a1432807cd95232d3ff6206826b229620941ee4fe996c20c1c5954fcb96ca0c1c5974fbd971e19a45c9456b958a15aa7ddc31d201d369618d844d21ca36927cfc40703ca0c5419e4f9d80361adc8844f818d6e14b45124f2996ba244c5ba4f278a4a3d0204bc389012d16364be858c9e2f1ae41908e4e8cbb0c8c32e458d986616340c586989b5343346d44f098b5603442e64045808a08fa779c01120213bae4bd858c9b4b0f641eb81231b4914e6421853894b71adc52d4da584d6019201cc039006e1bd2054c70d098a36940544ea3852a404a255c5650bae12ac27c428180c60a0261bc0c9194d01362d5804c82d32ff45ee8fbb0fd5026618691891ace05a404c8c369cc32db461e8b529c6f189c0a889989c0f0f948834dbd86261b8c1a086ad0d5e40c26bcc6d70f0e2712695c0cb0689309635186ee8b5316ac6124009801216a22ecc92d19723e4c2ec8c7c81cb269486680e48e7716ac39d4d1b9e2e37844eb473b81a21cea669c8f51fd131861f5830707752636352898c831b063462c4c558daa02a25ffd0e513792a6e54a90af10762fe45ab8b890f5242ca54ac87110da39ac3d48678939f16ac2e549bd8636445a4d2d0cd1a99261633f908e91e317b4551484988be117400947fd86463e723f0c5b10a5a130c3af857b12bd1f76695886e8e7743342e846c983ce433232ec12b119225041ec8627219a05742a3865c8c4743342e5461986363ca22cdc52b0f7a1d7a274c64b08450a4e4a090cc84571ab435789c2838736f41ee82c904ed030e35686af0079007e0e185510152109c39a84e30036006411584e90c9a433432785ab0e7a3d8c11887390c52007c262870d0c4e20a40878303018641c40968077052644a4442888904f620bc44987a70dfe0d940cf8c0122b2457c30d89f513ee27bc4d889cd12862d442cd81c7054e0f84793459b8d922ff2149c0a9084e1cf402481c30aa213a432785ab0e6a08c41158627018641c42e484e3003204b40b9810500ee01e47b188290606043c00d859b0c9a433439c8629003e18646178c4f0f4e096c14b829320ba3e0443a91491dd238dc54d8a01197221343b586228c331ce439e87350fba381a061c0a9084e070c2a884e90b561cd47b182310456189c271801b0c9a43342e4859b0e7a1ce4314801f098a1c345ff8ded130a26948af88c30c261f4c8a080c318c227d2309c5b1002a04a431340a981523aa22c8c9cf044113ee78485be89131354601426d961607fc5a240a98456070c314801f098a1c342d5864f0b924334326842704da22144788889105e224c3d3848909f602a400c84b3096e189c4148749021e41c4096830300f201dc0b987db020e313c023825b052e0a4c14a8345049e07dc7dc86130c322fd45c08b3316d20fcc2c88cca8c331a747f789b9135e32e436191d51092485a309cb3116ce188c2c8c5b9237913ee11581c30aa21224136801f11121e9c478864d0b561c3426282311ec6189c5ff915f17d22e645f98d1b177d12262d584dd22ba1224270c32117590bae0f2834084db08ac0e1826d09f6193432785ab0c52131438682eb0912006425984b70c4e04b403c895f09c10bae0e1826d09f6193400f84c50e1a42348668cd304d6313a136c427038613ec866864f0b5608ac2a8801f0e1a1b3436c874309ba0c042448c551bda1f5c309812b0c3204a428185910afe01cc175832104da07dc4de45918fae140c2bf91c089f7109c11581c30aa21cfc8d480190e8a01247b182310c9a43342e4864f0b56007c262870d0c4e13ec8a0873b20e204b403c807702e6462c3f08105227a164239dcded0e7626943fe8c02934b108c18a829513491ff65df907915291cee44e82f721ca127424c83af1cc113ee213873f046216ac1158627021e070c2a8874500923d8c8d4864d219a17243278629003e1c346178c4f23c2452c77587a70f7a1ff412d8297052a0054838817320ba041427d8ce506860d141b4873b17c62f1460786691ff91cee18184fb1c6e1cec54d8a03140224ec6cc82351faa35e465c8c230c4535e658a8bfb0cf23b02611c69d1a2d2a6e6118a9b1af138de774921f13de326c4a18c2307822dca27dc4fb22fe3ba490b8d291845334e32690cd18aa209435c8941025628a262ad14b04d61864295821912823f2c1ed4a9b87ca2dca309c6270432250419191a289d31cd42744247852e1d92121cb19180e2fac5b68b3715f2074c1c2805c8457109c0e186130aa2) (q (ReplayFast.packedGroup 6 0x10c45ae8b650b12159c3f0cdc11845159e2d587a711122dac2338469215647c4295924888631dac34e8227107e06644fa89f713de26c46cc82ad12863bc466a80391eea0c1c0e681d5124216842d188ad1152246c48582050dea1bc4279856704c22ad45ba88d708623182367c25d24551a1e7dc825d1dca48ac1458fb28b23469c5b844898022267223acc070f52303a140c07923ad04b65da8965178d035e2c880d706cd009e75485ab004e31542e5812d004e31541408ea9084e097486681eb157611d441783a30d7511d675490cd004e315421381eb157604b43a1828104ba380c175cbfd1c66300214bd25b177d04b62138ea9004e315439d874305020974096829707460ea491c4297804e3aa462a85ab0b96109c754802704ba315439d812d0e1a2ff42448c010c9643340f58835113e104492286e30ed2300c5cc8bbf1b862f72105c6af0d0d04b662a89990fc1009e75485ab084e09746b183a7052e172c12e8ea90502358c1058427074e0a5c23a915f22b20bac39d82270b560c9c38686290c96433413e8e030b52011c36584cf094604b41818be91802386c426907f14b227d44f791b1137226c44a1802716d600e45c18b5118ee0f9421691210776026c0d388b2825b16ac36588292396130488b8627044a01dc09644cf80e201d403984ce8d970c5c7708829037e445a14bc5ab052d11d621385ab1dde0e9c12e870d0e760bac365807113aa01d4039801d132200fc4d589d3007646a4268883f0b1218a48668ec1222e1e9c8e58889104a374a105cd631d52139421383a70b56097410582978462295400f861f09b21e942e490ba8417109c1d385ab04ba1cec36582eb14521ae418b81dd21de172c32590cd0822271410591a508ea0a5a175cc370632032417590cc8d97296c15585048d772214440913520ad188e7618b6685cb477c5f842819d5216ac213839706260b9462a87430d760a0431146bb8d9e1b2c6de42e58626109c1cb8ea90b5609748aa882922da1e746ca801f0e760a1c35d81bf0372320417291a108d2033c0764287862620a415584c1223a0a1c664516d862616ac7778ee714aa173c06491e5007e32028aac4e506260e5c2d58eef14ea3b9c52a8a29186e032486681e523413ef60089105247a2a8a33dc58905c619ec37b4f6d96222d2c4938b7c9c6738cc5b547e18d561b8c3f081eb03c642b42958f6d22aa37840394f6d8fbe487a4dbc9b71b453b0623d884c9ac709743a44d37a2c211c23a0c893110a22043e78740991b00448ec4bed91262214440845908b61f3c855465d912634da12ec4270e7e1d1402484e51a4e09745b48b1517f619742d588a300d229d45a78c1323b610f41868af514060de449d8ec08cbb097421fcb971756177c5de425d89ca109c693874500921cfc386843f17422dcc12e85ab178e13cc8bf8bc7163e29d45ac8c131ac60c340ff8aff137e0de406f8c8c84bb109c2728d2704ba10fe27284271a4e1d1439f843f16e22e7c32e85ab178a13cc5f18bef0d3a2c740348a7524be2d5a32ecf6d087f13942138d270e8a012439f8ea90b562fb421f8b67208e01a48c88a75182510fe2d587450e7e3abc024806914ea304c21f865d16122dd45c98fbd22da2ba221fcbb9161a2de45a38aed087e3364718465d8cba2b7c2f48b108cbb13cc34e85ed0cb9304e06783a918252fb6213873f113a2fb45ec8bbb1ea249862f48af297db109c44e84e51d5216ac69387450e7e2fb45848b9316ba2e3c0348a751ea22d0c574843d03fe037c1bc8d311b3a0d425f6d26117d93f3e7e789b8a4c3109c44e84e51d5216ac69387450e7e01a453a8f5124c249968e28bb8a4c34984931c5ed15bd498634e85ed09e62bc492f8ae28cbb2b9c32e8ae2a4bf34c46cd90a094eb0e5c777831314ea20a47a186b723c949765b58b1716a219745c1506fa0de2d7a92dc93b1b32496a390cb71173e2c745c4872116ad45e62349157223a45e292dcd171fa911be2d5864d08dd44f63cc913c910f493444342878c3e0a1c3135121861a20fc1f28fad085a448292cc2db0f5a396a92bcb6d160a36245ad52558aee14c2929cbf5170a2d4c7188b18a4a32efc4478af6a49f2f740c88af69b07006c3568d82a26b01e489a4c9988ce2222155c0790032149c096862682c711f423f82ab02c6326291dcb310d3a2cca719ce332475493603c80770fb5492e31391a523a13a9e3e78ea6a493189c8a685ce9c6f16ac71b87891576491e14a8c4e9c6f14b47d08e371f39491641286cf0679487e355921ea487193c866899915760a543b051a38a562892854c52b15250a5e30582970849042e0bb818102151346008801309a226723a0c45908b64152390c4f30cbb38c439090a08c8b1194038859b8b661972178c6ab0b3509d635587bb0efa42a48d1876123721d0432282f104e937de0088013002a37da920c5470c4d48fe009911898c320fc63052379a9a329c0be914ca43f1d8462586e2a4370c8c1494f8d9f1a27d2884c52b2211484e3e38882a3e313bc51e4a4f87ca20fc65c89451f5a0eec3b48a4ea3b3004c00a899ca3831e9c10342938c2e0a4a658c019003613046c144cf899e005465851b588c63c5c0394199a33606628d4c5ab0c4245342e851a3a34619fc17e50a980c2018c85451a38f76220228ac6b70a5a) (ReplayFast.packedGroup 6 0x1bbc0b390fb2209384e377816721f6410a30cce9b002a1a2c15886191c2545ce1f78e22a1a331bc3b3917d21a145b6377816721f641028b2c94104ed458e1f98fbea29310d416d8482a16716244b987f0984b303c8a490b289eb13d46124dd78ed22f7435586ef1d4e375c2865155873a3a622f9c73f0be545463408465110944f61828920955f222c557913d21bd18fe3b885870c7e1fac88fce510051360618d8d808fdb0b6c3f65117a2a221826ebc46521f5122624490fb191a1bbe37783230256375a87dc129039e43d2244c46322d2119400a8488a1eb01dc3408ec30c8943ce231846520813b0e29686128ddf1f441388ec30d6e168e296876681c7366449d830501c624842d085a312ea22b437787ab11ad418e18d836120c60d9a877c36106ce0e7411050d590e221b421587a71e2d3f0635b8fc0a06340c45dd50c9907e210c60750c1a3922dfa7a7c843061a3d3a12ac1e917da096412a82c1044917ce35585f2a1771cfc41c50b58606421c70e502b874e3a6217dc8911c5a40ac34e881d0d36386c5f78b4d16262dfc17d87bb1c6242be5278938a12f19fc3408ea5215541fe6388a74a0b341b45764ea588ce3f82390c721178939de1678882936f1c3c4db8e4685f322741d682f91d4a1a240c28e76a053116482c4ffd88b23f8644892129efb470c5364f1196863dac5844e9d91163dea674c011002a004c4d548af9546417c57b481387022b8a408c36b1b6a0cac0e688ae853b0a74408480d912e33a23f7c013063a455c8f78828811b203404688128abb15a42ae87ee9a8b1dbc0ea8c7685e316ac1784c3590d2458a526c3b921e5287e1bf8a4c8263005c098485f9082287a0a2c1850289164e42f859298471e347fe47138e26308a405c6b71d3914762048c348803202c6a240ff9de203fa16cc51d05b10bc620085ca84eb0bc413a4e4b8d6a43d2526c72714990e4e7788e4a87230e441c942f3989e0bca27bc36b09ed381e41f8e068c373c4430d4131a1aa04c24f6cef113d9355e4218d569eeb1c3c92c42ad8e1e0ab22b5ca830ad5070e18a81c28a3f1ad428f414580ee051242fc85f212d3cae03190c8924b0c5449244d1802a134270cc6ab248517262e48e189dcb16bc2e644e7830a139a74ec8231d393b8e00d8ee29dc30c1c8144d67860a359a62dcd4518b53ae63278eb89d871f448da4ebb860e46f203ec07d1f4139b641f90c09c6f06148bb4df3862e43ba6bdc6b51af5353e2d590b4986b0c4c6a7448f891e30d227dc3b909f5294623b8a509bbb0c5c87d46478d52191a6eac86922c9374e2598df29b830a946ea4dbd8102020c2424d838f0a2a1a6b5c7ab18650bc63be82f09ad3024c15a4d6394c2485a6abc43316aa3f848c44d1796562cbc686c5e915c1124e7368ba2872707a41c9849304b11c7e686871f0e322c62686cb9b0e362c22671c3a3106d332e2d18d6a98e31aac6f74bed83c63caa55dc39b106d296e5cf85ed15f929660ff83731bba368a528c74106ea2b8251ec1e318e128a68f08c4b0ec927fe89a8888938b1ab436e4965836e1b7a13cc891110a00244198c690f8a1f1c6938e2d0446259441188270b6616c403881e30f2609e40e2496582fa301431086270a8e14c4356882906661b82485c6210c4e151c29881e11b05236e66c88b291770e5c41948b3861a0dd46b448879a4e2efa3f0c00910611d061b5836f15cd1b3e5f18bd917b642bc5f240b7816e0592361c009106d1a1e15080648acf0ec441b44ef8e3e2c4a004c0091d5216ac32685cd1a9a172c0a6801f188238621f4c1d319c50bce92588230ec9078600c85b324aa189a004c00901332f6c013d227172d002612e8427004e00243a184ef07d20bcc01383e91c3a109c0048c551d520974277874303c2456459a8bfd1c66109c2d5870d1126221c4428881235210ac3d390570c5215dc313810f01320fac6868947129236644fd921083c300241f4802718aa3aa42d586ab105216ac2e585cf219a028c55d81e106490fa67dc84270012315475484ef0cba1d0c01383e922b22dac59a8b1707d60c1c2d585cb0b9e18a4059921713ea24bc195837f17050fa62d586ab1c6e20a418e831f223e0fa44ca8991135246a41bf8629219a01740e38aba85e70bcc59d44f793fe3b52277c42700121d0c0138f5e894f236c68b42f385e61642004c0091f710bce3a08c008073140c2bf40099dca1b3c2138ea90d0e09743a485b7004e1c34300869d0ed6159c70e803916c228cc53d8b2b168e20fc1f5884f05e627d45bc89b11242448466a86c3094e026c0e68008807338743b5870d00722cfc5ae8b2316ca162404c8b5b06d613bc3d387e089df0fcc2d5888909ee18a427788bb199513de8b98a3c81332fb45b54039907e38743b5869d0e1a0bcc0cc89f513ee27bc4d8893b1b3224844e682ad12863bc401c85a10b4622cc61186ef0de214745a18b2716ea13dc2168098916727d44d88cd50ed61c3477889ef12861e9c444842b1eea31840e681d51ef90bce3868893202a0eb44428881008e116c3d38a3d14a218a48668ebb05e627d42508d991aae445a2b3c6cf0ed61a742138ea90d0e09743a485ab004e1c3432e856716c22e3c5dc81990b1227d44fb89b1139a02a43f58bbf0f4e222423384690b9e44148a68cc48acf19741a3876b0e1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc2d5849d074e093c0dc81e500e6330c8669210893b2dac60082ed1c3a2cd425e862917062d441b591211dc2043c059849c883716ac326841b10ca25b476585d08a4f0c0c05180ad093a18a425ed15916d6300459a921713ea24ec5c18b5106d610b4928449d8b5647e465344598b5620c462a85ce85db224c66b82ed08b2127c00a80111d36004c24e80411469127e33f8cec893b224c176845919ae406222cc45921d50bb644982ed0cfe29dc3f042ed897a149c412869b0b263ff466b90151126004422c902905da220c8698d9520920b146829087093a32dc85a8bf317322d445df8b17202e2bda24ecc0122b216ac62a91c701663054064819b216a127c24e836907c2172c3148651166912f666b88930b5612f433f8a7720b512f666285270b263ff466b90151126197491f845905da220c3d384bd00e61abc3a48d2c897b149c449901519ae3ff4662865d247e116444284bd11061e9c17685930d5a4aa4696ccb72555164e44985931a5933162938cd7202a224c35c86b72052274c03a89a70bd24412293ccd7112616ac4148527002e0c8466280130cfe416e440857720e933164498cd70a4e33142d588290642372c18b80171ffa405422c8883058a47ec60a80d2998b40a4009867f20b5149e2d5889319ae149c41480ad198a0c8c6e580a31ffa47ee41891c78b56173c62a8f1b8f3a007a662d0290022278e33f8cc48a4f335c2d589e30cfe01d42938a7720e9278e66b90151126197478d9029202a2a8c00a89e30bda33a232eccd71126197422b839b11063b148fd4f1b99ae4054956911905db0eb44498459238e0bb4442849f02aa3c6a956c5ab10523ff466b889322321164039888511061e9c28292a9196e0c942c992ab09ba3f1a955c71f1c362fa48af8b1717e62d446d18b35137226bc69152a98b561d247ae8c550c2a172a7feccd7202a224c4c28ffd24b53ef600a8fbca02f13cc0ff837901be405c8504cd791261a0466b4e4989fe4a0a4a5c215073a252c724437d8e7a0df2953c5b10a5a41d2952c7cd0ecd0aae313861f02a20aaa951c6b30e093c6600d801309fe1f5478c509d88c64272950c7d309fa1c0a94fc89d191d36e641d8db910d94a765c4843916ad4a6e2bc857d0e051c2e16382cb0e154a66428876b22e945968b283de85830b141608704a52f0b1c1658704a52b2cc4949cbbb169a3a5c5795291978e2cf45ac8e9715fd4a3e13587830ec1376e0958ddb11913ac60308eb0a51b2df45a58ed5165d49062bb85731af5099e13383dc9bb749046ed4c6ba50633ac6358704a51700fc020870699832264660503d913240f2944c7a702d14a1e598830516994a163c688669d6b0e7475a52838e0e4124381527d8e7a13fc636927ca50315dc2b98702a4ff1c142bd8706a4fb13fc01f8706a4f71194231916921e6186400a8c8d0022410c82a8ef3003a1a743b589b690272944409526f8c4e04ac1e8926f1051205623284630856015c8b490f30c320054008904320aa3bcc40a801ca487419c3459242a39347248ba5067873a419a93cd25515f949de38d8d88a4eb2fec6048b8b16b22cf458f881587e60b8c0ff84f68bef2fe46078c0717122d5c59d85f7163a11d48f78305127a1c6c0ff87170de220546cf47fd9c2e1ff41908072a4e71c6c2f751c9a3922e027a6c3051e9949c635686af00e549be35686af00e934161918d049a731ea46cf44ef9a722e542778be6a4db20ec438926b9a5239d2934ca4107bd3fce41d8ff2a4cf0a8c0f9525f80363f1a92dd10511e233a2298c31b1bda030c356812b0a62040a8e3c3ad238d490e18d839d1b0233ac1b045318a622504921525990761f72818d0311779495657a8af905162bca891c6791cd610e489150c1a1822e02891c28b16fd030e71a831b1bda1ab40619122a4a71b8415186dca4970c141b58650a49301dc03c8ec2a48b0ec474c524380c210a2845cb33167a2cec8458b308f4b018402f87a485df0eb474c425785de084412b503596ca2df45a58e31162140ce5b88b89163a38c45ab4e358d5e40ca70bce1707b917de5fc8b3b17122c7481a8b568bc338d42f085f715e138d62f08b928beb0c8471a45f193ea354a2f0c5e1171a17d457445e18be2178291ed2570fd616247b68be2a473494c5b642558e860e9c12a521f990233ac66452139d360bfa908c4c10c491c7e38f8bf5162a1cbc5cb51f1873a3972840c62721021882833c31b08ba419a8f7c36b06e62c026afc36b1abd477e15081f4a3b70b1412b5117854a10a2329c653222d3a1e01e803f06c5367e6cf886e8ca3014c428459388a6224c202903d0ca23a1c2c950bb913a42ea8bec52b22fa18928ecc82b16a1475e1e68891130a454488240e786ea039a8e1d151203138b64488e2c86b727ec45f8b83249e0d6a8dec857180142662308fba86230c444564f27862a1ae413991c321321ef4009812907ba3c9c7964dfb8256208c6fd91bd0c4d3096436883b1849470e3df8271213130965c48c2516ad07be75181ef05421ff28dec5251e5919163408644a36b018402f87a2a3631aac18a81e3211d469e02f81eb0f25469666c8350a3230ea48c850c38e860e9c8615191862a3cb479d833f03d6032c03250d18dc6007c36f4ea78d561bbc8bb8465220a19fc753852b0f9e22043c490d0a2ef) (ReplayFast.packedGroup 6 0x3eb41f28f6d13ea27dc788893b139a162411a8e0b1e1622cc58142eb8062222c1768c01170600c444882ed11160bac70e8b6b166a204c5a8842d15ee2efc92780df052d0bae28682eb008e0952286d15f18022e0c5ee8b6b1f5a27ec45f8b5120da2bda25ecaf916a62f7c5e08b6d06ab236c836408d9c660232116caf5162a2ef45b48b4f11b6409a046caf916a62f7c5b6923919b241b2018c2ed011a00c411684bd1b960d541a3905f23e20e74419870d001219fc34090552086004474d80150d1644148558013191a00746408430897b02342d585f50dde45441168ab7097a22043e78fbc897b19fc92d435586aa1f82237c76b1ca50cde70e89f513f624bc45f8337045d0d561168ab7011a19fc340835511061f4492d435585da08b455b86810112372c1aa8421008e02342d5887f08d611bc16482c30d5620a453e87610ece12f44cc861d0146057a277cae7093b2a7c5be446f811a21fc176868108d60b241aa8dcb0b5620d453883690ec61da412e85cb0b9e18a40598fb908de12365ad8ee1164911be13c83cd9c3a27d44fd892f117e3e541174355a01608b213ac69d188508b6046822d068e417c13a915108c2059c30c42758b560234116905f1ef600c41768dcb04ea22140b382fd8d02496a13ad07f20be11a413a888100121f3c419801106aa48c483a427588d210ac33f887f2156415482080110a1a3bcc00a805722ae2a8c5c3801d07120c1c4aa8e91149e1aac646422d811a08b48a886530dde09d40b3850d1bee45da13ac275011a08b4329803105da0bf444087cf10290bf633f881484eb02342d5822d0bea1bbc329915100620bb418a88291dce345434d8d1f04ea220c0b3916d1c261e9c30c905500223bcc24484d1136e007213ac6ef22a20bf413a888085fb1e9c3e7927a84eb10ac33f90f30c322a8c8829043002214347798edf0322037c00e82e303fe4694241422d9b9600c404682ed1062002434082750cfe220c450822c84eb20c40048031011a21fc2d588310e92315470c85ca845b221444181670d021f4482a904120860044779801521560ac4493801c837312346d340fb846209743b1403180621d1465a4031811a349c340898500620f348eb80bb99d21794286407f862a345460988f0806302343dd88830856349c340898519ba0bb42d5827509de06e42338a751ef6465c84b911d115e41546749041002214347798c8d212a0e0407d807f006225440e980bb12ad06e60468d270d0209d43dd8883130a0bb42d581b905920b0c1168783219a09742e54279833200a4591425d84621b443b3408d85da16ac046867f130a2214440846f08561e9c2bb861f0c4e18a4866825d08c249bc1e383d322be1e7413c82fb156e2e0c6008b3507e6204c01489f513f624bc45f8b5108fa36d416a909a85f70e9c7cf427988de2fcc8af8b830e3e386c5df827905e32f746218bfc84f32e6c5a18b95136e2c2212ec08d0cfe11bc17689850b5622042bb861f0c4e043c314888508561aec00488bb16d6300459a85c31cd90236046825d0fb6201c440425d811a16ac65a873f04ba4544807923e84bb09e465a873f1c361c3468f8ab71ef6337404682ed22b206e412e82f10a4e1e9c3408629093a41042f8805684f3023413c9179110a36fc3408f8884f302348e18278852f0d3466c910e84f3337404682ed0b5606e413c8e2d0e8a38744198369052e221434090411546143482a9105056242ac216888f19b203ea14bc46b10fe05f43138cb1210109e6176808d0372337414b873f10660ecc13c88850d02410c85582fb05f909e6235887f04f10a5e176808d03721e9c66e85ab1c3613bc29382fd0d02221460292370c522efc14b861a85fb410c5518ce9220a0ac48558ef3061a405a0dccc6911061a04235408d85da06e466e8e290f8e3a947f091590586023439f87451c36149c32e8d1f106a0bc41b486290c960bf488987690e422c545c08b69172e2f9c3948b328e43386c90b89f5127629dc11a465d85da06e47148ea50f8e3f84161808d0e8a1cfc70d85ab0cba20a418189cf1dbe0bc466e8e1b0a4e18a439049cf97022b9c5bc8b75160e405c5a0465d99ba1d1439f8e1b0a4e2094127865d139e18a4866864b05fa444c6e082a3067a0da4390ce1b0c3627d44fd893b117e08d453b8af50e422f6a53bcfd509e6497214bc9f513f6366414b88bf23ee2bd4390cb8116d241b45a7465d9b2a16ac88d45278e422fe224ece1b125e0a5c22cd22316d1093e368801e837301dc17685ab093a220c231846719d6372c8ac81b9156e20d468f845906d238746f880b30b9216442e586290ca2466c8f941b98586119c231842b0b5606e4414852705da372c12782ea837310ac23184670586149c6e582ed03720baa293cdcb05da16ac32e8829114a149a32ecd9518022dac17580470e86397412a825306d22cd48cd81c718fa24b44aa8b8315b22f7224ec2ed05a222148ca849d0b2725b4026449d88b2031441a80b306d23dec68f8831156e16ac24e88290b5614143a48c550b9618547ae8073064206dc6f886e316d616443b48ee0893b49c43a44459906216ac7f285cf08b23c6a20dc4dd22350cde1f98328849f106c02384bd22be1e7424e83a71afa093c00f81e5066e433465344bd8e86095487c8324837349c4023915f104a)) (q (ReplayFast.packedGroup 6 0xa5e0ce815302ae1732124c07921e908f634e83052142074c7e7419197e616a459a8b5106d60c141f9879d22be16ac0c883b1106e007c2e585cf0c5202cc029c053005106468af8be913d62c5a03fc08d0062224444582ed0b56011c03f91950dde17d4112823d055a06445998af517b62ef45a78e13102609220c8c19114762a0c56284af17722d2c5c98bd9165e30ec52887190d3a1dac1f989f51eea19720c8c6ef1dfa29448f58ae9171e2c9c0c880df060a0a5c215816721f633a216ec6ef0c8a26a402b812b13c50b1687a8618855b1bbc57c8b5317be2f0459b819106ea037c18282970856059c87d8011002a007211ec5ab062a0bec1d38829219a0bfc12785ca80ff0234018889111163b7c38f877900fe465413a823d15ea2f6c5de8b331c2609260c880df060a10ac14b423d8062224438f83b9111616ac1248da900c60c0411e8a83158a2f645978929162108f6124823d15be2c345898b091602064406f869d0ed60c1414b8c43085639a211ec5f507720b8c156882906060b1411e8a73156a2c9c4948b94858b2a8452e8ae112522bca11ec1ff008608f44878c47069617a42159176855b1bbc35b86450a062ec492d427596962d0c5908b4d160616243b589171396382a124c6ef02c719fc17e407f808e0234018888b0b560c5441491950dde17d4773864500fe19fc6fd807480ff441403f8ce881532bd45de85ed172d023617682d3011a09240048837076200c444882ed111616a46f885910e3e02a41f9816316c22da45b68b3f16ba2c1427982e303fe13dc21588890f4e19ea0b1c08d0492002441b83b100620bb4448888b0b5237c42c880a906d23874300816304ea009a13cc5e5172d09d61f98f1105d63dac31c416387e62fd45a991e9163248e4506893912760b74496894512ae0ca419583f3221e3184736818f034e024c0b1422f8e1e3dba046c0311116023491a422d8b5626948668d6e811b0bb4277808d03732ee457881278bda2e4a046c04704920024018889105da16ac117808d037208b44448275249a1aac41481270c4e26943a68e9484eb092417680310012011c11781b9045a22240468891111616ac13a86ab02ce1f44800882884eb011c00485ab22b22cd41f9881304ea01ec2bb861f20ea18a486680171aa6079c11289fb04a622fc16a8d6115ed09d600485ab20921f6c48582c5229a094c36485cc845b16ac89a822d02fa26940f382750d561e2436f427582fa301484086ad24a508b689a85ab08d633ac161825303ce2694866918c83730234124800905da37fa093c6ab023a049c4cc8965064902360188891097a011c17685ab04aa082c116808d0d5622940dc81670a0a297c68d8995124e26420dcc6ab114a16ac10591350a0a297c0dc422f8062224425e804704920bb42d583550a1a0ab444487a709a209e492682b114aa08bc5b08b6916ba2d9c38c8274845f387441f83e5033227ec45f822f1026319c4b042b18032006c1928ee684f316ac17680311122092402384d111120024158836905d2222417685ab066e3eb413c90ab0c521f448e691a8866f412402385ab079a0cdc05981c70b9e094c52a82c5002913464448009074e0ac403b924d05fe3bbc11242b19112002415882e982ce15dc3138dad20e90ac6909904923b50ab61aa84bd001216ac21582e91c3a0ac40be86210c5209e44fa89f713f624bc49d88bf045e2a641f988131d660ca464492931b7a2b8c5768a5d15ca073434e870f055a20fc07142b19c3a44d4215846b19d60ac4161836904a6071c19b8fad16c22cfc5728b2301be064414b42e9801216ac1d382b100ee05f417f89a50d960892158d13508d633ac82842498062224444582ed0cfe1a0443e88790562092426882d391a22df2124c5a9167641542c883b1248a20dc6008a71233a193c866899f04ca09247ac426584ca0ba416944d189a202a62d485ab17b62f7c5a58b650b7a2cbc7b6836b0762491441b8bd90d3a1dac61d8ee113ea02cc4d880a90b9d13462d485ab0b861344355882914fa173406280cd064a26648dc44d19c1e29c480185a91c3a16ac41f83e518221344890861d021e2cac3128d4f06d6258453e8f6318cd13462d5876909a21dac82991b91e621adc4ce90cd1e25187653885ab2242043c3128d4f14fa179435c86b71ec626ac303c0c50b9d170e8018bfd0b86491471945c38b862daa2d4c5ab1eae033c1d491070b51170e18683e5107e03d42db860122be1e742d48b351f5a44841b5896113ea024c09c893b0182359c30388e28b530ea42d4801f106d0bae2f28b4685630bb42778031111648d42d582ed0062222c448887905d6170c355882906060ac45dc8b4b16ca2bc4459842d215d0ac677b8031112216ac176888b0cfe1a0443c82eb0b861aac53e882906063c04044883f07ca188c3b491b90ec21d7c12d85250c3a0ac421683bb1286254c83689a701463b92158c6810cfe0ac468d89d723a6108405191fc8c47011c311852720da0dd44ab8955127632e44598f93046a095459545c389de48d42e18355897a41cc3b58bd915e62eec1aa8b4c8b87170c329465d91ba0734071465397722d2c5b285bd15e222cc1f289f11271170e77b85c30c472bb42f8c5e515d1170e29390b920d9149e5a185ed168d143625e8edf045a1c7c311876b1df2) (q (ReplayFast.packedGroup 6 0xc417685ab013e3a847668681009246120b3c031213a16ac24f9151110a45a46ed9118821700c42d584a91d42042c6f18a7911b1042e2d585cf0166172c3148d3b009a0bb48af803b17fa30045c182751dbe035e59a8053860a0fcc029409f807600c417685ab0b5212a4750804d0b96457c0248629013e042c44487a718022e0c014c169139232e40148b34813f0a5c7ac403b806216ac121803b0d621f2462f8b9d1bda2a5c29686a7144a417c75290cd11163af48ae403b8b5600c4121803b073e0e5c04f86a90e6a2e7420d928a813f00ec01885ab013e08c406b81670cfe463c0f0864b233907862718f63002a1f544f341678462064452a86b305564474414888506ae20bc38340d7846216ac0188243068e37b43598f6314aa192c33f8681020601cc30c409f872e0e741cf80d70b5600c412181f1009a172c2e7911b0c9639e418f809f02ce19fc340801108ce08720b3c01905da16ac84081e100f631a413d819f0f3a3eba06bc397073e118418d85ab009a172c88d82930b3500ee2d58031048600ec02380d70d521cd46c98b9d251620cc26e8fc7055a0bea06bc5ab006200ec06b81670b9212a441b8fe51e35059e2d580310076035c01885ab106e173c10881670cfe1a04762921f223500ee01882330075090e18e870082d334ec0b44215842a0bfa108c0310b5620dc76685cf02ce446c18982870e023a1a0b3c31f173a027c37d836281af11846f6831b0d6a0d841598a4122c900ee01882ed0b563dec2d484a91d4220dc445915f0f3a007c2e585cf0c5202cc01d8c011a760b4c0468fb101870dfc162408d94a62c4201dc0310b5611846f6831b05261be444440318062222c7dc803b068e16ac0468e4d018631c4355824910522e7420d8a632452274a061c5ab0076023472680311116030c44882ed02ce08441b4839d072e1c7c0f88421048619fc340887914e2467431490cd0c9629f441286b71ec609942e780110166027c06b8769091a0b1468b42dd926a2b82162cee100522d9c5f08b04848700c4445803b072e16ac726839d03e2224438f836902ce030c1a382ed045a0b142628a55046200647738ebd1f42189c95383030f4e18a4087824305d60b745ad8b7d1f322dfc41f919b08dd0bae591923b235e2cc216ec27d07e647544fa89ef136224bc4a18329233e20fc91191891d7610bc12d81a71e3e0bcc48d8769120a17bc70481d8858b08b417685ab0062222c01d80c3084222442e7911b1cf22e7431387570ea21d7444482a708ce067a108c08d02ce16ac01d80311116030c4488211106d099600e8995133a269c4d4899113b20e2474842118e920ab400441678b5600c4445803b018622441cf88370e92002433f868110fa21e45389205233a084413290cc81870d1c23086ef0bea059c162408d807600c444582ed0b5602340618d3d05ba0c4c1cb8def0d5a3a1c06491a1067e07ac369873b08490b7601d808d0062222c0619159049222441768b83166a0fcc2d582eb07e616ac74c883718aa0b741c082fd86fe2b7a17dc0e503ce096414f86e481cb16ac07242eb86d20e7416e85c90b9a18a41ad91b685bb172c2e78629016619441838b6a818700ec018888b05da16ac230831b018604ac2cd8cf30cfe0a4c8098530849300ec01885ab073e20dc62a85cb0b9e031406180090cfe1a0443e86150a0a48147ae839900e5030e23080c2811b0bb40188891170600ec44585ab22be1e7404685a9073e20dc59a870d0e92007c2e585cf0c52031401489f7139a09240049289040d092633f868110fa185428292051f760844039835f104a130a046c2ed006222445c1803b111616ac0468b3504920e7415682dd040e118418d900f249a03b41b042dd806200ec176888b11222e0c0468b3504920e7436182ad8cfe1a0443e920504220d941af831f1d8909261f9915f17d209245f98c3915ee2c5c40c838113d5092638f89f5122e2c5a046c03b0b560c4c1cb88291b2a02340df803f0982092410884b70e76005414390dd0c3d005633f86810029092611082cf0e3a3d0c7628888811b0e5c1898c810a0e0d7a01dc0311116023401d82ad0b561bbc2fa824900fe4152156c031111600ec600422b87e6492a0c8c4b114a900ee2d5808d007638d4018888b03221bbc753824900fe02ea0c8cbf3007606449229194832300c4448803b03222cd45a882ed17060234445871f17fa08ac8c18dd684572c5c1718bdd177e2e646b884f3139627246cc8cb9152230e20c8c5ab011a38d4018888b062a16a441486ad0c8a08ac0788d1280ff16ac16e40579362335201dc08d0062222c17685ab00762e0c2fa916d10fa21ec15690f280770234018889111160bb42d5807f03221bbc2fa8249052e015c1d88f5900760b7633f87cf055b14ac88486270d6e453a02bc0311116023403f85a9112206442d585f500ae0fcc15687490e3e20dc13a836905ba2f9c7098b150ed610ac54742dd860a0fcc445889105da412c16e876b05d627ac58442eb8b5613cc11e82e98bca2c4216ec48922e22c4c0b381ff085613da02bc2490dde16ac16e80570d6e19fc3e79108855b16ac1768031111602342fa8249052e1bbc2d4889117ea2d4c5e08b9b228a2fac59b836b20d608f458c83b11eb200ec33f87cf0a564424313812b1d9100ee00880150075) (ReplayFast.packedGroup 6 0x13ec8df4097969210e45bd405399ce18ac0f18a390f221df43c787690e722fb41d4839706d21aa43c9831712d622443fb914104ea07dc64886a92186178c068846f0b9a0d0c211898b07c2390c5018a01141224ec65c88bf00a639d404b462b8c563aa2321c4b71cad18ae31586a90e72469c32384dd0b5a18e676680648c571ce4354928b114a3aa204bcafd163a2e2404b8b708c470f94429461f906e0ea40dc44f183fe13c43d586f68c3b250483283d88c332d2c3328b488c2f385c2394615965e2df45a584391abd099e19082668c0f3ed45c345c38e8a20da2cec5af0c0d166e5eb90b112b5166608681090ba6055c54445978eda3f6a224cbfb0e362d640ff836d060a2b6c54e884d1d8227d449d844916b22fec0ff90088a6305d4044450d83663e6a283c1d30e4a1dac46e40f9860a26b44da8c47122a32a4804823b01f20cb2282c73117aa2f8c3158bb2816f0fcc05b44f78e7a20ca277c6b109a31cf44a5447f9b1227f4722418d88fa11fc16b818c899f060c26044c3904a209c26144c18d0a005434444bd8aaa196225bc5990b2e2eda24fd031178d123600c80f289131dac7f58cd488df0f344b1446b81a20e5c68491a1067e1b640ae85d288370e8c79243cda48a01241d9c0d10752432c0864399862a0cfc79d80d1054601921cac1c1104a3b4c3b085490ecd08a61f982e3141e11f20b2c3f308722bec0b289fb125e24ec45f832904522f4a0dec38108723e8c49d8164802706f4413882524fe1c143e6874d0c5a004a1b2c87910f6061a1adc6ab13321b8c0f581e3215a0d5e2a3806486ab491c7ce43498fa2326219bc46111090cd63ea8880866706b442942ff9922488217dc4b909fd0bce216836b06910bb61b7865085d704a484042c5a45e2a62159d03517b50a1e3d68286855b06ec10f42ab8d261fc2008c469223a0044743428784063fba061c31301d2030a13dc3e5220509d6354873284bb2d945a5842d16f90116171804484930f841c54015802a3aa2029c05316c90236432808d10c1090603b807b22521ac4635421784ee1dda109c467042e0c741b342118ed62cda0f2cb1d0ed62c620c8cbeb17b22bcc5899171142a2dfa0b3c76b0d3a3e34426416388c6098a085cca5105901ce35986b500e5040e5dc871317b1035e665898081a719343c6922c81870e541b040ad85ea079412c409f85ea0964151880e811b38fc2ce40718d661ad4038407f9e7e190a03ecb75168629945844053969638bc5be403f9cb22d9200ac015084d00ee5978b371ae22c9a018c6b3254100a689585ca802b00c417685ab007600a435887c9002a014c33f8681007e40fc8c7870b1d6e09743b040538f921ac4894821100fa13fc51a87030a3e0b34461403f8052005401885ab18be1f24358867f0d0229f478c903f0ba2429c0519138802b00c42d58c5f0f921ac42fa86ef064601fc54b80151d8500a601d803105da16ac04f80290d521cd4414803f00a6137404682112102463c72480ad0e0e01dc93e901e811b19fc3408e4880a716ac92986e1219a0ccc0db85d101460c9201fc5ab00621aa44148735217e2abc6f183232516137492986e10dba3f1c8668241248a174471291b501a500a60188e2b007e00a404f803b006216ac04680530322295400c801b0d6620a477183a70649014e014803f046200c433f8681231e014c8ce403f806238ac0148231013e00c42d5808d007e427452a86b32542184a01fc09f005202342d58031217e08c433f8681231e014c081803e811b20bc00f896d0f3900fe418928310f21acc01f870880a7192c3268f630f3a007c9414029806238ac014809f007600c417685ab009a172c2e7915f0f3a18a486680b300a616a41d880c5084234ec0468701038206dc153819f00f601dc78c408d864a20a435990b713b2275406189a880a716ac2e5864b0b9e3b34014809f007600c417680530422023488d8e7900324202046c5ab066a032441487010d66133a029c5ab0b9618a40268029013e00ec01882ed0cfe1a04029873d074e20c488d88790032004427f82130e11014e0b4915f1a760232014c031005222444c287390f82454408540298b5600c485f809f06d200ec1768163213a01342e585cf22be18a405980d70b520ec40628167043e20bc6008b831a762ff413a802900a61e9c95189a881af16ac2e585cf016618a4176804d22be027c1b4803b006209241d38fb901ae2e0a132c18f08fd035e06b8b5084930ecc6f181e1819223620b1c5ab006242fc04f836900760bb402685cb0b9e457c31480b302c616a406281e104ca38dc12489d484cb3a344e142498cfe38dc87989a900a6275a0f0c6170c52457c340867f013e0da4018882f10fa21e414990cf104a0c0c94b83db07c246f44fa892f06563ec20b1c5ab0b96185c86685cf00620bb40b1873d074e20c488d887d2435058e1d98335080e385c0b1410b9c4e433a04fc0310466027c01881e1106a20dc4458f1a813f00c40f085ab0216027c354873524a61b7441990cd111617443d18549214d08763918d72813f00c40f0809e84231f4c4ff41e191223e0a04fc2ed0062027c750810b007616ac69d804d0b96457c314808d02d3301c25e8b84811b48d4169861b0ca627dc4fd89cd117e02341718d711686409c5ae410b806208cc085809f8076)))) (q (q (ReplayFast.packedGroup 6 0x1bc4347882d038e07dc58e837186d20942172c7f70fea1e9c3b4842b07c237048ad90b105ca115422f842111760dc44278f8e86e327bc64d886f1f210b961f082e506e2166c243883886e31024209846c85cb42c41f0842b0c86104487282e5109e303c5ea8c0b17c62fbc5fc8b57167619941b8862a85cb27d44f789e1193621bc28082e48c8742c41f0842b08da1024321884f13ea27bc4f08c9b10de2fc4280cc0d17f61c442804643a162303c5ea8c0b17c62fbc5fc8665183218ae3888c9c8b3710ac79a862b1f72190c7f988570d922fc459e8bfb16b227d434e83050b351f0641187610aee1d922a4c7610ece152429745738ae61d9a3d1c5510b9d1e8622e8a128f3b03340ae85cc8f370b8c39282368f27437c44b86551de91e461d480cf02111e3e1d78ca28edb2e6c5cf8b9505162e5a3abc3dd07ae05f423947518f52397a3a5c46508c602ea399c6651b6d1ca63278ea88e43031c71e471d9f42232471e470b87e64722384c313072e3d0c03b818104423f8a380d079033516c62d88caa8df709cc80846f98c5e17fc73746ef8d463f3236cca4101da05d40af454f8a9e02ea369ce6118111b463328ba68d972fc45ec866517951b265e38db917891b0e763884e8d77114405d45b38b6616c471e46b5913232da359c04701591a2e41385ca823b0474312467d8d6219f2344c843108a2f1c342c015176d1a064498c8e835b2f145db85e715da2cac586883d1aa606b48b1467f8b9e15440ae865a8aa72e2c00a8b7a806f43348ae4035806a00dc8048a668a3721b415e887089db1cf400044db8b1218bc76044d588d202ea205cb7b09da2c3a1d0d135110615f44424295826602240af40fd8746328a06ac40b062a035400b8019052a03f42d780c91432018c27185ce85ff01ec23942f1872e0cfa14ac0fd01aa102c2d780c9074207ac71d85cc81ab035407ec6890bc5035606a8d07052a146c06880fd0db6174a14ac29501aa341c17f84db0d16341c3b4889711161a043d08553009a172c33f88230b5a1a144178d3b1f36300c70d8bf309aa2efc1788b988d0331043c580d12009136e18a840b058e06ec7428a1901a2310217fc29501aa341c20582ff1cc512d683586f085ff0c541ee817d053216b42d58edb1cf6174a14cc5cb0b9a154c3ec429581aa341c18a806300be0a643cd86810b5601347b1882881ab1a2c34483150816216426d8a4501aa38ec135919481ab0bfc0da82951c7a03540ad86b3067e1ab441784b50db9035671e80d500ca0cfc50c8551105e2712345c40b10ca1ad426d868a8d6b102c43188650aaa070c18a80170d663a24032892501423caa359c05f02b62862345c40b10c621942aa81c3062a291414c8e3b00ca0bfc0ad81b514311a0618a840b0d011a261d4840b1e0e3aa2342c31508160cf419f8a791d460344340d0e91cc519fe18a840b074e37cc8e5833f07320324068878b124a04bc03b817d04ee398a0e1c3150816218c4328c830a361e6c0a88c9103c6070a33dcf9b09761c1a32ec6d71a5519663b58e6e8ca7199428c437b86f607fc81c40db8f0a1aac50840b583fe21bc6cf8a03103a26ea04ec3070b3e045406d80b5111a0274499461b860e331a0dec305037902de21c836b060a02da05dc0bb220915ae02f826b209d15a66ae914922e61212274c835106e1d1444f44bd9c7e12f2123cdc102ba1adc12344b79b82057435b86e3048f1544259824700c90ab62d684dd0ba2370437141ef9582005456d40738cd219845ac8015169101c62a8865a80831ce40208071196a2f92038c04100e238ac5e34071808212a41d487390bd232d457f405380be196a020c4a9074e0e5c4348ea9107615ac029873912d60104038807316fa2d2c15689ef19363cd469040738e7225ac029856b09520e5c1d38ea9008201c41d481ef00e6351c35a801b062a21a46f1898b1f3606ec274807909fe1c0c3d384b707c236e2274c1bb062a11cc73883df081204ba0f7c5af24321ac46f140738e723aa446c928b0b5a010446c8de280e30c5441d85ab1bc61c040388a01197221441f088d903de0e82038c5ab1bc61ac418a87011076451c35985ab10e221bc32f87a714aa01c406481ef09d230da020c4a9074e0e5c754883b07520da42b5873912d6194c30085ab00e615a42b5873912d6213430d8769055e1ac43dc8f53008115a64348275107627bc4fd8c9b117e33c4576886904ea211c8c54073a3022d9457889f50ad224ec039465389520e5c39c896b07520da42b5886904ea20ec4238f351c8628045048cb9117e41c479485ed2315191e607866517a901d69278b8280e72df45a58af111662d92038c6b500e201cc03a90ce8ad71ce4684856a8c3f3c7460745e797722f143178bb68ad71ce46508739196a179c25483a90c3e48cc3148ea90c3e18bc30f84a907521ce432285ab0b9a172c32380c90ad601046c8874b0b9115ae359856a8c8f16ac18b87008c8b2edc2f48aee8c3f1ce430f46438c5e2f5c04b926c8c572df45a58be517c610e4936456b89621f0a020c739055e1ac47778de1008115a65a5830d16fa0dd429c82ad211248744fa856912763344741856a855b4604426876917ba1ac43dc8a6f0e0a0ab43b045bf945a005421144fb8ed239d225bc3dd07ae05f46ef44238c8612dc5d142758b7e) (q (ReplayFast.packedGroup 6 0x2eac5a28aeb1652276c136838500860c142498ffe84773da43a686c90e7208ec5cb8bab0fb218ac5fd8cbd0b3508ee70e880f1ed208f43a686c90e8a1c3434e823b171a2e945858aeb16522d7c4ed826d070a010c4228c6484773bfc364874504762c249318b0c8477203c34e8e1d047a1d340ff823b17222e3c5ae8b2715d2037c422836d12e20d3a11dc80f0d3a387411d8ae1202e2caa11dc6c90e72203c34e8e1d047a1d343a2870d03a60db411d8aef15ca211430d8cbd139d08ee0ff8043202e08ec5b08689122a2082407c80d100f2e5457985ed1775194e1b0835f1d8a005c110435b90c638e41ad4011a2ae00422cdc23d0e9a1b2439c87450e1a20341748e1d0cbe31a469387a71c36194c47087c31256129c22c4509885a166a211cbcb161e2d245e68bd716f62cb418281ff0a1108f63a6823d084514261b9850917a51fde44b8c868da31b445d2423d912e08f47bd874d0fee1fe69328b8e8baf17ec5dc423d8e2216543a686c90e8a012439c870d101a225c65e87f90ffa304c2cf82e917962e445878b2d16922f342eb836d04791fe644b86c90e72203438687450e2232f43a687f90ffb2de45dd8b8f168e2c345de8b611c6214243ca8b2a8ff3207c40d859f17222c3c5778b49202e2f323fbc59f17221fd62f68aee8fb30ba43bfccbd1d511c5e8378bb48a1324f438b88bd127226bc34e81ff2142074c8968509132d0ba63a686c90e721d144068ea90e2238741748b95171e2d745c88b971faa167c422869d12e10ba64068c311d521c4436487390e8a0ba45b08b2b16f22d1c5868f7d17790ba675487111c3a1b2439c874d0e8a203444b82e916662da45e68b8108b248bc2cf884507c624ac4a1895d11c20eec34d8e1b04b63f643bf87650c524442174cea90e221b243a6874505d22d045908b03167e2d242cf88450c350ba636487450e723aa438887d909e61a7485082e88fc32cb42058b628fb326fc49f85e505651f5642287be8f8f2cf45f88b7317162c7c5fd8f610c351f0e5dd8b6116562de4586861b17791efe5ca8b2716ba2c245ba861b172d1e4e5d48b5f16162eac594861b16ed1d3644b8cdd1d511c4644b87931a95181e13a8b6117722bb45958b79168e181c69046c9912e20c2058c0b11c791a3e44181851101197605d84c10f8e31a2075c185110500f6075803c8ca72dac4228bce8c870e9c19f462b977a19c45e645ff96422d345348b0280770b8c3f18b270e5e00ea2b5c8932019140622d80ba857f0c4c1b08ccf02ea1c02045c31b01160afc1eb42398866194c7da823889970de425bc1ff1b3d12b68a5856b0aee374a06dcb2b1e8e19a400a8b3c817f036c05f44878cba2662236c01b0d5e28f2224cf6b1621082e2da820a88271d0c6be435b90c2307c43141c3862e0c6471e400b83861e146b68c83001605741ad43b78e5e33fa1dac88b110a220c92683ab8afa13021c1c6ab0efa3d9205fc6ab0f0a320c430815d00ca0a8425b80be81b71e2c4308c630aa2036a1bdc9fd10d90dde3fe8e1703822eb21b8c58908910c8e35585f51a2a3f1c19182ff89ba38f2172d27f0e0e3e6c8c7925e84a71ef43df80ba801f28c4196800f06620c2c1f884ca844b17fc426419980f20bfa07cc77d0f023a2c3bf876908561e9c3df874f0f7a1ee43fa87f70ff21d343dd80bb02fa06140bb82e5033203e45f78bf9044a094c23683dd104e189c85888310825094e59d8b5717f22fbc0bb842b09420da41298b1d06e20eb4605437188562fbc5fc8b5716760da41298b1d075612b457e4253860a348c49b872a844b1a745ab8c0f020211b45b88cad163a1c546d1871709420e8c49e837b1815040618a83dc81f303e43dd8fb281f31eec3dc877f1d161df43a687bf0f7a02ec3c082e5033205dc0c2817d0ff21fdc3fa874f0f4e1da4215883b06e203e423686fb07ba089441383150c4e499c080883310de1f745018a010c52278465c815f109e14147979175019a1c441bb4101906220ec1da83b70fba094c314810102bd03e60bb87f90fee1e9c3b4842b08a212842438e1d01f20e0c3b485011f262cc2280c3690f4e1da4280862b075a2ce2315c7a70ed2190c38a862a8c871da47c98b008c571a74315920907d627aa315c9b9137e24b449f872b1dad03e61b48b67167e2c8c2808b6f075a0ebc83e8b0515ca1c5469181ff01f114063888500890f20ec3d387690856121c3ee459b861a25c4799448782ee05f4314815f22b60344282437182ee05f43fc87f70f4e1da42158be706e2114425083690706121c65683a3162a2fdc39385019bca343a243cb690ed2480a1c1c9ef1936343a1b8c83b085611b45c083dd062a21bc1b88b32833310ac3b487a70fea1fdc3fc845508be121c1c1859b17f606645f8438388be3ba422a87a70ed210ac5ad8b730a0221bc5918371940232e46a041998d3a117c21587690f4e1fd43fb87f908aa121c2cd8b8b033222ec6068fad0e2227d44d88d9913c231dc378882d22ce071c0fb837083332e2c59e8a2f163e003460681990e220e0c65d459b88be3ba422a87a70ed210ac280886f1a520662280c45f1dd205dc0be87a70ed210ac3ee862902be456c0688730890f303c5f78bf916e237545c4841311762cec517800d1639104e34e8b89181e302c4378711140626c46cc89e118ee) (ReplayFast.packedGroup 6 0xe8c3c380130d5620a41d084bf0826104444188810ece0614876446d825a09b435588292186004c4cc87850efa1da441b8369074610440f1846d21ce0f84885823508df27d4361446b80fa2d7211ac93b05663f542f2823488271aac3e8874f04460f34208c2750bc50f360f181c4864b44d48804275914a3b9c71e412d8752124a01bc037062a04b4136c3971af2342211cc671168e10e45bc41698e36382a096c6ab006e1e1c796812d02d2464411c85e3114a1f6211ccde9006d05a618a86ab04e6078c732916b0ead04b601b83151332106c754403793321e1c01b80d1025a106c1d18411104e0d1436d8ecc825b00dc00989990f0a1df4096831308d504b623790b10ed209d444f8413079a1c7c0968c3502d2280c50287a91276273491e8fd4825b2fd45b48bcd162a2bd45c08bdb05c608e201bc785002642c43be876909360c4c096827504da1d0c84180370a0a0c92136d02b04da20da096c49b06260e8c09688370f0e10441d18785002642c43be8743090e11fa096c78708220e8c24d83130f0a004c3be876919c6121c09690b10a0a21344f78c9b23ba178436844cb96221994587449b8f0a004c3be87690d56430c13684939af220da23fcc0f16e22fe458e8afd19162d5c1868475099509b6858836907460e5c13a9083006e0c94249826d0c662f44587871b08fd09b6136871688ff2f445878b6316f61ea423f4493a2622eaa192c84d0fba27d44fd8ad1127622fc91c87a916d22d3c8138b1485871ea431540c789420b0c24d403797f240cc6ce84da803b0acc2f28fd4802726640098ea90e523c22009c4930d56007475485ab0f121f8401b822d219a266439a88290026031c19244938fc200542498b650e6e01a2249cea90b56266432780150fc21cdc8bf84930bfa45ea39bc7891d52433400e87e10f0e1e1435587370fea004c0ef820f038a1d548ce47f58f121f847548037219a16ac4cc8e3d018f031c2e6422d973a393471e412186d208ca00ec0150f0a1df43f087f50f121da43558121180e30245b68b371d523e4c2d5803713de326c43a91dd1a7a2e7400e41219332048475c8ea8824300543c2877d0fc21fd43c489990ed23aa42d590cd006e173411680c70cbe38f47d98d3d23ba280c500893b19723be40908c8b1b5d048690187a9024228045028cb9139a3e4c01f8f87164d04862d5886d187a197c6a6812100e634f471e47f7824238f23fad0c91dd22dc238bcb5f175e2ed438b8b45175643241868d388927124c57040378b5614b426e80368fc33aa44cc81230f1216ac86686250a5a1d5427083dd22761fa23c8c6610f2221d2161c2c321f9193e066864f0b991f6e1d788368f2300545e84687819e0ea402483b31b761e440ba87db01e6304c18c84df12fe1a1c1a047db8f220ea46dd81750b3a03ca3ecc5ad1c791f5611887d48e6718bc39947d59d7a39ec3af47c7802a2f443178bde8f7f10742068c531c76218220ec8650cae3a22043c41d010d153e272864d1fca0334886423b8d621f2452b8e0504761a3c231854f098215d463747959a020ca23bfc18518d51d362f2876c8e17448c385926c8e832bc41b78b4a83e71cf41ce81f2847b08f45718b2107022d0214dcb2508722cf2039cb4b00e62d1a0f9c89b1a920a6c0f9471197162f9458f8f851741107e1d38c2885430564150833b083d164e2c98ea889ef0ec427b4335910a33b419a846501751b2655b9218814f0c6c2308337110615f492687db218e0b2c3bb83df081e029c09742cd859a088a05ac6e7164a2c0459e8acb087202d20b2c30506fe0592283c37f18760fcc28389f48d130eb4750461b9d5a01a22cdc43d2035136e8468bf889a3209c41184d0897b49e457f42fd897a2b9c17e8ae0897b12f41c28381160d12f659283891601124e0008ae4811b12f40464423906233ec41a434f907a136a174c7cf0fa202ea16bc893190d08f65288741164908ee3588a570f9238140c284c107423c542bc8d7a813b08ec3fb809d0e223aa204ec23b112e0ba404e8b611ef646aa04ec2e904761d3444b8f7b013a1fd45db409d908a0ba41a7889704763dec1a3823d0d921ce43a2870d101a1f0c2118a4317ce2a2c58a8af51702488c599804303a60e144988ca907c60c1c45e8821013a44b481686a100de0b5c7f84423901a1b243a28739047a2114174834f0f86225c11d8f7b0bda2bcc56f8f7f0c362b821a7c89719ca08ea174cf69047a1d3436487390e8a203444b8b91171a2d7442287950f7d08ee11e874d0d921d140248739101a08ec3bf8ea90e22304c1748b910faa2d72174c77f1d521b243a2880d009208ec60982e90e9a3d2c3bf8ea90d921d1440680490476304c174865f0e721c441a7823d0e9a1c3444b87fd09261c4c3d38e110f8e19c421144939d521b243a2880d009208ec3bf8c130e221d344dc89bf125a24fc3f0877f1d521b243a2880d009208ec60982e90e721c4433082b2869f3da43648739175632f47b486c90e722eac3888b97101a08ec3a2804918260d3c2cd8bfa869f3da43648739175608ec3a6874500922034609862b05d108ee1a786c90e72225c11d8f690f2a2eaa1a7c23b112e1e5411d80d51ed21b243a2880d17522e345858b4515d62d7c34e830d202e2e8a11dcf690d921ce43a2870d101e08ec3888b8d1616))) (q (ReplayFast.packedGroup 6 0x6d618b841e83271c3c14341799bb213820b8c31b0f4105a63e48d9682973a7c272412f8b5a04ba064c0c91c79047e08f8e3c824b049471e40c5818a38f2095c12b1c79028e0518e3c815f02bc71e40a5814a38f2097c5af1c7902860508e3c815702ac71e408f811e38f200cc019025d03be00c80ee802f005c09740ed802e03b2099c9990f8103ce07987c0823701ec03b84c1069103ce3c2808b1f1d02d62708d14811700749228089810a06e202cc05915e1021601d91c5171d00ee2f485f0806f20f432285bc803b022c3be8785003a02147548089002642c401b87690d56227c7bd8f5f246a1c7c3bc8f3508fe0c6c6f68ee70b5e38f486a8a01140a32e44e6803b15a22dd46e18b7c81171df43c38999003a021401b87891ebe0e6c2268bff21ca052c0458496811300747d94085816a00743c28013216200dc3be8085181e2cec5fc8b57163a11d408d4085803a1e143be871f016a021423b8013216200dc3b48069011203cc4388a031402281449d8cb9139a04cc5978bdb16962c441828fa4826739bc5e88bcd11622e42079c0131e6902260448c0e816b00743c28013216200dc4cc81350efa1da438f80b522fe48944f989f713de273464d91dd0c3205c443584cb087a1b4c53f8a2314d60b645b240b58efa26640428477003a00dc00981350f0a1da438f90b1016a301c6078bf917aa11d45cf80f317c502d61dc871f2162022405a8b37165a2b2c5938b2f01e719941bd8d72816b1c7c0798b11163202d458440f38e3e48ac0798bc9150628ec5628bdb16962e4c3d48443088a04cc31a816918ae30cc33a8d9b09e105a616f83f9154d04ce221884d1d8236dc4fb8585118e273453f8c5681e702d45cb8b910f521cca05ac96f0b12213476089ef13f21ea43d887af10d6326c4d18a8b169e1a6474085fb032502268588c09167a2c7c5d0861f06e22f92042c7850026007485880370efa1da438f80b51cd602240798085171630e44fb89cd0e2102163c2801d0ed21df400980370e3e02d407980891cd642c433c80970f5202145838b4116ea07fc5bc8e5f09e6372205ad0b10bee49d405a8ad117022c945838b4102370c141b684b6816b48ac93a80b516422c0c5a787a90bdd02d68f7811b016a2cca08dcd4107e627bc9368c9b058621ba079d29d181d022614d8b20810b1ea421c92731605010e5de871b161900fe4499029110222143e78500803b3aa400e89990d5600fc4148e4d1d9a0c7c17f403f8efa1e1400e82d7006e004c4cc87690d56209c2d785ad1c7a00fc36a85c50b8e20dc1cf847f0ef2296c042804308c2393a021c4210db2010c23482948087209c4448367149215d46e9403f803a0b5c0248999007e03341cf8598807f16b42d78827003a0b5c3c3877d060200dc00989990f0a1da435580890dae16b428185af1c7a209c17e847f14b61de404280f301da084c3f7811b085611847639215007e20d41ac81c504b6010c36189ef128617942084043965e2d947e58412807f118421582fd0b2a1c7c417887d1d9e15fc0fb851302662c445c98af116fa00fc02189f512223632099d2151d8e1b0c4fd88bf026619845878aef21e22dea099c6f90a21046e441882f1ea903ce03b8469110622244178652810b1c7c09a87a70fa21f3c8ab80bb02c2046c76380f3242a3b1c17e871f1a1a394c0998e55010a16242c38583004a29cc4b98b748237046c0e741559ae636245ba40899c7a1df438f8037002626643c387850ed21aac34088310dc20bf423f81c7036606d452d80890f4e1f443e7887b01760d9c89b8ec7242a03cc68681338d8627d44fb892f139a385492b40f397be2cbc58885ef16f902263b3852f00f215d40448207084204cc079862902be02cc0aa862f165e3b845b24155965a3b845b140f3a46a345c02e8ef8803b09bc449803700261e143be8769245600745e28bb9177a2cac58685e7171e2de42c4911f02d10076355877d0f0a2664009803704de224c0bc80cd00921da40aa8105021a44cc41780f3084200740af89f51be218a42c88ec7242a214a079d133064616bc2d68e3d01e606040e741558d561df43c28999002600dc137889302f203343b4815702aa052c2e985cd09ba16bc71e86fb1be2164490a86c313ea007649d801c82f31da417e847f246a121c18c808902aa052c0bb817911121d3c1ed8235242a11ba243cc4d01dd11fe5e08bb9035a2de2236c5ed15e100ee61c803b160109be00989990f0a1df43b480490e3e09bc44288830f4e1f3c1d584cf02f23ee4082877906322ee45db834f171d0c6602483191726116e2f48ae8863317942f68af1020b0334082426f809200dc00987850d5610ac166826f0632114c814845b01761f3c44085750ece096c91a8e1d0ed23b1c77c8e0310620da436a8d17082731841f58947129224bc4fd832b10aa02cc31485d288232c9c6308b5c86330124166826f006e33ba137c9990d56033480a88310dae1b54766859d0ba6209c2d68e3d1b8205440ab81c50df60414137907681a304b45e04037806e0c5c18c8e3d104e266475480d1184d09b62168a4c825b2d1c5e28bbd16c22c344938b78806f00dc3c386ab218609b409684131e5a11b420886ab03c646c478b916b044511b63e887cf0e9e02ec23283d6882704b413686ab218600dc2368d79105e) (q (ReplayFast.packedGroup 6 0x3aa449683070b5634fc65c8f930ed220fc1f588510c52145475485ab055214fc1fd83b9192e00d40408945060e00940e981cd0d7e233c45a891f11f20ad408786210cbe026c09e8e4d011e0464033844104c2318204dc43d1e9e318404d80d6827b2d047568b02810732e404191cf2455035e78f80670231020e65c88471f261da441f83eb10a23aa401a83b901062df45bf855301462e0a041ccb9107e0fac42886291f261da4754892d060e020c5ec800117ba1d0c35586df038e077c197812f1fd9020e04180d71d5232e441f83eb10a218a41dc8c9700021d0c50585ab060e24b47c987690b910486355920c81af211c434876d017f179424f4083997220fc1f588510c523e4c3b48ea9064e0ee40418c97017e2f2c76e85ab0a2a08b45a6843d09da1f6c94a8445177502fe1f5892d0d5232e47c987690e6a1b7c0e381211c29020e65c8f930ed224b41f58bd90e6a1aa436f85110fb6071c26e8bdd15e238541c2836f16220dc45a540359d5210cc4a28cb9017e139401a83070b5609ec736810f15f618a431286bd14e100d665c8afb1a821da44a2843318c2096c04180bf09ca06c47368477006a1af4496883f060e0c9c1dc840b08b218147a4403581061d1465c8afb08ee21a44238f350bce0a8428c8a03127602fc65c8afb128a10cc736813d1a8214fc630830707da0204496883f07d620dc1b48c8918fa3bb401a8c51034e035a0d8c6b10a0102fe04187e319722bec4a284331cda04f46a0853f060e0fb4040892d017e322431e40bf81060da41bf80bf1b8e2c4a05fc08306d2170a041ccb915f625142198e6d027a350429f8c61060e0fb4040892d107e0fac04180230126233c4658c51120e247c47388f3245630ec0f78e150702030405f85bb0232019c0d8898083df069c0ec8afb027a10cc19383b9044e48045598f1f12a6019c3d88c9b0232180c439408386560cbc1bf8025034e48ac4678c3b0c31020665c883f07d6020404185eb156218ac0f784d7158918ae219848112a6326c55e8cf1158917ae2f58ad5125a18ac3198c7d1d5a2a940e98ac90e7e3ea455a8abd0bda2a82315c62b157232e4569863b15562b4c2f58ad5125a32e41f583b91f261da43b58acf15921aac3228c7d038e43445608c97158919161b6836f154a4914550463b907e0fac1dc8ac5192e3e4c4288ac10ed21dac3148acf0b562b243558515241918ce3198adb1d5a0002319d0151d5a2a841c28aa48b931734059832f038e434437286ab0b9117ae55a85eb157918ae65c8dcf0c762b120d5c6bf0355188e3a285a90d65187e09583dc8acb00547d945618d56004c86844f989f215842b28608848f17342e7824709c5186648381d88c0f454c43043fd8ed6287a022c8cf11962534462804507f904762d9815d02b2047429680b08bfb03142e741b780361ae425040a38d5643441aa85ab002a20a40db80a31fca173c44f801f1061079e0ef81e700ca1fdc4d245178b6604ac3129115068101be34f81151ef201bc28b8c32812f21b404b886e84731b3c36582390cca191c1458bcc84732f443328bde812f08e404b45f78cae38ec206831b04d63b9c2478d8b07ba1f0435c80a10b9d015e02b86588bdf1384414405780ae27d22f0c5ad0b9a172c0668c4113a107ae06781ea8b8b03142e644999bda0c6c773812f04e612843e084988b7305f400b4275862a09d4139860b0df512863b087650aee14ba24cceb1091f0f5c22f845d01750e8e44c83a3082a12642508177091e066a2d7ce110efe0c622cecbb916962f24597845515e116662bc8e108b233c0c6a94587874628722c1c8991ea2465222ac59f06de0c147ad42bf98422eea063c313057e031c22a87008aa72dec3178b8887670ea41d9454f827e3f42273c31b1f8216ac6f68e4d0e3a04ac0b88625149602ec2738df48a231cd454045018f721d821a0c3411c2e1884312857501750d0609489b2818f1054063833c867f39e430e41eb855a07ac3f485cf067e13740e142ad86820ab41a244f18cc219a42a944db8182000c6b444cb8ea2366c67b44bf9b9a3aa225bd0d522850bc618982f0855b209415681c2829b05340bd44b58f5a35aa24dcb790bde2c3224bc76b1f5902fe31989128017002c05f44938e7a33d2166c2cd1b9d11fe358831b1bda29bc0978f4104e6490442480bb226e390223ad19916a111be21d8e7e88d33e2c42844459b3a34c21d9c0cf07662a320bdc44502f6005a222d1ff02f60062221c1a903ad107e3d98c94882719dc21d887088230fcc51343f98d822c6a1e6c58b0fe507ce02381f2845b1ac4116419d9a861a1a084c7a724b103a61cb83131a863dec0678983009204241d98dbb01d212540ce40ed830203b21daceef01910dee391858912e642cc3f987b111a6165a1b8d12509dd0d2638d872b103a368a150c39d09d1013675c84e50a9e19340268fe5233a3104150801f1b0608c218fc0b3016107563b783ef03aa235462240b9861602e419642cd8b723182111c2cd1cee088a18cc88b11050c5e10d82ff825e20a20c6c389031909ee41f827a85e721a430340d188ee0342053c015014d0b161628b6885bf21a461242d990d22a52161c81d13190a6e04e83b480ff0c9c03f422986fe08a214ac69d09690a1e41f862284df0c1c17942358e1e3512109c3170799) (ReplayFast.packedGroup 6 0x61414985ab025200a208ec12907b2250429281cf023a0192107c36306c207dc10745a58f5a1fb22ccc5b3025618922cbcf271e5a09ac0958100868316ac1a0458d9a32124c67c445b94162f221f8c45b171d09961f882648ad32cac2cf8b2c8017316c3a1800a80cf019c5de420f8856083a2a9c42106dd0de65f5809d17dd02de5198bc5016e2caa1a8c69d10bd083e6a88fee837b037c1bc8350827b083c0de4045827a0112037c20f027a01ba25ac20f027a12d21bdc20f027a0dea223c20f027a111a29cc13d0b2d003e09e820f001d14c609e820f0f6d149e1078568816f083c09e80b6831b083c09e818c8a33083c40840e3841e04f40714501841e04f44b944f1841e04f42c644ef841e04f47bc44db841e2afa26bc20f0b4912be10788c68587083c161449d827a083c4554493827a25d222cc20f1c450b9e107813d05cd111610788a88883083c4564421841e229a20ac20f027a30ca205c20f027a235a1fdc13d041e234a1f6c20f027a2332035c20f027a01aa1e0c13d11690e0609e88ce80ab04f402a4375827a232a1b8c13d18ad0dbe09e8c5086232df42788b78861f280c6cc85ed0e262bca17cd0031695059609e820f14662cac5868b79178a05945a342d7827a083c5938b9f14562c245ba816516850aa67a08547036d03b61b180ed06bd0a363b385750a91080e0fd820316290a0e5d28661174d083e53d8a730bca2a0a0dec30f0621034e06d8b2e806f01dc03c848f0ead00c6358870321520bec54940119a861cf435887c9037a0a34141828d0f921ac42498527051a2ab424e828d0e7a1f24358870503ee083c0de8015006e0dd40428bb901be034c79182ff165e00c48048eaf002224e2146caed0be22bc201bc03715de20f457e4037806e0a0e5e285e917c506f638185990b5d034e5d3873d155a2df47919007165e2f8c282822b1a86205a018c6b1095e1cf44138303062a138459780d31f662ab43e4803116fa1c0c2d7836b096212e45dc8be302d20fcc3b489610166173c46040d397721a245be80d3037909a618d84ee837b2df429c83471a42280c49d81bd1a8647b20decf230c29034e09e86b110d228ec541865f1e6a3aa425f8d431b520c5418d8af101a62cbc5a581bd17c500ce3b68fb2804304f4010803318b109864458ab68447208c33d41dda04a077409741ef8636435a0e2c313082a1d1a0dcc313207506c602483b30d0e226467241ab8c5e2bea0d1ce9302f504f655a8ac50bca2af206bc0c90b99026e4d689ef0d8a213c0e383e1227d023e41385ce80e30ec4067897f1eae16a42e7879d00e1020e29684e08103003421340678d3a2eea00fcdd30dc5004600a8cb9107e0fac42880111792003480e8f2e802300540068cb9107e0fac4288f2f108e0ee464b8c1d0bcd0036006801119723e4c272804b128a1da4033801f0ed62f6426b8bca80cf224469387bb110610ac0c28c6104b61d8c2ba865c801b00347d9404b801a159201ad29b0efd00460068cb91f66005401a873f0022007e5ef84d717a1004600f8cb9107e0fac0068fb305ae21443148847002a14143cb91251f2614fc3b483b9064e10840408945125a0c1c1c78f030d564834097811b034600441b4839f19120cac55485d90166233c26f891f09420ad412d81bb04d2043c1dd80650856057c2988366802304bc3559125002a012c3e084a10022137c1af81b30dc5012e12d81bb1bd60eea01ac00d1f6600544968cb9107e0fac41b83691f26214463e8769038e2a1c781401f925a32e441f83eb060e007c41b83691f26214463e832b0ed218a40e380b30dbe208c2e68ea8803f007c0068081128a24b465c883f07d6211c183873f0e863ecc2b28f9310a21da429f87c7071e00d4195907b0aa62df201ac83f10a23c0c35588470a0a18a43cb83b9004602cc0a385d30b9a233c45a84df025e247c47c84a103460ad412d8093077609740b58c970231007e49683eb060e00341778fb31c060da419580b318fa071c64488931062321400a8081128a32e441f884707723e4c428828d0c5214fc2828aa9119e22d42e985cd120e23e43668595104e04bc4c082230356071412d83bb078205ac0498119192e2a0c3da8bda801b00d449683eb0106007c5be889d00962f640338e15011e2c443a2800d1f521d02047c38506da2bc47bd8b4a80cf074c7568b108097020c01a801f16fa1cfc7d481b8803f020c75480350102251465c883f07d6211c18383fb1f2621443b4853f0c52007c35e8067038e00941468e210706233c4838001044e3ab40ec8553034e012c89540678106007c75483eb125a3854183832f00461af465c883f10a23e4c29f83fb0772325c3f185b7006a21a404089450c7a09f41f68283088210f41e0810f0126046447b88e701820e14047806723b22e0a047cb7b10562d22033c5f309ba1cfc2d589a502422d0417c8b02803f32e441f83eb10a218a47c9853f0ed20fec1dc8c9701061f8c754803501022514496830700ce2dfc5e58a3f113a18f414683ed065e10f40598b4d194e007c647406799723e4c41f83eb10a214fc1fd83b9192e020c754803501020aa40338a3716f6233c45a889d123e23a404781d31d5a2c3a047c5b7128a24b441f83eb060e385419784db06de0e145a4800d161d019e65c84e5107e0fac42886290106))))) (q (q (q (ReplayFast.packedGroup 6 0x89c031845b107a00d479a88910622211c32f8bb91782179c33386630c0a1dac387805713ea27dc4f789b11b3227344a1895d0b4a102c482891d019201cc6ba91bb07c2056407281d7000e06a445b81a701ce1e9c1a786f3095613e2073c20711123abc21583ba81cb211c13e8fc323821092064c06308b62ee43318667006a3cd44488bc10ed6027c14383110e1e1af4423860513ee27342d2840b120a23bc4fd88bf13ea366449d89b100ae1a74113865f01921e9c444842b01ca0fd414287f30d261202072c1d713da424c001835301ce0d2a064c6f11f86424a04fc0631e6a00440aa4063806a0c444238015113e3ecc0318eaf013e01cc064874501ca0104069800d127240840fb867d02a9039601a8847002a227c0648745013e01cc0318eaf1f660c442b380e501a6003449c895501be04a482c40e5819200d44238015113e1d1475485670b56027c031865f074e188c02390cd04aa05547778fa1134a29548e891a88193018c757809f00e60c3400a83111f6600d4423889f049e01a40208ea9114638c449c8cb9128a16ac219865f04f5027e00a8fb300c63abc01a8847113e027c0aa80c91fbe000406940c9802a01a4056cea90b5641fa04fcea9073a00d44238015113e1d141888fb300c63abc219865f0b56159c023825702aa39340bc88250d561adc52a809f01a602b439d80c9084a286204fc7450ace011c75780151f6620ec193800d01ca28043c182f510de09643d38c4b013e15b43b141799c9a3abc00a8fb30cbe20a490683130b6214b4069810f0d4e1e9c6ab4063802a3ecc41d8035108e227c1888ea902aa16ac014865f1b52094c2fa80630f0609ac7c0871d02f21d8c2cb812b0c5214ac06989411aa602ec21589f502e224ec0398d5f0456036418f428797b604a45de424f962204a458641e190d23cd432f8419107e0ef41818c5e8147004c051415597ba04a45df4035806a20c2094c6690cc2036e7d9801508b503460948ea8806b197c0aa80351e6a3ecc33480d109aa036c3b4876b177e411c39a8ea9001204a62d581791a29036e26a8fb30cd23cd438683110cbe036c75780090e7a2c345c782e321ed036e26a8fb30cd23cd4423865f1d5216ac09485f50e3a18a40f08bbd093e1ea406d41e19d5216ac39e86b103c237b40b241299ee23eca06dc4d51f6620ec334870d0e862e3c24d80db0bf607ac57640d1806a3ecc0aa86691e6a197c39c80091d520a745df403582aa197c00a845b0cc2221c1888155049e3abc00a845b0c5e1984386865f09aa2e3c2c48d8502521dac5df8f4b006a1d0c068412988f60a1a068c84701a204a45df424f802a116c330865f110a2204232904d080d0556188865f02aa093c1a08885110211943e284068683197c79a8ea917ba0a7601485ab1b5217d4129878304d63e040bc87630c3e15b414e424f908e197c5ef824f06823cd43678ea90b562f7468a808b02f10d0632f88851102119420387cf17b9093e2de865f0e7a1cd45888bd90a0e2cbc0f083351e69078618a8ea9097e16ac12781e10b9d05562de83110cbe3abc1f281551e6a3ecc00484330e721cf439a887516222f6403482b906e63394039415586223abc1f2834117b605545ed83110cbe1a745ee8bd91a4e04a43a18bdf089201ca1a0c0150b7a1c3432f87390e7a1cd45ef8b111e960b8c6c28e5a82ab1c343738bb9002a116c2cf85bd0cbe2f74094888100e61e9c18684a70b65048e0aa8d731611040e5c9810317b5020e2d5864d221a048c4b480830681099e2c48b968263195471d864d21be04c4133410b870e042a310c8230b99186609785cc8c0b2f145dd8bc1093e1964342410b8e4e074c08545f191ba255c4e58db08bd701241d942f780c60bdc13581b7230d068e1cd8ccd089a068c4de42b98ed60b8c15c44d186360354358847f05fe1e3410d82731fcd090e70588df1fe907ce268824303e5077e35587430022022c36f86dd03be137427082fe8803088c3548dec82530cdc6938128806b1aac39a8e05006a295a094d05f110204a4442400b8802002a2dac4c309c1143618a8c7888e316d4777431d88162434102424b8d52143436f41c595de198457840c7813a0e5c0e288990746092c063412988e21f3c09440ed863a03b22ecc3971bb917269348cc88b870f7c16391648b770c5413982fe83d70ea40f54471850211c22d9cb910cc22e4a14dc29b1116027420390570d1d0e960678e3b10ba0e922d7c12f0ba1014e03180528a6f1f2435343a5874a3f120f5c0cf03d6377409744f18f961d9a03dc07b00ee392226ac7911781119e03d8829203e49fa160c223241908563548d8705820852131c80904c5037e5788bb91696037c30a4407898202ec8d9888487230e443928a8487232c6438a8bf4844704bc10d8222855b033c1d281e905590d8e78685370ab617ec1b884f085d749140238cbf1e460e4412a429397262c443978bde82bf34d46ce8bd28253119c26a411d819a057a01bc18b0a0100a627280290b56492429686b70c5a4334135914b054a2b1a014c129023a353432689a5002a13844a08451005209ac01b840707c2117c0c0842b0c5216ac7d985f5016202cc0629235107621444f78c9b10e201cc18880b704563494597411d805213842d5818503060a4c08e862c805316ac270807905d6) (q (ReplayFast.packedGroup 6 0x197c071801d00d61e9c3b0825b111210ac22d80c30cde19cc01a889101360a1c3d683fb11f612d43308a3b0622093c171883d0e62180c31a863706e20fd409e8955197225141c783bf01a616ec757413d88fa12041c4819480d7030c32f80631e6a001c0aa809f01c60a1c22d8661147619bc3398d990622093c01a889101360b8c41e806b0c6a18dc14985b309e61bdc0fe83fb06de0fd43b98e5481c71aac39a87c92252090475b8de71ce6427c3af8a250ece392c8528207043d01ae031845b0186198479a80351122001c149806b0186027c0318311000e093c0718389026f0714072c1eb1d51038e035806308b6030c0aa809f0d563cd46cc893b0622001c12780351122026c171883d0cbe038c07283e501923abc0398de306920a1c39a87c922523adc6f384bb224e392c12540e598fe11f2071c45b0cc228ec33786730d563cd4127865f085644a48808889050e00743e880e3017601cc6f78fe30e1206cc10585d90b8e3c82035c06308b6030c3308a3b0cde19cc0aa8d9912760c44003824f006a3cd4448809b05c620f4434865f01a60fcc1bf82291aa610ac4fb89ef13f644a44e68943117e0a1c93b84850e3613d43b9877103f2038c03581fd0baa1bda035c40b07f60fb4035844106de253c48f830b026e0ad422540e39b4610d4161840a818705541888007049e00d40318f351122026c171845b107a211c5dc85e701c61e9c3e480430186034c1f9837f1aa627dc4fd89cd117e1fc434984848187030c01a80631e6a224404d800702aa038c3e480431e8a1e9c22d8bb90cc6199c42385e7013e1af46cc89110622093c171883d064e03941fa80c908f201cc0ff8d19086a08dc0ed8903082903965c783b71ca22142061c15500c63cd407187d10f9e02ec01a88910136001c3e480431e8a21ec3d388470bce2ee46cc893b049e116c41e8311045229640698073018603245768c7f1f7d038e071803500c63cd4448809b0622001c127845b107a211c2f3865f111210ac5dc82e318fe1a4424040e3806a018c79a889101360c44003824f08b620f442385e702aa197c444842b0452034c5dc809f05c60f841f280c91d5e01cc18a816f08ca0dcc05d86910d56120c4aa8cb91cde1da43b0875f0b7614848c885e2813f018c79a8311000e093c01a889101360b8c22d883d0cbe3d2c283876b0e4a034c071884d13ee27ec4e688bf1c8e382c3d388890856027c5dc86930902120c064837300e5027e0318f350cbe001c12780351122026c7a5876b0622116c41e80e3109a27dc4e68e470f4e222421582e30aba27ec45f89ef128619cc072809f009e0fdc0a0848106e604dc03982071d5e0efc1de82b7035e246420a40e5800e093c01a80631e6a224404d8f4b0ed60c4422d883d01c621344fb89cd0e4a382c2c285b2813f018c22d86730cc20c4401a8f351122026c7a5876b000e093c392883d01c621344fb89cd1c160b8c2ae8e4713623bc404f82830bbe162c4bd897d07f60dc415b83f503a20a4204fc06308b63cd432f8007049e00d4448809b1e961dac188883d01c621344fb89cd1c8e1e9c444842b0e4a141c06989b11de224ec04f82b9071201241d981c481c7001c127806308b620f401a8f351122026c1888f4b0a0e034c392876b13623bc449d88470cbe1cc42f386350c6e038c3d388890856027c15c836906e60e2403981c501d21d2441b409f80c6116c3378673000e093c79a831107c20f941fa80c91d5e0dbc039831507f6260c15d809e81c7018c22d88470bce19bc33986370c6a1cc4003824f107a00d479a889101360c4428380d30e4a1dac1718e5b1c0e0f841fa80c91d5e0dbc039831507f6260c0fd8435013f06f40e2409b89aa2f7a003c063013e001c7a5874301c6034c0f4809a81c700d40318f351122116c072866117be28ec3378673000e3d2c41e831101c6251c4fa859108220e3c6a982830c0618d431b81df06de3abc1fd842f1cd9038e18883f3013e018c0038f4b0e8624bc09e807301c636d209ec063000e45547a540e7829e05ea072c09f00c6001c7a5874308b620f418888470bce03940aa86ab0116248c0698d5313ea24bc81b915500e5039603180071e961d0c04f80e3838e026e0aa80578d56022c36f4007813e0a1c113806308b620f401a8f3511220c4434e80072456034c3b5870f18760fcc4fa89f713de3dd44d88d99139a382466a8c931f56073402b8bb90cce102c20a84d7013644f4143831d0de9026e41e84a5088a0c2c47040579b32167c33980e312420c7418584930de9001e04f828700c6116c41e80351e6a22441888007038e026c03980c900ae19842448bde80af2ee402b8bc081930f841f282f11d5e1184679814d1991026e00381c7064e027c143822700c6116c41e80351e6a224418880c90cc2167c339866f14762f7c3b58cd501ca26b447e83f507ee31ec4fb8193109a0fec31a836e800f0e9c04f8287044e018c22d883d006a3cd444883110cbe001c330859f0ce619bc51d8bdf013601cc07283e107ca0cf418a8eae81cb1c3c3b5869d109e3dd44fa89f708160fec4d88921139a241409e897b1c1233544f684c709920a141e6409b8e1e1dac193869d044e0c4c6ba91bb01360f840ac88e1109e3dd44fa89f7081626c44e6890519aa03942214007864e027c143869d0d7a) (ReplayFast.packedGroup 6 0x1fe5f38bf7060a0c9c5fa872d068e089c79e89df125a35544f488bf13ba326c4f289cd12f20dfc23b8a4301fe0e2c8fa8a651b6a01fc21a8437027e07241c0837507820dc47e889c111f2157c2ad81371b121dec2578a4301ba00545e684d7107a184207fc3e107e62b0c5fc40dd97ea0d1c23b8bfb153610e41248ac2808b290c171837f17b6030c4ac89cd12ae24bc31481d3008a36d481b8e47017b0f846b28bf8808b1f942af81d30d7a14ec182837f064e0b8c1138477148626c4488892f1276237448b86c51fea08fc20b9223065a35540a4869f07f2143c05e80ff08b2011406e849c81871a5c24281490a4d01de1bf81d3040610d43cd8cdb1da901461698fb315f627d449788471076348419381ab00d23abc09a82fd07e6116c0d78bdd1f6620ec523854315f627e44d188710876146c7b481d1018601440c78699232601da0d7c87108560bf40de8303063617fc0d782d8818720ec06188e511ea2bec4fc89a313de25744fa892f10e210ec28d83f3038a000c184811706560ca430780c103960d8a0e8cd0317e5071657d89ef12ba20ec438843b0a360fcc061840b11ea135c306813703a106f619f85cd037a173a09ac32705fa3ecc41d884705a60fcc2ca88270b5604bc22d80691d5e0714438886d082643542158bdd0c5e2bec4f7895d0c12327c3068563021e030c10c88f5085204dc09a81d18ca20c2c08b41c5864e211c0348eaf0b56116c4118fb305a6280c500893b19722bec6a0862f0ed2037c24c8f0283573ecc41d884705a60c9c15081c51046209c75482ff0b56262c22d800d1d5e12dc5018a01127632e40d580de838b211c27482a106d200c41698fb31d520c9c0e28a03140224bc49d8cb915f618a42e680df01663f5c80141c585a63ecc41d8d211dfd06f62a8865b02a230b2006cfb31076211c19383b900d200341508a011c8506be39f8322835309cc7328eb1036d068e61380b4832b4a0417d409181220d320c9d0231d5d06365958bbb161a141c5bc4179873611340d1836106be100c0bd81cf02e208820b7c5131e8105ae73282730b720f720aac189020d03ae44883a101d619720a6c36d160d05069308bba815f20f473788511aa608448ba40ab863621c4436842b0f4e2cd478b877d0be61aac68a8761185e02bc13880ab20c504f664d895d10e221b428d86090c1a05ac2b18446826f024c09c81168233046447a8414821315ac449839b066e07bc666857d20c1034e2c984050345034634e8cb281931e9c69784e48187104c28d8414813f0c6c27380290b563f0439490cd04a63934745826b02561d8c0b8852b017501de67080768137136c363407787f63baa039c735157501ae297876280c7356466c8d768087118478b403580ee11948b2403182aa002600e865f007e3cd47d98ea90b56002400985610d5603441aa8a2910523abc29281c303ce01a2004d047006a3abc4348f35003a211c32f85ab00121ac4414804301361dac01881c3062614b47d080730c52192c21e8109152500c6823801d10d23cd401a85ab0012010c04d876b1d5e211c069808107d63e4c50089ef1286013c6a1873d03e601cc21e8c3d03c21e9c3258030809f411475740438d6201047568739055e4a7c158846709fd002675788691e6a007432f88a300120a2c43a896b0c3500d64348f35003a197c7548da90b5609ac01a88a3051621d444e829c806b1ac42f7852d09e24a94309401d908e197c188803500c63cd422d8891107a001c127809b05c600744e589f500861cc42f3862f0c6a18dc339866f1476013c7a585070ed6391c069884f0f4e0fd4064836f00e61a1c76f888907f607ec0e2842b00d5013e027806308b6010c3178a3b108e179c33786730e6218dc31a801d13ea255c1888007049e00d479a889101360b8c41e80d307e60dfc2c8838f187211f4355836f0ed20fec21a842f00e61264757404f80c6116c021862f1476211c2f3866f0ce61cc431b8635003a27d41888007049e00d479a889101360b8c41e81eb038a0e24027884f07ea03241b7807307f607ec21a806b837a24f445e806a809f001c127831100c6211c02185e70e6207ac0e2838908b618bc51d866f0ce618dc31a801d12ae00d479a889101360b8c3b9884b02aa0dbc23e86ab07f610ac21a842f00e63abc18985bb0b91010e00e89f51396255c1888007049e00d40318f351122026c171845b107a197c6a980d3009e04a433386630cb228cc7a5884d10a205543b9877107ee0324071836f06e201cc143804307f60dcc25a82ab2291013e0318bb90b66116c41e80351e6a224404d801d13ea0c44003824f1aa6034c027866f0ce628ec4ab884d10a21dcc1fb80c907820dbc03988ff07f60dcc8a485ed032901ae2d982931ff5013e22d883d07cd007601a80631e6a224404d8007049e116c41e83110cbe24ec0aa809f018619843398a3b01c60a1c03584b50f4e2224215801d0452034c02783e507ea0fdc0648eaf06e201cc85e8535037a46440e2404f806a018c79a889101360c44003824f08b620f40aa865f00d61e9c444842b003a08a4069809f01c6030c3378673050e1eb41fd88fb096a198451d804f027a01440a08955031a04da0a0c83d117104f602782e306e204f43b88332809f0b8c0278773066604f200ec0631e6a055404f86ab000e))) (q (ReplayFast.packedGroup 6 0xc6c773805109c5007601e8fb308b621043b48e8b030a27bc64d8ea906363b9c7d9801d21aa21c417f811f08561d4c1ef403d80a23aa41cb803d01721e047968398807b3aa418d8ee70042208c35c83b514ea190c34185031e5a035c01e924304a614842c7857e81af0c6c66483c7016102e6754831b05fe20a42dd87c11092035c66440518042211c754831b00a2022c355849905fe05240f1838280a30144423889f1ef64652028cbdd1f66116c317873f1f9221046848051140232e4055c2dd1aa60b4a028c73f1a123ecc22d86650c5e3aa47e4802110820144055402182d63aa4010839b03de086c097816d09c90086754831b02861ce4010867d0d620c5a010c45b1f6621040a380b9030a27bc4fa892f02861ce47e481f3068e0ee400e8bdd12ba326c17e88410c5e00845bc859f0279008616e862f07e6008c01090e117d10616737884f165e0fcc5be416d8636317a0a1c1430173211c1cb8fdf017245ba0b5cea90e6a10020a4cea90636022c2dd82ff00ee084a04dc09b0fbd051e754876908fe13920a1c8471d520c6c272847f18be1e94097911702d504fe341857e826b222c19b409b88ba026a069c7c118a60f72060c88b0c0e01b2053c89901a5009651f870f1925008e0118025066101b604e888b014d000e31481430ed2219c1f081351f66027481e860101aa04e479a813f00061ea40138fdc800714fc420886d14063664081863100062e545158b27171e2e5c29c869d0b3e13d4490850b06161082001c84110da280c6cc8103068e16dc913886d140a27342c487f10512282445f8a031b3224bc2f28b79165628cc5dd8067076e0b6c1b783c1052a01b448483fb11d2081421d80030612073475980c1065d050e09a8fb31082027430084e5027204fc79a814317722e3c6e28bbc828721040a1886d140628146cc89cd0fd61a5408141438f5209e47ee413f813a48aa09cc26909a104de182885e826b18a444590db0c0e0cd45ee86c9013a1d2480340958d723442048c095012104c63df88591a1609ac71d41198cae04c2085ce65039e05fc0a7801681ff1f2435c8c5f0a3e07042b98394806b05fc01a40e78b021eac3f540dd9e5a137c37181e3067616ba06bc31b091e039c1ef40c385a206142be80ba817b113c35d40b9889a32bc28e817b187d026e18d82cb059e05c41eb80e706cd024e1f1830712ae2554497894506560eec8c482b702da024c09c811881070c84847407f93ea27bc49d8c9b10e24a4203bc7650ec20a042bb904880bb04bc06b405580521454270812b07be292c13880ba805b1efc326802d09c2145a022c3a1053500be314862f08b616ac1da85cc805b1934041885b0a2900864208d5319fa0fcc3ca805d0662207c184860d0c1236e409c85630389007e3a28566801f2f9c007809d17f22f6c317845b23c62eac2d583f303a60dfc3148fed0661003e5f381d306fe089c5218bf507220b8c00f80210a76003c5fb882d13be27944f489af125a22f445f81d50f3608fc016814900aa259c0178acd1fea207434f850f07f2134a017c22706fe074c29d882d13be24b44f488bf135e07544f288bd0f3600b41fe802e805b11dc016402f8ed2097c5fc400f97ea089c1c881d306fe18a423b8bdb0d1a1a5c0178bfb001e1da43b587e517f2219c1f091f512ae254c4978c9b14420ca2007c5890d2e14ec17181d306fe089c23b8a43008a05241f7805512ce003c4ab89cb0906391c15e843b08b1003e0e9837f136224bc1c98ff50b82003a022d1f511ba255a017cbdb17ea0b8c113839103a60dfc3148015179a18bc5fc888b10c221943b483e10be100865fa82e317ce089c1c881d306fe18a423b8021005e24c449689cd117a277c3f88e0b1856105c3b4876b0a7e1dbc5fb8bf910c2219c3f3888b07c22fec8fa87af0876050c7e8402f8042007c5fa82e317ce089c1c881d306fe18a401787f30486272c26289b10d8a20741fc832d21b22eaa017c1d306fe089c31484770ed21dac29f876f17f201144e589110f36219c1f0802d805a00ba022c2e303a60dfc113862908ee1fc470587690a7e1dbc0228bf7105a279445e879b082e35fc017ca4323ea0cc4017813f041224341ba40458ed211dc43088670fce222c1f082bd17f647d419887af0876153a010cbf505c62f9c113839103a60dfc314895712b2254c488892f13c2273464d879b047e30ac3f88e0b05762fdc3b4876b0a7e1dbc5fc8bdb10c2219c44583e117f60ca419887af1032051c2378020803f2f9c113839117ea074c3148045003e255c4ac892f139a36d481b80bd1c15007e5fa801f17ce089c1c8804517b60b8c1bf86291aba01dc49889cd0fe2382c3b4876b17f221843f3888b08722fea03bcbf5003e2f9c1138391008a2f6c18282e303a618a46aa8db5206e0f840a48bf910ce21943b4888b0fe6090c5fd89c70a7a10e403b8c9b18e63f4200fc305068e0dfc193862917ea0b8c1138a4317ee1cb479e89df13ca27a44d7892d139a22fc6aa801f17ce074c1fe810b1b6a2fe41f0807f1aca382a03fc1470a76030c02a836f1336192405c85c10135007e1938bf517ee1cb41a382271e7a27a445f89e5139a277c49686290d7a2fcc07f838b1b6a10e421a8437038e007c29d807e803f2fec00a86ab05c61fc470587a70a621da42ac801f0ebd) (q (ReplayFast.packedGroup 6 0x116c41e82f9018302cc062859d1f4e02e611582d28157116c7dc883d025e007411e80f10b3a02c431780b30e4201942ab84c5084620c4915870d1ede4a1c8ba86511661029e029807f08ca02942708041025e00b400183c50ec6445c6e08721003a03c4058407f91161efa029c0a5025e17bc2708041000606640288c231c76014c05d818110161c84620910d078a1d8a029c2c91c2e314c3b140518082000c09785ef0d3600b4010842b1f72014422d8fb3108200242ce807f0c5e02aa028c4e1025e000c062801d0162014c0c080510c2d029609785ef0d621a6c2708041005a008421580030f4e1d6401a83dd08ca0604405828107c23ecc062809d1f72116c420859d0c5e3fca020c0a50082122c70f40a588a63ecc7558fb9017a008422d8ee70d6e14a41e787670eca13c43d387bd0ed2022c04fc7330d9d010600182f908a600847558451017a04bc01684e1016a17bc1ee869b0d6209ac3ae8759008202c403684e31da101b609780f10f460072020d0b108b610ac39080c500ca1a0c01c908b097a115424f40398b1e00e2016c3151dce00b41ff87ff0df602941da402d8042116c06a8fb9107a10ac001802d1046165409785bb0df60f8420482750f4e00d42328fb310de280c5008d99197225e402182a91e82037428980090c1218bc76c8e750ed62f7c0208102808713ec7dc402d862a3b9c00185f51bc637a41da80b1030200b401a804304d60f1450c404382021d8c8628f2c806b0ba46ef402d8eba040479685470a8a1742010c5ab0bea00842d580bd22fa14ac32590cd0c4e439413580c307ba20948d14021805200542158003033211cc6ef80211a9a00a42604021802a3ecc2d585f5005a3ee441d8629219a3e041bb83e110a227bc64d802080070c6c7548003002a16ac7d984e51dce139c1168e4d1a2a193432590cd013e04ac7dc8da504d6227c86086cf128220ec1ee8f7b08560f8479684bd21163edc24f4021806221c2001c31b00061184010839d20ce42641b0803522ca05ec02f814f042d00d601a800308c20c6c010839d06c23aa484c812f1dce47fc8f28cf30cfe173201ac00308c2008475a8ea911161efc036402180061184754831b0042010c053888b063204d471d87bf0afa00d420681630175029e7548043025e0084001846102120c6c02980a702ba01447f18cc902f60f7c163822118be4592053c46106361ddc679815102f60d9c163822118be09da021c02100061184754831b0232010c272405182ba10a2021ce650d7209cc63a402180061184084831b0042139402880431cca073c13982e9029e44dc664809ba22e06a2028cea900060c6c2728ee700421184084812f003a317c68a8a75037900862308ea911160c6409a80c10f7e1f4c1d584cf1c82051200ec12f0b89003e6a181f2800700747dc8ea90042003c2728ea900a20e7441a801d1f72000c010831b05fe04bc22d8fb310823b9c05385cd018a026a053c65510b23d8c2fb409b9d520c6c773839d106e1c3483382ff0d3604bc05380d5013a17342e5872123ca44348778d8107c210ac1e281f7186a03ec50187a71b32040c3788d1717022ef47db8af480a300747dc800300423aa409780a701aa027422d8fb310820c6c0f887491f920bf42728ee700a238ec2e685cb016639e439091e502e2443487783e108560f1461a80fb140628243d3892f1b3222fc0818d170322363c5838b0d1f6e2b7a028c40d0f1a09ac1538263033d0086754831b000604bc68a84e4800700747dc809d1d520c6c00d80030d5e317401084e504e603cc04d879e80431cd416040039d5200747dc8003001f04e42724003801e3aa418d801d1f72027422d8fb3108200841ce8f350d060d7c076805110923f24500870d12f213947268273000616546d980d280ef04f48ef928503e90086007801d1f7202e403b8020827b1ae404140b99d520c6c08c80d510ce13943c686b903ea020a03bc31b081e0f1c0bd836680a3435444a4021801e00747dc80d509ca1ae437d91df0105003e00e8fb9014e035404e845b1f662104754831b03ee086c0df81bb041a20a42ca898b004200f402890d500ee280c5008a050ed2314c4978979139a399437d835d06b2043c30686110a261d9c3d3800f041e479c1bc400f97022ccc0078b1480a33ee404e8fb317d22ff45df84cb17e500f67dc809d07220de45f3871b1625008600e8ea906363ee40df88290d0606ec0d9821b0232006c04e90db00a2438c3eb850310b61e6424783010a6615fa00ec01d073600f401090bb03de014405c40d782ea066a05cc39b199a07bc2268ea9063602e417f86ad23fe170a05cc1bb1ce20f7c89b8403002d0146754831b01161aac17f827300ed00f600e802106360d1c01e8ead08ea22740bc403d803a0084423845b1f6608e4367862f073633342268477108e3ecc4208ea906360d1c1dc903109ca167c773813d13de21441f08e6523fe26f200ec021108e3ecc028801d0d9e227c7bd92550bd240c200ec4e500a200844238ea906363b9c01e801d09321ae405c8eb1028608c42a586830a06035c1eb83d904e247fc87740d788be117406b414381723aa401e8847003a126435c882306363b9c01085fd0b9606f42a6854708be1174341850301af094c2bf80ba81733aa401e8847003a12644118ed11d52) (ReplayFast.packedGroup 6 0x7c0248105030622240358fb280db01b40cb811c80db121c21185cd1122054c0364061803a1384010875504d6130c26c806504e2017405d83d50792209400d8f17005a04bc001831902621a0c2f08487030e054c2e6405d80ba1da401c801d09c20084135801b1e2e04bc00182f900c212c42bc85d1111218a471d8fb31f720024035ce0d05a501860108755003a1384412801b1e2e00b47ae84c309b2018442387d500d62244441406b8d0615fc4028801106101867dc809d06321a0c8d6405d80421d5400e83c909c2006c78b802d025e017404e831902621e2c3418d332359017601087550ed200e400e84e1062a209400d8f17005a04bc00182f91f72017475e8f0f0b6a222427e8fb30116018202ec8251d1e056c0668d3308462244402813e8073008400e83c909c2209400d8f17005a09ac0978eab00a6136475e8c2f0072019444e85cd02ae20c4401905c80a7172c76885550a8e1d7a01cceab09b23af46178065113a30544018830803b006c78b8021005a09c40978ee705fe3454358875d00a60f6401c805d0b9617347b1854b23ca140c00e8eb10ad601ac3418076803b006c78b82ff0d6200e4773801d0042140c09785cd23ca1c8468a85cb1ec6152c029875d005a09c418c8eab0d06068403bc57f030e02ea01cc01b00a60f6478b812f004209ac0ae80650aa2173c0108271007202ec00d8f17005a09ac71d805307b204bc77383b523ca18742b5806b00db1a0c0c3406b8922125441a403980363c5c010802d08b609ac71d8fb9107a014c1ec815d00ca18a41f082ff0eba1ac40978d151dce000c17c807900d602cc1da80c50c3a15ac3418039211612f418282ec80d704bc03680b080a7008400d8f17025e3b9c135811f014201943d1801b1e2e0bfc773804181421882016c27104d600a46d490cd017615d4525859907aa3f02010c01b1e2e008401688250b461382016cee702560f7a010c01b1e2e00840168ee701420f7a016c02d00363c5c097882509c21d9c01ac4b30b9500b6010801b1cfa00d40168c410cb500b678b8d0b0ec23cb486f90e5104a1adc050861c804300b401080358aaa151c3b14021803600b473e8020805b006c78b86188043006c78b812f00ca00842f7904f251e3af42e7402180360194412838d0cb6188200dc00300360f441e9817d1dce008409580a105fe047c01680350c42010403f8c410caa0664035404180360f4c01083d11dce028417f800302fa00b401a8621023e04ac020865b0a4243143b14041805a000c00d83d307a23b9c010812f0256028408f817d006a01047dc82ff0d6234541e382f90e963ecc02987630ed2431403282a30686018684582390e15010674587630082014e2978dd30a8e1742020c1990aea31a2016c01b07a2008417f86b10d363b9c095845b025e345408f80a107a60f1c215800305f23aac05e84530ffe00b40208ead1d1603ec17b876306ae1742020cfb3211604dc24f402d9d5642c47d9845b08561e9c3de8239093e422c43b859f1e99008600d83d11dce0f4c2fa86b90b5616e403084a100423aac05e802d01f21f2c04587a4805b17d401084530b563aac8588fb30036116c2ca810f18de144c79a861112f2280486a402180360f4c2fa85ab07a23b9c35c85b900c212840be8003006a152414681991a4e01fc052401b8856000c17c802108b600b402085f50d7209cc37d805100a606dc7a0809522c21f042a287a7017a45a47588fb3013a210479a922b0fbe21dc2888a03140a24ec4e6809f003601dc0fb80a7060a40840a6834a814f2c9459383b71601006e00d84ff18d9027e00180df251a350c0fb807680a7008402086fb04e61ae42fa845b0ed2314c7dc8053017a114c20181331f66182c74587a70f96027a029c0410df6314c3b483e104e61ae400d802d004210ac88b805322d21f3c1468d27014b1e9404581df01c5014e7dc800924da3eca028c2731b820aa2020c0511dce0f3c1e183030d6e0104097802d0042116c215800305f20ee4029809d0f7e01fc79a922b1f6606644208871140228145048979139a22fc05280a70c52216471d91610ec21d9425680bb0f4e1f7c28984b902c21444304860f0b3e169c2b48bb914662eec5bc836b02be09940fb81170e0e23cc386873d0a72048a053c07f1f66000c4208871140a2734501893b1dce1adc886886715861da408e80df252a029c3b387a7043a0fc2053c4b30d1502960bb829680a7014477383cf0d6e0104016802108b6000c7dc883d00a61d9c3b287a7006a1da42328fb3012e280465c818480a7014409780210a4612cc7684051808204bc016802108b610ac00184e1016a17bc34d86b100a61d741ee80a51f720144758883d08ca14bc2ba8d27014d02961f0812f0bde1ac434d845b00060be404e87bf00fe437c42e8fb30a8a00744208c350ba208f42ce8a0301660b744978fd280a704bc2f786b10d3602d42708041005a008422d842b0006014c232807f1f7220f40528891014f029c314862f003a1672053c45b1f7220f434d82f90182116c7dc883d0d3604bc17c80b101b248ac07885fd098a029c599822f1661029e6fc82d2814b0084029807f08ca118c05d80a5025e17bc34d80b509c20104016842b000622042b780a707ba09ac3a980ab018602c403680f11ec617f2061c6291f72)))) (q (q (ReplayFast.packedGroup 6 0x365788fb91ed22e9c37380031d5e00642f58b2f172600c40068891006a48aa01ccaf11ed22e9c0018eaf010217ac597401980063abc7bd8d1f0031002e57886e70006222c0058939156e3a74159400b911624b455b888b0dce2df400a80031d5e2c4474e80290016347c5ec8a6d165d00d65dc84f30dce005422d859f165e000c7e58b7d1d5e21147dc8081127225544c38bdd0bb6036401a924517b21a745308496806b2df40018eaf16220acc559839f023610ac7aa402f9116002a016c00306b500863d4920e80370d1c00d8bbf161a0084756801c80432ee45c78021202a4712010c01b068e2efc586801500060084355808b0e86015c36e8a291ba615d4192402197822ee45bc8b8f0e32006c5868a3300063abc00a845b108a019c5dd87f9156e222c7dc85e70c0a1dac7b789f72242008426689cd022604443d585011ae100a6001888b008900861a78fb88037089c1a380031d5e2efc00d801d16f22f047b5812d07c2222c20e401d8006349c3dd80ea803740543fc401985662cbc0408938802f077403840098d52092c172807b043d000e2728ea90006006c00e87a7003216542d5845b025e39940e7814f021e0024755807f18823ecc4c58f411082025c2898bc31401002600d8019025e073c2d58e65021e0f84085845b0b2a00747dc883d0012005c014803f1f6600b40108f40805b1da493590d480433ecc004883d0f4e144c0108610802f3ee400480190b56116c41e801b025e073c732810f07c2042c1398595003a1e9c001850d002e22147d982df140232e44bc804302de184200bc01b003204bc73282730a1a3ee400485ab08b620f40e7810f029e0f842d68595003a1e9c00b87691d16266444f87c9109e27d44f78d9912ba040c017860c802f3ee400d8019025e073c08785ab08b620f42ca80091e82144c308897713f2264c6cc8e65029e005c03c8dd31046014406e801d0f4e174c19c80cf067620dc04187fb0dfe040c3bc8659028100a60e78e65029e026a00cc01d0f4e006c2fa8035003213842f7811f025604943ac82e907ae00a431483e11f663cd401686551b723ee2016d0df0cb500a62fa8035003201042f74019806a006c77386b707aa00643b284b3005239f46ad4029806a3b9c1ea86b700321d9425985230a2617d4016810f0b96116c00e87a70c52196c03f8fb31e6a21043078021940e21b200cc01b006a3b9c1ea80191cfa31042aa8769003a1e9c7dc86290012196c6db85648033172c3b480351dce0f2c18a85f5003a006c26c84dd004231047458065053e17340598ff9005200e43ed905d02e6014c00c4039862a00d4087801d00060be47dc87a70012227c00a845b0f9220f40c289f513de36644ae81030c5e183405c856880533b9c18a8ff91f7200743d3801b000620c47a88ab70e921f2c3e680bb0052002401c405387561c7201ccfb908b6006441e817f030a22144f78fb319360b7a010c03507aa006c0104035803a006c02980350e9e0f6c1528dc10b9613647fb4035803600740298ee700aa00d42e784d90072019202ec5cd0b9e136432d40358bea006c00e8053005a116c02a8ee7062a0c0c35b84a30f4e000c17c80b31ff201847dc800900ba20f401a826b04e21d6c032853509b216d42e58c4909d618a403587bb0f92405491580b916622ccc387816680d715ec27587a700d61f6c7a887fb0dfa1f7a035cfb305f2167c7dc883d05be280c5008db71b7226244908979051e45d42ed860d0d423474070813b0aa500d635b83db0eca31d401a402d805a313a02ecee7062a2cac00d80611f72000c17c845b0bce017441e9015017101863df85e110ba399c71d405d88b63ecc4208f3500062ee477383150d6e00743d3801b05f23ee42f380b71b722de443683e10fb63d4450083db0ff632e4135922b0cb201945dd84d91891015600d801d00a63b9c18a86b70bea000c02e815902b603340a983db00aa219c24382710eb63b3426284dd1f72116c3d3806b02d21eec030862f1db2179c5c98bdb17be1dac842406b9f72002422d883d0f4e3ecc341818704a602ec3e5886d0152127c187876c80bb006c00e805300ba12cc3ad8e7d0ba101762fa801b003a014c35b8765005a478402f8ee7062a3b342e681a3098a18a471d815700ba01847d98683030e094c05d87cb093e1d3436740619f72116c3d3816905d21eec1b2883510621c343a483ad245601ac03089f480bb3b9c18a8fb908b61adc00e87a70006036424680ef00f2060c02e803f02d21eec915806b13ea018438685671a7501ae41e9299030901864d88d99020601844fb89cd057e19043b58e0904cd018632c80af16fd01767dc80090f4e017441a8837021a1fec024873d12bd01767d983af07620b7c16b8165140624ec2f2861480a713846d585ee8073209427084b32295008602f8e7d05310076010801d09c2209400d8f1704d604bc01c875f185e148c31c4039804200741ea83c909c2209400d8f17005a09c4097800300ba02ec01c84b100a60c640988c410d0617442f08153090e061a029c01d09c200e42588021104a006c78b802d025e014a01cc02104e2017405d87550ed200e400e83d50792138418a882500363c5c016826b025e000c7ae84c309b201940308fb90faa01b43148157001201ac2438423030e2244341406b85f2) (q (ReplayFast.packedGroup 6 0x3abc1f1892f085a24ec00b8e1d06560244011800b004a34c45008a09117e099401585e30b6e14642d0869f1ecd00ae00e82f900520dac0018eaf00160f8c6988a09117e35640c4892f1276005c70e86e901b20cac05980090762041a013c027057e002a013c01d05f2000c75780271df600ac501402790d23cd40138ea88057007417c802906d6005c0018e1d12762f4c0fb892f006e3abc1f1842d001200b477d82f3141200d445f802a806f007417c800b00520dac0018eaf07c610b400480171c3a00b40948d31140628246d0892f117e07dc23e82d5007600d63a180031d5e0ec412881c71c2900b60018eaf108a210c06d4029802e2cac7b9800a8013002401a4027801a000c05184e48013009c00e800d002e002c001801508b648ac014802d006e1af439a86a9190a0b9444581ed1f72137490a80090ed243fc4aa846b0bca2cac01f8b78806f00b40018eaf001a005c00e922b05f200dc5928b0716fe0db47488fb91706222c11d4037805a003400b801d24560be48f7803716622c0401c8fb9111608ec59a4037801a005c0018eaf003a0054915800b05f247bc216845b108a38741f180370a82299423e8b0d049e2c4c50d82e105b6167c01e8fb903ca18bc6b19121044a1a84037403d803a00b4445823b162d00de01680031d5e0074005895501023ee4445823b230500b604c8029801a005c0018eaf003a48ac00586e700523ee46f8812d242a02042f2895500f900a600e82f90dce000c757801508b6211400680172456009c2db8e1d0016211c445802f00520e8420e803d080e0f840b0868f1d7e1e9c01691ef1ed62c345898a1b0b3e17a434e80371302142407089b90402080c2499068805b2de45838b7f0b3e0342013c027008610fa013c035004e3ee44458c850059009e01a8015004e116a016c035002a007400680170006222c016823b0119010e0018eaf006a005422d884510d216fc00b800b0dce010c01787c30bba1e4a021c035002a116c0138fb8805f005400e802f0051009e7b4802716ed01060498b54807f000c7578845003a0be41b583e3085a005c70e800d00160204317826d08d224e44aa822b0f2a0b34915818b14ca42440d381a503b209bc48088eb000900e600e82f900063abc2168017107e485415c40378d3a0f8c21688451abe018c49c818f125a260437785a70a31009e00e82f900063abc2168845001a005c0058f690c5e2ebc594822916150076754801700163e9c006801d2455009642184331f6d00760018eaf060e00e400e8027001a002c0448ab70ace491438680371f66227c026845b1e6e482c5018a05136236644e68025007e17949038351172900fe3d48b79171e019c5dd8d57083e3ddc089811106f500de00e80890ace1c349228ab700720d1c00b800b00063abc00a845b111621147dc80310c5e0b4c0408dcf134227244fa82bf13621a742188c930ed63dbc5c78d7101ce13342c480370d31009e6a18047004d00e600e800b003e0212013c39d001a005c39e8215001d007e0058d43004d007600e80891f923dec1698035002a116c445809900163ee43178031002e000c90a8eaf108a0034915839f122627ec45f801f1fd22cac586818d05c60dfc2428651031202cc897401f801618bc0018eaf122627bc4ae89f7139a27d4422870d0b3e17942fc860d1456044c08a801f060e248435186a50882111425a863f1f860dd200fc017164d007601a80031d5e005422d8845001a005c005801d0e6a02247bd922b11163ee40c685e5057e2dd459385071611007600a800d002e002c7e482231062222c915801d170600ec0d6401d802a000c358811b0f92317c07f8703032a14da006c09d1f7200747d98039003e0a8400b800b00063abc01882dd001a3ce201cc01d006b005c010401d912200d400e84e4806b002c7bd8084802f002c01a898f00720ea41d98837019e16a4024824d036a00fc00b8345025e070c3ce805c8073465401ac00b010a000c1d480351d520ecc41b80cf03d620d44458049049a06d41a2812f182e091a01bc18f006d00d6072803500723aa401fc0cf156e06d41d2812f1ead00e61d484e8806b3ecc1d48035000600fc0568f35008206c401c8a7508e23104411805b0e1234dc7f1404180063abc7dc85eb0a0a3da48448b76807f1a1c754403980be032c0434035806a002c7b48b8f174600648e240359d52006401d800a803303a40ce400d81022802005cbb9024e2bc400c8d43001a2bc400c809d16fa000c7578bdb00163ecc42184331fba30d45018d99248a040a010c0031ebd0066754800d15e206c4588800d013a48ac5be80031d5e2cbc00c8bdb0042002c7d9402180422b5a00cc00315e2003400c825d1622003404e922b00063abc01a8bd90e6a401c034403596fa2cbc1bf80031d5e0f8c7e582e307d100660018eaf1ef6222c034400d95e22df40018eaf1f723da45d38019162200e4006895517b617ac597837f006a0be41cf84a9046648ac7488bd8806b2c440018eaf204e2f7c39c8cb500d100665788fb91ed22e9c5be80031d5e0ec4922801f1a8613a45ec922b17b6125c3b589f5136238242628019019e023c00b4019972649145ec876b1a862f6c0018eaf16fa125c4fa89b11c12131c2b3870d0d3a1dd466a801508b628ec5978235039a13bc89084311771) (ReplayFast.packedGroup 5 0x201a005c009000a002c44c8fb911263ecc009807305f1004e018800100063abc77d8a01010200468518b2a80173214004c005001200540058ead0041002e004800b000a052c7dc80010062004413f8015000a052c7dc8fb31d52000401680031d5e012c50091dd017e16ac001856100260d54090401180120054002814b1f723ecc01680031d5e3f74597801110d9002e002800902963ee400a8fb3005a000c757800b112a2cd4008c04b1401002e0048005029600c47dc400980120014005800d9f664054042400b8012116c00080031d5e002c17c800d1f72166c13f400d801200143c78084801700240008005183646642f28869000a000c24f82ef1e09002622d8009000a000c7578899113a224c7dc8b2f17b62ee45ef8fb3010228043a84009800200145dc8f5108d900060008ea8800f00141cd836101ae3742000cb8f1726001400088991f2d0006003800106fa000401d800500063abc80a801900d1000600280031d5e002401d90151ea23ecc44e80010eda07ac5934009807600147569015248a00ca003c129000a00b40018eaf05f200ec80a878f1ea23ecc7dc889d087a21c45008081164e006434382ad0ed900161698009003a0be40028fb3000e02247b48ba31a86006c5de4007801600ec00680031d5e007417c842d00520dac003893b1e6600147d9801508b6167c00b80091c3a00b400889210dda007a008c01d0016366400480170006387401685e5248a24842b3870d172e2e543758cf8801b00246a180051f66002400880031d5e007417c842d0052001c49d8e9715ed001e00580031d5e00740028fb3002a116c17c802907c600244ab89f51ab2325c7dc888b000e004427b8074800f00147d98003001600a475783e3002a116c0068017003a48ac4fa8c971f72222c1d084070d1e1e9c17c842d12ae2e1c011859f06d611f416d802d128e462408a85411c3a00bc0038af3142e0b1434e870f130226e42c64007800a3ecc001800b00523abc1f1801508b627d464b80071f71008e576800784c20022002c01d05f200a40018eaf07c610b400b8e1d001a00b4002894714060eec61a8b5504b613b43d384e501921ac40ca8766800b00a400e82f900160dac0018eaf07c610b40168023004a1994335800515da3acc07b8040800b002401280071f7221a479a800b0cda19ac3328023003a0be40018eaf085a24ec014836b002e38741f1892f0656024437480f5009a0b9c0028ba31aae23b456e8cd2804b008c00e82f900520dac00b80031c3a24ec75786e901b20f8c497832b016600240168efb05e628241d888bf02aa3562011c029004e007417c836b0006))) (q (ReplayFast.packedGroup 3 0x3d4373800500123aa400880031126161c00d82f9161a06e41898457048a106c00340038dce004407a8fb30006003e0058009000a2c3424f874305d5000e005800500123aa4000802d00063abc75586b50746003c38682d505f22f045dc843d0b1215c2008c5ed0001003e0028009018e1ad2006c009205e0012005c0051bfa0026754800b001200140068aad001e33047d982f900263ee2006c00d00123804002400da4560044002800d165e2c441c28021202a2bc2006c0050006013c006401180222c3458885e50001004600280111d56160a008c0150002000c7578fb91d22004200ac00b000a000c5988193202a) (q (ReplayFast.packedGroup 2 0x24001801900b20002001c00300022ef42f28bda8007000400285d70005001600085ed000700040018af10bca2bb2001c003044e1b9c0058ea9001200143ed81eb0e91000e37380050012003400180fd001d000e3738003001a002c00280091d52000400388990bca2bc40f586ce800f001466f80088007) (ReplayFast.packedGroup 0 0x21380091d52000c00c80851d52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1847690 : (runProg 6 (evenMask 217) (s1847690,get4 s1847690 0) p1847690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h100 h107 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1847690 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z2897,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,Z3882,Z913,Z913⟩,⟨Z1509,(R Z4160 u53 53),Z1509,Z1509⟩,Z2276⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3962,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1611 u64 64),Z2424⟩,⟨⟨Z567,Z3488,Z567,Z567⟩,⟨Z1214,Z4032,Z1214,Z1214⟩,(R Z1795 u100 100),Z2630⟩,⟨⟨(R u71 Z729 71),Z3706,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1387,Z4096,Z1387,Z1387⟩,Z2017,Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3910,Z947,Z947⟩,Z1529,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z399 65),(R Z3315 u112 112),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3979,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1639,(R u57 Z2497 57)⟩,⟨⟨Z613,Z3531,Z613,Z613⟩,⟨(R u121 Z1260 121),Z4048,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,Z2658⟩,⟨⟨(R Z791 u112 112),Z3759,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1412,(R Z4112 u100 100),Z1412,Z1412⟩,(R u57 Z2078 57),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z3926,Z979,Z979⟩,Z1550,Z2345⟩,⟨⟨Z443,Z3341,Z443,Z443⟩,⟨(R u71 Z1142 71),Z3997,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1685 65),Z2551⟩,⟨⟨(R u6 Z647 6),Z3581,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1319 u122 122),Z4064,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1926,Z2686⟩,⟨⟨(R u65 Z835 65),Z3816,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1453,(R Z4128 u107 107),Z1453,Z1453⟩,Z2135,Z2837⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3205 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3945,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1573,Z2383⟩,⟨⟨Z490,Z3408,Z490,Z490⟩,⟨Z1178,Z4016,Z1178,Z1178⟩,(R Z1741 u100 100),(R Z2591 u122 122)⟩,⟨⟨Z686,Z3632,Z686,Z686⟩,⟨(R Z1371 u123 123),(R Z4080 u107 107),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1971 7),(R Z2748 u125 125)⟩,⟨⟨Z878,Z3860,Z878,Z878⟩,⟨Z1481,(R Z4144 u112 112),Z1481,Z1481⟩,(R u44 Z2226 44),Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z3886,Z924,Z924⟩,⟨Z1513,Z4164,Z1513,Z1513⟩,Z2297⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z3966,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1616,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R Z577 u108 108),Z3498,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1225 57),(R Z4036 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1803,(R Z2645 u123 123)⟩,⟨⟨Z739,Z3719,Z739,Z739⟩,⟨Z1392,Z4100,Z1392,Z1392⟩,Z2028,Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z3914,Z952,Z952⟩,Z1533,Z2329⟩,⟨⟨(R u65 Z408 65),Z3319,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,(R u1 Z1650 1),(R u121 Z2516 121)⟩,⟨⟨Z622,Z3550,Z622,Z622⟩,⟨(R Z1291 u58 58),Z4052,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1890,Z2663⟩,⟨⟨(R u1 Z800 1),Z3769,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1417,Z4116,Z1417,Z1417⟩,Z2086,Z2811⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3167,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z987,(R Z3930 u53 53),Z987,Z987⟩,Z1558,Z2355⟩,⟨⟨Z457,Z3373,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4001,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1699,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3596,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1343,Z4068,Z1343,Z1343⟩,(R u70 Z1941 70),(R Z2696 u100 100)⟩,⟨⟨Z847,Z3827,Z847,Z847⟩,⟨Z1459,(R Z4132 u112 112),Z1459,Z1459⟩,Z2161,Z2843⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3211,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,Z3950,Z1037,Z1037⟩,Z1579,Z2388⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,⟨Z1190,(R Z4020 u100 100),Z1190,Z1190⟩,(R Z1745 u100 100),Z2595⟩,⟨⟨(R u7 Z697 7),Z3644,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1375,Z4084,Z1375,Z1375⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨Z886,Z3864,Z886,Z886⟩,⟨Z1487,(R Z4148 u53 53),Z1487,Z1487⟩,(R u44 Z2230 44),Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2909,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3898,Z929,Z929⟩,Z1518,Z2302⟩,⟨⟨(R u1 Z370 1),Z3295,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1079,Z3971,Z1079,Z1079⟩,Z1625,(R u44 Z2442 44)⟩,⟨⟨Z590,Z3510,Z590,Z590⟩,⟨(R u57 Z1232 57),(R Z4040 u112 112),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1822,Z2649⟩,⟨⟨Z758,Z3735,Z758,Z758⟩,⟨Z1402,(R Z4104 u100 100),Z1402,Z1402⟩,(R (R Z2059 u100 100) u112 112),Z2791⟩⟩,⟨⟨⟨Z88,(R (R (R Z3099 u108 108) u122 122) u123 123),Z88,Z88⟩,⟨Z962,Z3918,Z962,Z962⟩,Z1537,Z2333⟩,⟨⟨Z417,Z3324,Z417,Z417⟩,⟨(R u7 Z1120 7),Z3989,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1670 65),(R u121 Z2525 121)⟩,⟨⟨(R Z631 u69 69),Z3568,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1295 u58 58),Z4056,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),Z2667⟩,⟨⟨(R u1 Z811 1),Z3778,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1421,Z4120,Z1421,Z1421⟩,(R u121 Z2107 121),Z2815⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3181 u58 58) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z3934,Z999,Z999⟩,Z1563,Z2363⟩,⟨⟨Z466,Z3380,Z466,Z466⟩,⟨(R u71 Z1156 71),(R Z4006 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1710,Z2573⟩,⟨⟨(R u70 Z668 70),Z3613,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1347 u59 59),(R Z4072 u53 53),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1949 70),Z2732⟩,⟨⟨Z858,Z3833,Z858,Z858⟩,⟨Z1466,Z4136,Z1466,Z1466⟩,(R Z2168 u122 122),Z2847⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3234 u59 59) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3954,Z1045,Z1045⟩,Z1584,Z2394⟩,⟨⟨(R Z525 u107 107),Z3427,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1198,(R Z4024 u112 112),Z1198,Z1198⟩,Z1752,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3661,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1379,Z4088,Z1379,Z1379⟩,(R u71 Z1994 71),Z2767⟩,⟨⟨Z895,Z3874,Z895,Z895⟩,⟨Z1493,Z4152,Z1493,Z1493⟩,(R u44 Z2234 44),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2925 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3904,Z937,Z937⟩,Z1523,Z2311⟩,⟨⟨(R u1 Z379 1),Z3303,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1635,(R Z2459 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3519,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1252 121),Z4044,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1857,Z2653⟩,⟨⟨Z771,Z3746,Z771,Z771⟩,⟨Z1407,(R (R Z4108 u53 53) u100 100),Z1407,Z1407⟩,(R u57 Z2070 57),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z3922,Z974,Z974⟩,Z1541,Z2340⟩,⟨⟨Z431,Z3331,Z431,Z431⟩,⟨(R u7 Z1127 7),Z3993,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1679 65),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z638 6),Z3574,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1307,Z4060,Z1307,Z1307⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨(R u65 Z828 65),Z3786,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1428,(R (R Z4124 u107 107) u112 112),Z1428,Z1428⟩,(R u44 Z2121 44),Z2833⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3198,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z3939,Z1003,Z1003⟩,Z1569,(R Z2377 u112 112)⟩,⟨⟨Z474,Z3386,Z474,Z474⟩,⟨Z1170,Z4011,Z1170,Z1170⟩,Z1724,Z2583⟩,⟨⟨(R u70 Z676 70),Z3617,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1353,Z4076,Z1353,Z1353⟩,Z1958,Z2739⟩,⟨⟨Z868,Z3841,Z868,Z868⟩,⟨(R Z1477 u125 125),(R Z4140 u112 112),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2188,Z2854⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3245,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z3958,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1588,Z2399⟩,⟨⟨Z529,Z3446,Z529,Z529⟩,⟨Z1207,Z4028,Z1207,Z1207⟩,Z1768,Z2621⟩,⟨⟨(R u71 Z721 71),Z3684,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1383,(R Z4092 u107 107),Z1383,Z1383⟩,(R u71 Z2002 71),(R Z2776 u53 53)⟩,⟨⟨Z902,Z3878,Z902,Z902⟩,⟨Z1499,Z4156,Z1499,Z1499⟩,(R u44 Z2240 44),Z2889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2898,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3883,Z916,Z916⟩,⟨Z1510,(R Z4161 u53 53),Z1510,Z1510⟩,Z2280⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),(R Z3963 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1612 u64 64),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z574,Z3489,Z574,Z574⟩,⟨Z1216,Z4033,Z1216,Z1216⟩,(R (R Z1796 u100 100) u107 107),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3710,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1388,(R Z4097 u53 53),Z1388,Z1388⟩,Z2019,Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,Z3911,Z949,Z949⟩,Z1530,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z402 65),(R Z3316 u112 112),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1102 70),Z3980,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1640,(R u57 Z2502 57)⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,⟨(R u121 Z1261 121),Z4049,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1884,Z2659⟩,⟨⟨Z792,Z3762,Z792,Z792⟩,⟨Z1414,(R Z4113 u107 107),Z1414,Z1414⟩,(R u57 Z2080 57),Z2803⟩⟩,⟨⟨⟨Z161,(R u57 Z3118 57),Z161,Z161⟩,⟨Z981,Z3927,Z981,Z981⟩,Z1552,Z2346⟩,⟨⟨Z450,Z3351,Z450,Z450⟩,⟨(R u71 Z1144 71),Z3998,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1687,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3589,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1320 u122 122),(R Z4065 u100 100),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1935 70),Z2688⟩,⟨⟨(R u65 Z837 65),Z3823,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1455,(R Z4129 u107 107),Z1455,Z1455⟩,(R Z2142 u58 58),Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3206 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z3946,Z1032,Z1032⟩,Z1575,Z2384⟩,⟨⟨Z493,Z3412,Z493,Z493⟩,⟨Z1181,Z4017,Z1181,Z1181⟩,(R Z1742 u100 100),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3633,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1372 u123 123),Z4081,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨Z880,Z3861,Z880,Z880⟩,⟨Z1482,(R Z4145 u112 112),Z1482,Z1482⟩,(R u44 Z2227 44),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2906,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z3895,Z925,Z925⟩,⟨Z1514,Z4165,Z1514,Z1514⟩,Z2298⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3291,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z3967,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1617,(R u44 Z2436 44)⟩,⟨⟨(R Z578 u108 108),Z3500,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1226 57),Z4037,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u44 Z1804 44),(R Z2646 u123 123)⟩,⟨⟨Z749,Z3725,Z749,Z749⟩,⟨Z1393,Z4101,Z1393,Z1393⟩,Z2033,Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z953,(R Z3915 u100 100),Z953,Z953⟩,Z1534,Z2330⟩,⟨⟨(R u65 Z409 65),Z3320,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1113 7),Z3985,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1655 1),(R u121 Z2519 121)⟩,⟨⟨Z625,Z3563,Z625,Z625⟩,⟨(R Z1292 u58 58),(R Z4053 u107 107),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1892,Z2664⟩,⟨⟨(R u1 Z802 1),Z3771,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1418,Z4117,Z1418,Z1418⟩,(R u121 Z2096 121),Z2812⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3178,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,Z3931,Z990,Z990⟩,Z1560,Z2360⟩,⟨⟨Z459,Z3375,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4002,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1701,Z2568⟩,⟨⟨(R u70 Z661 70),Z3598,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1344 u59 59),(R Z4069 u112 112),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1944 70),(R Z2698 u100 100)⟩,⟨⟨Z850,Z3828,Z850,Z850⟩,⟨Z1460,Z4133,Z1460,Z1460⟩,(R (R Z2164 u108 108) u122 122),Z2844⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3231,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z3951,Z1039,Z1039⟩,Z1581,Z2390⟩,⟨⟨Z512,Z3422,Z512,Z512⟩,⟨Z1191,Z4021,Z1191,Z1191⟩,Z1746,Z2607⟩,⟨⟨(R u7 Z700 7),Z3645,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1376,(R Z4085 u53 53),Z1376,Z1376⟩,Z1979,Z2764⟩,⟨⟨Z889,Z3866,Z889,Z889⟩,⟨Z1488,Z4149,Z1488,Z1488⟩,(R u44 Z2231 44),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2910,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3901,Z931,Z931⟩,Z1519,Z2303⟩,⟨⟨(R u1 Z373 1),Z3297,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z3972,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1628,Z2444⟩,⟨⟨Z596,Z3512,Z596,Z596⟩,⟨(R u121 Z1246 121),Z4041,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1852,Z2650⟩,⟨⟨Z760,Z3737,Z760,Z760⟩,⟨Z1403,(R (R Z4105 u100 100) u112 112),Z1403,Z1403⟩,(R (R Z2063 u100 100) u112 112),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,(R Z3919 u107 107),Z964,Z964⟩,Z1538,Z2335⟩,⟨⟨Z421,Z3325,Z421,Z421⟩,⟨(R u7 Z1122 7),Z3990,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1673 65),(R u121 Z2528 121)⟩,⟨⟨(R Z632 u69 69),Z3569,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1297,Z4057,Z1297,Z1297⟩,(R Z1903 u69 69),Z2674⟩,⟨⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1422,Z4121,Z1422,Z1422⟩,(R u121 Z2109 121),Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3182 u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,Z1564,Z2365⟩,⟨⟨Z468,Z3382,Z468,Z468⟩,⟨Z1158,Z4007,Z1158,Z1158⟩,Z1715,Z2577⟩,⟨⟨(R u70 Z670 70),Z3614,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1348 u59 59),Z4073,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1950 70),Z2733⟩,⟨⟨Z860,Z3835,Z860,Z860⟩,⟨Z1468,Z4137,Z1468,Z1468⟩,(R (R Z2169 u108 108) u122 122),Z2849⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3235 u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,(R Z3955 u100 100),Z1048,Z1048⟩,Z1585,Z2395⟩,⟨⟨(R Z526 u107 107),Z3441,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1200,Z4025,Z1200,Z1200⟩,Z1754,Z2617⟩,⟨⟨(R u71 Z714 71),Z3663,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1380,Z4089,Z1380,Z1380⟩,(R u71 Z1997 71),Z2768⟩,⟨⟨Z896,Z3875,Z896,Z896⟩,⟨Z1494,(R Z4153 u53 53),Z1494,Z1494⟩,(R u44 Z2235 44),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z3905,Z939,Z939⟩,Z1525,Z2313⟩,⟨⟨(R u1 Z386 1),Z3305,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1636,Z2488⟩,⟨⟨Z609,Z3521,Z609,Z609⟩,⟨(R u121 Z1255 121),Z4045,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1863,Z2654⟩,⟨⟨(R Z787 u112 112),Z3749,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1408,(R Z4109 u100 100),Z1408,Z1408⟩,(R u57 Z2072 57),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3106 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,(R Z3923 u112 112),Z975,Z975⟩,Z1544,Z2341⟩,⟨⟨Z433,Z3333,Z433,Z433⟩,⟨(R u7 Z1129 7),Z3994,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1681 65),Z2537⟩,⟨⟨(R u6 Z641 6),Z3575,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1312,Z4061,Z1312,Z1312⟩,(R u6 Z1920 6),Z2680⟩,⟨⟨(R u65 Z830 65),Z3787,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1450,(R Z4125 u107 107),Z1450,Z1450⟩,Z2124,Z2834⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3199,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z3941,Z1004,Z1004⟩,Z1570,(R Z2379 u112 112)⟩,⟨⟨Z478,Z3388,Z478,Z478⟩,⟨Z1172,Z4013,Z1172,Z1172⟩,Z1725,Z2586⟩,⟨⟨(R u70 Z677 70),Z3619,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1359,Z4077,Z1359,Z1359⟩,(R u7 Z1962 7),Z2742⟩,⟨⟨Z870,Z3854,Z870,Z870⟩,⟨(R Z1478 u125 125),(R Z4141 u112 112),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2196 u59 59),Z2855⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3246,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),(R Z3959 u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1589,Z2401⟩,⟨⟨(R u44 Z531 44),Z3469,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1210,Z4029,Z1210,Z1210⟩,Z1769,Z2624⟩,⟨⟨(R u71 Z723 71),Z3689,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1384,Z4093,Z1384,Z1384⟩,(R u71 Z2003 71),(R Z2778 u53 53)⟩,⟨⟨Z903,Z3879,Z903,Z903⟩,⟨Z1500,Z4157,Z1500,Z1500⟩,(R u44 Z2241 44),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2899,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z3884,Z919,Z919⟩,⟨Z1511,Z4162,Z1511,Z1511⟩,Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),(R Z3964 u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1613 u64 64),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R Z575 u108 108),Z3491,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1220 57),Z4034,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1797 u100 100) u107 107),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3716,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1389,Z4098,Z1389,Z1389⟩,Z2023,Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z3912,Z950,Z950⟩,Z1531,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3317,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1103 70),Z3981,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1644 1),(R u57 Z2503 57)⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,⟨Z1263,Z4050,Z1263,Z1263⟩,Z1886,Z2660⟩,⟨⟨(R u1 Z795 1),Z3763,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1415,Z4114,Z1415,Z1415⟩,(R u57 Z2081 57),Z2805⟩⟩,⟨⟨⟨Z163,(R u57 Z3124 57),Z163,Z163⟩,⟨Z984,Z3928,Z984,Z984⟩,Z1553,Z2348⟩,⟨⟨Z451,Z3353,Z451,Z451⟩,⟨(R u71 Z1146 71),(R Z3999 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1693,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3591,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),Z4066,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),Z2691⟩,⟨⟨Z840,Z3825,Z840,Z840⟩,⟨Z1456,(R Z4130 u107 107),Z1456,Z1456⟩,Z2148,Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3207 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,Z1576,Z2385⟩,⟨⟨Z495,Z3413,Z495,Z495⟩,⟨Z1184,Z4018,Z1184,Z1184⟩,(R Z1743 u100 100),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3635,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1373 u123 123),(R Z4082 u112 112),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1976 7),(R Z2751 u125 125)⟩,⟨⟨Z882,Z3862,Z882,Z882⟩,⟨Z1485,(R Z4146 u112 112),Z1485,Z1485⟩,(R u44 Z2228 44),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2907,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3896,Z926,Z926⟩,⟨Z1516,Z4166,Z1516,Z1516⟩,Z2299⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3292,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z3968,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1618,Z2437⟩,⟨⟨(R Z579 u108 108),Z3501,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1229 57),(R Z4038 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u44 Z1810 44),Z2647⟩,⟨⟨Z751,Z3729,Z751,Z751⟩,⟨Z1394,(R Z4102 u100 100),Z1394,Z1394⟩,Z2034,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z955,(R Z3916 u100 100),Z955,Z955⟩,Z1535,Z2331⟩,⟨⟨(R u65 Z411 65),Z3321,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1116 7),Z3986,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1659 1),(R u121 Z2522 121)⟩,⟨⟨(R Z627 u69 69),Z3564,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z4054,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1895,Z2665⟩,⟨⟨(R u1 Z806 1),Z3775,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1419,(R Z4118 u53 53),Z1419,Z1419⟩,(R u121 Z2098 121),Z2813⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3179 u58 58) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z993,Z3932,Z993,Z993⟩,Z1561,Z2361⟩,⟨⟨Z460,Z3376,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4003,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1705,Z2570⟩,⟨⟨(R u70 Z664 70),Z3603,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1345 u59 59),Z4070,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1946 70),Z2729⟩,⟨⟨Z854,Z3829,Z854,Z854⟩,⟨Z1462,Z4134,Z1462,Z1462⟩,(R (R Z2166 u108 108) u122 122),Z2845⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3232 u59 59) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z3952,Z1041,Z1041⟩,Z1582,Z2392⟩,⟨⟨(R Z522 u107 107),Z3424,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1194,(R Z4022 u107 107),Z1194,Z1194⟩,Z1747,Z2610⟩,⟨⟨(R u7 Z701 7),Z3651,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1377,Z4086,Z1377,Z1377⟩,(R u71 Z1988 71),Z2765⟩,⟨⟨Z892,Z3868,Z892,Z892⟩,⟨Z1490,Z4150,Z1490,Z1490⟩,(R u44 Z2232 44),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2923 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3902,Z933,Z933⟩,Z1520,Z2304⟩,⟨⟨(R u1 Z376 1),Z3299,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z3973,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1629,(R u44 Z2446 44)⟩,⟨⟨Z599,Z3515,Z599,Z599⟩,⟨(R u121 Z1249 121),Z4042,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1853,Z2651⟩,⟨⟨Z761,Z3739,Z761,Z761⟩,⟨Z1404,(R Z4106 u100 100),Z1404,Z1404⟩,Z2064,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,(R Z3920 u107 107),Z966,Z966⟩,Z1539,Z2337⟩,⟨⟨Z424,Z3327,Z424,Z424⟩,⟨(R u7 Z1124 7),(R Z3991 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1675 65),(R u121 Z2529 121)⟩,⟨⟨Z633,Z3570,Z633,Z633⟩,⟨Z1298,(R Z4058 u53 53),Z1298,Z1298⟩,Z1905,Z2675⟩,⟨⟨(R u65 Z824 65),Z3783,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1423,Z4122,Z1423,Z1423⟩,(R Z2112 u107 107),Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3183 u58 58),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z3937,Z1001,Z1001⟩,Z1566,Z2372⟩,⟨⟨Z469,Z3384,Z469,Z469⟩,⟨Z1163,Z4009,Z1163,Z1163⟩,Z1716,Z2579⟩,⟨⟨(R u70 Z673 70),Z3615,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1349,Z4074,Z1349,Z1349⟩,(R u70 Z1951 70),Z2736⟩,⟨⟨Z863,Z3837,Z863,Z863⟩,⟨Z1471,Z4138,Z1471,Z1471⟩,(R u44 Z2175 44),Z2850⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3236 u59 59) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),(R Z3956 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1586,Z2396⟩,⟨⟨Z527,Z3443,Z527,Z527⟩,⟨Z1202,Z4026,Z1202,Z1202⟩,Z1760,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3670,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1381,(R Z4090 u100 100),Z1381,Z1381⟩,(R u71 Z1999 71),Z2770⟩,⟨⟨Z897,Z3876,Z897,Z897⟩,⟨Z1496,Z4154,Z1496,Z1496⟩,(R u44 Z2236 44),Z2886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2927 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z3906,Z942,Z942⟩,Z1526,Z2317⟩,⟨⟨Z391,Z3308,Z391,Z391⟩,⟨(R u70 Z1097 70),Z3977,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1637,(R u57 Z2490 57)⟩,⟨⟨Z610,Z3522,Z610,Z610⟩,⟨(R u121 Z1257 121),Z4046,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R Z1875 u5 5) u53 53),Z2656⟩,⟨⟨(R Z789 u112 112),Z3756,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1410,(R Z4110 u100 100),Z1410,Z1410⟩,(R u57 Z2074 57),Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3111 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z3924 u112 112),Z976,Z976⟩,Z1547,Z2342⟩,⟨⟨Z437,Z3335,Z437,Z437⟩,⟨(R u7 Z1130 7),(R Z3995 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1682 65),Z2541⟩,⟨⟨(R u6 Z642 6),Z3577,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1317 u122 122),Z4062,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1923 6),Z2682⟩,⟨⟨(R u65 Z832 65),Z3789,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1451,(R Z4126 u107 107),Z1451,Z1451⟩,(R u44 Z2128 44),Z2835⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3200,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1006,Z3943,Z1006,Z1006⟩,Z1571,(R Z2381 u112 112)⟩,⟨⟨Z480,Z3390,Z480,Z480⟩,⟨Z1174,Z4014,Z1174,Z1174⟩,Z1727,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3620,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1365,(R Z4078 u100 100),Z1365,Z1365⟩,(R u7 Z1967 7),Z2745⟩,⟨⟨Z873,Z3858,Z873,Z873⟩,⟨(R Z1479 u125 125),(R (R Z4142 u53 53) u112 112),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u44 Z2224 44),Z2856⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3247,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,(R Z3960 u107 107),Z1057,Z1057⟩,(R Z1609 u64 64),Z2404⟩,⟨⟨(R u44 Z534 44),Z3470,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1212,Z4030,Z1212,Z1212⟩,Z1784,Z2626⟩,⟨⟨(R u71 Z726 71),Z3690,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1385,(R Z4094 u112 112),Z1385,Z1385⟩,(R u71 Z2004 71),Z2780⟩,⟨⟨Z905,Z3880,Z905,Z905⟩,⟨Z1505,(R Z4158 u53 53),Z1505,Z1505⟩,(R u44 Z2242 44),Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2903,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z3885,Z921,Z921⟩,⟨Z1512,Z4163,Z1512,Z1512⟩,Z2285⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3261 u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z3965,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1614,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R Z576 u108 108),Z3495,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1223 57),Z4035,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1800,(R Z2644 u123 123)⟩,⟨⟨Z735,Z3718,Z735,Z735⟩,⟨Z1390,Z4099,Z1390,Z1390⟩,Z2025,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z3913,Z951,Z951⟩,Z1532,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3318,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z3982,Z1105,Z1105⟩,(R u1 Z1649 1),(R Z2511 u53 53)⟩,⟨⟨Z619,Z3548,Z619,Z619⟩,⟨Z1269,(R Z4051 u100 100),Z1269,Z1269⟩,Z1889,Z2662⟩,⟨⟨(R u1 Z798 1),Z3767,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1416,(R Z4115 u112 112),Z1416,Z1416⟩,(R u57 Z2083 57),Z2806⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3158,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z986,(R Z3929 u53 53),Z986,Z986⟩,Z1555,Z2351⟩,⟨⟨Z454,Z3372,Z454,Z454⟩,⟨(R u71 Z1148 71),(R Z4000 u112 112),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1696,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3593,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,(R Z4067 u107 107),Z1322,Z1322⟩,(R u70 Z1940 70),(R Z2694 u100 100)⟩,⟨⟨Z845,Z3826,Z845,Z845⟩,⟨Z1457,(R Z4131 u107 107),Z1457,Z1457⟩,Z2152,Z2841⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3209 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3949,Z1035,Z1035⟩,Z1578,Z2386⟩,⟨⟨Z496,Z3415,Z496,Z496⟩,⟨Z1186,Z4019,Z1186,Z1186⟩,Z1744,Z2594⟩,⟨⟨(R u7 Z695 7),Z3641,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1374 u123 123),Z4083,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1977 7),(R Z2752 u125 125)⟩,⟨⟨Z884,Z3863,Z884,Z884⟩,⟨Z1486,Z4147,Z1486,Z1486⟩,(R u44 Z2229 44),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2908,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3897,Z928,Z928⟩,⟨Z1517,Z4167,Z1517,Z1517⟩,Z2300⟩,⟨⟨Z368,Z3294,Z368,Z368⟩,⟨(R u6 Z1077 6),(R Z3970 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1623,(R u44 Z2440 44)⟩,⟨⟨Z580,Z3508,Z580,Z580⟩,⟨(R u57 Z1231 57),Z4039,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1812,Z2648⟩,⟨⟨Z755,Z3733,Z755,Z755⟩,⟨Z1400,(R (R Z4103 u100 100) u107 107),Z1400,Z1400⟩,Z2040,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3096,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z956,Z3917,Z956,Z956⟩,Z1536,Z2332⟩,⟨⟨(R u65 Z412 65),Z3323,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1118 7),Z3988,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1661,(R u121 Z2523 121)⟩,⟨⟨(R Z628 u69 69),Z3566,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1294 u58 58),(R Z4055 u112 112),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1900 u69 69),Z2666⟩,⟨⟨(R u1 Z809 1),Z3776,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1420,Z4119,Z1420,Z1420⟩,(R u121 Z2100 121),Z2814⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3180 u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z3933,Z998,Z998⟩,Z1562,Z2362⟩,⟨⟨Z463,Z3378,Z463,Z463⟩,⟨(R u71 Z1155 71),(R Z4005 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1707,Z2571⟩,⟨⟨(R u70 Z667 70),Z3610,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1346 u59 59),Z4071,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1947 70),Z2730⟩,⟨⟨Z856,Z3830,Z856,Z856⟩,⟨Z1465,(R Z4135 u53 53),Z1465,Z1465⟩,(R (R Z2167 u108 108) u122 122),Z2846⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3233 u59 59) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3953,Z1043,Z1043⟩,Z1583,Z2393⟩,⟨⟨(R Z524 u107 107),Z3425,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1196,Z4023,Z1196,Z1196⟩,Z1751,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3654,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1378,Z4087,Z1378,Z1378⟩,(R u71 Z1993 71),Z2766⟩,⟨⟨Z894,Z3873,Z894,Z894⟩,⟨Z1492,Z4151,Z1492,Z1492⟩,(R u44 Z2233 44),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2924 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3903,Z935,Z935⟩,Z1522,Z2306⟩,⟨⟨(R u1 Z377 1),Z3301,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1634,Z2450⟩,⟨⟨(R Z601 u5 5),Z3517,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1251 121),(R Z4043 u53 53),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1854,Z2652⟩,⟨⟨Z766,Z3742,Z766,Z766⟩,⟨Z1405,(R Z4107 u100 100),Z1405,Z1405⟩,(R u57 Z2067 57),Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z3921,Z973,Z973⟩,Z1540,Z2339⟩,⟨⟨Z427,Z3328,Z427,Z427⟩,⟨(R u7 Z1126 7),(R Z3992 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1676 65),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z635 6),Z3572,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1303,Z4059,Z1303,Z1303⟩,(R u6 Z1909 6),Z2677⟩,⟨⟨(R u65 Z826 65),Z3784,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1424,(R Z4123 u107 107),Z1424,Z1424⟩,Z2117,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3184 u58 58) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z3938,Z1002,Z1002⟩,Z1567,Z2374⟩,⟨⟨Z472,Z3385,Z472,Z472⟩,⟨Z1168,Z4010,Z1168,Z1168⟩,Z1718,Z2580⟩,⟨⟨(R u70 Z674 70),Z3616,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1350,Z4075,Z1350,Z1350⟩,Z1952,Z2738⟩,⟨⟨Z866,Z3839,Z866,Z866⟩,⟨(R Z1476 u125 125),Z4139,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2181,Z2853⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3237 u59 59),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3957,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1587,Z2398⟩,⟨⟨Z528,Z3445,Z528,Z528⟩,⟨Z1204,(R Z4027 u53 53),Z1204,Z1204⟩,Z1763,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3672,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1382,Z4091,Z1382,Z1382⟩,(R u71 Z2000 71),Z2771⟩,⟨⟨Z898,Z3877,Z898,Z898⟩,⟨Z1497,Z4155,Z1497,Z1497⟩,(R u44 Z2238 44),Z2887⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2928 57),Z35,Z35⟩,⟨Z945,Z3908,Z945,Z945⟩,Z1528,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z396 65),(R Z3314 u112 112),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z3978,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1638,(R u57 Z2496 57)⟩,⟨⟨Z612,Z3524,Z612,Z612⟩,⟨(R u121 Z1258 121),Z4047,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1880,Z2657⟩,⟨⟨(R Z790 u112 112),Z3757,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1411,(R Z4111 u100 100),Z1411,Z1411⟩,(R u57 Z2076 57),Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3112 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z3925,Z977,Z977⟩,Z1549,Z2343⟩,⟨⟨Z440,Z3339,Z440,Z440⟩,⟨(R u71 Z1139 71),(R Z3996 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1684 65),Z2548⟩,⟨⟨(R u6 Z644 6),Z3579,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1318 u122 122),Z4063,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1925 6),Z2684⟩,⟨⟨(R u65 Z834 65),Z3792,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1452,(R (R Z4127 u53 53) u107 107),Z1452,Z1452⟩,(R u44 Z2132 44),Z2836⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3204,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,Z3944,Z1009,Z1009⟩,Z1572,Z2382⟩,⟨⟨Z484,Z3401,Z484,Z484⟩,⟨Z1176,Z4015,Z1176,Z1176⟩,Z1736,(R Z2589 u122 122)⟩,⟨⟨Z682,Z3621,Z682,Z682⟩,⟨(R Z1370 u123 123),Z4079,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1968 7),(R Z2747 u125 125)⟩,⟨⟨Z875,Z3859,Z875,Z875⟩,⟨(R Z1480 u125 125),(R Z4143 u112 112),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u44 Z2225 44),Z2857⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3257,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z3961,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1610 u64 64),Z2422⟩,⟨⟨(R u44 Z540 44),Z3472,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1213,Z4031,Z1213,Z1213⟩,(R (R Z1794 u100 100) u107 107),Z2627⟩,⟨⟨(R u71 Z727 71),Z3696,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1386,Z4095,Z1386,Z1386⟩,Z2005,Z2781⟩,⟨⟨Z907,Z3881,Z907,Z907⟩,⟨Z1508,(R Z4159 u53 53),Z1508,Z1508⟩,(R u44 Z2247 44),Z2896⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1847690 ok1847690)
