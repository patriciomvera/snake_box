import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2434507 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138549740404776) (lf 286739) (lf 286739)) (lf 4094009387) (lf 13826064583) (lf 131957033566376)) (node (lf 99516339658901) (lf 3959857203) (lf 14966989007) (lf 62129856929871)) (node (lf 10537361557) (lf 279255615845777434) (lf 51133398278219) (lf 141304224686305)) (node (lf 55528894341157) (lf 35738356162593) (lf 1153045214564909264) (lf 3195187))) (node (node (node (lf 368669) (lf 119859250413626) (lf 368669) (lf 368669)) (lf 15906218149) (lf 128107668971721) (lf 130857723322570)) (node (lf 252215324504653832) (lf 270245118056103956) (lf 12396644407632502292552) (lf 131957436268718)) (node (lf 10671579287) (lf 68723570860077) (lf 53332555817045) (lf 3350935)) (node (lf 2751782947) (lf 9445602264933327044768) (lf 59930162520133) (lf 3342663))) (node (node (node (lf 1204243) (lf 1638472) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 129206509461699) (lf 62129722662989)) (node (lf 7969822190145161576584) (lf 1515577) (lf 5704933443) (lf 132507057856721)) (node (lf 106113677910173) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3326223)) (node (lf 3837174995301750308872) (lf 55530236715075) (lf 129757741613220) (lf 3195245))) (node (node (node (lf 29139004465171) (lf 1917034) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126824) (lf 14027432139) (lf 139104127639757)) (node (lf 120409073868947) (lf 12953526425) (lf 118761551593620) (lf 68726792364093)) (node (lf 3422855203) (lf 4362592315) (lf 53332690051153) (lf 3195173)) (node (lf 10994736874783114616866) (lf 125908377182403) (lf 860201) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 44535120453641) (lf 61030211084363)) (node (lf 810733705035423890) (lf 3959840787) (lf 16040714443) (lf 7584211023)) (node (lf 12684861589) (lf 104466222637226) (lf 423388948615282762) (lf 141304157569248)) (node (lf 99517145063587) (lf 292768064398032928) (lf 9445746397715736690848) (lf 3178813))) (node (node (node (lf 1417373) (lf 131953878499386) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 8560262142083443769480) (lf 130857655943338)) (node (lf 119307280507029) (lf 103366442524836) (lf 123709085573325) (lf 62129856946257)) (node (lf 14966579351) (lf 68723839311925) (lf 51133398294605) (lf 3326217)) (node (lf 96218610196643) (lf 5033730115) (lf 486445941139456036) (lf 3293515))) (node (node (node (lf 5570207763) (lf 131954818023496) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 1053955576194228418) (lf 68726792429645)) (node (lf 50031738707987) (lf 31339638497305) (lf 12470404363979179180050) (lf 141303419314353)) (node (lf 106113677893785) (lf 106115557138605) (lf 6510338127) (lf 3277077)) (node (lf 128104984289447) (lf 46734412161093) (lf 57181181886502) (lf 3285391))) (node (node (node (lf 46731190542357) (lf 131956025983066) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 15906513101) (lf 132507057823917)) (node (lf 981886983952621714) (lf 101716973658265) (lf 118761551593620) (lf 68726725247036)) (node (lf 6644129827) (lf 4228341791) (lf 53332622934048) (lf 3211559)) (node (lf 129204227498147) (lf 125908377247941) (lf 62129454227497) (lf 138548666662936)))) (node (node (node (node (lf 40134926082057) (lf 125356405981236) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 119310502125765) (lf 495455339820105802)) (node (lf 87421443301523) (lf 33538661834773) (lf 8781650092566125297862) (lf 7449960495)) (node (lf 6375612447) (lf 104466155389082) (lf 423388398255423514) (lf 3162371)) (node (lf 125906229436579) (lf 141300197744801) (lf 6778806339) (lf 3309887))) (node (node (node (lf 385055) (lf 1572928) (lf 385055) (lf 385055)) (lf 7449468971) (lf 12175328513094859710530) (lf 62129722712141)) (node (lf 101715631349909) (lf 846777897163456660) (lf 123709085556937) (lf 508967238012370992)) (node (lf 35736342749209) (lf 68723570810909) (lf 68725718605853) (lf 3260685)) (node (lf 95668787273890) (lf 5570617411) (lf 130307766132933) (lf 3277139))) (node (node (node (lf 5570256915) (lf 123159530176596) (lf 5570256915) (lf 5570256915)) (lf 35737416622121) (lf 6241755211) (lf 110016824868412175078228012)) (node (lf 102815008792731) (lf 4362543145) (lf 46734814781461) (lf 9445818464107209818288)) (node (lf 864779649745649816) (lf 139101174472861) (lf 12913153249393756454942) (lf 3195163)) (node (lf 8560118009301034123428) (lf 11953868503918762827842) (lf 7584161893) (lf 92369177608216))) (node (node (node (lf 10182981046451145187346) (lf 131956428636256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030833321) (lf 5436465223) (lf 139104127590573)) (node (lf 4093878299) (lf 34638710399027) (lf 123709622395033) (lf 17181941948)) (node (lf 93469629776035) (lf 106115691405471) (lf 123710025179345) (lf 3195179)) (node (lf 129205167055019) (lf 1026937276964839618) (lf 7584161833) (lf 109962437656616)))) (node (node (node (node (lf 110512261243017) (lf 105565599039546) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 119311039013061) (lf 495454789460115498)) (node (lf 86871620378770) (lf 33538661720085) (lf 53331750395977) (lf 909359)) (node (lf 10805829787) (lf 68723839311931) (lf 14899962010) (lf 3227907)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 811043) (lf 3227973))) (node (node (node (lf 1433759) (lf 128655746220096) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 120410282221763) (lf 59930565189677)) (node (lf 119309428072601) (lf 1564839) (lf 1008921229322191048) (lf 132507192074449)) (node (lf 53330676293661) (lf 106115557187757) (lf 68725987057741) (lf 3211535)) (node (lf 2066251531580122365960) (lf 13624729795) (lf 129757943210180) (lf 3277151))) (node (node (node (lf 84672462880915) (lf 138552693194836) (lf 84672462880915) (lf 84672462880915)) (lf 62125695672361) (lf 7315529805) (lf 132507057873069)) (node (lf 120409073885339) (lf 12953526453) (lf 46734747664404) (lf 811059)) (node (lf 1008911880453062808) (lf 9298023808194401632412) (lf 123160269373598) (lf 3211553)) (node (lf 8560118009301034107016) (lf 117111478853827) (lf 925801) (lf 109961363914776))) (node (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 1080961229026328744) (lf 6375989319) (lf 9298240007368015970476)) (node (lf 4093878293) (lf 279256166205636650) (lf 123159866572952) (lf 7449862207)) (node (lf 55528894275619) (lf 12819325087) (lf 123710025113761) (lf 3178801)) (node (lf 1053944579064430763) (lf 5302198343) (lf 132506789388457) (lf 123156577386536))))) (node (node (node (node (node (lf 548883) (lf 102266661453876) (lf 548883) (lf 548883)) (lf 7315234859) (lf 13826056386) (lf 128108407095464)) (node (lf 117108525703317) (lf 3557187619) (lf 16040730831) (lf 925807)) (node (lf 12684861595) (lf 105016045559963) (lf 51133398278171) (lf 141304224686273)) (node (lf 10773132750418941878306) (lf 35738221944865) (lf 1013431976446263456) (lf 3309875))) (node (node (node (lf 630813) (lf 123157785346106) (lf 630813) (lf 630813)) (lf 15906349229) (lf 7969930299079227113608) (lf 130857723322538)) (node (lf 252219172996694024) (lf 270246767524872212) (lf 12396716465226540220488) (lf 131957436039342)) (node (lf 12819095707) (lf 68723570860061) (lf 53332555817037) (lf 3178761)) (node (lf 3154452519) (lf 9445602263833815416992) (lf 59930162520101) (lf 3162443))) (node (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 129207314800843) (lf 62129722662957)) (node (lf 7969822190145161560200) (lf 35737953542185) (lf 5704933395) (lf 141303419347121)) (node (lf 106113677910169) (lf 139100906021045) (lf 105181121531399715726917660) (lf 3178773)) (node (lf 97318121824421) (lf 46734412128323) (lf 7449665575) (lf 3244397))) (node (node (node (lf 46731190509587) (lf 1966192) (lf 46731190509587) (lf 46731190509587)) (lf 11216124835161333678124) (lf 13758980293) (lf 139104127639725)) (node (lf 837756402579759250) (lf 12416524441) (lf 14497259668) (lf 8389492828)) (node (lf 6644080675) (lf 4362592303) (lf 53332690051105) (lf 3227941)) (node (lf 102816082665643) (lf 117111747322053) (lf 7047028777) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 1474612) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 468414498119122952) (lf 61030211084331)) (node (lf 954848893111279762) (lf 11289668610479358230546) (lf 14966972615) (lf 7584210991)) (node (lf 846764701413228692) (lf 104466222637210) (lf 423388948615282714) (lf 141304157569216)) (node (lf 125905424130211) (lf 292766964886405152) (lf 1153045214162190496) (lf 3277117))) (node (node (node (lf 1679517) (lf 138550948364346) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 8560262142083443753096) (lf 1941613)) (node (lf 119307817394327) (lf 103366442524820) (lf 123709085573321) (lf 508967238281003088)) (node (lf 14966841503) (lf 68723839311917) (lf 68725718605909) (lf 3178765)) (node (lf 11342766243) (lf 5570601027) (lf 468429893160960036) (lf 3342667))) (node (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 1053962173398212802) (lf 68726792429613)) (node (lf 10404224882845128286226) (lf 3825639465) (lf 1744981) (lf 9445818464107210014928)) (node (lf 123705863938201) (lf 106115557138589) (lf 6510338079) (lf 3227927)) (node (lf 128104984289445) (lf 55530505183301) (lf 60480119423014) (lf 3252619))) (node (node (node (lf 46732801155093) (lf 138553095848026) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849705) (lf 15906480325) (lf 139104396091597)) (node (lf 1286173) (lf 106115288604825) (lf 123709622493385) (lf 141304224653501)) (node (lf 11208532131) (lf 11732417495893935505438) (lf 436900847076114464) (lf 3227943)) (node (lf 129205167038635) (lf 954875284611965122) (lf 7047258185) (lf 98967321215016)))) (node (node (node (node (lf 145138219417609) (lf 128654940913716) (lf 145138219417609) (lf 145138219417609)) (lf 11611234469) (lf 128106595147973) (lf 495455339820105770)) (node (lf 10268893331) (lf 29140480991253) (lf 1712209) (lf 7449960527)) (node (lf 4228112411) (lf 1548349) (lf 122610245001371) (lf 3187075)) (node (lf 99517413531813) (lf 106115557105825) (lf 6778806307) (lf 3350935))) (node (node (node (lf 647199) (lf 119859653066816) (lf 647199) (lf 647199)) (lf 4228243495) (lf 113813212455107) (lf 62129722712109)) (node (lf 119307817394325) (lf 1564857) (lf 132505178579145) (lf 141303419363565)) (node (lf 53330676293663) (lf 95507501207548606221221916) (lf 53332555767885) (lf 3293453)) (node (lf 1384489) (lf 6644359235) (lf 130307766132901) (lf 3277149))) (node (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 7315497035) (lf 132507057873125)) (node (lf 120407194837147) (lf 4362543129) (lf 51132995510293) (lf 9445818464106941382832)) (node (lf 1008894837821505688) (lf 139100905971885) (lf 123710025195727) (lf 3244315)) (node (lf 8560081976655523119240) (lf 11953940561512800755778) (lf 860261) (lf 98966247473176))) (node (node (node (lf 10182981059645553156114) (lf 138553498501216) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607917) (lf 6376005711) (lf 9298240007368016167116)) (node (lf 6241361947) (lf 34638710399019) (lf 123159866671304) (lf 140754468831420)) (node (lf 1351717) (lf 12953575599) (lf 141302345490649) (lf 3244331)) (node (lf 129205167022243) (lf 1026937276964864197) (lf 62129453998121) (lf 116559507521576)))) (node (node (node (node (lf 11275534473) (lf 109963645616186) (lf 11275534473) (lf 11275534473)) (lf 12685025453) (lf 128107132035269) (lf 131407546245291)) (node (lf 1253401) (lf 270246767524986916) (lf 62127843418185) (lf 132507192090831)) (node (lf 10805829783) (lf 33539064504365) (lf 122060489179290) (lf 3260675)) (node (lf 810742502202319010) (lf 9445602264933595545776) (lf 7181459523) (lf 3342661))) (node (node (node (lf 1695903) (lf 131954281152576) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 129206375243971) (lf 68726792478797)) (node (lf 6789122479188201341064) (lf 1564823) (lf 1080978823360118984) (lf 132507192074417)) (node (lf 53330676293657) (lf 106115557187741) (lf 68725987057693) (lf 3244303)) (node (lf 3837174995301750325284) (lf 111063963566275) (lf 129757943210148) (lf 3318163))) (node (node (node (lf 1220629) (lf 1785946) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 6241755205) (lf 139104127639781)) (node (lf 102815008776339) (lf 12416622761) (lf 50583239688212) (lf 679987)) (node (lf 1335331) (lf 9298010295745849426076) (lf 123160269275294) (lf 3277089)) (node (lf 1400875) (lf 125907571876035) (lf 7584161865) (lf 116558433779736))) (node (node (node (lf 99516339626131) (lf 131957099724906) (lf 99516339626131) (lf 99516339626131)) (lf 1080969475564880044) (lf 7449862223) (lf 1957999)) (node (lf 6241361941) (lf 279256166205636634) (lf 1794139) (lf 901214)) (node (lf 29140078370853) (lf 864796144299262110) (lf 141302345490593) (lf 3211569)) (node (lf 1053944579064422562) (lf 1468216364308684866) (lf 128108474212521) (lf 125355600674856))))) (node (node (node (node (node (lf 548899) (lf 105565196386356) (lf 548899) (lf 548899)) (lf 3288703013) (lf 1646665) (lf 131957033337000)) (node (lf 117110136316053) (lf 3557187603) (lf 13893198023) (lf 7584211023)) (node (lf 10805813397) (lf 103916399583387) (lf 52232909905995) (lf 141304224555201)) (node (lf 10773348923201055662114) (lf 292768064666533936) (lf 1153045214564909216) (lf 3178809))) (node (node (node (lf 630829) (lf 125356808634426) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 8560226109437932765320) (lf 1071986469458493610)) (node (lf 252219172996677640) (lf 103916265447573) (lf 12396716473473078771788) (lf 131407344681134)) (node (lf 14966579355) (lf 35738221977645) (lf 68725987057755) (lf 3211529)) (node (lf 3154436131) (lf 1597507) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 1812111379) (lf 125357748158536) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 129207314768067) (lf 68727060930637)) (node (lf 1269787) (lf 35737953542169) (lf 6107586627) (lf 132507057660081)) (node (lf 123705863954585) (lf 139100906021037) (lf 1826911) (lf 3195157)) (node (lf 92919941079177) (lf 55530505150531) (lf 60480119652422) (lf 3309933))) (node (node (node (lf 46732801122323) (lf 2064508) (lf 46732801122323) (lf 46732801122323)) (lf 11216124835161333661736) (lf 15906480331) (lf 139104396091621)) (node (lf 981871590655615122) (lf 106115288703145) (lf 118761551593620) (lf 8389492796)) (node (lf 2886000675) (lf 4362592287) (lf 53332689952801) (lf 3309861)) (node (lf 129204361732267) (lf 125907840344261) (lf 7584161893) (lf 128653061865496)))) (node (node (node (node (lf 1597603) (lf 119858847760436) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 468418346611163144) (lf 59930565173323)) (node (lf 1237015) (lf 1482805) (lf 16040714439) (lf 909419)) (node (lf 1302559) (lf 855787295844155546) (lf 423388948615217178) (lf 141304157438144)) (node (lf 99517413499043) (lf 141300197744829) (lf 827491) (lf 3211583))) (node (node (node (lf 1679533) (lf 109964048269376) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 1663051) (lf 62129722712165)) (node (lf 119307280507017) (lf 101167217803412) (lf 132505178595529) (lf 508967238281003056)) (node (lf 8191210140627843104918) (lf 68723839311901) (lf 51133398294557) (lf 3195149)) (node (lf 11745435815) (lf 6644342851) (lf 486444291670442020) (lf 3178833))) (node (node (node (lf 3422740499) (lf 1736788) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715651750) (lf 1679437) (lf 110016382146554406048989228)) (node (lf 10404368998033204142098) (lf 3825639449) (lf 51132995625029) (lf 9445818464107210014896)) (node (lf 123708011454621) (lf 139101174472885) (lf 6376087631) (lf 3277079)) (node (lf 128105521225897) (lf 55531042054213) (lf 60479716769830) (lf 3187075))) (node (node (node (lf 46732801187861) (lf 125359358771296) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607919) (lf 1062963875027697860) (lf 139104396091565)) (node (lf 2214830107) (lf 864792845361676440) (lf 123709622493337) (lf 17181941996)) (node (lf 11476967587) (lf 12953575611) (lf 53332622835744) (lf 3309863)) (node (lf 102816082649251) (lf 1026932878649893058) (lf 7047258153) (lf 102265856147496)))) (node (node (node (node (lf 145140366901257) (lf 131953475846196) (lf 145140366901257) (lf 145140366901257)) (lf 12684992683) (lf 128107668906183) (lf 495455339819909162)) (node (lf 10671562903) (lf 33538930286629) (lf 53331750412361) (lf 7449960495)) (node (lf 6375596059) (lf 35738222026805) (lf 14899962058) (lf 3195139)) (node (lf 125905692598437) (lf 141300197728433) (lf 876643) (lf 3178821))) (node (node (node (lf 647215) (lf 123158187999296) (lf 647215) (lf 647215)) (lf 7449468967) (lf 120410416455883) (lf 68726792478821)) (node (lf 119307280490633) (lf 1515671) (lf 132506252353741) (lf 132507192107217)) (node (lf 35736342732825) (lf 95509714830349899919622172) (lf 68725987057749) (lf 3326221)) (node (lf 26940786663461) (lf 13356277955) (lf 128108474179749) (lf 3342685))) (node (node (node (lf 10403094675) (lf 128657088397396) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 5436448837) (lf 139104396091627)) (node (lf 102814874558611) (lf 3825541145) (lf 50583239802948) (lf 9445818463007429755056)) (node (lf 1008911880453079196) (lf 139100905971869) (lf 123710025195679) (lf 3277083)) (node (lf 8560118005452542083208) (lf 11953940565911115702338) (lf 7047258185) (lf 102264782405656))) (node (node (node (lf 86321931657363) (lf 128658162139236) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 7449747535) (lf 9298240007368016167084)) (node (lf 4093911069) (lf 33539064487979) (lf 123159866671256) (lf 16980476092)) (node (lf 29139809902627) (lf 12953575583) (lf 123710025179297) (lf 3260715)) (node (lf 837765199746654370) (lf 1630279) (lf 7047028777) (lf 1376296)))) (node (node (node (node (lf 13423018121) (lf 116560715481146) (lf 13423018121) (lf 13423018121)) (lf 15906250925) (lf 128107668906181) (lf 130307900137643)) (node (lf 18143619751945) (lf 270246767524986900) (lf 62128917192781) (lf 132507192090799)) (node (lf 12819112095) (lf 33539064504349) (lf 14698496154) (lf 3293443)) (node (lf 1026915284316102818) (lf 9445602264933595545760) (lf 7181459491) (lf 3211591))) (node (node (node (lf 1695919) (lf 138551351017536) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 129207314784459) (lf 68726792478765)) (node (lf 7969714099905612644488) (lf 1368215) (lf 1080987069898670284) (lf 132507191877809)) (node (lf 10625612834976808796184) (lf 139101174472891) (lf 68725718556749) (lf 3260687)) (node (lf 3837174991453258285064) (lf 1613893) (lf 1062977070777794724) (lf 3342687))) (node (node (node (lf 29138736029715) (lf 1835104) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 7315497029) (lf 130307900350669)) (node (lf 120407194820755) (lf 12416622745) (lf 119311307415701) (lf 6577340466)) (node (lf 2617548835) (lf 9298023808193998979228) (lf 122610177917086) (lf 3293473)) (node (lf 58827831861283) (lf 117111747289283) (lf 7584161833) (lf 1245208))) (node (node (node (lf 117108525670547) (lf 138554169589866) (lf 117108525670547) (lf 117108525670547)) (lf 1080969475564880040) (lf 14027448523) (lf 7584211051)) (node (lf 6241624093) (lf 279256166205571098) (lf 52233044189259) (lf 901182)) (node (lf 55528357437477) (lf 1581121) (lf 141302345441489) (lf 3309873)) (node (lf 1417261) (lf 113812943986883) (lf 132506789159081) (lf 128654135607336))))) (node (node (node (node (node (lf 141841429446674) (lf 109963242962996) (lf 141841429446674) (lf 141841429446674)) (lf 4094042157) (lf 44535120453701) (lf 1925227)) (node (lf 117110136348821) (lf 3959840803) (lf 14966972619) (lf 7584210991)) (node (lf 12684894365) (lf 105015911211163) (lf 52232909905947) (lf 141303419248833)) (node (lf 95119098552483) (lf 292768064666533920) (lf 1153045214564843680) (lf 3309881))) (node (node (node (lf 147339658756124) (lf 128655343566906) (lf 147339658756124) (lf 147339658756124)) (lf 3288719399) (lf 8560262138234951729288) (lf 129758144315562)) (node (lf 88520954929301) (lf 103915996881045) (lf 114912858317001) (lf 1974385)) (node (lf 12819095703) (lf 35738221977629) (lf 53332555816989) (lf 3227913)) (node (lf 1324083581899038754) (lf 4765294659) (lf 486445941139456068) (lf 3244363))) (node (node (node (lf 3422724115) (lf 128656283091016) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 981897982156300482) (lf 68727060930605)) (node (lf 50031738724379) (lf 4362543157) (lf 6107586579) (lf 141303419314385)) (node (lf 123708011454623) (lf 139100906021021) (lf 6510338139) (lf 3227925)) (node (lf 128104447402149) (lf 55531042021443) (lf 60480119652390) (lf 3342701))) (node (node (node (lf 29139004497941) (lf 123159932829786) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 14027432133) (lf 132507057823949)) (node (lf 981886983952629915) (lf 106115288703129) (lf 14295793812) (lf 8389361724)) (node (lf 3422871587) (lf 4228341807) (lf 53332622934096) (lf 3162407)) (node (lf 102815948431523) (lf 125908377215173) (lf 62129454227529) (lf 131951596797976)))) (node (node (node (node (lf 13020446866) (lf 123157382692916) (lf 13020446866) (lf 13020446866)) (lf 7315365933) (lf 468418346611146760) (lf 59930565173291)) (node (lf 152834129715218) (lf 33538661834789) (lf 16040845519) (lf 7449960527)) (node (lf 4228128799) (lf 103366643761306) (lf 414381199000682522) (lf 141303352131776)) (node (lf 125905692565667) (lf 106115691323553) (lf 7181475939) (lf 3277119))) (node (node (node (lf 13691617436) (lf 116561118134336) (lf 13691617436) (lf 13691617436)) (lf 4228243499) (lf 12175256455500821782594) (lf 68727060930667)) (node (lf 88520954912905) (lf 103366241058964) (lf 132506252353743) (lf 508967238280806448)) (node (lf 1318945) (lf 68723570810925) (lf 68725718605901) (lf 3244301)) (node (lf 11745419427) (lf 5033746499) (lf 486445941139210276) (lf 3342673))) (node (node (node (lf 3422773267) (lf 119860995244116) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 5167996997) (lf 110016824881924623630434348)) (node (lf 87421711769747) (lf 35737953443865) (lf 51132995624981) (lf 8892402629997261095088)) (node (lf 123708011454617) (lf 139101174472877) (lf 6376087583) (lf 3162395)) (node (lf 6789194545579406164104) (lf 55531042086981) (lf 1908841) (lf 3219847))) (node (node (node (lf 10182836931263069331474) (lf 128657893703776) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 106114751766697) (lf 1695823) (lf 139104127590605)) (node (lf 1946378261) (lf 1531963) (lf 119311307448473) (lf 140754468831420)) (node (lf 11476983971) (lf 106115691405487) (lf 53332488618016) (lf 3162411)) (node (lf 129204361715875) (lf 1026937276696404162) (lf 7584161865) (lf 105564391079976)))) (node (node (node (node (lf 145140367032329) (lf 138550545711156) (lf 145140367032329) (lf 145140367032329)) (lf 15906218155) (lf 119310502125705) (lf 486447590205374506)) (node (lf 10671546515) (lf 33538930286613) (lf 62128917192783) (lf 909391)) (node (lf 6375858207) (lf 35738222026781) (lf 122060489179290) (lf 3219847)) (node (lf 125906229469349) (lf 141300197728417) (lf 811075) (lf 3195205))) (node (node (node (lf 148439304618014) (lf 125357211287616) (lf 148439304618014) (lf 148439304618014)) (lf 7449600047) (lf 129206509478091) (lf 59930565189709)) (node (lf 119309428007061) (lf 12819161239) (lf 132506252353737) (lf 141303419363561)) (node (lf 53328528777241) (lf 106115557187765) (lf 53332555767837) (lf 3162383)) (node (lf 57727649128487) (lf 13624713411) (lf 130307497435301) (lf 3162463))) (node (node (node (lf 10403111059) (lf 131955623329876) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 6241787981) (lf 132507057873101)) (node (lf 120407060603027) (lf 11511056563710483300376) (lf 50583239802900) (lf 811091)) (node (lf 1008911880453079192) (lf 7084401006900703232156) (lf 123160269373646) (lf 3178785)) (node (lf 8560118009301034123400) (lf 112713432342723) (lf 7047258153) (lf 105563317338136))) (node (node (node (lf 99516071190675) (lf 131956697071716) (lf 99516071190675) (lf 99516071190675)) (lf 864788446912544936) (lf 6375989323) (lf 8855504637150434525356)) (node (lf 6241394717) (lf 34638576115755) (lf 119311240331416) (lf 140754468831420)) (node (lf 55528088969251) (lf 12819325103) (lf 141302345490641) (lf 3309867)) (node (lf 1053937981860438178) (lf 4899528771) (lf 132506789388489) (lf 119858042454056)))) (node (node (node (node (lf 13423149193) (lf 1523770) (lf 13423149193) (lf 13423149193)) (lf 12684992677) (lf 128106595131529) (lf 131407411765419)) (node (lf 252219172996694036) (lf 252230719546621972) (lf 62128917192777) (lf 131957436268750)) (node (lf 14966595743) (lf 68723570860085) (lf 122060489179290) (lf 3326211)) (node (lf 1368103) (lf 9445602264933595480224) (lf 1876069) (lf 3227975))) (node (node (node (lf 13825851550) (lf 116561655005256) (lf 13825851550) (lf 13825851550)) (lf 16040468655) (lf 120410416439491) (lf 68727060930661)) (node (lf 7969822186296669536392) (lf 104465954029718) (lf 6107603027) (lf 141303419347177)) (node (lf 10625756950164884652056) (lf 103916399665325) (lf 68725718556701) (lf 3293455)) (node (lf 3837174995301750325256) (lf 46734143692867) (lf 127558718357668) (lf 3178861))) (node (node (node (lf 46730922074131) (lf 1867876) (lf 46730922074131) (lf 46730922074131)) (lf 11215908654132681343016) (lf 7315628109) (lf 130307900350637)) (node (lf 120409073901723) (lf 12953526441) (lf 14497259716) (lf 2072701)) (node (lf 2885984291) (lf 1564735) (lf 1843297) (lf 3178789)) (node (lf 10994520702001000833058) (lf 125907840311491) (lf 860233) (lf 119856968712216))) (node (node (node (lf 117110136283283) (lf 138554572243056) (lf 117110136283283) (lf 117110136283283)) (lf 1080969475564863656) (lf 14027448519) (lf 7584211051)) (node (lf 10805813403) (lf 270248416591036442) (lf 52233044189211) (lf 770110)) (node (lf 55528894308389) (lf 35738356260897) (lf 141302345441441) (lf 3162419)) (node (lf 3020251173) (lf 13423403202) (lf 131957033566408) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p2434507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2a3bfc7cf0f811dc63e787a48edf1f3c3b847618f9e1d823a2c7cf0e891cf63e6873c8ecf1f343b7473f8f9a1d9a264c7b109910a2e3c0828a8e7b1dfc14547358f060a2a01bc73f006d1cc639e8036804f1cd4013472f8e5e009a38fc731004d001e38f80068e3b1c74003471b8e36001a38cc719000d17562ea89c8939f16344e74959858a25622e6c5950b99278e2e889e2933f175c4cf49c388c6270a524c13b058a0e1a523c0190181291633f86fc9487110c28a49ef93de161a520c4430c4128fe24784810da528f636684830da928ee00c84289473036428c4a378032030a51ac19503b128ce3d1842e9437187428e473981fe0e72396ca1f0d2600dc39c87cf0e5a286c31e863b004d28c632e862108c616e2517c125061528b602e809e9457195c32c802e945318ac3564a2783d60c22512c0fb0dcd1cde39b80369447085c0fb4a218cae10f431043d5881a103c1d383d4943f14ec50ec3310dcd286e37286e306620cbc29c80269433152c37f4a1780ce0cc414e4a1586621b9c509c0fb05391cce01387bb0e65284636b85a6941f18bc3724a0d8a4a213a505c6cd08d21b4a504c14d073d281e2c688528e2b1c540034717804e1c5c3bd47998f961e62502c1f106111e5e3e787968ddf0cf43774a038c5a2152500c019017527fe29286e293fb0f942de49fb8946226644c803693f307cc18449f78a8a1bea4fac3db0b7127ce127819f039d27c608c80ff02a527be0a784f70b0127b602b851893d71ab40b9824f039d27a618986e493cf1c1c25b86d293cb0b7c0cb892692370f942dc467586220c2408188aa8cd319a448d46738ce600b433a49e38b1a1a0c2e349e1805600a433b49df8de2277628c85150446276e08188b5005d276629d86e701ea15a24ebc7f910e2208c12e8361070922e61bc88b893ab151c4c749d3805600b41ab49d182560dea4e7c5d30b91273615682a90212022a4e5c5950db927262c6893e938f062c2dd49c584360d5a39bc7cd0e6d270e1db84489383042448249bf85020a6a4dec6350dc526ee175839893730d7c37e49b78b1a1b72487c5d1121d26d633d86fc93671a0c4d749b18bee24524d7c5470df526b61b086fc935717dc36a49a98b1e16a239dc73b006d269e18f86e6934b18fc37149a38d4618824d0c085018526161fa8984933f05fc462499d8cf61bea4cdc54511f5266631585a6932f01ac14f499582fe0a6a4c9c35f0dfd264618a82fa931f04ec2b4498d86261b9a4c5c17f0545262612e86ac930f19ec36749858cf617124c1c67f0df526062c7862d0b5125fe1e684d892fb17ac463497b86261bd24bcc54712ef1a3437d49758d1a17124b9c68d0b8d25c616c83a287970f2c2d3496f8a8a14524b6c62b119525ae16e82ac92d30a2436e49678a6a1b8a4b2c62b0de9258e26084c3114125862c78637079e169a4afc6350dc925762c7862d12b717942d34959826a019c04f47158f9e1c524abc139115322a401b489d804e22743b34955893e1aaa4a9c6190c26114c217495180ce0a724a7c2c705020c5414d472b8e56009a4a6c5450b0d252e31786e2929301ac26b49478bd624fa4a2c2850e211c4e1af83088e231c4c388494386521b9a4a0c06b053924fe1e685a68f471f343d1493d876e118c1f8493b8e0624ea489c4b51225236e1a888da927319bc37646718dda19bc338893892771bb4336866b127300bc1a886f0926f0b2400880a4926b0bac0a780c08b1313c42c44933869a0aaa498c5450dfd24be13a839a8f1f00dc1b5873d0f921e3a496c1970bf216ea495c1970bf2194c2dd447588e611d2470c2e511c11ede3e687b6925309a41cc4927866e0aa23a0c2e504ea0e62390c0370e421d02492c31f05f5248e36d84d892431a5c37d491f86861bd248ec33d0de1246e333802e92330d3415449178b8218ac372491587ce16e2489c6670da924461b6830a920b19ac482490f8d0624362c685c4921716342e44247848e00fa484c3f50b89241e2a4856d08eb11d437d49058cda00ba2e6c68d0b99240e1f184de8e9f1f343a749018dfe11ec37e48ff806e033439c87518f9e1d4247ec433077523ee34186fa91f30d3437848f78d121bea47ac275074123ce1a1830a91e30fa427388ef854e1702476c5950b8d23ae18c86e691d30cf418548e787ba137a472c671005d238e2a386fe91c309d41d148df8e721a6401b48dd868e1bd246dc34f005d23661f384de91af1a0c37e48d58a4a1b9a469c3f90b8923462c685aa8ed71f2c3b5479f8f961e7a467c68d0df9233633288cb8e021bb23bac7c90ee92326140831f0535231e1e685aa918b16342d448c3869200ba460c5bf0b7611ac334802e917f16fc2dd846b07d522e624688b8917b163c31686129177163c31a86109173092c01f48b78b1e186245ac4650dd9224644880069167016c26b48b182e61702457c0e10a31227e0038181113d22b61a388969157188c314822308ca00ba454c739114f009c38bc7170e59229633e85c68e231c4400348a3888a189a450c007113f009c388889d8f9a1caa44dc5e50b51226639b87cd0f59225e3318661005d225619b830a91270ca43724891806e1c543e78738911f1ce401b488d876e1882445c2e30181222604284e4910f065c2df48858bb22052441c5d910ad22062e985d910ed) (q (ReplayFast.packedGroup 6 0x2c2c5828b0d85020c7c37282f90dfa18ac30581db0cf6188c4374b0b89a22c2c58287f896170d9c1b484fb16130b2c140831f134e1b9456489bf15c60a7422f817500ca133c395872f0e321b743a787670b360334583c1e105fd2c1629a89a695ef152457b44d189a2202a580ca630acd2bf634188148787204c33f881480c71cdc4478acb15ce135c26a83cf078e1cac031871480d31cdc4478acb00d22b9c26b406980d2017c39583c30e292bee3b8888e8bd3164c2c8871489a313442f4887293af1a3443745e98ff217a441a82c3062a2b6443682ef0dda19944eb45e98ce221b40bf893b0dda2a04438862b10de17a44d44af990e219fc43744d189a22192573c4c109861c52025c04b011d2b961de85be952305bc0fa47c18b5a253a3bacaa115c605d42d68b0106d20d9c37c8a6e89a31f0454887f505961dd42688afb0ce2217a537caf9027a29ba0dcc281053e01ac0328aa115c61bf437f854b0a922b9457f8737111e1c8c3ab87790e561d44565813d019a15bc1808499093a059400a826303712b961158231046a06e418081bb019a17d43a98727002929e611582350375237e11888a88b5b1bfc2a4854b0dfa2b8c0ba82810b5a05ec56588de8b5b2bd42d684c109aa0eb61d686dc8b5b1c6c38c87550e76033457e44d1850219c43fd8ae5053e29e436b84d10b5a18ac3764ae58ce21fec573817915ca2c0257ec23106012bce0bc8ae305022bd4579829915f92bce26b84db15820f3c39546f395e61bca581c737111e1cac56583cf09b52c0657186fb0dfa152c2a4836715ff1cdc39d888f0e562b2c1e18af50e311dd63ba883095f70a040bf85ed158e29e257ac4c300ca135a1e1c4c1078613523bac315137e2bd457d854b06c21bf40bd877495fb0bec52482f88eeb05d418a8361050213ec571829d00ca0bec17c80cd04621d543ba868d03c12bee14086ff06d20d9c1b08ae3154229bc57c813d00d62adc14e4af98eae1d6439b8acb15ef11d42b34af5850213ec3f78361062a1bf437f854b0a922b8c14e82fb05f201945244af386260bec062851895e30f342d74aef8d0620ea576c8770cfe21d2575c8390cfe20ea574c1e90c452b9649d87ff0cfe2b92573c31b050206040ff87fb05f219c41b087ee95cb2a043fe4ae385020c74570c06d05391f0654887c110c92b7e00881be88a7184c229861895bb1dbc44749df8022103a3e0c9df0f812b6e3208abb893a1aaa545c58f0c6e184a543c17f0b1a267c34c8aba94cb163c34a8a8a8f831fcc3e0854513b903b61408361062a03b24efca8705961bb4532854513bd299654386f106260bbc37f836114ca2b643388a81127621d44c1887695b305fc4df4a658de21bb4111862b06ae277408181090a3a139c24383bd1386196c32a883714ca2b5e0bf85ae950f27742a286ff06c21fbc540893b150e1ff256ac68310fd292611888fe81db0a7417d838514920e1c02280ed04a201c43a3873a93bb1bc44ee86ec8f831f044298671158b2a5441747c182fe1f04417893b10ae17a44c08ac495a7121c4e14ad18cf627da567c6950df92b363418870959714dc29988a695930b2c550c28115412b1e14f86d709a216aa562ca8110a92b0e25f8948958313042618710954714cc5514abf952a201255ec4c70e312aee2d58ab9911e11744534ab786261bc255ac45d1567193c01387c6956317d44224aaf8b36131436e4aad827a15ba555c1a303422242554c31505392a9e09c8568954b25dc4374aa38932159a550c31b153f05ec14d4a9d90f6127c4234a9b90aa260c42b4a738a4225245394a998a42135a54bc65b0dd92a561b086fe95232a444324a938cfe26ba548ca690dfe1bec1b0883115022a3e3468860951b094c3584a8b8b52223c31b88a695130da41b388a8819303244504a8793061ffa542c7470e5d29f62c786dc800f0f4c003879a87670ecc26b84d500ca101c22a8a7c95070a0436e4a7194e2032a540c6ed0de229fe1a8889694fb0f4c3ca85990e2129ee09e871f0eb529e614086dd053e26fc2c8859300da019418d87110e5629de2998a75879e1352539c4bf0a42159c2b484750e621d6c09e80ed0a1529c63a8888e94df15a44838533115129b653682d1058e1faa536c7ef05962012535c36110611f0618a87c094d321742a3885a94cf1204245842894cb1fbc2f4883a8ceb07cc33a4a63893a125c4544419883210743674a61810e0d2c1554a5f8cd200bc1f485c094bb0914124817094b728ac3104a598916121c1dd4a578916100a4b9c59512e5295633e861094a704940714a518b1a18d42d34a4f8b1e169a4cac99510f618d443b4a4d891e1a8c2acc0390ab5155e2ac803b0aad292e35b86bf0c4127261f18422932b18bc31f8874901b020c27147a58f4a1b8c372831f101e149440648e98422188a3e5c0090f95208631187cf8b821ea60b687a88f9b05fc46447cb80fe1f2615682ab043e06723d2c7a50dc51f0614082c313291eee31082170c511ec609d82cf07151ea6109819a8f4b208c29288208f2705f4462478386da23a2013c793004d001e3c980068e531e4c39440378f7600da38ec7bb0e391e063dd87a88ebb1eec3ae47318f921cc238fc7c90e3d1c6e3e4871a8e331f2c38c47638f961d8a3a5c7cb0e951d1e3e587468e4f1f2c393428b8f9e) (ReplayFast.packedGroup 6 0x13142cb86dc82d305a45164a498e661ddc18f828111922c2c5244a658d160784399877694930bfc0ba81e091ff25943564449890a11220adc15b0a29237e1f385f70f4b194c2dc4061842a188a025c06100961fe416587a509f6237c4288b0d06d20d9c58448df89960b2c27d8b1c8097012c419c2cb0fe9012e0308833163e13ec02586ff1202152c50f88de90672c5c03046318b821ea4313406180c2217224dc49b0c621aaa3acc3e709f1134628584510a210186030886482b7049428e406180c2056c26845ad827a1cc43ad41b98ada115c2b4415b91f61bfc1b0875881db040402a808880c321943fa8061059a15242a585470372132c2688ac911fe1bf40ad80ed10661c0c341886882b70b344a8854505021464062830105f60c4c18a86f50462151428a85190a92152c44785ad0ede218c33f886103c2111444b815b1427035c00748ff9592134416689510df20d842a4883116521c0c4538863089a12742f888db12ca1aaa3dcc82d0e0621223bac8970de901860dc886500c2134453487f505961abc56485450a3203142b085490a96132c14080ed0eea1bf417d8301062608c437a888f0e8a1dbc2d688630cfe0784000817500e20a7a3bac7590be22bca3acc8630e0620c2357c281142501862688a6910ca151428c8515018a1fd41658ac90a92152c265828101da018437e82fb06020c4c18e82310dea1cc43ad8aad10c616b638186650caa20dc41c817f0bda2992030c5490a960d9c37c8b290e621d6c418876f085a0a043818863155a0c744df829d05fe05d402d806103c2139c38a84630b36184446d8964837306e442e42c985020a7417d82f900ca045452442518e621ee42a841b989a209440dc86ff06d20d9c1b082c90fee1fcc25f8a7285931bfc1b0836706d21bec3ac82c911fe2164427882f0e062b2442b868912a22ca44538a630a46159a0dcc5470a9615243fb886b109e16b45648b2d03720d9c1b08b290e6220cc565875b0e0604f44348a630add094626882510d5e1bfc1b0877510021fbc38188fb0ffd1dd637f836106ce0da437d8775059223fc42c882f15921c0c42b8a9b0be21a244a8888f114e113422f845b11b629bc56b885294df196c37a48ff8dfe0d9c1b4892111fd1dd637f83610df629bc3ba4a13863a284a537c5370dfe0d841b38369159229ba357c7f50ac215242a5854505021abc1648b2f10b22b240768519105e03144a8870310ae17c457986fd060219ec33f868b03b62154447876f114e188c0f0845b0cb605d40b485ab10a52bce37c8b290d561f0622f88a68d5f21342a484fb15922b2c59481b985961f040dc42518502134412886af0dfe0da41b3836115e620043f987ef059a01ac38187ff15c60a742b3831b14c52bce37f836106ce0da41648af310b220bc564870310ae25445804af38dfe0d9c1b48af2966305d414f4af395ee23fa357c4fb0502152c2a48b3110021fcc166806b09b62b8c14e829f077a0c5418d81730fde1c0c3ff86af0dfa19fc57987fd0ff62cce32d85c08d5f15242a583670df22ca439b8a63114e1de422e825f0d5d2cc6597884c92a30a0418e8950965f13ec2d6cb2f00d60b2414085ad053d2cbe2a5854906ce23fe03582c905022b2414f817500d109463fa84d104a21d6637f86fb06c21d643bac859105e1c0c59047598dfe0d841b3836915922cb45374251909a13443ac8b2d0a92152c1408775062a0b0c1c282fb04a213ec57a88fe8eeb13ec0dcc2cb0eea06e23acc759165b0b2c5714759965a00941658758965b0d841b385490a96219441887030e6e2cb44314aad94c62ab2596ca630eae2ab2595c3210dca080c17c4a8d8d162a32594c36906ce223a593c64b0f251346268880a964b1bfc1b383690dce1b8c2b38af7064211644544b1989de23623d9c461097113463d984d1164a0b2c58c4a0d8a6a283258cc7b309a22c64592c7f9163f2c7c3fb4b198f66134458c87a58f4a219c58ac31f0502269c53dc2fb09fe1bfa3d2c31f137e05d4140829d15422b64433836706d20bbc3d289a708be14c44538733111e1ddc3e2854d14f62c5455788f70c992c8e29589a69633134458bcb17163e2c6258bcb1f162d2c863418856963f14944d34b118b1a175c2d54b0b82262c4253dc04500920bfc36e822f14591ece58584fb09a229ec3fc82cb163915062a0871f0f652c7618f8281134e1b945098b1b88be15043da8aa1004d29ee2688a7b16361fd246fc31f134e1b9429c8281137e0be437e820d11bd2a165428070963713ec1658b1985020c7c4d38a1f05f61bfc29c854b162129ee58c87f480970d841b3836905020c7c53d89a7143e1b944df829d0a72083402e804b114e1c7c39587330df6223c3aa87670f8a1cb434480cd0c9a0bfc0bc81e094f70c7c4d38a1f0dca26fc29c820d114e29ec4474b1989a20b2c58c4495892a15b253dc54915ee11d429c8a7b0ad928b630781e080970d9c1b482810a92158c398888f0eaa1d34453820305fe03340258a2c963313ec58bc9a70a72287c1b3836905020c7c4df8aa1162205d4453873305fe223c3bb854903c21cb437d4b15937e2a840ba88a08eb30d841b383691542229c44785490eb12c4e1f084de96230a04550829d0e3e0114587c75501991326000800509911d663ac888f08ea04f42b64b0b89a2))) (q (q (ReplayFast.packedGroup 6 0x10b428a4c6986c2235a491c2cd128201ac4914a99897e2a62633c20907093196070830e98c718d42d44a25866228941514c618a561b8a4a5c313054524fe29a894a8bcf179c49f49558bb6255262fc0e10a392cc61418b3098bb021427144038852100c2154c5b8cba0f7c310848d077531661b68c570202225262bc2d90555315613a86cc98a70d0c1844c518c5a1842627c00b011531360f98626988b0ab415481091889312e1548c49867e0d040174c47855a0aa42dd85bf021211ac622c223005d2d0e1148b4298871b8c373864506461caa49fc62d127d2af62628abc98830a1c36e49fb8a8e26bc26a83cf079a2dac37f8af70ace044c11b89fa94e31444284811301e629c261fc6f10dda0d1c4824c3d912e0d543784c3b89ce16dc1574c39896e13ac2c043cb8c920f2a115c6fd1202043c115888e986f12dc383858a986b009c3e3864c9867168c5c94bad975a1462618c1390a6e15a2617c109011130b612d88a8985713bc04440bd89de02f2223c463088d09ee10d827a9853084c0fa4c27833a0aa25bcc47316f130960b988c48e271c4c37e489f879e0f1c44f4c2384662f820ddc58d184a308c53c81ba984723143c98c2283772aac44781bb0412229a53cc1a314f2171a540c705150130960be8c2382ee2282610c17905060a7a60fc2df057d307609080988d6b1ad42c34c1b864a06041514c19865a305e29886e6982b153c37f4beb97d606c2609c1f50c452fae1248bea8b230e741cc86c90e110f061e085910b5530461b288a8981f14d43734c0d8a2a04462478620821f043c08886fe98170a1436e4c0985b60ab2602c2331809301e0b3815d0535227644e81a6980b089c1c24c038ade11cc2514c01879a251c36b84d897ff0d0c1574bfd8a561b9a5fdc4bf0a56135a5fcc49f0d612a7e1928a9e97ef08141c24bf5864e04e41c34bf38a6a250a5f8c1f106212fbe3b1818497db11e42e24beb8482188a5f4c52b12852f9e194838497cb07dc1874ae1864e2b825f1c6ff120209425f0c71516f52f7e349873697bb11d42504bdb8c922b5c5ecc45b0dc52f5e02280ca966f0cbc59b478b8a8e1bfc285835f018a0c2a19ac3350e3e1e2a497c703125d2f5629e86e297a70ea42174bd18e3e1e2c1994bcf81be1462050c01701412f3619e830897970cdc1844bc986d228625e3c6b1070215ba5e2c17915cd2f0e38286f097830c7c3724bbf835a0dcc15f4bbd83020c9414d4bbb83e2188a2d0c6e30dba168426a4bb98bda05fc2d44bb795821d7c0c14bb58b22164c3884bb38d061ab25d8c0c3017e046c0aa4baf879e0f1c4504bad890e14724d4c18113512eae32f865d005d2ea604282aa974f0d4c1aa802e974b11ac3764ba38dda0d141a3846b005d2e8606c851c88070ed42014b9f842e0c3a5cec30b042a0c425cdc1190b052e66116816503bd288e185830f0486288a5cbc1970b752e5612e85f10d612e4e36c829a9723047c0a84b8f889e0f425c6c1971717197c32e82a9055a2e26084802e913f05e444f4b87865e2e1632586e49703164c14186dc96ff16342e886830b8a1a0c37d847917021bf45bf81170ba2163431f87210f42169c23c83a707f52e0e4538b7a97031a0c2e8858d0c7e1aac20385a696ff08cc4f14b7d85ce249a5bdc47916f3045c4474b6580ba0a1414e4b5d94c2230a452c59511492c8e2d985b508d92c6e2a28580961315344904aa195422d941b3836916462c22550cb65063e2cb42af82cb134e1b9455086af16362d645ae892095b30b2c56c4b77828e2dd6136803e96e70ef426f4b6596be2cb45b2886506260b2c56c88cd10bd2dc62a686fa96df05fc14f4b6d896a162a5b5c4bf0a152da6029808896cf09cc3684b6596c221925b1c93b105d2d8638086f096bf05d43fa4b5b85f22c1e0af81ff03c129962f287fa8463058c0c2417584622cb45ad817516bd292631f86aa82eb0c7c14082cb134e1b9459c829b16a61abc322862f02ea292417c8a650df929263578281063e1cac524876709fe2c1a5afc31f0502157c1658ad91592269c37286af08be1ccc3e2864d16ba182e17c860b0df92d764d3831f0dca117c16586af06d20d9c544854d16122c6a5adc23111f60c7c1658ad91592269c37286ff0df61abc22f8a890e661a4c3e2864c96b314bc2988a88956f088c1ab423184621fd2535c7ad094108c61188a6b10c62adc4324b578c5a1aaa55bc671156e19fc37e885f05962b6417988bc956f19c41658ab696ab13b42714b5386ce2d0a472c66f11c92d46082858a969f165443a426391b221320dec1c1037a089c1314b4d8942009c3d74b478c5a169a55bcb47156e2b625a3ca8110e929ae5968b4704632d241188a6b11ad2d2e1e485298a521352118c2cb050220ec1b083151542253c14e82fb05f2240437e8175022a01140778231006e1cc444787150eee1d540f08aaf01992d2647d8a9510752d1e3828864968b01ac26c48d989d623625a1c68b0df92d0659c8b3d0e562cfe29c86450dc52cf629d8b3b86461b9a59cc321166f191c37241bf845608d40df4b358c7a1b92597c13b07112cb6025880a963f16640d085c6963b0edc23183ec962f1464586c0ed09cd2c2e24e845d0d552c062ce86dc95e712fc26a4aad8eb2139a54dc05b09cd139627784e494e708cc11481be945b) (ReplayFast.packedGroup 6 0x366e46d86f49b332cb440f4d979186365616c82a89b2700341f58d2502e200b40fc4d87807609f46c6800d001217dc6c383ea9aef35dc4294d8d84fa00ec49e8009001a0fc46c3c02b01c6147213ecbad060e09f42da82b89ad716ac42f4b2f8b562944409817f0ff909f66be8d6b1b0e2eb418186f501b20c1c006800906be0ef42e78515086a110c244847d07da10742fe8b2f0b021c1c13e81731b192cbe01783bd0dea0d7c271836d0e1a1b441278219165e36465368d91119e21f26c8c6fd1b16294441c822b10252cbe0428c4b0582233c41c886f165e1f926c7cd8b0df936365a786fd0b56362e34688749b0f0d7c4988d6b1b0e00342fb83eb08c631342da85cf0a360c1c0b88d89833e36026c3cd6b001a0fc449e83ef005a119c2fe851d0a2a0c0c2a9848f007a1bd41b68d8584ee1c343684d8385520abc16e808a9b0325cc4304b4790fe21f45a38878969f16345a74d6b9ad616d46c184871b0214726c1cd6b0b6a360a49fc93f10c9360e28c8d81860e0ae615c81709ad72eb418383031afe10d406c8d6b005d35fe6be85149ad735ac3004d7d8a8a264a6bdc87d130221e26bcc6f50dda0cf43874d778a6a21b26bac2a9055e0ba40454d738b1e16aa6b8c85310aa257442b4d6f90be218c4ae8860927f21744268863127e21826b6cd1f0de935ae0c38225039205c26b4c8930dc620bc6b3c5351069359643f887d12ba21e26b1c347005d35864fb85149abf00bc21e8a5a99e331246784d5d805600b41ad4d5b8ba6327a6acc1a30d231a442e34b6d8e0e2db26abc2691aab0dcc1d04d53975a270c28e4d518da21b2c11c82110bf209da6a7c4bf10b511861eb842508c20eea5f3c02f11862f9a2c4c4b70b1135362fc8b9681931c9400940c7818e03226a5c01d039d35263be82289a8f139c05484de9a8b15cc26f4d43812a0afa6a0c329070d32363768c8d16c134fe13781f89a7b1d8c3974d3b8626235269cc44519f934de08381509a6b00bc1f484de9a67086413c4d3183220ab267cc55519f12f7e34a8bde97cf020415546738a56143a13ec03d007600bc072844317ce09f4339822497cf1b2435f822491870d2c46147c18a32145406c843d005d08ae1948be7070e224c4a18209045603dc3e04d2f868a289a622c2db188934b63f282d310712e462c58b910b010bf618082fd050e0a241918321114116fe0c585be9a571a0c4314d2983120aa2646c66b174d2d665a98c8d16b21a263448b7096b30da459c8b590e6e310a646cb5316721bfc480854f0e6e223c6468c4283df07bc01f4d278b2a2a0a692c1ab0c09348e36385849a430cec19c802e9a3f0d1c68ec345005d346e37886ed068e239268cc701187d345e3fa8d1585a220c2633c20f18cd2fde1058bf69a271a6c688c69d007d343e3108627048a1a6c01f4d0d8ba617843fd4d0b841e2f42684c5d303022314107829a9a0f16342e985a698c7163c6314d05858a2d925cbc197172e16fc2358c449a07225c31146b588721452359c6b30d6928be0958a2e9a03138c27384eb07d933fe0b985a899fb189c310824503e933ee12181f4987b30f43764441801a11040fb4cf9887a00bc069851893f726bc29084bf0d0627ea66cc12119b133de082815099eb04ac679c1230a3133c606c830e99df07ac3114ced8d1a204a669c5fd19a533ae2ca861097af143c284811517ad33a603e805899cf17f436a4ce591b61bda3d9c47d0f650246048800e99c7051c01f4ce18af2053451586d0809f013c0654cdf8916091a66ec82502fe1fb266dc8290c7e209266cc05701c5256e2c6895a941b2834428852b10cd335e49e851499ab00640ec4cd38032075a668c249007d333e50686e287671b5c1d94aa1851a2a820bac1b302e92506166894080970a3402549a98c7226a2350c101005d1a7e34f803d0d412a860d98aa096bf0a345af4c5b8866316a628c58f18a12a7e1618a9e8f27175c3c949758b2a25d2593c5d7164d179e2c785e6977f0b7c5df4b8f87522e3a0b4c20302d12a461208a90985305b4614447f884e11fc2154c1d80ae3072666c70f0de1273600481911399332e02d84da99931dfc447497b92f60a6a4abc70f0dd904ce0998956998f151c2928566998b0a6c151828500e1017602e829e99272d0c6494cc393861452660c011059e070265fc7a906110226004808891ef152447b4cbd85d20ab265dc31319730b6c1544cb782da0672484c909084532d604284e684c307cc3114229870e0e2c11482609967174c4624cb18502323a508ca1109a932be19586e4995b164c0ae85a8930317944c04cab8a922482654c6990dfa08cc64f4b8586422e12653c2e717513296005808899470824107838a9943117c22c856e840f081c13044958a92125264fc58d0b8d327631a858f12be326e2d4831302e60aa264cc6430e55325e32a86f4992b19543764c938d161ac2458c62b1161324607b8386934313b44d04c8f95360a72646c5310a5e229a645c00901c5322631589e8990f0cb4642c53f0dcd320e19586e504120e2a616c53d0792135212ac25518590f4e2d083d299030d7c4da4c7f84560e1a63ec6470dca081c3564c7b83220aba63cc3630d321bf263bc1670db931d618c86e498e7022c1574c7186560e12239c47308f61aaa637c67f135931b6222851498d7)) (q (ReplayFast.packedGroup 6 0x38b670a80e30bf60f944618dc49c2f110c2a985149bcb37940f7800e9bcb188c6688de49c2b3684708c8311c1f0d8440f4dd385f2044c0664d279046203c693886e99b71ac410486aa83c30bfc17d822f03c11ce608187389737229443746bb90ba14d4426461f87360e7c17589f0830734f40c1441b89b203ec26a40e38d76187c071803b02b6270c21e8b1d0dea236c20e841b0dda1c3c2aa8b9b0a31038e35d8cdb1c1e038c37a86ed1ba615cc2a284e31c32042421e802f042a267468140e399b60fc449e802b005a147470a80e29c1f336c35d861f0bfe385c1f18e058dda366c3874df380a6003a6b8ce0f0ae61bb266dcdf30a8a187c520cdef0df5146e07181ef091e146a35dc6bb148215546fe8519083a106c5cd4a418c3e35c435d8a410a8a154c2ff841d19b538064298e0110b1336e01f8a53127a00fc271899d1827294c21e8e290c46079470e4a538c4209143134a418a2a374c49e46bb9ae2187c0fc86bb0bfe10747088a53148200ec01c8129023e1a8c702800f1826219438485450c460854108839f09c601fc66d4c138072304a702c3e30a8a2ba4311802f152221942718087183e336e37f8e05152a200c66d88929483187c6b88e11149a29042ad4a5387e224f4015802d14a5384630f8d710bfe335c1f1841d1c2138960c38170817b02f405f82eb02a9388601c86a31c45384628a844309c6374c7088df180721a8a6d5c1e50c452d1e6d18b469ae3187c0fc86bb1ae237c46d54e1b83260aa2709c70b0b0e04640a84e059bfe20f46eacb7f107535c61de85cf07e20fbc6d6893d0056107428a851d02b633646b88553007e2efc0d6870b17220b8c15f4d718a8a35c46b28b4f1baa14d447d88709c032dfc42b4df1883a17fa5a3cdd5168e169c6bb4dab9c1e37c261bc48913851aee300861f9c0238141de8e2102b610f449e8b1d1bd6107470d86bb0c3e30dc7098dab09c530de0a38c369b57021c03f88c3005e36ac0074e1b9c0a38840ad8b1d083a10f46f5893d077a388c28c8e1b09c538867028e251c4138ae18f82fe9c5307bc3114e2782520162700ce051c0238966f585fd005600b42318a531bf9388e06980dd1c0d38067028603083a385c1f184e31c323884711867b0c3e1adc4fb83e30b9e146470086a100aa003c6cc818d02e2067c41889ad193e2092711c3bd1c22386e2aa8e1b1c272cb47094e219c0a180c20e8e1709c6386422183e31a22188c0f78e1d1c3f079401f4e1d805e01f603e800e9c37021c03f8e079c0e00ba70cc5151c1a147270bc3f1127a00ac016851514a714745298e15801233f2709c8250fda33745884e118a321a8402a8e0795d2003a702ce051c0e37ca707cd5309c638360928dae9c0f151437f86fb1276381a705c60305b630240e382be9c131bfc4bb8df69c0b38146f94e078d1a37da702c545077a173c37d8d8b1b76380e52888609c03107420d85809bff20941b088369bfb2c7428a4dfb90560d8441e4df98d1a26b26fbc82706c220e26fac17f102d37ce66b8df18a2a374c01d89c29bdf1a0c346887a9bdb154c2484be586ee2f926f5c5f90bfa0fb24dac9b50c4537a6311862708861a8a093c127007d379e33e89889bcb05c40074de3903a2d7c4044de1824e048c6efc059001d377641288eb106d376e46182aa9bb3230c62b4dd59b4637526ebcda30dc537563718b469b3f2d442714cf398920aba0fccd7d03f2367c6798a43948600fa0fdcdcd03f60faa6e9c5150a322c746d78d8683f700b467e41f983f207ec6be827c9b67003c6bfc03f090e317a5aecc5f001d09f64578db50a2907ee13e8db303f611f61af83918dfa233c341887a83f70d7c49881fa871b0b645ae82a883f707e413e837303f635fc1c883e90b6a14546a989c3091211f46da80d7005e2d9c139838d0449374646788609b9f1b9c29a8855141e215a1c8c27d1afe0d7c49885151b9a17dc4e1847d1b9a10741c84dcd88c60edc1f54dcb8d0620a26e4c82b100205d440b4dc791860aba13ecd7d04f9371640f8b5f1015330e317886084fb09f4661837a84fb00ec4e1827c93230a044c84da5919e20e26bfcda503f2354c0708db51afd370e38686d10bfd36d61db800e99bb33744014da59b4a0d7c4988db49b8336bc6a94dbf8ae215cc3684cc3807a330a6dec057013136ee346887c9b730ba41554db78836119c25c4db59aa6048c6d7851508c60edc6c383ec9b671bb41c686f49b631c0c3684daf80aa0ae24cac9950dc936b620d846707e536a6015802d06b1104e20983b507dd07e60fc8cf5007e367c6d44dab831a08926d4c1f9138635fa6d1c9951b4621e26d3c1ed02e136961af893d126214526d1c87d0c5a21fa6d0cd2b0df9367e12582430c4524fe38386d084fb04ac091851683f309f449f81f9083a00ec0048bad0572138a6cecb2d105536366cb8087031a00ba15cc10101c507e601d827d007a00246c685b50572121c247862103f10ae6521803b007a00240fccbad01c600a40fc82b89a7f181469282df02e234fc0e74d8d807609f4006800907da00ac0718bac9b0f107427149258502249249fc27d007a00ec0068d8d1b0e10d4221847d090e0fac20e85f706f6366c1c8c93f0b020e442c14d938b2a21526c3c27d1b1a00ec01e837b0b6a361c28a8553091e18846c983e5127e) (ReplayFast.packedGroup 6 0x7b66da85ff015a09f40fc85cf1b6e2b4c28e815b01b207b437a85cf03f202b46da827d0bfe36dc569815b0a3a03640f6869f0c020c146bc8553007e06a43a08e3283db0ef46b2899506260c240f381ed005e00fc1f18553168d36de1de8dad03ce0c241898345132a35926dac5b504fa02b42e78d571b5a36266c48c5e9b5b145428c846316bb0364017427d815a09f45698b5c9b4f26743104c5f83ce05c24f7cdf510011d060e5824c84771c1c4f740e381c6215a0fdc1e7005d07360f98310839302b411d81c9083a13740e68b1d18be07ec3a04d0f866e329a3a0c6030e82062400747418c0632f427c41fb83f208ec05681c9083a13740e68e1f163a317c0fd8e0a839b16d41f48cf2839308ec271807f001e02b411d81f9123e3174271808700fe36d46878da708c6145428e89f107c60074301815b08ce36b40c48e37091e07ec0e48741055207346e141c98c060cdc1528dc303920afa687cdad0b6a0fa452f8c491a1d36b66d68dc09b6b08ec05681f909c636d403f8c5d1c5a36dc58e8603003a37f40ad8553001e38de0c4803f03da06a41358309054a073a6dbc4e300fe021c6db4e2d9b6a01fc0438dc18bfe36de1f18da69b6b01fc0438dad87d2369e624802f1a1f0c240f3800e99af0abc05b82a898e7317c71644138a6a21521f7c96710d908ee6e080ad1b5a0fbc0fc8db50b9e104c6db85fd04750fc66c586fa84770ef462f83f1001e3134016802b1c7231cc48f8c4d1a1e1c3411d803d1b0a123c66b423b807e369c52e823b0da1343e01d80390d4a36125a3cb4f168d104e6e080ad03f236d41de85cf1c76104c6878e371c732d3c0b98d6a9c6f02b40fc8db51c76317c28a85531c6d37b665488a8882702b40fc8db51c7637042098dad18be18040078c4d03121a7c6f68e389c77037c2aa85169c73369c0d4803e9b4f369c01f4dc1815a07e46da8db70bee0fac015802d1b82357c33d8d609c6f003c719c03f03da06bc0b84c73866e2df46394db7815a07e46da8c5f1b6e38b6626800e8d47188452986a29b6b118c49e8c490b6a0c241858cf301c21a840f38db49b1f37fc6c741fb83f602622acc03d0ab1354e70c8d531386268e01d8dae8a37294c0a089a283cb1aec43240e390fe14d443840ad83ca038c05686ed0dea146c71683e9174e236c3878e318bf23662716ce331b9a36dc6fcc93b1c6935c66fc881e8a37079407180ad0dda1bd471985cf09f6157c38087050c0a146c6b88515138637bc37e86fb1c5a37da28dc5b51b9a0fac4e98e191811079607180ad0dea38cc71b85f90a360fa440f86ed0dea236c3878e3103c926d60ed89b483cb236c0a08b490a8a1464081803f005e0794681867b135a20c271bc6ed0dea38cc30287011496118c5d38d989c6717ec1f285f7174e236c6a586831c0f207c6e4cb5f024b26b440240ad81c602b42fc81250b6a37241f48e331c0e38d6430868d0e7138ce2e784fb0abe21846e8868d12ea25cc37d823308f2045c1284e2f90360d844164e2d88de25cc46781171c4308cc1284e1f89da31726f2c0f70715372607180ad0bee04946e68dc192de34fa6dec5451c11355e2a28d3f951e1bea609ccd90a3107be67b8584815b07bc09280e30b6a37946098dc91c260b7c70f8dc109c636f438484f90156024c0568d571a7e003a6dec4ed1b7a354a70fc1f9024a304c70985cf1b12307a709cdef0e7137266e68db79bde35826a5c82916be2052688c82716be204a609cde50c0915e62a28a408ae320ac4118535103907be09281ee83f704a4090851683df00ec4e1815a824b038c0f7814107d204942da81f903f615c468886231c5236dc2ad85188ae305042b887071a22188c7148db70a32304c5b3821504e615e41cf4c1383ea38741368dbf09c515c60a08d110c4638a46db85190ae2138c609803e8ae315cc2b88d4a9b6f284c70f8a5e83f7038c0f7814107d204942fc85b503f636dc6e48e079b2e36626e4c1fb0e1a34946a5cd510c45349633d8738981b27dc28c4739906215d64d6881e83f7155428c8e2302321adc35c858683df038c09285f71b9a07ec31086270d36056c0f7426781062d520a0c443181904966e480e30b6a07e46f286050a36049416f83e904ce1c242c8839b04d209bc017873902822eb401f42678c0a385c7188d4b001e34940f78170824b099c6f28dc901c616d40fc86050a360fa42ba84dd1c2604942ad811188860442092c03b0072047c09481250d4601640858e069c27146428a84431c4213e4171803f035a0afc02b800f14ba38a22bac4e31c32110c2ba85190a8a372e37d8da115de0d846e545759c4236ba133c70b1bca372407185b503f2181428d83e91c2e38c425d8e2d09ba13b47098575007e294c289810b005e079413382249c271c2c28c858701fe384a716c4e30b1633dc0588079014e0afc692800e9bcb038c70a85fb07ca16d46cb8dc48a3737341f581fb0c42189c529802b0012146c01d86a29b93385407185b503f238b46e4860505be38bc6ae8e331bca110c3108a4d0a2938ce01d80391c421a8c28c86230252085454882be9b930c4c1f385fb07ca230c6f18b2d1b92303c4114e2d9c2a038c2da8e2d0c0a38bc6ae8e171c6237966f28d4b85be00fc0d68bbf04d2024c6a54e319c2e155471085189c5f230c60484631c31)))) (q (q (q (ReplayFast.packedGroup 6 0x173c4318cc3081b1b8c355847308ae1584178c89917b90ad623e881e82df16cc5c5405788fa016402b85fb1b8904865f5816f035e37a202bc47d00b2015c40f8121056a2192090c6fd02420a0457e42b5937211f402c80570c0a207c1af82f10df62d2457e82df17820ad431582cd0e2617040c581c7001e0afc04987dc85e31514636880b178218ac2e085150a32062c0ca843d001e035c01741218dfa2bf456a831f178218ac3e9405788fa016434f8dc5103e37bc37e835f06c2202c4328a4110620a0418f8bc10a8a18ac4dc85150a32031417f81db0b82062c0e381cb183e09340908057007e10fc00742b5978222c446440599372103417886530b8211f440f81990ca6064467e843d005e11146b083610ca633f421e802f088a003c06b807b00b20ad4155834b106135f604384e69ac31bfc2a289b594261462205c7210f5e102a3e9c9b505f1103623e82f10ca617e44dc881f0fea10343e9416f82de2faa410c31f05020be23e9c6fd1542202a3dec2cb05aa1f4a206c67b1041102e205840d08aa1292178c86508fa17e43fa85cf103e218427d868d0b2a25d44678d590df611e417886e70dca117c31e83690e422a243de853b0aa10bc623c85950d1a0bc417989cb0c32114c1d8842f0ee22ca24dcc5b1015911f60e4847d1756219406c862b13d226e2639cc4913712c8e69089b98a3a19e630e830e88fb26e40e48def08fa19e42328d6088fb11f410b8223061126e60e48653137219a251ccd21122126e66ab8a389263212c41f8535108515de6bf88ae839302b40e485770b82247c37689310e2626e45378347005e10f463949b9843e29ba498c5f90d6e1ea431146b586f20ddc01f4577839202b42e089311bde1ad40c581950dda35e437a8347005e15dc00789f7115d15de5ae84390aee2c8a35ac1c9015a170448f89311bde1a7c30287a90d6a063c0b586ed1af21bd4382834704fe00bc258846d086a26e46c849318bf202b40e485c1123e1ea46be818f02d61bb437a86c70d6e1b241a3802f08da10d46c8835f060624c428c4d918622093406f803e9afb17e40e480ad0d6b170448f819b043e1bd20f6cc490615072635a81ed1c0635f408886a3088a10f40e48d909c0702b40f686b50b8222bc701818f0f81380e0568713001d373e31181eb0f811c4e22283bb0c42123435146b583da15e438980ad0b82064445781990d691c4e0f685790e2530ae635861096bb146428a80d9087200ba389c71316ba38cc0c588af0d6b146406c802f0d6a003a5aec713015a06542e0471383da15e40f6847d015a1c4c06f85c10f520c42389ce33015a07b43028713033600243d483090622040c701802f18560c4c0cd816b0f52181434f8b5d007e09341ca83930f9e373a615c4e71856137a6e7c8650dce373c0718a0f10dd2d760568b5c8e271ea46f7821f0e2538ce05685c09c5b16041cb858296bb129c21a846c8f9f161c210858483db38b45ae85f9015a1f3c2e081990a8a24c41af81ed01b20d041854ad185ce2f9a3e7c7cf15a2188a716cb5d179f2eec65f8bcf007d2eee34e8bba997f110c34d862098b303b418841f986de07e25aecd5716b92cd61978b3496bb31645ae85f7015a32fc705c4df09ce021427c4cbf8b9e219428a842d10c2165434686110c7a1a344ba8973119e18ec42e86fb0466202c50f8b8298b32d740568519115e145426f84e701be10b4276809901da173c43085950d1a25cc4678619033e0d7c0ed82bf054a0c225aec5f70bf2173c5ae8e0b197e0cdc1b682d918b2225418489270556164407081990322022c05381f70483090415f4cbf90c21a344ba897310ba1bec23c81e50fea2134420880b0a962bd41fb8aaa97cb2f941854b5d8bee17e40568e0b047612d46908cbf16ba1462713cb67005d382e2fc80ad115e170428a851901b2382c0cc8191005e10e40074e0b8f52380c184835f1b4b29b46d286fd19da233c115887c9c07087c1ae4cbf8b820db40cc8cbe9bfb00fc06f851e9beb19243714deb832635d26e1c851093e20fa4c6c98d0611104e209886e9b83086c1844db7861208e41cd41f984da0e7a056c0ad076e07e428a4db58ff621144ef87e29a47348c2c14db392e637da6d3c27505be0e6268ec80902fe1fca664c6f507ba347252ec1ad0499267611c83088e83084418441f9815a0edc6ab814182b60504529803e83db26746af41c98e82144c0e6831103d607c40178109001e389c6bf40ad83da072405681f914ba15146648da69b231a8c664c513061529760f681c9015a07e43a084630a2607343a08513062229740f58129001e00bc084805894bb1d04289831103e236ca3a0c51d04fb0c1431341ed839202b43e081eb0a32037c28a844303f20c24457821f001e19d452e803e839307b4353827d1b6a02b40fc83bd0b9e1d042a28ad30a3a056c6c886df039237ac22686f512762e8c18286b70d9206a401f846f169e1bfc42f85ab0b4e083437d82370d1a20e43278365199106a60d4824c83931d046da81c90b9e15141de8b4f0df60fc467685ab02fe36b634687fc9b2336d41de85cf10ca380c42f4d658dca317e42f863510c11d060f680ad04fa36d40e481f9077a173c6fe8dad0bfa079c1848345043e0ce46b28741033e317a6b2cb4f07e22cbc4f785aa8e832d3c6c886f90b8d) (ReplayFast.packedGroup 6 0xc643ce89b915821b7439e804700060fec2e481b50b521b8426b48a39146003a615c657171d304e1968c910dcd2f663248bd91a0d1f3643285cf0f9a13ec2af8c0d120210144058c0b8b1a26d4593817f171616ac453872b0e5e0f1c3ce89b91582302c38c4c0d8b1a32a437c81170ce319c42e247cd8b9e32a425b858d0a8a10144048d1d05962ee43e68bdb0b5618ac40e87970cf61be4115882f0e0e2d9c3e041238caa1f040f583451146319400789f9197e2eec1878123007d2f763808c94971f10f42364b8d84ae31c25c5c33119092cbe3cf89b8959314e46fa456d804e229c3d7888f0946043c2b64aab89d6137a4ccc5cf077a2664056456b914e128c29d81390ad52a2e1098cb6950f259c29a89d9164a342c3734a6b990e3042145c28b10c12946633879293db0b442a585490df20d8c58f80630e761e4c0be8209041e1c9c0e087b10029018e2a58062937300140d083fb0b9126d61e786490b4d23263808c8c85eb11dc5e9428b85ea015c5a78603080a173c34685b305161bec464893b0fde25163468d5b12ea233c23c8363022e00dc39d876d0f3e069c1d88c7691932004377cc6314a226f44af89751952233c105845b01fa2e0a145c977051a2d3c20284fb12e625d4467811708f206840d1868d16f61cec377876f0f3e26b41d8828b0db91bbe08b8479034600dc39d87910f3e0dac1d886ef0db90a2e145802503be2a2a1d8c47907620fea377c28905ee2aac1d788b685171dc43b7828a8b67015c42f45898e0e053c2c442f580ae2d3c35385cf05ea1b7c2d9887510261ff45dc817f059618ac05685ab1192117442a83c7129620e4381894515921bbc41349458596193c3df87c50e6601b45988945053d252e0bf82cb0b560f1c5dc845d14f2252c34b89b906ca26d24dcc2cb0e6e1efc32780211a120a140dd49b598ce193c3df87c50e6e1ccc0878327070d252e0bf82cb0b560f1c53c8b1f0b8a171c37d86fd08f2045c5bd8aab15ce302a464c4e70dea016c4a548b1823203fc0a845b385ea24ec2d9463792ea11e44b989a912c2233c08b8233170600dc571879106d516ce34682f500ae180c2e786fb0a8a16cc4ee85190d7e02b426f84e709de03b22d9c973119e08cc34686fb12ea11e45368b4f09f6217c2d987eb100a20245bd8b1f06c225843b7877115ce1b74145c28b000610bc30886190c722e622d9c233022e11e44d485b30fe61cdc01b89610e561db40368c21034d16ce4d4823308f22a845dc817f0c6d0bd602b85cf0b660df417a887910fa20046dd88170df6356c0d188b112e90bd62d9837d00ae180c2e782f5119221823cbc6fb0b8a1bf45bd83a70f2e0f42464c4cb169e101434688c9165e318c4de895f1176116c10580fd171e009c3cd48c98d1a1fec40886fb12ea3564458c8cf08f2045c550878e85eb0bd443048898d2e2a1a17ac68d169e217c31a8b2f18c626f44af8d1d0626184c26681db0dba0a3c17a88030e270db418445b380ae2d3c2e784fb1b4a16cc43c887d1bf620f440089771b76205c4b9897513de0bbc1b189a9177211e431bcb7b0b5618dc3b78771074e2e6421788b68b67218402b868d0df6151442f8c6b117510366228da91971072616882d30fa1071e03f84e680af26e402b81c70cb617040b9840d039216cc0cb818b032a33f421e8a6f1b3600bc0818c0d15fa2bbc4a7881e8b6726e402b81c70cb6170420681c90b661c4c3d48627087a366a389c34d14dd16ce32d86f50b661ea4311867b1c0d16ce10f865b03222e9c21e8cfc838f015c4dc81c70b661c4c0cb8cb906aa23942e045b385b20d3415485b30de91c4e0e3840d1bde072402b8e09072215146fb8595111218ac47285b306aa0abc08087130a2d22260e4840d072237dc7048605038e37bc02b89b90dea2e9c376870f0abe12c4236842d111122664d6882e9113173c2ca811709f618644ba822f0ce311e412841c7881a072402b8899111219c438285fb1bde173c1c88a4106be15140e3862b0a2a10b4675887b10de2a7435541c793721bd41a888b1038e1702458cc13183d22262068def039238241c888b10a8a37dc3158888916322c444c4125824a200a458c1c9081a0e446fb85950bf638bc7048def00ae173c4ab84fb0abe045c2e285c707f2388244cc40d0392015c2e78605113218ac52085451bde22246884899880a226433887051b3122666f78a6d0dea34446a586fb06260e446e481171b6608cc3f688190b2a171412e8b9508f21ab41c584590e6e159453548898b2a30aa389c42d0c21072602b81c911ca0364206865b08fb37bc606440d80ae26e433281c9081a11f42e08199032233f4537843d174d11f602b8665039237e2206c057119a19940e48e30824314fc29e872a80b313bc444405780ae048402c42b5832e2e342e04121832e32e418989b9122e219202cc2b500ae11f402c81210c0905be049800e8243101444c88651372048433d840d0e2617043108199032210f4017816f001e2d2403d8dd882df19ec2a2816e881b18ac2d9865d18ea365c577416f8e2617043108199032205ba090c9b90b9e1bf44d686fb06be0d9c1b485450242103431587130b8206640c88cfd02df10f44da802e824315144dc883b05b205bc38981210b820afc0c889ed001d22661c8886514820da41b38def080a)) (q (ReplayFast.packedGroup 6 0x15ac59687ed0dfe0d7c2b7456b880a27645ec8ca9124215b40fe8d7d005d06ee2e780570d4e180c145804d0572054405684e103762cb435382b900b2101437f835f0ad615bc6618d9c8adf0ae41c6456b90460e366908ae88377173c0568059080a230c30385cf188a248437f835f0e7a15ac439882b16520b641c6877f0b2229840b9812f005e23140dc81ba8ad71bfc4908bd9164e15ac5938bd9124227642b6456b86be1cf44118a8901d60b641c6802f0f96084c0c688a280b310142b588010ff21fbc2b787d100b229b437d87eb0d2e1a641158bd906ca2cbc50f88a88ad7132c2028791165a29b437d86970d3215ac41a8805107a287c5ed8b870ad915ae37f835f0b1a181c1b2888f0e6e1d143bf87ad0ad621cc415881713de2ee4588894b08ba0a14574864f0626008412b8c1b0f2f1ec4038456b97b22c9c453856b065a203c373817f01f60a8a3c8c40500b2248437f835f181a32345ec8b270f2220d450288188f232a5441187d50adf263c37d853b0a721a5c34c8b2f0ad9138605680571556180a0a8c0570c060a2c02681510573195c21e84b307c611b20a8c28b009a15140a886590a321a842c6899909cd05460a887f482fb2f645978ca918e10546056858d00ae180c145804d0a8a05442e784fb188a13841be817d05721be42e28865164e2f6423c8117006e1e441b58a0504a10ae637e82b9165a36744018823164e287c2a5888885731bf433d82b882fb34840be867b0ade1bf2270c5cf188a015c301828b009a15140a884050d4e138441e8835164e2f6463b44e1815a015c301828b009a15140a884e10f2e237637c87388f2f0b4437e867b05722cb46ce822b10050ae62a281c78a3231b40e384e71c460ae22b7c35f15d113862e78c450b1a015c301828b009a15140a884cb080a13841af86f915d231244328b2717b21e5c6388b1102fe203a270c28b0dfa19ec0bec5451b9d054627585191872348c70b8c6d0d7e1adc38380ff023202b40a88e2909c201e603c800e809b013402b828b0c0615bc32a80ad192205f446e4ab59a3e325a46ec6ff12760d7c68a8dfe82fb19540568c91080a1a9c2e78bdd02fa1fcc3fc858d0df6248434c84a30a6614dc675856d165a07f43f688dd005d05f65ee8655015a173c0be494b8b1a2ee4168829b153e2c441938ab482fb32440be8b63152a207437f835f1a2905f6648840512961bec34c817c992319546a5417d9242163432a86a71922128c299853719d615b43c9817d041e2c442698d1d19cb1c0c6724d1d94da0a8c40244a38ad2159c08787370f5a128c1e784590b4d252e37f835f0b1a195436f86070d4e2a544a58d1d1a9710f4259846c9a3b33ac4018d1595d234bc6b14ceb974e1bd22b7c0570ade217a3e7c2a300d604fa2b7c7f50f9e013402b8603080a1a9c2e7856f10b22144661cbd913b22c9c62289210ad9302e4908a890dfd281659e8a8893db3484502456f809a1bec33d828b1442173c02b8603080a01343e7856f13da1bec34b828b10ca1bfc1af8bd9164e302c543880f0e7a32de4118b3b9512294629f8b3a93db1bec34b883d106a2f646058a868adf1f3c02680570516180c20286a70b9e31142b7885910a22cbc5ec89210dfe0d9444787370f5a15aa2b7c37d0e1a1a9c37d856f0cf600b432b843d0966361436882390c491f3e02680570516180c25b8c8513da0b0416887cf0aaa154c4188707096e1bec37f867b06be22540a68b75074127b614580570c0612dc642804d080a173c52885550aa627b437d89210dfe32dc33d8859105e2f645938707112a03ac544881d01b228e244aca2b1c4d1cf6461873d112932de37d89210dfe19ec1af8831007e1c1c1368ce1073e219460588c3101527b6353884d0adf0df42c686070dfe27b4593856e94a3015c1458603009a29443e7c4b7190a1bec33d87cf106132366248ae986161cf618480d90e7929462e78a95188a12dc6428a5110b220745ec8b270df6248437f867b06be0d9444788a701d628ac0178ae9173a07ac07088a294a30df42e7858d096e321430386a7191a2c9c2b78a50991b173c25b8c850d4e27b61be8c450b1a181c49086ff036a15be606894b102d06d65ec8a6a809b015c14586030b6606d43fa804d05a224ec418404d809a21320ddc1fd0c9d027e1af8361103a34bc3e04063827632842b784551a0d01362e78c450b1a2f7432a84050d4e018c01080250f2605f41048b1103820f1c4f68c910a92152c0dd873709861c8c00a805f09ae158c36e804d013d27b63c9858d0dbe181c4a58c6713da3234407406397ba018a648c93b106932361b0891f1045321632b80ad185506d60da87f4965f192c65741b5836a16cc02b86030d4e21945938bd90b9e31142028b2f10a231de2a4854b111e1cdc45387ad0a76128c37380f50add2cbe59380638b9e101442e8c450b1a15242a58063165e1cea638c5490a96223c45387cd8a760cb437341b580ae180c2d9858d051626643e6828d036a2192622c1a30d32327a606c35f1bf6312418489f9061607ac0ce86a1055d26e622f85a6836b12dc615884d17b2173c654855f0a8a13ec60686fd120219ec128810f0f9e34542a287cf036a20c23e7c4b70e0e1f3c32c8b668f9f00bc0a687ce8e7b07ac01741b5964e173c2c68405190e0e241c388a70e56) (ReplayFast.packedGroup 6 0x201c14086dd05da1be41b385c50e421e841d842ed8502146406286f313221ee20c3c8db05be24ba0aec6550ade1f041a2827103d6061c632800e81a7034c0ae8d3e838f03dc11441b58c9616a410586e482bb015c42f82ed02ba181c069804d0bfa06d42c689991c16219449086ff17b2071c377881e838f208c1f7880e836b0bb406986ff06be1bec33d815d009a071c0da8dfa838f128c2af86ff06be1bec33d84cb0c0e06cc35384fb0b1a26640e381b517b2248437d86ff046e0c1c1f78b870d822062183cabf1005071e26f84e7010e28ac01781c704e236fa176c2ed060e0574069804d0b9e16344cc838d0df61bfc33d835f0cea003c07088af173a0c2c2ac8577079604a4674835c879717f413a83cb09be13e41758d21073202cc27343cb8cae10f428e846d0c4a0c14363861e871b11145d087c2860f057402685fd00ae0c1c70542ed82ba034c02684a305da219437d86ff0cf62f644058b8706be128c2af84cb09f62ba418986e50dce18ac2a080eb19de00ba183c0ad163a2e8451542ed81ba0bb2180c36d07190bb6646856b005e0c1c6be8c73015906d616f82750bfa128c38383a1073605340a3814f005e225400e821f095e073c0d6803e82bb034c02b804d0bfa06cc35385cf060206d442f86070b1a0bb442588590f2220ac40b897d041a0572176c60705da24841e5881d10120fbe140831f17b2269c5c286ff16522a243b780fb01e60a840bc81e08797163449083cd12fa2f644a386ff0c960fcc59d880285db206c41f880717b22e145c58c0a85730f2c36b8c2c836b217c30385fd03661a9c2e7858d036a212c42c8791102e0f344be818102f20bb422f864f0f7e1f145608984836b16342fe86a70b9e0fbc65489210572213437f892117b216341e6897d128e08340da83f3150e203a15cc2b9107d0fbe2fe85cf094632a449086fb0dfe0fbc33d85d510991b0619482c712860d942a0803701ee35222eac35f17b216341e6897d128e083431581b507e6201413a8d210e0e24fc184839f095e07c467143f3971605e43958ac10dba0a4c26c43ef907e201c1af8b87036a0e3441643018c0e034c02b804d0bfa1a9c18083ef10f2212c42c879110561634490897d041a1bfc1af8dfb16520fcc3bf88731546193a1f7c30101a6015c02683ef051a17f44228853104a1bfc54a835f1bfe0fcc4368aa3150d0fce25185d487df0c0414680d30b9e0fcc49083ef17b232a437f86c110a22074377cb8514091b0637f8bd90b1a251c32581b5150e32da1f7c3f30602034c02684a307de00bc07589210df61bfc34c835f0baa1b04562881c8d8316345ec89470c962a2436043ef83fa248437d86ff0d320d7c1f786c1152a20bc5ec8b3a8d8320740da881887df09c41f743f38b1a0c0414680d3009a17f42e7881b07e6128c54a86ff105a0d7c2eac27505ca1c1c461839a894712d464243f3907e24c442188eb136a2a1a1f7c2e506921c1c1cd4301809a037406986fb0dfe19ec1af856d19190ae649884a310850a2e26d84d500da258a06ec6590515034e02b804d0bfa06cc2e784fb01a62d3c06e8d8b108a05f443a40dd81a6015c5a7804d0bfa06cc2e784fb01ba21f44258dbb02fb25cc4ba88cf046611e45bd83f7022e1cec3b8876b12a605940d340dd81a6037207fc33f1c3503762e786ef10c1035e0c98cb881a7151402685fd00ae034c31586bf0d8228ac06e80ff10f2214c06b83ee81bb034c32b8a2b0cb21b0435f862b0e7a151402b804d0bfa06cc2e780dd01ff146428a80f182022c7427340dd81d615141f980d701ba1e443718bc10ae10376078817d0dca1b8c190893101ba175442840dd8a92152c29c8dec81af161c07f851881a71cf406e894b0a8a146428a843d005e034c06b88e1001d0576140817905da1b74560845f0f7e193a078c859109616344be8791041a0f3441586070d4e13ec15c88730a92152c0788a7708362aca078c6db09862edc0ae815f193e1be434c830105f21cc40788b0e85732164425858d12fa083430386a709f6157c15c87cb005e117c0758ab291c332fc470803e930b106c399417d903620742b885d502fa1b9a4a5c00d1a7105f6324881b103a208c1e6817d09b603e468548e18d3a38a2451c70711c11f0e22283bb130a296a06ec545009a31b43e1800f0a3203746898dab14851f0e0f481ab1c49061e0c381e904490bb64258859102e16341e6897d09aa05e426184c10e322b0450887c30e46136c327806b05d92226009840e8fa30bac0a783a28f97212c42c882b0b1a0f344be84d50db62edc0ae815f193e1be423d869906020454128473d8a8a1cf432c87c08f23212c2ea88588e7b15145e7459186be0c422b7c445197e2eec6fe456d8056357a2b5ccf1005d0bb60098459081d0ae625a8c2a85170cfc13881eb032608920ddcba70de10166115805386c629aa026c5b300ae180c145804d0572016449d8655192a02b437a8ceb09be139c38084ef01da0bb46178519175a0024029855b0ab233d40a8c1b1057d016602b86030516013415c86a702a206ec35f86c1145615ac02b86030ada2cb431585cf0b1a16442b7899900b116464018bb90fd915be06c8b228adb35f40438d868ad713ac6cf44e195360a8a0ddc5cf00ae1a9c301828b009a0ae40a880ad09c201640dd88010ff2))) (q (q (ReplayFast.packedGroup 6 0x16342e7881515fa0fbc40785a90d5a2b6c4f18205195a060a1f7c4050b9e157c1f7880909d62aac20f86c087df16342d48d070d5a1aac48783cf040a08b62388b4c824b37bc0d981250c6e08b442641259bde20544078813101228444b08c510d5a243c52088cf11ee2f4c5a1877116f501a60a5815d0932015c0268601036617fc2e780ad024a2d3c6f7840507de15ac431806909ce03b44cd851880d337bc1e589e31bde1f944378855059a08b40358c211bde23ec1c888f70ac2152c1198cdb00d10fbe6f78405155615ac37a831307de175638286ec87df18dc48789e307de0b346038b650baa248c1e388fb18460e4231bcdef0c3e215c1be86368ad720541e58812845b243c4f1856b0fca18b44ae88bd12ee233c57a8cad078e08b45f046378fce21ec16686370df5175641785d510a915ae166806b1292308457388fb0f3a0ec21f7c7d70baa1f92092c0ad00ae01342ff83ef00ae01342ff849902ba052c0568d9b024a0fbe21e86f3171d04964ab8aab0dea0c4c68f83ef0ad61a0c092881f05021cf22b5c56b1029146e21e851a8e7b250444c470390060b343ea43cb98a2260c216896e82970f2c3928057009a18042ff814b05d600642e789e3033e1c0c316886087971c9402b804d0c0217fc24c814b05d600642e783cb084210744f1819f0e0618ac37a8b8f11b51c0e34189eb11890f2e02b804d0bfe12640a587030e4a015c02686010bfe00641e5862b0d811c9602688628e07236c53f843d015a11b4379c4a70d45052e02680570c0206cc2ff814b169e20c420285cf0baa2182377c4ef09bd1b260d581ce87971bd424c414b8796052c3158057009a17fc30085cf184a1a0c00c85cf0d5a278c17189f2829701340a5870f0dda126235fc21f0436073a0a5c3cb0d92015c02685ff09e20f2c37786010032057424c80ad0d7e347c37983570296042417180c28593240416446f38436087c4f1819f05c6073a1e5c6ef02ba126402b804d0bfe173c40a858d13321bcc38786ed112e22b408484e707951bce278856b0dd6225c456814b105216142a28b488ad720ec35f8d1f0ad620a2377c499009a1bbc66643cb907620541e5831510511bbe24c804d10c61bd4364c62b00ae01342ff84f10c020064360c6830b9e1aac24985cf0b1a1a0c4cc8908879720ec40a88571052163416383610502034c36e817915ce31fc1e5456b86c20c5414087d282bb126402b804d0c02173c360834d05ca15ac5a7815c8ad712643608057009a1804172891905ca0624499834d0dea198444b86630ad601ec70c8445001d15ae06c8a1b0ad51b0624c804d0d821b1e3878c3d1bde1bc41a187388d83126402b804d0bfe101430081b30b9e1b045a78def0c3e1b1c1a186fd1c1237dc2a28c6b18a11b1e5a786f50c5616a40b98cb88d83015c2e7804d0c0217fc24c86c1005633ac3158c2506aa32e20aec6f50c560572360c897015a1bd461e8ba70dd61afe2588b8e8c3f37bc41d887b128a1bea2eac94512ed15de14985aa8adf386c017456d96fe21c22a1c0270f6a150a25cc1f302e1128e29c86e2871b0e3442f449980ae217c026838c87e7041408382aa87df1f543eb8c690fcd0e364318b7f10c90bb64e086ec84870a7402480708353130c037418789de31720becac112d21c420aeccff0551048e121830a822334841b7839e81a72b1c36e40618012022a026c0611aae01842e78057009a2d3c0d980d3022213ec346817d12ed0446030886081a701342fe8061108e0444069893b1c5e233a088c0d3009a22bc28c851513ba037c35f86b70d921bd41a28d1f060a0c0c5ae8435001e06a401f409f8e4a2222030c2ed01a6013402b809f00c2057432a80ad156a00ac0168b8f0d72357a030c655015a044437a86ed09ce1b1c35b8109171e018401741118bfa048c2e78bdd0df619ec51086550222207454a8ce5105d044632a8ceb0c0e044437d86990cf6248437f858d0dbe1a9c0c384b9021a223c3a2877f09320fbc71782751b61048e37d86ff0cf60d7c68a8d2f0ad9027e17680d3009a015c04f812302bb209454a83f2813f173c2fe838d17ba1bec33d86ff06be057463686550c0e146428a843d088633ac711809f030f12e437f835f0df61a6433d89210b1a1b7c35384a3152a2ca43a2877f09320fbc0c3882c8933210c4078307079a1262251c81b007e251c4be826b041a36c4411881d10322a8c6188c1089331b745e285aa85db015c069804d05da217a23dc0c513210fce49d883687970c54163838485db1514176838d8caa02b428c85150dea31b437684e7087a1adc3508e23068a36ba176cbdd0b9e17f4176435d903e0a04405430790460a0440742ed8b1a151432a86070dbe1a9c28a830705da10f437e85c5193e33ac1ae8233101621744be8b7b03021d143bf83ca860f151428a843d088612e432a8ceb0a32031463682ed0b1a057430386df0d4e19ec37c847b0d32388c1c6854b07e625f44a3820d0e621c844478acb0e921f1c18343f38a32031440e8809050226443798703105d0fbe2c6897d128e08341e5cacb060d0e36411880f007e26441358db110690d761af809f813e061c41743078b1a0f344be894709aa136c32784c315ce008c24c8ca102f2103c04e806e85db15142c6815d0caa1a9c421881b0a92152c28a843d19d6) (ReplayFast.packedGroup 6 0x17ec2fe89f2872f26941cb884c814f0aec049801905d602fc042805b097a299c24584810bf617f400b80a7084512f60498a470286006449a855a85770aec049801905d602fc03b8085056e0d240078a4702860ff4213cbbf007d0aee00c82eb012602fc03b8085056e0d24007834d126a0aec6f5802e85770f5c21384230bfa129c25e86f4856f0bac04080a9829228da053c3bd1c02353c26c409385d60adc0498187015202040538a0b069a360c0e582bb0731282e2fe85fb071902a60c382b7002e17f42fd80a905d628dc44c814f13e7269442f886310ca18fc66743979a9e0e5c26b49a590e221cc4368a0d13490d260c4834d1ae90ade04a80bd01520bac00c80770102029c1a48df3056e109c1fe803f04d227ca1a4c00d06910ade6f983d7118600bc13782b68dab129c21240a985d602a42b584ef09e2282c36a82b106260d34700808b181e2192505c2750bfa1b5441549bd85d624ca36ac19701520bac499838d0bfa02f21cbca0d0a4221aa15bc1d7056e0e62123c03d007209a40eb824707310d2600782bd831206ac0ea40bd85d6006415582ad083e062405e81d704d20e4c05d8095007e024c00783fd08c102f605e801905d60af405d40bd85d60ab40e1818902e60aac1a58349066e107c4998b970032053c0a18397057a02f40d68a91007e129c36a8425091a22ac505808b1c022b6429a8dd68dab0ef449e846b19fa1b544408b4680bb0b34142805c851f318c0bc89a90b1e26f44af8499051e0cc436e872f157a1502474c2e912ad196632c88e90d99302e31d863d0e5d2fe63f782d50fad2f563228bd4921303340af82fe82432ce4090890897c3033417f4bd385b62e5a109c21303ed2f3e0cb82e9055118ce12d86330d592f1631982590d591fc62f785f10fe12c5e1e488a894cb299458b887694cb17c45324adb95b621dc2f5884895b7179456d4bb78bb221c2460c8c1032a00ba1adc39b074234844618223020e0d6a5d6c819150620125d0c5df10852e76424894710ed2e3e6e18856956f1bc455b86ec96c70b8c00c8a0494bb09ac52e4b178bda1ffa2dfc5fb0b7d291e1758a468ddf1bbc58b445b8322170222ac45b08aa159a5aec23918512d0639b8b40946b17642ef8848930f09bc51a427184e2064c0ec44938926261a59dc18f0b752cc62e985df10892c8e4618ca6961f239401786f5043e16ea578c2e9172d2ade4f08ab695d32e8c3784adb8bde211256ccd7b10fd26ee0a189ba958f17ac2f687f08c532c743144ac58c5616e46d1499993320c4254dca9b10ad2afe0f586590c452a8e6318aa29577079c1874ab58cfe3142551caf1108d2a6e33f8854950f0f9468f4a7f94761fa2535c87b14ab16543094a4380aa0aaa108c2770422370251dc7e716fe1f8a510c10f070d286e03582a0940b09ac4f9c1ad03ad048e091830e847f1b54365823f04ed27be37386e5040a18d46bb49eb8dea11b468f405780ae1bb22eec5dd1bcd2776333891a937300a40cc88c0934f312462582ab0332020401740ad8b8202b42dd499b8bb62fe24cccb9d03ed1cb63228aba8ba3174439649858dfe1bec1af867b0ce925be515893e92d3375441b496385ca2e5a4abc5fb172d252e63a8d670dc52516383826d0ca61a74366404d95ea013225ec469097924e61378195105524c627884b7147524be036853709ad246603684d68e5b190c0c088c48d2b1a5439649099672310a05ec019017923be2af804a8ce712fc33948e18e0a2f0c49c88da824b190c09240bd89de02f245fc36f1b6d15ee2bd8ce09167174c6544175851a05d20d2c599034922be2eb8c44913f16546ac489d850238aa227c2cb16610bd622782f491330b644994441807a110244ac44f17a5111e1db84469113229c395888f034a1c42415c2eb19a91f4e32d85ba834b1a1c0d285c68f971a1444747c38ca632fa3e0c04503c11ee632d85b90adb15b42dd47b588ca19da3c8c1990b751dfe0cb8cb88e7f0644623473d951e26b2394c19719791c960c888be8adb37340abca531852189a08ec10b023a055a045c8730ada21b202ac0550202022a379c8b305551b06408862d10251aae01d8df08cfb05ac00746398d1a211a31bc68d10a908960ca822481d701b4075461f91de1bd22d9c86f02761f922b5c1971811128642f886318a219f4431449988b626e2238c59514a9107e1728dda87df09bc1cc43cb886a1452116c6390f250816209887c82bb05342c3414b863e2b620a0c44502810496320872b18420a7c56085a509b103ae032889e80d319041454017802e16ca033c6db15c101362c6804c80af22b4378404d918a227c2d340178b9e015c02686010bfe10140ae814b00d218ac0d984fb01d637bc2b5820510c6049426583ef045a0f2c01187e51a0e243c166813700ce0e9c05283d1002e1ca43cd41259bde16340d983ef045a1aac09285370ac225dc42a42058b9e013402b85ff093205740a58601080a01a40758def0ad618ac0d9855f040a08b61168023118a1ab4355890f13c605e4113847109421eb439f81a6840b1634202861f0c6e1c1427584e3155624746a940eb8b9e015c02686010bfe101424c815d00d218ac0d9889701d6081439283ef8d0608b44628d070d5a2c2c4f181790302089c44e422d8d06231468386ab121e060422a822c840b)) (q (ReplayFast.packedGroup 6 0x4ce2b3856908b204ca04fc9210d2e2fb2012c02508be115c1e28ad7013d004e1e685eb0dae16ac4a3817f030205e456087230e56117c22c84db081e01ac0094ad98d2e234a542c54f06ca1bfa240c14f0e0e19ca0f7c4bb007612040f74a7582f2034c5c04a6b829e0b841d04a67893229d2019c4bf0a16142420880cb006610c2245cc8709161cac0298a4797be1bf251bcbd9116622a2506c643064a06045c9889a8d171a2c505c3630df9280e09d89069403152c0878568808f011c5fd45e9859617b456b85ab1ae62acc1078c3281a71b5c36d80d2878b17a42d485a702f20f12067c097019e377a499c4ed09c62c4c03c4407880e1352164cae30591039636f893280ff17945ab400f80fe003a06ac0d5001d033e067800e81b7036c007407580ea003a03bc077001d0386070800e80830104007400b80160392074c00b01d1002600480e48133002404c49f38fb61f7c5fe87e88fef1fdc29587f2929712fc5a5488b8032222a49ac05b17f524ce2b88c75129620ba434c8fb0a922d4c49a47a78e7e134603d82aa88fb048c01f4301829e13c42c14101860220541a68bc3060220541a682a902e624cc02d86d910e2134442b83a50a4221a437a862b0f4e16a443b8a6f11ca040423e47a79102065c2f087fe89a30c0440a834d1266021c3d384d093cf151c52047a78dea239444044d1860220541a68933010e0aa40b986d90dea18ac47285a910ed0e9636d84d686030a04414891d0e0a21c43c180c506da2f3419e828505061b6c37a89e70c0e198444b830113f207c406880d510d2003c01f8547074a11bc38c87a70a22134421849e78c56076c6f78a6a899b1b5c37184cd0b4d25ae042896a93bf00ac4f08cea92d3042410f82a706ad094e1298b1713bd20f64b4883c93bb191c5d949cf90da21bc31688708bcf20542f388109393272c42a40ab81560afa176c6f105da138a4dec03b00721a9204bc097001d26ee0ab82ac8bcf201c2f388088f0311dc0ef87770f0200dc2a782f48747053c38383a2934b17dc4ee499d8ffa18d43fd474187c21702392c3990e82267413c46b984da3552312c5990dba059c2e44447801a1c92161c08105ba0aaa03dc07b001d08f6247855a814b0f5c15440a3873a0e8c11e827880e70b8c6a1404381460294021807285771b2c36684af088e2d74312411f8d721adc2c5811f0b01056e67c815a824b0b0c0bf85d70b1a267c2d58c1b053e11741e386db0575017603582cd0c86017426c89230db6049202ec06b059a30842d2805d054603f45d743c58e2a0f14453497186ee2fc21bdc03b007a0dea49ac54b1681054e1f98152923707cc18748fd8d320d9c37e40bd994e021405e88c282bb1c1c0ae48f587ce16fa448c5bb0b7206641f4802e90d70dc401f456f85ca2984461856e908b11ac27347ef9a420dc41cf412581fa04922c2c5870b0a12dc27b47c78bc21fba1e9c4f100320f4a3cdcb5117211b560bc800118420a6c07c8a848cfb1bec11b86fe8ce70bac47a46318bf62452306c46b09bd16ce26f84e308d61a822cdc547152913a6422862d108d12f65018852891714f4230c63b0dc5115622a84d488170044205442792421a5c23c85ca8847196c318441d95ee16b42b443d3896e17f4214429184ea17f44f3424789622722094c02903d6340a023c4bf17fa1b8c26a820f01f21174395871f004e1d243cd87c7083a011c03782910252091c36e40478006011c1e9441d897e135422e83cd077e1934094806f008e011436e860d0ce504a626a845d15ea04a43884411800601143398b6b07f311dc21841558b6620e208cc7dd10ba263c4184107820e04640aa43f79a3e0c2a1fac64119310f5e0cc802e879705cc151439787ee0fe44484349941a21ac439852110b10aee36e8b8105460a1438883270e55091e5da859b0c9904a65c082831602193205ec3e309d102ce094855a814f00bc472891a8127108c05384ef012602f41a68247083a105405981cb81ae00ba059c2eb12662efc03b8349001e02cc1a682eb039509a621d86208397360c0e5839906ea23f401f4247817a0d3421180a709de024c1758019048e09bc134802f137a01dc1a4800f056e335c0e1827186ea0afa123c0bd05d624cc211882b032600bc175801903ae02f41a680a700ee02cc33e8247072e0ada05ec0a709de13c404982eb04e2016c2b58a01025e02f42fe8017134a21945068a690ad10ade1eb803f07fa1b52138c2eb04e20fd415b856b071a09d4669819f139e217a15bc0a704e2104420a83f509e20bac00c807701660adc44382bb03120a9c00783fd007e0e5c0eb82750e120dd41ce439783860f2a15dc2eb00320754415819f04ea2204485885e84e323a40538427016601dc21184ef09e20bac00c82bb072e075c415816b054e09c43848970884f029c27784f10ad60aec05e442381260bac040814914010f2e1ba89ba872f09d41c642bb8bfa005c1cb42b78126006417580bb04d2091c153882a84e30bac00c8271005e0064259842507ae003a053c093148e029c0a18426814f029c15b82bb084609bc1e5802e8847024c00c82eb017e005c03b82b703ae20ac0b5800f03260ff4230802e85770aec049801905d602fc03b8085126a108c2458af113e5122e175801904ea12b40eb882b085205ac1fe800e8847) (ReplayFast.packedGroup 6 0x834140871f04621d540184017802e0c7c14086e70ee6014429d80f3018a0bec3fa835f04ea0aec42e405197820c7c373845f00920834140871f0eaa02b402581b3046200c636e818b006200040af82f905fe0da4066403180922f04106831f0dce117c39987770e5e1d8c38f8755050206144af81e100a203340188113160d02b60248bc1063e1b9c22f820d0e561dcc00b82810abe1c1c0a780c504621b743fa867306be2084492815f0a062b042a040178092168c18f8281002e1f9c0ba8bc10dce062c1668941142e2d94106845f0e3e1cbc0638540802f02b402581b3002e062c18f86df0dce0d24265804b03662f0422f8049041a0a043ef8867059a285c5b2871f0e5e031e06387550ec6257c0ad4017978218ac0248173002e16ec0a0415b830a2f24484414189f60c7c05686e71782012462f8607028235dc2d2815b0a6a248c3f0415b863e1f6c1668b65018d050626580ad178218ac62f81410c0e012c00b84fb04ea01240b982df03a206ac02087dd018f2f0418f86e708be012410685a305020b3450b871f0e66150461a87550eee05e40f08bc9019902b606380ad0abe0c7c36f82ef0dce03140ad814b8d5e052a0adc707051a0b040ad87f482970a04024831f0dce2f0422f82310dba08342af829d099e062c2a040c580922f04106831f0dce117c2d1828102962a841658925053a1abc61a80c5099e05a2063c55f0092168c18f828117821b9c22f820d018e052c55082cb0d5e182c61a40c7818e062c00b87de831701245e0820d063e1b9c22f859d0f95031e0248bc1041a0c7c373845f05020b344a08a170a82167439740ad815a157c23780490b460c7c5e086e708be083400b81fd0996062c3ef80c70a6230d4397817f0b39062e0248bc1041a0c7c373845f05020b3450b818b0a8107f60248bc1041a0c7c373845f0dbe0a044f982cd1282285c427818b951229ea056c4af0e0e157c0248173178218ac51e86cb04ea1a6c2478c5f031602b40248bc1041a0c7c373845f0dbe0a044f987f7059a25045508a17162a15020c5c4af0e0e062c51e85bd04e60fa40ae802e8317057433441698a0615020adc27512420e841ad8147162e00fc00e8a0480e312bc51e86d3147e1aca024c5a3063e1b9c5e0845f05020a840b4859f01f601c461a8049139503165e082810dba2a84307882080e30a0418f86e717822cac0388a1b0a6a132c31e81fd02d21dcc4df86df0596253c3fa85f9018a1f843f289f30fae1f0c4a2815b007d03161af80c5090220c2062c4cb0d7501c6140831f05422f0410182ff008a0314595811306be18f40b486e701f618ac3b9805b137e1b7c165894f059a1fd403887430e9e033427d88d503161f6c417848106910aee3838a6a831717e417785bb0b72062c1f08ddf02de025c3f087e50fae344c38382ba80930a0418f82a10dce03ec5e089bf099e01241d6820316560bfc0898503019a1d4c3a3871a875b012426780fb08be1c7c3a4871a82d30a0418f82a10dce03ec4df8169099e01241d6871b859a01c21d6c31f0dce2f0422f82810e861d243a7871f04062cac17f83690a0603320b4c31f137e0b3414086dd1782317c303831f05421b9c07d845f0b460eb461a820316560bfc02285990b2e1c6c38e87550e921ddc0b48bfd00e10eb618f86e701f62f0422f8281170e2e0438f87330eaa1d243bb87c103c214ac1d6477390c6168e2d186a7178218fc59b831f141e1b9c5f08175181a03cc44e8bf102be2fbc3b94c0d978218fc18f86e708be2cdc50782810e3e1ccc11887550eca1ddc36e818517e201440af8dd2875b2e2c18f86e717820a0426780650dba033408983ac97c30c7c3738bc108be2cdc5078281137e0a8416680fb0e3e1ccc3aa87490eee1f0426780650dba0eb40b4c36706d205a45f043ad904224941d681688b470c7c35386e71782117c59b8a0f05022ff4298871f0e661cbc3a4877702ea16744df82a1059a1f022cec31f0dce14c45e0845f0502168c2ce4b07960e20825f8c31f05020bec44e822f160d167611886dc818f0c7c5e086e70a62302c22f831f0502031c2d186dc818f167431e80c686b70e6c6ae835a97db163442f4bc38bf23152557c5f904ea0b7c0ec40c7955e183c06345a38a062af40af889c818f031c17f4231841a34f411843ad80620332118c5a304610eae1d583ac977f1b9c0cb8cba9423044401f4681869a365224bc593188101fe24b868100fd01a60348a10976b1c7c39787550e320ea45eb4b418c762d025c4c21f17112ece2588ba987ca10aa5cbc4e309be020c44b8cc896e3051c3f746b58d6a0c225aec365026235025abc07b1bbd2b3e1b18ace96a32a1439b8bdf16e11f0603880010f81187e30f8a1991ca021c1aa8c3a8c3f2d4450c861e96a3139c50cc3e919d524c6321889a8f9714c439746878d0e1f2a093c24b024d17265b985a6808f14ac02342bd86ca286205fc019057a12dc278893108560ed403b816f017d08d62e482350b8928861b28a2096970b745d44b4780f202fa58bc70704ea2c5a5a0c63d12ee233c5c18974962f12dc6734a1d8a62287235ec1470e0e1af425a87ee95f72bec2184ad78d9a28f4352499d98be2192490c37306ea00fa22bc457133a0b543f286350fc5115e40082d50fd10f1638388c3073a0e6c0a68273005d))))) (q (q (q (ReplayFast.packedGroup 6 0x230249cc5f512bd0d6e2fb835a817f0b7405f40a989de02a2486c5fb1271091e27582468f2317f45b1426783e6099a32fc65f0f2123462028b308f8b012440545158a2a216a28fc51f10b5143e2ec85c6883f00bc03d8dc7083e0672027c5090a1e045402747bf877a234220ac4af0b02057420a4511969e184c3fe88751772204a286c4b108490d261a4862286ef07c41bb8a5c89d313a442442138a22148c286416d82da084a250c5050941077e56e81de8bc7178c3fa4789905e148441a4483891e120c2c1464f892200fa2d1c03b0072168a263cb09114113160bc89b7098a131c38a854711c61bec34b88a1165220622dbc5f90b7112561638bbc881f2acc3278bf502721f141b28363092a00da17cc4e705f20fa42db8cea84570ca416389430dca14ec29c863d0456229c15e8363081d1d7e3298623136218843d98d50874f174c2c682c71a1224a40c082850df216ac38a83a712191c460d38165000a254a193c32712b2341404744a38e6e128c34ac9d903721caa251cc711942128a052c2dd174e0b0c05242eb8e5e2ebc3a382ea8c9b1bd41898c8e8a870a1438c440f881e1524447440f8d2a1bea064c5c70b96165c1fd4069879a16342e9849f12fa341c0bf818102f201a4207805d1596032212fccdb04bd0cce119878e81eb18843d986ce818b19f450b4023841e1e243d687bf0666008c07c80f5018a19321dfc337055e0aac172819c818b136c1e680c481ef2e1451b4021858e00841938ae100da0a8c36d8283050a136426b83cd077e03dc388838b0ebe09740c240658d061b6414182850d160e5c2e24025858e28341e68013168a136426a8065004a150a50dc5fb0b7123c61b282508aef15dc26c43d591e2312204ec09d0bbe0f520a0c141143520360a0880c968f301c4774b2b85ba23cc02a8bfe964b0d7c522415b84ea056a44fc4b70bee1b2a220c5e1113e165404f88cf12ee045c3c743498c42099e0f881eb069200fc21b844104cd21ae1b7886a964709d4172839a962b23e40a68a2a82a70154488411b85b224841cc8153023600e40d882be91cf239c4064b0f829e13b45b68b2282432d4c39b81208f5f1ebc0624b07810a1b941898db8960327c46d34adf967a2e14563cbc91117163404f8a36843313bc05482190286222a558c23311dd0a562d482950dc90e8e13a83a2954303e45e84a7b8d621ab41068459114d29b60b08b0085d7136420d806e80eb0bac03a80ba94d321644a1882e8ddf15143778a6894d7189c31186ab0912334250dc4df09c60f8c70e4a1794022bdc3c7441d94021072485c2f909ba1702270c5c102e6138211ac58d121608d4477451b879e0f1c09285d10a35283e27184df01060fa458749f393b2159c37186e7164a116468549dd87d232d20e4c1c917f110565158d130d962d9c20a802f086e12424b1c32d1bc9257e16a8ade8e4b053c16e833706da0e74383872492af00dc3be49459a3e29ba49bc2d9096a12bc49083c48fa309d43e846c387321b0c1ce49298ba6319c5fb88c481970a1406544618a721182492ca8516121cda491c81300d61f9212dc25b13b916460f88590828b051404a80c08bcf179c40941138a8e1bfc33e8cab0a16044c3c74909877a332a022c04501de032a3cdc32315110416082815883df1e6c23381ee81b7036c18548a1950a19f444744b9835612e20d8c16b03610ede1db85b88acb15941c5451b80ca01b445044a79276218c4208a8110ba1a0c540893b135e216c4aa862b0a363812054c08301510b8e1f4889c85970b2c5b740a985d602a210cc01905c6129c01f81ad04320142445c0951115129e00c82e3094e00bc23f83d9043206ac0b78b468433075410c81d6894f0f8c253842a817f17f405f48f9927e12bc25a8b71007d23be39d876b034d227646d8a6e8a2f151428b8a68825704ac66f46518e661f1432848678c5a20da427c9050de920860c48c08901b003c27147f7901a225a394c0850e511dde1f487768bc7178c42047df8bf22f4a1ebc3d71b2d1afe0d586be8faf12d423647cb92d21702238c70511f1089e2ec822708a31a0c23986fa844f260c2ec822711ae045c447868308e2295437286e301fa080422888a6844f1a0c356822712e51f0e3418b430d591f0601e82df124224a22d1c5a3007d0d6e0cb82db06b6312a3bbc6670b791dce0c480ac8ec703f42a045a386f226620c6c21f031a0b742d1463b8c7a18ec39545118a22143455e85270e5d1c760c88b7c854b0a9c15281d88e370f3446385a7041a060a359cd2107351abe3fd8b7f0ffd19ce62f86e28c1f0d7c6e8460b8cd22242072c0e50dc516965638ab10ff5168e03b82aa883b19f44ec841c8b3b1fd42f88862899f08e41cc40bd89de02f21d6c34316950d6e33389fc869307cc0f580db01a210ec017431f80761ad217fc63f10d90be627383e9174e0aba150c27505410aee2fc896285430bac669426781aa00ba101c4ed16aa020c69a41fd842e16ca0c5c2db12ad05a60cb868082b717e4489414b80d624da0a0c3d909bd03ce3e9865b0b72055c2318cea819b2d0c12f40c782de377a062cc030ad102b6172892680a3240c017403184ce19a200bc031063e005c373828d11de29b402580c5029500c618f80170dce06cc01886af00930b1c418403197820c7c373845f0092) (q (ReplayFast.packedGroup 6 0xf64157817311ba03642f98189169e34342d48d8e91bb1474569851883cf13ac271400983ce2aec18f8008823321742a38118835b021c0d6884f909e3332458ce0911ba1f620d6c1ad1192384a3f7c9b71346137a0d6c0ff09d62034043805103ce2aec18f86b51162002425587ee81ff067437a86f1169603fc0d689bf0e1d03fe41888c901fe234e43088630bbb31bc40f40ff8dea286446489df0c5603fc43088630bba1fd221fc43f12ad1f66471885c8f97341c43642f98de20be438747bf8a8a27620eac08503a917fe2738b1d02ad067664b85ff0dea1dd453786630cc2021c15782ab05b606740068d008bff1c3c61e4353974e0d0c33783e90f96139a07fc2db06a632e40c482ab16fa2f94479800b01fd1396473802e88c710f44db43ad887a147217cc66519d60be437a802b005a0a9c52f40e781ce0b421bdc2d310610b46418827b85a61f720d6c4f909c5039e5d481ad00560b044b58085075a2d2c13d818909ce118c1ee816f1bbe041c05d81c5057e37841bd80e70ab6145213dcba9010a07544b5817313ba0eb42d281bb0cd6139c1de846304f620dc6b98157107109ee16887f483ab0f8c27241ad9c3e26041a188c9175207240d6817312d2065c3df84e705a6118c2358bbd02ae34b20d6cba9005600b416081c900a2260446481ad0cde242c69a41ad803a17fc46981d5035a09ea3dfc8c90fce2ea4015802d039201443ec85ef13020d0c0b98969032e139c3df87e2930323245d4802b05822d2c154877502e634b40e48197177a0b4c3f389810fc52ef641d8981106d2ea61608ba716960aac1548087005e064c0e449bf810e2412469c01d0bfe0762342c439001d0d4e1a980d681ff021c1a180ff123e1bc45be802f08ca0f746a285148377387c0c3870f1c161bb423581ba8c87163434288d2826b04d412a45d583c203b428e851908c635120f0c4e309ce15cc231851481df18ac2ea893b0c561bd46bc80ef0626236c413887507d232c2077c86f10f6368432086430c561bd46bc8313104e26fc47b828117522ca40bc8a890ede03bc0f04ba985020a7418e83f517922d4c47b8736881f211c41c886f0e1e1a9c20743cb879617024edc8370fe2169a33bc677005e138c08486f492df0d7417d881e81e31dd453780f08d271bb437882230a2a276c28c4617801a00f462d81f68c272b4427b858a871f05341c7896e885f185c3098693085d07460e781d10bfa00725becd29001d2dc60ab89b705612dbe21e8626961711143104335887a1a8a137c5370a660cd2112c5331616136a0f5c26f067207ac1124a5394a62db601f85550a292d965b2862080470c8c0114b678c422afc5b2c43d005d2d8e50989c7017116be06f8d130691097e24f825f1335124e37d84930acd164e2d385af0b26082c0c146c38cd2052419d86c296bb110c28a4b458886255e2a98514819b152c2a486f90d62336c5a1895701992b862a3852508392b7621e851489870d4405343fb8d0617642e286dd11f6130426184790a960fea56bc0d90a3916fe1f385fb110e23642df45cd88ee202a2dfc6ef148111de16687dc84ff21ac18541af87ca12c423684390daa0c4406f80e1007e16fc0d7827f04990b3e25f8514836f00d42ca847908ee25d42e686191732059418c8361034e0b3c0db838484d717e413586cc8173038428c40ab8b0e160469b80b90155123616e89a682fb31040be4403885212342014987803a261c01744898e0e12bc244815d1c4d056e383815a849309b412486d0848b09b412286d09357037c2aa8518922712bc2a985868fdf154c2c147d1896e26aa224c5f90e0e09d40a389130fdd0ee61dc844883a71c1c3e885f904ea2f0c00e8ad70492074a4dcc9a513722f9a03ac14900e92ace2fc89c6849717e456b86cd0496091418443b78bf2271c28c80e1076e1452117c5450a31077e11781de94270f842dc4453889a284c2294aa780a6233a52ec0e10a39284e0ed8d1f061128362a389f293df12cc5d4475981da139c3ac84e293b310b428a49c3861e048c0b64953857a240444748f3807205b418f48b78686314c479805505560abc16d8a8a8baf223c3b8858f116e254c00283af12ea17342eb88ee936f1454706851c93472b4c4e189a30a3110665698463163a30dc28c8ceb0832040c4e2490389de240a433c9990ab21462424c06110411fc641d886710711e863d088628beb1fc43ff85f510911e86430862f10c91c56430862d10bd12f625e885687f70fec3ce87a10e2a069439046918b2a3014348468f8b2a1a3c469485b8656229a36ac5b90b8217ec3d44091812200fa2edc28d059a1c0c00b87e885db1ab422c86b084cb13b4176425983e21ad2032c5db00c9094e12c8252819b0334132455d85061b52027c6db009d14ee29d8aa6869309841a442278c5e089a27dc4fb0ab9002627d8008801713ec00540e989f603a2225c4fb0895039e27d80e68aaf13ec2ab451d8a3a216a28cc51910b50386070885a8be7284c42d443f887e216a289c51310b5036606c885a81bf037c42d44398872216a2aac55510b5154e2a9885a8887110c42d4435886a216a222c44510b510f621e885a84a717cc12940338a5600ca208c52b0821257e36f89ee8f370c843cd42c5858a2d72163c2c714190bb638082ec80a313ac02848c18bf2) (ReplayFast.packedGroup 6 0x139c58e8dbd0a29024605d87c5035a137404189051016207c140864c8083002c00480bb0082195437a8d1f068e02bc2ab80af0fb20be41af867b0cea09a405884e309ce13e458e84670c5207c418283ff1bbe124404840b18cea01e427c810501da32945b484df025a2c74233862903e20ffc32740af887a16bc28e4041817600240058c3f0dbe02bc17c87d90df2010427383bd01621bd468f844d01d102c61de862b10be2d3c31c88d10b4d010600480bb015e1f6417c86f9001630fc36f80410106213c68f844d01620ef407440b18fb20d7c26f8d47016e02c2020c05b001202ec3e280af0fb20d7c17c86f9046e19ec0058c3f05de1b7c27c80ed09be0ef418583110626347c1a386eb089a0f7423380891332010411c86cf0b9e217442f8b4f101632ac2d585a70302103c14e86090db629c2057c009001602ac482884f1a3e02bc27383bd163a237466484670a2a0c0c18280df01c2156411e80ff01e205cc5988b4f1ad503fe10886030d9d03c60d58170815f0024055884f1a3e11340058c3f01761b7c05783bd163a14542a280e996622d3c3e2885f0b561bec2d3820d19da25dc20740af815e137c6a380b71ba20d7c058c2bf033e2cc46c040af89f203b446e84de8157036446e84e709be020c27c400b8016002438780ab0de21bb444b81090206139c58e85171b9502ae05d8ab6801700243878057001600366f782f88017002438780570af21a4a004c00904ca002400688cd0015023639e881e801b1c0427585fe8017002400583bd163a003405d80091a322f74405808d0dfe38bc6ff8df70bd625b4527408d9062207c5a7831506c22a0c283896e801b346405d851d16c2232c081866d06ad002e00484e716c2270446540098176002c00484eb09be0f64271800d010601e4028808d0eea225c0f4896914d605c2046c00b01760024709400d89c6016c10b400989d6137c1ec83e309c6236468f86f5011a1f2c04180790baa19dc00680090442087425585530a2a160c1dc80b1015e10a43648600811b137c1f1814101da1752005ce150016023427685b0811b002c05d80ab01d2196c53783451a3e0d1c1f48d35011a139a074c80b1bde29046d0854d0a9e0d7c420883110c621843ee85ef0d162d442ca87310e9a114c31983270e5502ae68d815514de1bd40ef806581b22392005c00b09da02ec5aa84df0106019470988970eea0d5c10a862680cb002c27684df163a0ef45aa8d6f0fee2e5c335400d8dea07f435a400b80ca002c05d80f101d2274c07f84e71a0234940068b1d0c5222343dd8a9119f607d4375803d007212ec27d80aa81ff02ec03280e913a6042465283ed01fd03a6005806501e21bc43ba802b005209f402d84e709c634042bf800d021603a401c81f51a4a18a213ec065042f02ec1ae880b08ee20c4554881e81ff02ec032835d101611dc418881f062a323a078c0bb01e204c41ab8897042a1bb431384e71a8a03fa098c1090206139c58e851c81e31bc40988b1d01e20e12098c9b70a2a15cc27140658176002c10b806501da25c404684df163a04c467b803f09061882098c03b0d45023602b857f0afa15cc18f40658176002c09882170dea347c226834709ce332458e8c4d00822b6c405827d12e2377c0468097007e2104418886310be1f745f6846f150a0b1c4ac8065145a222213ecb1d04f90c7e37a83471a3e03b426e8b6912e227ac21b803f06f204b210bc00b0176015c3318897115a198410b80ed01a2139c6808b1d076a0c7c2d9861b03e215f42b9864e863f18a46408308842f0c2c1af8da08263015c0aa84190ee9002e0058b731add002e70980bb00161bb437a857d02aa202c6b783bd09ce012437a8d1f089a0d1c18980bb01da1374652808913d6112c01e899906be04c2005c9e10176002c18981550dd6347c574844d08d2139c07680890b4633dc2c384fb007a26641af87dd06f604c2005c00b005a11ac27380ed01122f92005c02f042e0c3c35a831f01da3404005843e8f97240c3fb8d6c8c4f2c74313466b989a01e22d8c4df141e0fa42d88d6c8bff12dc6cf8b908bab347c33b8b9f0de9118e271814181da118c084834501120502231c775123600a40a041318fba218c480813088332b5c06c8b1d070b351428c43538212040c46e84e683bf146446e8d4482ab347c2ea88b517462c3428e40ff81da1462073c1df117902ee41880ff174e039c0ea808506a60d0c4b580bb0cc217fa05dc0ff02aa0d0c1c280ba86ab151c0ddca95103d041e1b088228177039c16e896b02aa03fc5d381d5010a0d4c1aa834303760674273866b0832237428a810719b215644e880bb057e071400f41559c3e039a09ac1610305039e41880e7026a03fc1a1838481cf04d407f8ba708c60f8c1a1831301ce139c4db843d1062383c1c388cf02a9118e09a80ff174e0d0c27c819d07e320c41c2ce0f0fb106760d6846309c504d6464819d026907861b08828833b03fc1a18e10826b03fc5d3844d0626039c0ce88630fba1a24098c831070a0e1c0988134833b0e445d38343087a26dc0ce41ad8fde138a0cec4e703c22e9207fc19d035a061c07f42f98df6079e2a3885c835b03fc0d681e711ce0be437a862b055e0aac0b982db09ce0ef45a78d0d0f9616a42a383f091cf03fc0d681e705f21bd442784e70c56))) (q (q (ReplayFast.packedGroup 6 0x1fc010870f001201b44178835107620dc5778c3d100a04a637d812580d2278c2c680918a96152437e83fb04660a043c7406d9102008400481ff0f8a01b40928129109a024440886fb0a96152403386fd18f2081c0ec406780ce24ba103c533093a2f1a0ecc8a904aa336c19285648123002401081ff0f8a01b4092812901222132094c06d1102215c43b88150df616342e28a750dfa31e45bd8ae7074e24bc53b8b82824b1a0c0ff802115fa0024590867b00fe1f1403688810e1e21dc4fd8125169204a441441258d321a5c2a586f914ea2fd44948afe80db22044288871159a21b4407868b14ea16346ad88d7013e1bec2e8836504a20764103806d0249088659089ae83ff008436341658cb6188c31087a91b9a2cca094c12902c9024603f80210e1e30f43e2809082cb03c41a380d915ae19e437b40918122202a03fc83100fe00843878d1b11a501fe5a78881004237bc0048221105e20e441d88370fe2276c03f8a41117a31445de87c30a1e0bbc0b281ff0f01087e10f895c8443218c4308def135a2d3c440863310be05e42878cad011101fe41a8aeb107220ec41b881900fe22f45e48b530dfa0bdc0ee888f15ce29f210fc895156908764098a93101d02462f282c70d160af447b8a75111e2bfc573892e8097174c3f1402180422f74025408d85020c545ad894e81071cec4478b810ba612541d3823501220412025c021119a00840048b4f0106012c046882f097e23245d6408d8096023210bc5d310bd08564d4872a842312fc29689188107012c0108701010638220d7c43908d9039e2e98810817721542c7885280af0c54164404b9a32008670a804b00ae196c01084050abe039c48f82110cf6218c37e883106be02ec69785fb014e00ac4a240579062015c469416790ae20bc634881c80af20c401084050abe0554431805710c219fc05d81b30cfe12fc542868b0df6153439d876b0b2a17644e581670b8d02ee2ce80bb0fe9015e0258d1b00421a7c1c8835f00ae247c37a83451a3e12c41f281af086a11b20b8c4b107ca05c2108c65b0c461b545438a6e840f2a14584868b11dd07f608b833283eb04fc65141e98712081c1c3404b809638520f0c54516b904b6176812c83b3223c39b88a707ea0f3c4ad404b9062217c02581551a56218c40580490bca1bf43458a7506ca2fb46ad809f11de05fc28d8b1082e310f4236416782ce069a025cd2b0096002437e835f02e1012e0258e12837729d404441598b1e226a025c55f0012012c0ac81798e2a218a0acc2ef110237bc418886110c6213442f880b08a2019446b86fb0f8612fc4784065970226a4044404b923e0024315804b10c2019442f404b93c218ac1a18877196605cc5ff804b0551009621e8cea804320c401281591b42218c01086830ae90086004865b06c60d942af80e70d061bec420884d0a9a17bc4a58731111e1d6c537891f0626202c024802104aa29ec3e7838a82b336844318adb06c60d94341815502b221020b8c343116e0b0c3ba415990be157c1e681590df6190c1284159897e03fc37d841b0a9a1cdc12a83f50d590556004884c8283155401f412d969a1ac2083c03f01be1462081c55f17c503fe25f83cf0a5103c644b8b6481d3065c30240e78cb62d1437a8a53087a347a012c02501ce37dc1c840e7804a039c2ee883081cf20ec0f083908177097434486fb0a9e0bb45ca868b05e101962c78343113605cc1548b251655009651a8009004a213440588311bde218c42088610936165456c8983148a045c33f80e680af239437580f0804b28d40128def001220c44268343072229041af811706c60c2c02b84bf0a9a1dfc420886110c61fd4447894b0c6625d45ca88a70a5a101a02bc065123d0096177855f00121b7c0128343169e213442f805702e60aa45ff891f13be012e16e804a80af2b6c2d4897d09d100962f3885f004a213425f8b4f00ae1b74274897d052625fa012cadb0bce02ec2c78839108e21ec42a80210049039e34580210c6622a205dc05709d212f41e68d6e80af2b6c2d4818102f2015c0448847128e2152044c983148a19fc239811701cd015e5ce88568097018402a8a228017196c07f40099062040c074808900ae02ec004800b06aa1f141838823062a012c2fc829b116205cc3e940578176040c02b81ba820b0a0c2a1410381d2002c044866501761f1407fc6f50626347c1f484e081d302ec40540898012002c3878a971a3602241b08da08113208c41388290cfe26bc37d80838a8a1a4a005c00900160fc405d800b00ae06ec41840578a8a202c418881f0a320d8423d400b811202ec004800b0aae0be454780570e1e020c23186550dea347c1a383e30966056418f84e68123000c1d78a7081130024005809113260222041c4ef1206138c68f8083109d022607480bb01fe347c1a383e31206139c076808910cd03fe42780f181b20c2a074c0570e1e02de32a86f5015e347a058c0e10ab22662048c0bb0a8a146406c884f1a3e0f8c3774041963a26da005c00b016219540488041001202ec3e2880b0fb237fc05a835d098a25ea05ac107106902c60208e3481230244020800b001202ec64a86550dea0c4c0988357138a085410f862709ce137c02d84f9016a02dc45586b703b22cb466e88030f8a0a8a048c009008206b427c800b0122) (ReplayFast.packedGroup 6 0x1cec4a089970ec21c8c3a5831b030a22a4565800109b6023c1e480a080bb0094077800900ba022405b8b2d01a60db44268bcd03b6032c1e188bd1025032e2f2806d00120df436f80cb12461ff4165898b02fe1b641d2893104dd02de01280ef00ba02242f28def13ce04a447b8391016e1c0c5948771024a087c16687e4816f009407785e500ba02246f7812914820e4447b80b7165203ac3b881248253002416f833d06da1e0c4f88399049e23fa075c5e5179223dc5a9888f0ee203ac571817b03ce1f92092c813043a087a075c855153626bc10f40898bca21bc3f0880f10a20224166812480bb0094077800902522cb402e80d3067a0db43c18d2f179a07c413380eb01e60882075c0df01b200fc44b802f0c42123c56e40d380da33746f187ed0faa200c4cb806b01d501762f2806d0fc2203c42887f900d605fc16580d30db201744a44129804a03bc094815502b105ee1408ae300d6250418d8b02816f02dc40e4159825223ec2a5881f101621343ee835d16a60b3410a415580120cf404180f3109904a60d985e50fc2203c42882cd14ea2b342c688d71ab623ec04f8233022e23ba077c85f0b9a04a4077802500120df46d088f702aa2cb43f688af027223ea0aac1291b4200240d9837d02aa1f745a98bc90bca1a0c37d880b019a25442e88a6282ab23dc1be89e311f608cc09cc54b0f1d04a607780250fc2208c40782cd02ea25445a985e50ba2163446b89e3013e2a241b488ef0c8232b2077c5e5004a00243c180ed13e204a4077813900d903be01280090f0603b409489f10bca04e4004836d179a076c6f78511117a03bc360413980120db419e82df073237bc1278a291af104a6004878306da0cf44fc877509ce129c1ec80d4824b2b8c0f34107893e0332044c5e510de2be44e7880f135222f40ac815f011103fe341812881e712fc290878a81d70e9436c805d80ba2ee2065c62d135206ea05bc00906fa209441488030d060492046cb5d020d020e004833d0dea1dd456b84430c3a21ac5e6407f8d060be2020c04109c501b63de87f4804b0024470802480cb37bc44188551b26202447d82810a9a153c36e8505114a2d4c30c81dd11dd01164148803104e20742ec859511f612fc36e854d0a9e0a0c4528ab1072100960048a81004a0114431880b169e220442f80090e0a019402b806d10c101960048a8300ca2474413406d93061efc55a40658c5a019202bc4bf1099009600488e1004a00245408705123a01145a7880b1bde207c14086dd0df61284430404588e20022012c0090e0a247454086ed11c21bc411187b511b626dc42240218dba00561428baf0aed002600480570042009403680150caa181c36f804500fe151c47186fb06be19ec041808d038202d62908062811b0d241fb4083934a28c42fc8164808b1f1430380450106023441740838a8e238c542859b03b22024429808315ee263c2b488a102720dfc3a887450b1a02d436d8242816b142c06586dc8107166c0ec88531012151c293852301061b6c2818501092a084c453855d14062282041c5230a4e166c0ec885310122a142a3867d11c6281c58484c70dba1d14453828518360c9404182570f2d011641a8851101e21b454284bf170202dc57a84d709aa03ac1e3894f0e321d4c05a8044816f203c41a80b706c2264427f8a94816f21443e280ff101e084425f8835150a1a9c05a867d0dfe2c2426388a70106060460d84d30bd102d642880ff101e084425f8b81106a2a142a68c79124a223c1d3872a80af009400a86070042002402b882f106a02363c480638a8e12fc500817b09aa142433e8b0907522bea02bc02500da005432a80210012018c02b8021004a023405a87d8811b00540ff806c80c721442cd891f1039015e2cd81d8804b005403680210012015c05b8025011a2cb4031408d816e19542fc89c70f721f4c2dc89a502ae0f6c46084430be61bd428c8b89019e156a031c06d00c60052012c655187a03cc0128a4a80af20c4036801500ae0d84031c0b7103d015e0368015016e181c353802102aa015c10387c5046a2cb454a8bc911fa08b448081b312a61cdc3b78779011a07a440885631252018a11ac825100624a45fa85d314ea240415e8c7915fd081e0368015016e195440f82071529018e39b87430ba61634581872b14ce018c0d4405782aa00840368015016e208c32a86ff135a08d43e28057101d08d610386fe845b04e418b8386842b16342e98cab14ea1b74573888e840f151456e8cea83ff195448f417b8a66115200ac02102f622c400a41c190a220bc2cd881c82f70bbc00a817b038225e441c81d98a42151c2638a850ea2011625f80448383005401089d700420be20bdc015004200244288637135d019e2f087f2802b21842ca815503b201b401081c10f8a20c46b889770a8a202c0bd868d119e31e41af811708a621743fa854900ce1784447873b114e25d458f8727002907064188d7100da0764332891e82f719941db4015864a2a7c0bd8257050a07043d883970029079e0ff89a90b1e29d456086dd050a2ebc26c82931ae5011626b804516d5076669f802103ce07620ffc9610429076603f854b0a9220c4430885f169e1a342e985c511da233c63c89ad16f600dc2eb876f0ee21db45cc822d0e2101fe010885c80db01fc010870f152e)) (q (ReplayFast.packedGroup 6 0x20e0a6802481031c1c170814f09da1ae44898145007d01fe07e85a90932082c2a0406d911e1a1c23a8a4880a7266c064404d80020e3201ac053114e027c23a84270ed216645ca81a680471bf408b8035168608cc358850f0b960ecc2958550802b00d45a1812c802700041c6884d10be01a400a80130046217429a85d317162804026864b195628da011c0010f8a0df440b880f0a6a008c3714015909a000400986a700fe005443c8d7710da2c144128943171620dc37386730dc60c4c19786070c5630d422c8cc70b5e244200ac01300fe01b400088730ba6163453a8ca9002a085436e8d090a96043c5008ac1037214dc39540158ba6000436d86d9002a219203fc001102e203c40889670a6a280432586e715ee008c1968a368047000440b853515ee1b9c408864b0c6a280435380e7195228dc39b8022802b29d436e8b8717160052009c0131099008606c8a2b0b5d004e42f880b00fe01a42c68b31171600845c08013108101fe405807f010201a4036c5d300d9020602488330b120f4c150812b090101fe40580690ba611dc036ca750b1a00865c38b8b136a1cac560802080d3000443240658b56341c106813480c7145422280b8804b0cec012400990d600fc0a3839c8003000449d8008808b051c1ba83a0804b21ac1cf400b85ce052404080c2800f0f842f94001801200040058007069a029433786f4801b214425f86f2800f218c0128001001a018c0508405000e0114034884d10c20d740324063800e01140068001004a00241be806d165a02842fa881b0fda127c5468063104e260c52288f7027101b60228025000e0034000800906fa06cc0348def01421bec37e8a35012101a6004865b14de236c1a78351087a03c435186ab047a2d72031c0830c0a1ee2022c863001600040068b19004a018c0348d9900020034031802500120df40d985bf008a37bc42e8da10df6041c42040699af202ac47240638012023c53788db07d210f4211400d80160024006807f10ae12fc031887b05c204044e54063804a01fc438800d10ae14843038062801b0094006806900020094004865b05f219ec31187a9016d01a60008025011e0032022c08f0b7e28d2005c86300020094004800b008a05a444c868105b201540c8807f0a3a146424380b30ab224840a84045804a002c000800906fa01b40228b2d013201a420280a11a22200c411867f0111028600480a90f0501a604c802500160114596806d000217d40348d111bc6200c41187d50fda206c33f898311ee052c24f854b026e094c358406980121e0c03480d90f52239430285ba813300940228b2d00da02646888a9310450266005806d00120cf403481db013226bc0798a9a813300940058045165a01b44378af9019602844c184fd0c561852022c06d004a002c000800906fa06cc6f78045014e101404c80cd01a2221440488131006165447d83fb0a96152414388ed16a623ba068c0890502034406982cd12820e4418d831d06d20d9c4cb88f715fe058c1fd40d380ca1f92068c28110aa220c1c889c911f60da41b385490e6223b426488ee8113209c40e85d90b2a022447640cd90de2edc411859511f6235c1b483670ce1029e022806d1bde06cc012800b00120df451a80d302520e4447d8091819a127c54e8b8f100e206c14080658b2a0fea022c00100da06cc012800b0012024404c804500ca12fc4f38d26813317ec00482df067a0db43c1806913e21f041f781f7014e06ac0688099183d02466f7837d146a26bc437880f10a2260c52284bf0b2a2c24476854f15060cca036c0250016000432d807f010602440368b2d1bc6200c41187d500d603ac53780090626236c1f283ca81d71fb42f8880300d6181c2cf86df02ca206c33d814b093e2554112813719b61942048c08300120b7c07585fb0fa6065404840eb8cb61bb400e8a6f0012236c1a7839516de10f45488157039d01fe012807e81971f844078ac310a1002e000861f0016000401280cb01d606b46f789f70a3203b455640eb80121d643c140d390de210c46b86fb022e2e6c3478e208197032c2a3800b1481032e005802515f20be2005c0010012196c047861f01961ea40058b6f1139002e000865b011e187c06587a90c4619ec4d7800a8197002405bc2e31665002e000861f011e01b4012880f16be002c41140a981b223946bc40a1804a35e44114091898629ba047c65b001218c425340018002218a02ec439136d000642f800900ba0002034c00906da2f3202ec68102e60d344b28cb28003217c0038001004a017459681b31bde2d3c4d78b53179223dc39d87210ed61eac430871113c5017640f80011bde00241b68bcd03b622f4430400190be009400480070002017459681b306fa023c5f6880b050201a41fd408f901223dc5a98bc90e761e7c39b87790bca2c8450386fb121e097c1d88a8280bb0004003805d00120df440180ff1039022634180910df500060128001000e01740048089165a129c27780a91366067446d87748113001c40f805d9366020a003c02510b90006012800906fa03bc02e886d0fc62044429806b15320004412808315da21d44c18a4511ee152c3c78b430466022453287fb044a1ac45e2844f1272158457a8949051613040034089910204a2000c2cd00d605d45a98bc912a20a0447b888f0e6e) (ReplayFast.packedGroup 6 0x284c2a2855301c21bec01f81df0cf609aa068c1a700d10206034806b011e034404080f1834e202a040c8d9003e1c1c07889ab007e09b4041808106da1c1c3348113096a0fa41228c5909cd044e690802f03c61ad2078c4af0aa6057428a8669086a1222068c06b01a2023a012c27502b61c1c690824b0cd20534489802481a309d42fc815b11b20b7c068814f029a261a068c707122624841d040c58ca6034205bc63b016e1caa03ec37d01e212fc089406b90ba1a9c047859f00fa06041be812f165a01f404786a7037a01ac407810d1046031407880cf8a5612fc4a4804680d701f40978b2d037a0df4047806b029603fc65585e10376033a035c07d025e2cb40de837d011e167c353853512ce1b9c189806b03521fac4f984410a8a151c0dc8812835314d43738313041e167c50f81a903830df409a406b8a6a1b9c4b3820f15ee280459687ed100617842208a1f186a117465084d509b61b5c035829914f216b20dec37d011e0494428881d0fe6110442a837d016203c20d4c6a70c0e30d422c845d0ace13542a284bf037104be42e86a7011e01f4097859f03030604034808f0b3e1a9c29a896714021b9c57b820f037a20146438c7909161cdc61a874308ba328426a84db027606a20decbf3106106064048125105e06046b48a1f19560ca41158c79057a14e439b8c350e86320c106813b198904be097885c81e3194c1b680f0825f01f40b5884d05de0df404786a706da06ec034853512ce1b9c57b820f101621841898331034211846d380270bbe04bc3d741bb86da181c32980b501e3029c010867b14721bec21e80f0814f00840e686230c422d9c58581f108860cec05341b98042147c221827e82d7207c405801700d102a632986fb01521bfa055ca1f08c205aa03ec0ab00fa2cb4047881f10ba06e4418806910c208ac40541b982561d7c33d869d0df615142a3808c815701f4596885d011e0df440f80ab026b1fd42208860815702ac06540cf834204d2062c86f08821fe2058c5470a4a031447140ab8a8e194c47186fb015326141af867b157e0d240cd8a5f06760c2a03ec80b00d206ec054808f002e207c09585f9036601f46e8883103720d7c4a188930a4a18ac5b189c7142602c203ec5f90ca61e942dd80ab138e284c1f481951a2600bc03e80ce837702a404780691062224c31589b08373275c5528ba110de210c41a86fd11da045c34783290d222d1a054c80b015201a20b5cb350e5502a613a808f0bf2069c1b681ad00f205ac1f388f50dde02a20b5c079035a0db416f82750bf2007427c81d7140a2abc0b5816d09be0fa41f08d2111820354186407986da0b7c2fc86c3138e284c0b780791bbe16e406a83e9118106b62fc86530f4a271c50983e91182035451c40a9954a02a43ac8866834f005c40f41a1919e25dc0fe8972800300042ed419d80021e820c0c00114d105fe000899c82f7000422b4175800229fa0b4c001107905960008ac482c7000456a408b8002022a0acc00104090556000840c81c70004071414b800236720a4c00103c905160008570827300046d4413780021c2a09ac00110f904b6000870882570004386412980021fa2092c00110b1043e000887e821b000443941058002212a080c00106b103fe000880081e71454046843d13d9014e3978b4304661e7c02940a58002029443c40ef8df61b8c27e861081431c1c077408f90be013407980a10002174c2c6808f102e203c40281b5057a1f34445408f800221942e9858d0d4e06d4047888b10ba0af4418408f943e0cc441a86e7006e05fc04740f380d2202c2e980170b1a06d405088b310ba287c445854b01e503ee32b80ae81e725dc37f837d142e149443080cb103d03c62a2851e81a7110c28f40a98a8e02a2065c021075a28e2050c04d00d2028400980cb0ba61a9c0d9855f0996034c01b8805002e0a3c40c883901db26ac01085190a8a154c37f8591007d00de2e98ca917b216340da8037021e0d94609871703d100de2e9858d013e32a44458037065a1df40e386e681a7174c2c68ca917b206d406688308197032c05082750e0e01a4076880b002e034c40f40ed8ba616340da809f01d6202c50e8a37021a153c68986ff06be03b2077c93f11f212d44f640ed84ea1c1c40f82df06ee2c541d040eb81ce0c8c60b40e7970a174c2c6809f17b228dc5448c1481a726ac0108d130a3214742bd8553087a2842065c0690abe004c26585d310160a3c43040a1800201a4065880b071a343400980a1170e1fd40bf80d309da28944458831058a1f72069c17f16e62c42068c7071a261b2c36684af16e902863fa8d0d17b2163404f870706fa1a9c00b8607099605fc4cf862b103e034c3018841078203440bf8b87143a1cac45387a30ef610c405081bc81a705fc58883bd155503464d585af1a261464366855316e903364928c190e55032e034855f0026132c0658c5f169e34345dc828f0ff9032e62f88130fd633b46ad86fb0a22068c0d08d070f261b9445d86fd05e61e02061c645016f14bc37140ab81561b2a059c6230cb21b3411c827681571ecc31040a993fe14943158492814f036c01f40a593fe21b2050cbdb170e287438f87550e5e005c0bf83c1002204142ae82cb05362af404cc6e117ad02465428bdf14162d42047c0fb01fa0a8a044c35f1411)))) (q (q (q (ReplayFast.packedGroup 6 0x163445981b5103e03ac06280b0816b0d8460940b19062217418c83611442040a047c08f00d102ae00084eb1019023e047885e814f00045a2892105b2298451580a6811f207c2e980eb17b216340da80c5011e317c42e80ab009a000462f8b4505b202641e2826d087a2db2055c35f1242078437f40a7878a10f44db89ba814300545fe8aa117f5026600089370e0e0b64022862b18be344c368408f8ba616340da86e30dca341c1918763078e1cac266817c80e703944118145103231c409940599aee3772029c001032606242724049904620943ea8ca917b22cbc65582bd027631c439b8694806b14945064023906e206441a85d315bd0056146800180d200543e28049000201cc011855f166e1a0c2ec88d70df6023c1948943112631e422f8099190e014c02c8b79014100060008015110a201440a8afd1012096c46b836317aa321c01a40a1813e2e541188b92809301a440584cb0046157c00a8049011e01cc59b89431126117c04cc32914421a2c34185d9019a02642a0825d12c502660668541142a1b64141850f013e23ba047c0151061008e034880b0002218c00a8b3710ba20c450f868b057a008a040c65d087a2d14529407d8cba05c203cc339144d00c62a2803080eb0da460a407187f200ca011c8f7111e2cfc45340178d12030c454401580d2202c00a81a700ea0b344198073002e01c43ee8a1d166e089c4308b7f0d060bbc2ec855f06fa1bec37e8b090a9e1e3c5a187c305da18ac39581eb0f6e008c101884c80eb069c03a8072802b202c0788073002e01e41be855f011e167c1778a1d0bb2030c59b82270d06235c34486fb022e229c39587330e5e1e34447874f0f461d943e181a50466005455e850f030a1b642cb829b053e10c404c407980e603c403ac8d7044e1a0c37d854506be03cc4304053966e2f545c588a6802b176434188d70df6153c1b58c930346005453984090b95005e034880b002e2cb4039885d06fa176434188d70df6152c2a48b37143e1cb4029878e802f06cc039885d0002368459b837d002e287c47b85d90d0623ec396854b020e229c3c7879d04660322039c00110c501c6000804c804b218c11388608027368437d88631082041c42e4001901601cc0128833009201c438382750582004c0ad800106da1aca009c025059a20cc024807100261f8c265858d0ba60b3409482c10e0e20cc13a80450abe0004147829506da1f943158d13014101c638382750902053c4908071095e17e400984ed0b1501ce4058025059a1f74058802510661f14353807900ea01cc068836d109a21740348535019e263437381db052e135c26d886110822a3c36b84c1079202ac30c8cab146501ce01282c10f8a20cc058807500f213cc03e86530bf209d41b680f51a2602540a18073018207142dd407d816201d401287c5106601e4040407580d2009441987910f8a0a840d580b1121a01d40fb801900f217e435381a706da213406783091332348406f82b701c101d632988330bf209d441580190542243403c80cb021a049403a82ef014e148403e4075824a181c0d58a91016a01d2065c83300f220cc2fc86a7034e213406780a7814e1e9203acb6f02ae00bc222816f00e901e603c80d08163009441982cd0f8a004c05880db0fb902c659880690162217c62f8b4f052902c600b837d103e032c058885c81b717f410c40c5967a2b1a04ec52510a1020e5fe88d510a101ae33489fd005d0096012806b0abe023c2cf86a70106036c034880b022203144a1852b0139044641884cb0abe167c353809d8652250c37281110a5e14c45848c79124a1e543d6872b094a08346518841013a0a8a088ca1d1286224c5428c79124a14bc3ab81f50e55036e041802500d6023c40580690d4e23640628be904c50316067882e815311741958c348113102c00881a3037e172a041c80b02d6009403586a700d2020c062808f08920df417781350892051c3838653015206044a64083804a020c06d8068810702240b5806b011e0444047837d05de04d43298d130152020c3108545086e1222088c70702b606b413a8d21031e0534088815c831f056c334802f032a074a0aec2750bf2056c383803f118212bc51f815c830312d435e83491471020e6898707007e21ac13680830cd2028206dc6a7018b033c426408980d201ac047816b004a02240358371011e11240a385f70e0e098c5fe8c61062618ac1cf889f04e626f44fc80db03360f6c2de40898bee03141be82ef026a1c1c0ad8b1704ea0a4469086690cf6022437e414b8dc61b9c19188fd168104fe2ca8b4101dd029e1f283db1a4228e438980d903f60382018c9d90c210096405803100d6009405380690abe1a9c426883106522e2c449894318f2288422f88610d1a2cd44bb8b41181618ec55387330e3e17843b587670efa1d6c0db813f0451044e41681131071029e035808f02d6194c5dd808d968a00fc2aa808c804b023c035816b014e009417781c0825f1fcc2208854814f194c5a2886b014e26ac68941138bbe165404f81a0810317e4329856d0f4900c6040806b011e05ac034880b01da236408980310bc620c442088610fea1f74547832918f228844ba8d05163e0e5a018c0311266080c59d818f0b9e3622089c9ab01da044c33480d906a614642a9847c822717e44d58b631566) (ReplayFast.packedGroup 6 0x1c02e82c1001603ac07a80f1021a0114088c7fb05aa1f8a086c00101d6046c383826d04e6039c0178585028e0e4c01f84351486147a022c0151a1a03c4383855f000e0b0404c80450dc61b9407e8313012a0e6c266853d06be0dcc49086fd01ce10545a781951b5a06d436e849705aa0a2417540f1800213ac05584df09c60f8c6c640eb800224dc383814f0d72161c073c553028101ee075881e80eb011c426405d801601ec00082bb04ea026402e8001057609d404c89370e0e15bc226881f0dca057403a831306421cac4518b2306be1bf433d8bdf071e218203dc00b00020aec13a8099126e1c1c073807b0dca0c4c11d80f1164501ee0008b170e0e01ec23289e91646255c49040df8dca0c4c06f407b823601ea078c5531241039e00082bb04ea02642af84cb0ade113437186e50ec60c841058cb31049037e3698c8107350256503807e80f7000446181ca80bb1b8c6308531103a039c429404190da03ac411400b82660004020837d0d4e001c160805d0b3e03c400581a9139a207c03d886108c2025405ac2d50fe901ee000865302220d2c155815700f5002e000804100ba03c405a84f3003e167c1be86a70136002c08683d7089a207c42e8095967a2f2404a85490d76037a04ac41d0df614d431b405d8082001c686805d0352207c07b82d515be1fea02ec85d0082018400382c1103e069402e802b005a195c21e8a5b16de344c548809504e1017600088c300ba1114154818d15a101860008b4b12d60c4c4618a8b0dca18ac5b7817e8083217400082bb04ea001c160813d0082207c0d28061005600b432b843d109233f2030c00111860174222844312420aac1cc80d707e6018420f41a59956069202ec001118626dc15540418002017427c80411c150176000856f04ea17f41f184e709be017415382a503a2105c0d5800f08720eea02ec0010ade0f8c273805d16f904f600a81b306fa001c04d82d70f0a1e1c3ae881f17922cf409e890711fa1cda06fc6e301be1b9a07bcbc9167a1f8c65580f6835b17dc4fa41a98ff20b543f041a7895a1a6c36741a598be2cf433986e5082614e41908bc90e562a245234017950a005a0cdc00103362ff4189893518ad0576298815c834715bc000409d8a5602720cdc19b1039068601a882316b221c20cdcb5910ad051e38381470aaa16120cac001104e1fb441285ed1939063e0238856830b0bfc4384181800217e4578417d9a9a00020b8c0470fb505ae70f800082bb0c8c3744151836a2f42003c00700d1052e00085cf0bc217645e987fe822f2f4c00040c9925a0002047c18b0001001e003808f0b3e207c41883610191001e00380688073045c0784007800e00e440f8b5910c501461f4802d0cba0144074407d80560542003c001029600e440f808f05b2001c03e802b00520d2c1618c57139a056e350807b02b611144db415b845e29020abc001088a2dc203ec001011e207c01c814b000e0f5c226807d029a0546067843d02a22eac35141518076154c645851e829b28d4431884d14820e4459c8a5101b72a240ce847280fb12c403e8007000229042a2830101b6315c189819d0dc9001e000855f0996236400383d7089a0fa4074862b0dc61b94190876281d3000444880e90b81052e01c837d02960be401a8acc8297000401c812d103e023c16c80d107ae041c5d580cf087a188469886ab149a36bc28f410790c6089c434886e812f00041f484e709be245422d8421035e003a01cc08f020e04cc0a5800102661c1c49b80f5007200040158029029a184a01cc001026603d449b82d90e0e19a401c823b0a8a1bec33d86cb0b6a0ab402d8bfb109900e600083d70cd204cc07a89370576116c01c8057047611b42a2842d0df6142429586368073000449b82d9047611b421d8487124213ec01c809702a103d6000893705b20aec2fb80f3003603d4015834b0f4e0f141ed892107fa10920a5c08f026b000438382d9126e298433483d707d2116c273846d001e10cc2e08921054e0e745bb839a82670df4085c03510b9041e000808f0576041c2f1810b023603d2085c001011e0aec2f180f10169001e000814d0696021c08584e718f6001a092c60b0001041e000808f020e1c1c49b8117023619a407a823b0a8a154c2aa86fb124200fc33d826d04920914126411b80021c1c16c802b029a0f14489892081eb000415d80f3003603d42fb89370e0e19a41eb87d1113e0f94136850d08da12143524117800224dc16c8a610cd20f5c1f4845b08da1a14273410780020b6404782bb103e03c405a801f09e6041c329810d139a0444014834b19fa315c222807a8223000406783d6821b0004005810c820f041c426410d80020f5c16c80cf087a26dc698410790ba14d40a58860816b17dc07984f5003627bc00080f3003617dc16c88c307ae365c3d383db085611fc05a85b881eb000416c85f70e7e197c3d289a5005e0f6c46184d081e7000416c85f7137103c600082d914c219a41eb83e91362382a06fc3210e5630d43cd8a4681b7015428c40d180020b64014834b07e61dfc05140cf805a2eac21e8cfc819700a456840c38552000205ac6c5023500d600a803481631a0c63e408f80d2023c0588dff11ae37fc4128837016a030c6ee40c991ae23ac05a80c398ea233c63380c188be30d2058c08f0ba6)) (q (ReplayFast.packedGroup 6 0x112030c01900a30004042800705ba2d2c3e4831300523592023c01900a21a9c016800901363434023803480bb2d2c0ea8c4880a30064686800105ba00b4022c00d008900d641787f310a6214415e88af164e2b2401a888a805b061c000401980d2006402880011c3e00b2028c05100120064353809b00ba00f6023803c80bb00045a583130dce0166292885c80a3000400c8187005b1a9c011c09b00e90066034802300322cc4016404990a602ec03f402d8002001c0768e1f0abe06cc01640198002008c70f80190bfa13c425b83d308560ed449e8a570a2900b600a8c5f0dca19cc07e8b4f10be02544da85a9036a251c266818314da211a014c001004200a2011c00100460ba4003802d1662003400080458ce635dc64e8158808300040c484b8801b001c0108971001a004a01ecb31105e214c41f8851140e2cbc5648ad9057a32a451b803598e214ea016c001010a2d2c4108c4901f6139c46e83dd01c100a60f9891b1892195c5b740238002061c3c8800d002605243394013800e0084185835f06f21bfc01f854501a5003600080070626312407d895e801301a40008007066e004c5e78725000200240118007066e343c173837d01360274570800c804700041738007066e004c155871d00ee008c0a789ab087e21ac01f84cf1795008e00082e7000e0cdc00982ab0e3a01dc4d38bcf005a0aa409680a3117e050c699803f0736316c30740098002004c1738007134e0cdc155871d00ee0f7c687837d01361a9c33380230092053c38384b503f20024219846c8047004c00380f300021c7417383370556269c016807707be10e41dd87130c2e1002009c04d002601a200ec001000e0cdc010891080270004003801305ce343c19b837d06da1c94686801d00f227e4613401d802a001c1778c5f0ce62d3c3728d77093203f40a840138002001c687833705ce0e8c42686a7013601a402389110042317c4b3885c801f2efc000400b8002326c3724007800e004c68b80010026002c00382c10046003c01481970ad61dfc09c81090202313c10d8073003a28d41f581cf056a067c4b98d2c801f0004003801300460b0401481970ad6062c3bf81550e82021c00e800f0d7e0402014c0070026008c005816905a605d2011c0010026002c0118065032e15ac474815500b617041de8dcd02ce372c26c8545059d008e000801300161ca470f818715b601a4020805c8027001c0058013007a01142ec8001007a00d4003801300c2016402882c100ca2734005804500462ce45288bd516b200a403e839101b62902030c7f305aa1f6a014c00107ae230c014815b18ad016600387d505aa1fb2028c0070016004c01e8045004606a4434881e807b01a40328051007a00d403d800b00c201645ac881e80b312c402c406180ca014401e803500f612c404d800b10ae011c02cc07d1bde27dc18040518002032c1eb403d80020194005812d01a20f5c016844d10c600f440f810717562d6419a403d8026002c01e846f04f2002c0968035000e0b046d0835f07360c4c37286e70c8e05141b48a8902422cf442840458fce0b543ff40358002004c00382c1008a006c0118a6100b20f5c01a8061001617d41f4844d0c0a014440f83911482218c1b48367167205943728473064622a2030c00109d612c412380ab1626295c0c88e2d1b2900d60008059000e0b0453083d707d2382c0008059000e002c009804503520b0453083d700460df401a881f012e2eac08340598026001c022800b004628ec16a86ae808b01a4000800b0026001c1608045003e018402c812d0c0a2d2c0688c8911210186000814f13410166034800b06fa004c0d08060802701a4000805900ca1dfc4618013031601ee226800b033601f40a6881e80b30004032877f11860d2c1898013001623641f480e90c561b94034401380020164005812d03660df400382c100e628d4032877f01a2230c27c807b139a004c0b18def0342033a03dc3e90c1a03a2039c00103160196005804c80b300040058093146a06cc1be80590efe1ca4189806900262b346078b2080b3002c045813d00d1012e5ab80008093011c01a8850804703fc16a81288017002c0038d1700d2002c0248001009606cc011800b0d4e001c160809b017e05f4598807500b2217c00a8c790b1a2f6440f836106322a54420884d0206321c1e6811500ca0bea02cc82d002a206441b882f0b1a231c15c8b8514a22b64445871b151200140af86ff022a0bf2025c00b0046000470f804985a2001a011c00b0046345c003402380d2002c00382c100b20004039800b000e1f7c0208b31030e008c169804a8083000402480411a762d2a039c00b000e0b0403d805980e605f42e9805880e70004005873900e61a3402c892b10c101ce072858d0c961924654809f00e6031442e4049800e008c169804901ee1f8203dc0010016001c3ef805d04f6008a02ec001030e2d2c4b58139032604c4017400b801601a2022c0bd0001002e022805d0d4e001c00580b500e9002e053805d000e0114005813500f60442053c00100160114353809b161e01d2022c00100ba002c00382c1126e046c02285e3014e043406f8669127e19ec4fb823a81bf000449b87070c06026406f40a7800e0b040758135022204d426582c101d6157c053817b169e19cc03f86e4808b) (ReplayFast.packedGroup 6 0x1b940da849901fa03aa004c0090099003609d82bd1906241c63c84a28013181c00a800d00122132006c00701da003400ac007001e001400a8001003a20c400d803d0dc61b9c315820f065a007c0008037004e117422c8db4807b001c0078005002a20c4297803798f20334597885e806708241068cc0804f2a14445401f89d612dc09682611a26047c201401d8002016408c401581f6008406d830f06162a2c15980c2801f001400380a30e262a2c0834009897e14ac00382ef002a1b9c26a832d06562fec371845d004e1c7c3d5875517ae0ea40384005801206cc00e800518be2d3c00f86a7001e00ac0b489950dc6226c196832b0a7a03cc0b084cd0db9007e0028b4f18be007400481b300021b94339801f01fa00ec295853d0656009c3d580730066169c1e385a91a5a10bc0af80f2806700740028c5f00121b940d9801f007619cc29e803700e50016026801d0012181c0d986a7003e0104000800705de20c402b852b17f62ff40b88c8706561354371805f08ba2ed461a80270e3e001431285a10f561d54019847900790106004800701da003200fc0010fb620bc00f8852807b10c4027401d80120df4426803b001221341be8015003a013200ac52b002a1b8a01dcb4f18be001c17786e30a7e14f4372802d81d606d410088751b16295200cc36f03e2044a00ac4bf0a56001c17786e709aa083c22e80a080171b8c37280fd099600040da80150b52172439780f309f21e64002840507a10026004801900ea2d3c005885e801300b400c8009026e1b8c3728313007a14940458001000e01d402080d7017602ac043813d005e0f7421d83bb080200ec52c84a919ee161a01ec00700ea010406b80bb00c6021c09e8a2f005e0f7421d8a590776156c05584008013002400380dd003201d401e86e5062602ec043813d145600bc1ee843b0fad00f601e86e502e60c4c061403d918a0292016c00700f2033c05680a300020db44888c1d183e070c1cd839913e215fc029402b90ee089c43a4023969e21d46c580ee8033006431f885e80330064431401f85a600da00cc001003e0064168401f803220c40d9803710bd006662f800701ba18ac00080a300f209d408d81a3025204f41ee843b04d20eec45c891101322c02004c007000203b406e80fb0042036c0d1802f0616021c08e400180d200b44268009003e0004630400f844e2152004c00f000e00f409c80810012006409b801f00fa37bc37d84f109622c6a00fc01900562202000c02d007a001c09c844d0002008c3178647109a14ac02b801f0dcd0006003803d027218ac0078019001204dc03e84f107ca12c4000846d0b0210e42898077018d00b60b5800e805728d4098859c803f026c26b80f9004e1cbc3d58747082201ba007c02d0032026c01e800f0fea052c42e802b003e063c17c86a9198d007e00c803d001e052c01687f5003e00ae00480190109007e0048019005a011c003803d0272003c030802b07be0f9400f84f30c0a2ec407a8076810b259c417885716422622030c019000e36841af803d001e04e43158001033a011c5f58335057e316c0b7400f805a0064003814101e204e4049800f0626038c372862b0c5e170420983df008201da01ec019009900b601e80070202036c042802d09ce0fa4030403d800e040406d831301ee021400c8093007a04540bc81850dce1494273843d07ba297200ac0150b25000622d800082831dfc000413d96fa000209cc48d000104ce4958000826323a4000412d901a0002094c3bf00010486443800082371dcc000411590420002089cbcb0001035e06b80008223315c000410d98f60002084c35b000102b60568000820f365400041038cbe0002080cb4b000103de4b5800080ef01dc0004043802a010a07ac447000103ce00a818281e315ac00040eb802a2f4206ec0dd000103a6705800081cb0ad400040df99e6000206dcc490001034e625800081a3005439a40cf94c20002065c9e5000103164938000817f0b640004087810e0002042c085000102f6157800081770aac000406f802a01ba05ac33f0001029e1a0800081470cdc000409d854e000204bc199000102560c880008127065c000407985ca000203ac2db0001011e16e8000807b2c1c000401980d200f400c81810bc6011c00c8001000e1a9c04d848d0cce01e403a4047807a0064023807d800200242af8007091a020403dc05d1ba20d941b18841151e218437d868f04a1017600382ef0225011e000803d000e00640c0801f00120b74246802b089a199c02e807b09e62ec402d80fb109a21744b3853509ae218431e86d7008d01ee000807987aa2d2a02ec009106101460f68000809317843fc403d8032001c00089a509190066034803d0d4e00640b580228033000416e801900ba169401e80510abe001c03c80ed18be1b94024885f00020c4c55181730562016c600884080f301e4003405d80f61a9c003802300ba000203dc02d007a00640048065800e019403cc6e70ce60c4c010897100250196686855f000e03b462f86e501fa012429e806500e72d3c41b887506560112032c0151a1a317c3728b4f000e0bbc0da8bd1008f2184022c09f154d00f600486a70136011c022803d0032011c030c001010a25ac5a58a8b06261b943158c5f0c4e139a022c0010032011c2d2806105ba))) (q (q (ReplayFast.packedGroup 5 0x45a008c00d0031003e08680bd01c2025c5f2400d800a000c006800f146a16fc2ce400f800a000c2e780070056178c1f384e7010e0492006c0050006173c08b859d11be178a002c217000701a400680050582000c00080190392003c00981370022000c0a0831301e20004072808f09ee07bc041401380060b04000817d0391003e0008019039203c400380550582024c069800f075a00466968011044e0b4c3f3400f8282029c3348133003900360028003001a0b040018001000e0724049814101a60c4c1f48916801b001c16080010146032c062836d12221c4c0078c1d048205b2005c00d00162152006c091016e18ec657400b8a562ff463080a915e5001600580250016000c00a8831000e31e400680051832218c0588016800b020406d8004802320e4113883a8017004c008800b003d008e1898140803f20c44308acf190e1654467809f06ca007a009c0110046321c009852b17fa31845848a8515e6083c63c8ab88027000c32980071776004c05780da8047002c418401f8e6e223c31d86e30dca14f442d401d91ba16da008c84d000600440058023003a236402e8c1910c21a34013401d800220c417c801d003e275a011c0030022002c011855f11b201ea011c831001b008c006885c8057024c2fc80c90eee19a404380de804f31e409f401f8a4a275200ec7e512f21f82008c84d0006194c099860700161a9c2cf8007136220c400e8c19003e157c5848a8518f21cc43a480230fea210400880890086009c37e837f0dca1b9c01980c0804f009c63c85c30df224e45c68383019a14bc37340278df61bfc2e183811271008e00087dc803f04ac3af867b05f1007601080ed01f604ac3af805106f2344a005c00b0996006600380a30002054c088400b800e000c1be80cb0032002c01c8135021500660018015800e032c007c0070032028c0008107017e0db448881b1183a0afa001c00300d1002609180e70a3100165a282590119000e00382ef0012317c5a780030056265437180fd036a169c24c88a701d61cac3d18def14820e4401382f506ca0d8c45d806d10f5000e001800918be001401180150dc61b94298832b004d0016001837d00122d3c62f800705de1b94339852f0a6200b2001c00f000a000c032800918be1b8c0ac8d77003a2584426401d800a317c372801506561b8c5a78159008a00d2007c0050012000c1be803b0017001c177812e8007001c0048b4f18be0bbc265800f0dc61b9407e8015065600742d385a9093201fc1de872f0e66157c0748799001610140bb83d1000603441d5401d969e317c43a8d8b006225da00ac837169e317c00382ef0dc6) (ReplayFast.packedGroup 3 0xcb4005400f8006173c00381030ca626940d68bbb0b7609dc06d802f012a069c06a803f06f20c2a004c0110006004c00685e3000a002400a80070006019c2f180050dce1b8c189862b035a003c00185cf0002001c02d805509b6270c5724015800e000c2e781030ca6008401480ed134a06b45dd812b00a200bc13b80b3009628f40934009800e000c03385e3000a14d402480ed0012005405e810d1386036407086690359005625b80010036000c2e7800701b602d400a8667176602540d6823f0ae602e2004c001000e0154004809d0029004e0098004802f015400440158006173c00380b5014e01aa009c0030b9e)) (q (ReplayFast.packedGroup 2 0x412000c00500060034004859d110600040118bfc8003003400480050006167451a800b000e024c000800f01b6005c06f400f8006173c1f281208017001400180090b3a024c0068883146a2edc29a86e712ce0c4c31580bd1212286a004c011001a00142cf80030d4e004c2f180670f8e0024295800f0dce) (ReplayFast.packedGroup 0 0x50006001c00085d90bc2177c08780ff0212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434507 : (runProg 6 (evenMask 217) (s2434507,get4 s2434507 0) p2434507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h43 h44 h51 h58 h61 h64 h91 h110 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u60 := (R (R (R Z4129 u43 43) u107 107) u124 124)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434507 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4046,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1065 6),(R (R (R Z1797 u67 67) u107 107) u115 115),(R (R Z2695 u115 115) u124 124)⟩,⟨Z459,(R u57 Z1223 57),(R u71 Z1993 71),Z2809⟩,⟨(R u70 Z664 70),(R (R Z1454 u61 61) u157 157),Z2281,Z3304⟩,⟨Z863,Z1595,(R Z2482 u110 110),Z3555⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4081,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),Z1842,(R (R Z2747 u113 113) u125 125)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1294 u58 58) u154 154),(R Z2033 u8 8),(R (R Z2854 u115 115) u127 127)⟩,⟨(R u71 Z723 71),Z1490,Z2330,Z3328⟩,⟨(R u51 Z902 51),Z1638,Z2547,Z3651⟩⟩,⟨⟨⟨Z368,(R (R Z4103 u43 43) u107 107),Z368,Z368⟩,(R u71 Z1148 71),Z1890,Z2765⟩,⟨Z578,Z1375,(R u57 Z2072 57),Z2897⟩,⟨Z768,Z1513,Z2351,Z3390⟩,⟨(R Z977 u148 148),Z1696,(R (R Z2592 u113 113) u122 122),Z3811⟩⟩,⟨⟨⟨Z427,(R (R Z4127 u43 43) u107 107),Z427,Z427⟩,(R Z1186 u8 8),(R u70 Z1935 70),Z2787⟩,⟨Z625,(R u91 Z1407 91),(R (R Z2165 u105 105) u110 110),Z3178⟩,⟨(R u1 Z800 1),(R u63 Z1538 63),Z2437,Z3489⟩,⟨(R Z1027 u5 5),Z1727,(R u60 (R u51 Z2656 51) 60),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),Z1806,Z2703⟩,⟨(R Z468 u66 66),(R u57 Z1235 57),(R u71 Z2000 71),(R u63 Z2814 63)⟩,⟨(R u70 Z676 70),(R (R Z1476 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),(R (R Z3311 u124 124) u127 127)⟩,⟨Z873,(R (R Z1612 u64 64) u160 160),Z2486,Z3598⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4086,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),Z1850,(R (R Z2752 u113 113) u125 125)⟩,⟨Z557,(R (R Z1317 u89 89) u122 122),Z2039,Z2862⟩,⟨(R u71 Z730 71),Z1494,Z2334,Z3359⟩,⟨Z925,(R u1 Z1647 1),(R (R Z2563 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4109,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),(R Z1901 u69 69),Z2770⟩,⟨Z599,Z1389,(R Z2086 u43 43),Z2903⟩,⟨Z777,Z1518,(R u63 Z2390 63),Z3417⟩,⟨Z984,Z1704,(R (R (R u51 Z2618 51) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z434,Z4136,Z434,Z434⟩,Z1194,(R u70 Z1947 70),Z2792⟩,⟨(R Z632 u69 69),Z1415,(R (R Z2169 u110 110) u122 122),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u1 Z811 1),(R u63 Z1550 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨Z1037,Z1736,Z2660,Z4030⟩⟩⟩,⟨⟨⟨⟨Z161,Z4056,Z161,Z161⟩,(R u70 Z1086 70),Z1827,(R (R Z2721 u61 61) u181 181)⟩,⟨Z501,Z1275,Z2005,(R u51 Z2819 51)⟩,⟨(R u7 Z695 7),(R (R Z1480 u89 89) u125 125),(R (R Z2302 u61 61) u173 173),Z3317⟩,⟨Z880,Z1623,(R u57 Z2496 57),Z3611⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4092 u43 43) u107 107),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1126 7),(R Z1875 u5 5),Z2756⟩,⟨Z565,(R Z1321 u122 122),Z2048,(R (R Z2884 u64 64) u184 184)⟩,⟨Z745,Z1500,Z2339,Z3376⟩,⟨(R (R Z947 u67 67) u115 115),(R u1 Z1655 1),Z2579,Z3703⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4115,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1168,(R u6 Z1914 6),Z2778⟩,⟨Z609,(R u60 Z1393 60),Z2126,Z2909⟩,⟨(R Z786 u72 72),Z1523,(R Z2404 u43 43),Z3443⟩,⟨Z999,(R Z1715 u2 2),(R u51 Z2648 51),Z4015⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4143,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1202,(R u7 Z1965 7),Z2797⟩,⟨(R u6 Z641 6),Z1429,Z2267,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),Z1563,Z2466,Z3519⟩,⟨Z1045,(R Z1744 u66 66),(R u60 Z2665 60),Z4036⟩⟩⟩,⟨⟨⟨⟨Z187,Z4077,Z187,Z187⟩,(R u70 Z1095 70),Z1836,(R (R Z2726 u61 61) u181 181)⟩,⟨(R (R Z522 u67 67) u107 107),Z1286,Z2022,(R u63 (R u51 Z2824 51) 63)⟩,⟨(R u71 Z714 71),Z1485,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3321⟩,⟨Z889,Z1634,(R u57 (R u51 Z2503 51) 57),Z3635⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4097,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),Z1883,Z2760⟩,⟨Z572,(R u123 (R u91 Z1366 91) 123),(R Z2059 u72 72),Z2891⟩,⟨Z755,Z1509,Z2343,Z3384⟩,⟨(R Z972 u148 148),(R u65 Z1679 65),(R (R Z2588 u113 113) u122 122),Z3754⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4121,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1176,(R u6 Z1921 6),Z2783⟩,⟨Z616,(R u91 Z1402 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R Z791 u72 72),Z1531,(R (R Z2431 u107 107) u127 127),Z3470⟩,⟨Z1003,Z1721,(R u60 (R u51 Z2652 51) 60),Z4020⟩⟩,⟨⟨⟨Z451,Z4151,Z451,Z451⟩,(R Z1212 u72 72),(R u7 Z1976 7),Z2803⟩,⟨(R u6 Z650 6),(R (R Z1450 u61 61) u157 157),(R (R Z2274 u107 107) u124 124),(R u63 Z3231 63)⟩,⟨Z854,(R u91 Z1572 91),Z2470,Z3545⟩,⟨(R Z1054 u69 69),(R u51 Z1752 51),Z2686,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4049,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1067 6),(R (R (R Z1798 u67 67) u107 107) u115 115),(R (R Z2697 u115 115) u124 124)⟩,⟨Z460,(R u57 Z1225 57),(R u71 Z1994 71),(R u63 (R u51 Z2811 51) 63)⟩,⟨(R u70 Z667 70),Z1457,Z2283,Z3305⟩,⟨(R Z866 u2 2),Z1601,(R Z2483 u110 110),Z3560⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4082,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),Z1847,(R (R Z2748 u113 113) u125 125)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1295 u58 58) u154 154),(R Z2034 u8 8),(R (R Z2857 u115 115) u127 127)⟩,⟨(R u71 Z726 71),Z1491,Z2331,Z3351⟩,⟨(R u51 Z905 51),Z1639,Z2548,Z3661⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4105,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),Z1892,Z2766⟩,⟨Z579,Z1386,(R u57 Z2074 57),Z2900⟩,⟨Z771,Z1514,Z2353,Z3412⟩,⟨Z978,Z1698,(R u51 Z2613 51),Z3813⟩⟩,⟨⟨⟨Z428,(R (R Z4128 u43 43) u107 107),Z428,Z428⟩,(R Z1187 u8 8),(R u70 Z1938 70),Z2788⟩,⟨(R Z627 u69 69),(R u91 Z1409 91),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z802 1),(R u63 Z1543 63),Z2439,Z3491⟩,⟨Z1032,Z1730,(R u51 Z2657 51),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4053 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),(R (R Z1823 u44 44) u164 164),Z2704⟩,⟨(R Z469 u66 66),(R Z1237 u27 27),(R u71 Z2002 71),(R u63 Z2815 63)⟩,⟨(R Z682 u110 110),(R (R Z1477 u89 89) u125 125),(R (R Z2299 u61 61) u173 173),(R (R Z3312 u124 124) u127 127)⟩,⟨Z875,(R (R Z1613 u64 64) u160 160),(R Z2487 u110 110),Z3602⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4088,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),Z1851,Z2753⟩,⟨Z560,(R (R Z1318 u89 89) u122 122),Z2042,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z732 71),Z1496,Z2335,Z3372⟩,⟨(R u91 Z926 91),(R u1 Z1649 1),(R (R Z2565 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4111,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R Z1904 u69 69),Z2771⟩,⟨(R Z601 u5 5),(R u60 Z1390 60),Z2117,Z2906⟩,⟨Z778,Z1519,(R u63 Z2392 63),Z3425⟩,⟨Z990,Z1705,(R (R (R u51 Z2619 51) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨Z437,Z4138,Z437,Z437⟩,Z1196,(R u70 Z1950 70),Z2793⟩,⟨Z633,Z1418,Z2260,Z3199⟩,⟨(R u65 Z821 65),(R Z1555 u27 27),(R (R Z2459 u64 64) u176 176),Z3501⟩,⟨Z1039,(R Z1741 u66 66),(R u60 Z2661 60),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4058,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1089 70),Z1828,(R (R Z2722 u61 61) u181 181)⟩,⟨(R u91 Z503 91),Z1277,Z2011,(R u63 Z2820 63)⟩,⟨(R u7 Z700 7),Z1481,Z2317,Z3318⟩,⟨Z882,Z1627,(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4093,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),Z1879,Z2757⟩,⟨Z566,(R u123 (R u91 Z1355 91) 123),Z2049,Z2887⟩,⟨Z749,Z1502,Z2340,Z3378⟩,⟨Z951,(R u1 Z1656 1),Z2580,Z3746⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4116,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1170,(R u6 Z1915 6),Z2780⟩,⟨Z610,(R u60 Z1394 60),Z2135,Z2910⟩,⟨(R Z787 u72 72),Z1525,Z2410,Z3445⟩,⟨Z1000,(R Z1716 u2 2),(R u60 (R u51 Z2649 51) 60),Z4016⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4145,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1204,(R u7 Z1967 7),Z2800⟩,⟨(R u6 Z642 6),Z1430,(R (R Z2270 u107 107) u124 124),(R (R Z3208 u110 110) u125 125)⟩,⟨Z845,(R u91 Z1565 91),Z2467,Z3521⟩,⟨Z1048,(R Z1745 u66 66),Z2666,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4078,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),Z1837,Z2730⟩,⟨Z527,(R (R Z1291 u58 58) u154 154),Z2023,Z2835⟩,⟨(R u71 Z717 71),Z1486,(R (R Z2326 u110 110) u125 125),Z3323⟩,⟨(R Z892 u66 66),Z1635,(R u57 Z2505 57),Z3641⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4098,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),Z1884,Z2761⟩,⟨Z574,(R u123 (R u91 Z1367 91) 123),(R Z2060 u72 72),Z2892⟩,⟨Z758,Z1510,Z2345,Z3385⟩,⟨(R Z973 u148 148),(R (R Z1687 u105 105) u113 113),(R (R Z2589 u113 113) u122 122),Z3756⟩⟩,⟨⟨⟨Z421,(R (R Z4123 u43 43) u107 107),Z421,Z421⟩,Z1178,(R u6 Z1923 6),Z2784⟩,⟨Z618,(R u91 Z1403 91),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z792,Z1532,(R (R Z2433 u107 107) u127 127),Z3472⟩,⟨Z1004,Z1722,(R u51 Z2653 51),Z4021⟩⟩,⟨⟨⟨Z453,Z4158,Z453,Z453⟩,(R Z1213 u72 72),(R u7 Z1978 7),Z2806⟩,⟨(R u6 Z651 6),(R (R Z1451 u61 61) u157 157),Z2276,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z856,(R Z1584 u127 127),Z2471,Z3546⟩,⟨(R Z1056 u69 69),(R (R Z1768 u3 3) u43 43),Z2689,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4050,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1069 6),Z1799,(R (R Z2698 u115 115) u124 124)⟩,⟨Z463,(R u57 Z1226 57),(R u71 Z1997 71),(R u51 Z2812 51)⟩,⟨(R u70 Z670 70),Z1462,Z2287,Z3306⟩,⟨(R Z868 u2 2),(R (R Z1609 u64 64) u160 160),(R Z2484 u110 110),Z3581⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4083,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,Z1848,(R Z2750 u125 125)⟩,⟨(R (R Z553 u44 44) u140 140),Z1307,(R Z2035 u8 8),(R (R Z2858 u115 115) u127 127)⟩,⟨(R u71 Z727 71),Z1492,Z2332,Z3352⟩,⟨(R u51 Z911 51),Z1640,Z2560,Z3663⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4106,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),Z1895,Z2767⟩,⟨Z580,Z1387,(R u57 Z2081 57),Z2901⟩,⟨Z772,Z1516,Z2382,Z3413⟩,⟨Z980,Z1699,(R (R (R u51 Z2615 51) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨Z431,(R (R Z4130 u43 43) u107 107),Z431,Z431⟩,(R Z1189 u8 8),(R u70 Z1941 70),Z2790⟩,⟨(R Z628 u69 69),Z1412,(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z804 1),(R u63 Z1544 63),Z2444,Z3495⟩,⟨Z1034,Z1731,(R u60 Z2658 60),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4054,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),(R (R Z1824 u44 44) u164 164),Z2706⟩,⟨Z474,Z1269,(R u71 Z2003 71),(R u63 (R u51 Z2817 51) 63)⟩,⟨Z686,(R Z1478 u125 125),(R (R Z2300 u61 61) u173 173),(R (R Z3313 u124 124) u127 127)⟩,⟨Z876,Z1617,(R u57 (R u51 Z2490 51) 57),Z3608⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4090,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),Z1852,Z2754⟩,⟨Z562,(R (R Z1319 u89 89) u122 122),Z2043,(R (R Z2881 u64 64) u184 184)⟩,⟨Z735,Z1497,Z2336,Z3373⟩,⟨(R u91 Z929 91),(R u1 Z1650 1),(R (R Z2566 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4113 u43 43) u107 107),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1158,Z1905,Z2776⟩,⟨(R Z602 u5 5),(R u60 Z1391 60),Z2122,Z2907⟩,⟨Z781,Z1520,(R u63 Z2396 63),Z3427⟩,⟨Z995,Z1707,(R (R (R u51 Z2620 51) u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨Z440,Z4140,Z440,Z440⟩,Z1198,(R Z1952 u110 110),Z2794⟩,⟨(R u6 Z635 6),(R Z1427 u124 124),Z2262,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u65 Z824 65),(R u91 Z1561 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩,⟨Z1041,(R Z1742 u66 66),(R u60 Z2662 60),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4059,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1091 70),Z1833,(R (R Z2724 u61 61) u181 181)⟩,⟨(R u91 Z506 91),Z1280,Z2016,(R u63 Z2821 63)⟩,⟨(R u7 Z701 7),Z1482,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3319⟩,⟨Z884,Z1628,(R u57 (R u51 Z2499 51) 57),Z3632⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4094,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1129 7),Z1880,Z2758⟩,⟨Z568,(R u123 (R u91 Z1358 91) 123),Z2051,Z2888⟩,⟨Z751,Z1505,Z2341,Z3380⟩,⟨Z952,(R u65 Z1670 65),Z2583,Z3749⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4118,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1172,(R u6 Z1918 6),Z2781⟩,⟨Z612,(R u60 Z1395 60),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2911⟩,⟨(R Z789 u72 72),Z1526,Z2412,Z3446⟩,⟨Z1001,(R Z1718 u2 2),(R u51 Z2650 51),Z4018⟩⟩,⟨⟨⟨Z448,Z4148,Z448,Z448⟩,Z1207,(R u7 Z1968 7),Z2801⟩,⟨(R u6 Z647 6),Z1433,(R (R Z2272 u107 107) u124 124),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z847,(R u91 Z1566 91),Z2468,Z3522⟩,⟨(R Z1051 u69 69),Z1746,(R u60 Z2667 60),(R (R Z4038 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4079,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),Z1839,Z2736⟩,⟨Z538,(R (R Z1292 u58 58) u154 154),Z2025,Z2836⟩,⟨(R u71 Z720 71),Z1487,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3325⟩,⟨(R Z894 u66 66),Z1636,(R u57 Z2506 57),Z3644⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4100,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),Z1886,Z2762⟩,⟨Z575,(R u123 (R u91 Z1368 91) 123),(R Z2061 u72 72),Z2895⟩,⟨(R Z760 u8 8),Z1511,Z2346,Z3386⟩,⟨(R Z975 u148 148),Z1693,(R Z2590 u113 113),Z3757⟩⟩,⟨⟨⟨Z424,(R (R Z4124 u43 43) u107 107),Z424,Z424⟩,Z1181,(R u6 Z1924 6),Z2785⟩,⟨Z619,(R u91 Z1404 91),Z2158,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z795 1),Z1533,(R (R Z2434 u107 107) u127 127),Z3473⟩,⟨Z1022,Z1724,(R u51 Z2654 51),(R (R Z4022 u43 43) u107 107)⟩⟩,⟨⟨⟨Z454,Z4160,Z454,Z454⟩,(R Z1214 u72 72),(R u71 Z1988 71),(R u51 Z2807 51)⟩,⟨(R u6 Z653 6),(R (R Z1452 u61 61) u157 157),Z2278,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z858,Z1587,Z2478,Z3550⟩,⟨Z1057,Z1773,Z2692,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4051,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1071 6),Z1800,Z2700⟩,⟨Z466,(R u57 Z1234 57),(R u71 Z1999 71),(R u51 Z2813 51)⟩,⟨(R u70 Z673 70),Z1468,Z2289,Z3310⟩,⟨Z872,(R (R Z1610 u64 64) u160 160),(R Z2485 u110 110),Z3586⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4085,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1116 7),Z1849,(R (R Z2751 u113 113) u125 125)⟩,⟨Z554,Z1312,Z2038,Z2859⟩,⟨(R u71 Z729 71),Z1493,Z2333,Z3353⟩,⟨(R (R Z919 u3 3) u27 27),(R u1 Z1644 1),(R (R Z2562 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4108,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R Z1900 u69 69),Z2768⟩,⟨Z590,(R u60 Z1388 60),(R u57 Z2083 57),Z2902⟩,⟨Z775,Z1517,(R u63 Z2385 63),Z3415⟩,⟨Z981,Z1701,(R (R (R u51 Z2616 51) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨Z433,Z4132,Z433,Z433⟩,Z1190,(R u70 Z1944 70),Z2791⟩,⟨(R Z630 u69 69),Z1413,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z806 1),(R u63 Z1549 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3498⟩,⟨Z1035,Z1733,Z2659,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4055,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1077 6),(R (R Z1825 u44 44) u164 164),Z2707⟩,⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z1274,(R u71 Z2004 71),(R u51 Z2818 51)⟩,⟨(R u7 Z694 7),(R (R Z1479 u89 89) u125 125),(R (R Z2301 u61 61) u173 173),(R (R Z3315 u124 124) u127 127)⟩,⟨Z878,Z1621,(R u57 Z2493 57),Z3610⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4091,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1124 7),(R Z1874 u5 5),Z2755⟩,⟨Z564,(R (R Z1320 u89 89) u122 122),Z2045,(R (R Z2883 u64 64) u184 184)⟩,⟨Z739,Z1499,Z2337,Z3375⟩,⟨(R u91 Z935 91),(R u1 Z1653 1),(R (R Z2567 u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4114,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1163,(R u6 Z1912 6),Z2777⟩,⟨Z607,Z1392,Z2124,Z2908⟩,⟨Z784,Z1522,(R u63 Z2398 63),Z3441⟩,⟨Z998,Z1710,Z2647,Z3868⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4142,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1200,Z1958,Z2796⟩,⟨(R u6 Z638 6),Z1428,Z2264,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u65 Z830 65),Z1562,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3517⟩,⟨Z1043,(R Z1743 u66 66),(R u60 Z2664 60),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4061,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1093 70),Z1834,(R (R Z2725 u61 61) u181 181)⟩,⟨(R u91 Z512 91),Z1281,Z2019,(R u63 (R u51 Z2823 51) 63)⟩,⟨(R u7 Z706 7),Z1484,(R (R Z2324 u105 105) u110 110),Z3320⟩,⟨Z886,Z1629,(R u57 (R u51 Z2502 51) 57),Z3633⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4095,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1130 7),Z1881,Z2759⟩,⟨Z569,(R u91 Z1365 91),Z2054,Z2890⟩,⟨Z752,Z1508,Z2342,Z3382⟩,⟨Z958,(R u65 Z1673 65),Z2586,Z3750⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4119,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1174,(R u6 Z1920 6),Z2782⟩,⟨Z613,(R Z1396 u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R Z790 u72 72),Z1528,(R (R Z2429 u107 107) u127 127),Z3469⟩,⟨Z1002,Z1720,(R u51 Z2651 51),Z4019⟩⟩,⟨⟨⟨Z450,Z4149,Z450,Z450⟩,(R Z1210 u72 72),(R u7 Z1973 7),Z2802⟩,⟨(R u6 Z648 6),Z1439,(R (R Z2273 u107 107) u124 124),(R (R Z3210 u110 110) u122 122)⟩,⟨Z849,(R u91 Z1571 91),Z2469,Z3524⟩,⟨(R Z1053 u69 69),(R u51 Z1749 51),Z2685,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4080 u43 43) u107 107),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),Z1841,Z2742⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1293 u58 58) u154 154),Z2028,(R (R Z2853 u115 115) u127 127)⟩,⟨(R u71 Z721 71),Z1488,(R (R Z2328 u105 105) u125 125),Z3327⟩,⟨Z898,Z1637,Z2541,Z3645⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4102,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1146 71),Z1889,Z2764⟩,⟨Z577,(R u91 (R Z1369 u89 89) 91),(R u57 Z2070 57),Z2896⟩,⟨(R Z761 u8 8),Z1512,Z2348,Z3388⟩,⟨(R Z976 u148 148),Z1695,(R (R Z2591 u113 113) u122 122),Z3810⟩⟩,⟨⟨⟨Z425,(R (R Z4125 u43 43) u107 107),Z425,Z425⟩,(R Z1184 u8 8),(R u6 Z1925 6),Z2786⟩,⟨Z622,(R u91 Z1406 91),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3158⟩,⟨(R u1 Z798 1),Z1534,Z2435,Z3488⟩,⟨(R Z1025 u5 5),Z1725,(R u60 (R u51 Z2655 51) 60),Z4023⟩⟩,⟨⟨⟨Z457,Z4163,Z457,Z457⟩,(R Z1215 u72 72),(R u71 Z1991 71),(R u63 Z2808 63)⟩,⟨(R u70 Z661 70),(R (R Z1453 u61 61) u157 157),Z2280,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z860,Z1590,Z2480,Z3553⟩,⟨(R u6 Z1063 6),(R (R (R Z1796 u67 67) u107 107) u115 115),(R (R Z2694 u115 115) u124 124),Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434507 ok2434507)
