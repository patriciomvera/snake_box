import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153061708313116862) (lf 286739) (lf 286739)) (node (lf 58826892337187) (lf 17046683655) (lf 58826892337187) (lf 58826892337187)) (lf 14295834821) (lf 53332690051153)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 139649252048936) (lf 132504104607919) (lf 132504104607919)) (lf 15772262603) (lf 1071984270166999238)) (node (node (lf 6241394717) (lf 3408201) (lf 6241394717) (lf 6241394717)) (node (lf 101716973658265) (lf 126458199326806) (lf 101716973658265) (lf 101716973658265)) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 55528357404707) (lf 3482023) (lf 55528357404707) (lf 55528357404707)) (lf 4362592303) (lf 122610379350171) (lf 141303419363565))) (node (node (node (lf 92369178460297) (lf 1157564758318907584) (lf 92369178460297) (lf 92369178460297)) (node (lf 7315234853) (lf 1785873) (lf 7315234853) (lf 7315234853)) (lf 12027736546106405347334) (lf 141302345490593)) (node (node (lf 118208171548823) (lf 3326247) (lf 118208171548823) (lf 118208171548823)) (node (lf 1387141674337476644) (lf 109963645616186) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14832738507) (lf 132506789388489)) (node (node (lf 2214846487) (lf 3539285) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559987) (lf 128657893703776) (lf 105016045559987) (lf 105016045559987)) (lf 121510330671253) (lf 1957999)) (node (node (lf 1368103) (lf 3416479) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 12839366271999003951132) (lf 9445818464107210014928))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 17046683665) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 1876195)) (node (node (lf 119307280507029) (lf 3424565) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825524759) (lf 123158187999296) (lf 3825524759) (lf 3825524759)) (lf 7449731143) (lf 7449976939)) (node (node (lf 14966841503) (lf 3408225) (lf 14966841503) (lf 14966841503)) (node (lf 35738222026797) (lf 131957099724906) (lf 35738222026797) (lf 35738222026797)) (lf 999917878962077846) (lf 110621361578709332567638062)) (node (node (lf 1384489) (lf 11274616837) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 53332690001999) (lf 141303956054201))) (node (node (node (lf 1812127763) (lf 3260687) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 10201563160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 1062977070778040484)) (node (node (lf 7969822186296669536392) (lf 3350935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825541145) (lf 136352864600136) (lf 3825541145) (lf 3825541145)) (lf 53331750412361) (lf 1071985919098699946)) (node (node (lf 123705863938201) (lf 3506535) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 136904298930389) (lf 140203773452495)) (node (node (lf 128104447402121) (lf 1187847) (lf 128104447402121) (lf 128104447402121)) (lf 1630405) (lf 123710025162911) (lf 8389500989)))) (node (node (node (node (lf 303109) (lf 141304358969569) (lf 303109) (lf 303109)) (node (lf 129204361732267) (lf 12080021521) (lf 129204361732267) (lf 129204361732267)) (lf 15369674949) (lf 1585320401457348688)) (node (node (lf 116560313385109) (lf 3359011) (lf 116560313385109) (lf 116560313385109)) (node (lf 132504104607913) (lf 116560312827956) (lf 132504104607913) (lf 132504104607913)) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 10805813403) (lf 3539273) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184553) (lf 14362312790) (lf 136902151184553) (lf 136902151184553)) (lf 8855378520966094717072) (lf 132507057873125)) (node (node (lf 55528894308389) (lf 3375481) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956063) (lf 122060556427418) (lf 132507192074417))) (node (node (node (lf 368669) (lf 3195139) (lf 368669) (lf 368669)) (node (lf 12684992683) (lf 15301640209) (lf 12684992683) (lf 12684992683)) (lf 15503794375) (lf 141302345474257)) (node (node (lf 14362591383) (lf 3457321) (lf 14362591383) (lf 14362591383)) (node (lf 11363464596172608667668) (lf 123157785346106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 128108474212521)) (node (node (lf 4228112407) (lf 3473751) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 139653010145376) (lf 105015911276715) (lf 105015911276715)) (lf 118761551593620) (lf 69826572574823)) (node (node (lf 3154452519) (lf 3539325) (lf 3154452519) (lf 3154452519)) (lf 1144019871287689374) (lf 123709890977997) (lf 9445818464106941382832))) (node (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 102264782405656) (lf 7449600047) (lf 7449600047)) (lf 1477220814650114056) (lf 1876069)) (node (node (lf 119309428007063) (lf 3359031) (lf 119309428007063) (lf 119309428007063)) (node (lf 170428463513622) (lf 131954281152576) (lf 170428463513622) (lf 170428463513622)) (lf 14027448519) (lf 131407546245323)) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (lf 122060220711062) (lf 132507192090831)) (node (node (lf 26940786647049) (lf 13422362629) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744825) (lf 69825498701855) (lf 140754200232120))) (node (node (node (lf 46730922074131) (lf 3522835) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 105564391079976) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906121) (lf 1892455)) (node (node (lf 32437539397651) (lf 3473729) (lf 32437539397651) (lf 32437539397651)) (node (lf 35737953542169) (lf 14631469140) (lf 35737953542169) (lf 35737953542169)) (lf 62127843418185) (lf 62129722712141)) (node (node (lf 8264866511433774596240) (lf 3178861) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 136903762026649) (lf 9372026984762097385646)) (node (node (lf 128104447385737) (lf 12885426183) (lf 128104447385737) (lf 128104447385737)) (lf 1859783) (lf 140202699612375) (lf 2089087)))) (node (node (node (node (lf 319495) (lf 141304358772929) (lf 319495) (lf 319495)) (node (lf 128654538801323) (lf 12885426193) (lf 128654538801323) (lf 128654538801323)) (lf 125908377247941) (lf 1585320401323032608)) (node (node (lf 47830433718291) (lf 3178789) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855301943827497287824) (lf 125356405981236) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5436448837) (lf 128108608659625)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (node (lf 1116998273120764072) (lf 15436824678) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 51132995510293) (lf 130307900350637)) (node (node (lf 99517413531813) (lf 3473785) (lf 99517413531813) (lf 99517413531813)) (lf 8523341871) (lf 1810525) (lf 141303419347177))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 15906250925) (lf 15704342545) (lf 15906250925) (lf 15906250925)) (lf 14430101703) (lf 9445746397716005191888)) (node (node (lf 18143619751945) (lf 3309867) (lf 18143619751945) (lf 18143619751945)) (node (lf 99517816152213) (lf 131953878499386) (lf 99517816152213) (lf 99517816152213)) (lf 8707854109071898132676) (lf 136904835670185)) (node (node (lf 10805829783) (lf 3277149) (lf 10805829783) (lf 10805829783)) (node (lf 7010609527555859234970) (lf 136354743648356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 52232641372183) (lf 69826572574767)) (node (node (lf 6912532515) (lf 3441023) (lf 6912532515) (lf 6912532515)) (lf 35738356260913) (lf 123709890928845) (lf 2039929))) (node (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 117657945423896) (lf 12819243183) (lf 12819243183)) (lf 119311039013063) (lf 195719848296484)) (node (node (lf 101715094446217) (lf 3506487) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 116561655005256) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 131407411962059)) (node (node (lf 53330676293661) (lf 3424613) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311917) (lf 139654620758136) (lf 68723839311917) (lf 68723839311917)) (lf 119311441764505) (lf 132507192058031)) (node (node (lf 10920724719606218145800) (lf 15033171973) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197728417) (lf 12913288357932668928030) (lf 1040509))) (node (node (node (lf 29139004497941) (lf 3277077) (lf 29139004497941) (lf 29139004497941)) (node (lf 91880723694654925561987088) (lf 14631108648) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262138234951729288) (lf 1612349146650951718)) (node (node (lf 120409073885339) (lf 3178821) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119897) (lf 128657088397396) (lf 66524279119897) (lf 66524279119897)) (lf 101553901283135817486237712) (lf 59930565189677)) (node (node (lf 2617548835) (lf 3211631) (lf 2617548835) (lf 2617548835)) (lf 864795044787617948) (lf 136903761928345) (lf 62129856946225)) (node (node (lf 128105521160329) (lf 1785863) (lf 128105521160329) (lf 128105521160329)) (lf 46734412161093) (lf 140202699579599) (lf 1720444884026638398)))) (node (node (node (node (lf 79790579942186610048679940) (lf 141303419248833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288703013) (lf 14227767313) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 141302345490649)) (node (node (lf 2080563219) (lf 3326245) (lf 2080563219) (lf 2080563219)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (lf 7315497029) (lf 136904835915977)) (node (node (lf 14832345237) (lf 3391829) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 1785980) (lf 1531963) (lf 1531963)) (lf 1531274456545656852) (lf 1080994218402152620)) (node (node (lf 98967590600869) (lf 3219847) (lf 98967590600869) (lf 98967590600869)) (lf 106115691405471) (lf 68725987057741) (lf 132507057660081))) (node (node (node (lf 112161730035856) (lf 3350935) (lf 112161730035856) (lf 112161730035856)) (node (lf 8707709976289488486564) (lf 16643981329) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035945575865450695) (lf 9445746397715736690848)) (node (node (lf 10330428900450345582600) (lf 3309873) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 846777897163571348) (lf 109964048269376) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 9150634525732254580904)) (node (node (lf 12819095707) (lf 3277151) (lf 12819095707) (lf 12819095707)) (node (lf 846779546229620890) (lf 131956831289446) (lf 846779546229620890) (lf 846779546229620890)) (lf 1540282755446259734) (lf 69826438291535)) (node (node (lf 11678318759) (lf 57349) (lf 11678318759) (lf 11678318759)) (lf 11806208975238779568160) (lf 1008927827197264028) (lf 25233924152))) (node (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 126454038577176) (lf 16040452267) (lf 16040452267)) (lf 119310502125705) (lf 130307766132933)) (node (node (lf 119309428072601) (lf 3277117) (lf 119309428072601) (lf 119309428072601)) (node (lf 8120639541) (lf 125357748158536) (lf 8120639541) (lf 8120639541)) (lf 16040845519) (lf 1071986469458690250)) (node (node (lf 106113677910169) (lf 3359079) (lf 106113677910169) (lf 106113677910169)) (lf 95507501207548606221221916) (lf 136903762043081) (lf 131407411994831)) (node (node (lf 92919941079177) (lf 16107044869) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545760) (lf 140202833862875) (lf 1040443))) (node (node (node (lf 83417800140907063963435012) (lf 3473689) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 128654135607336) (lf 106114751783085) (lf 106114751783085)) (lf 181424653697099) (lf 131407277777095)) (node (node (lf 119859250970779) (lf 3162439) (lf 119859250970779) (lf 119859250970779)) (node (lf 66524279021593) (lf 139652204838996) (lf 66524279021593) (lf 66524279021593)) (lf 123709085573321) (lf 62129722662957)) (node (node (lf 24741763391523) (lf 3375473) (lf 24741763391523) (lf 24741763391523)) (lf 4362592315) (lf 9150562459341049888920) (lf 1657386792662171696)) (node (node (lf 8560118005452542083208) (lf 15704342535) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11953868503918762827780) (lf 9371954918371161194654) (lf 140203773386943))))) (node (node (node (node (node (lf 1161947396767268868) (lf 1153061708313116862) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 10994520702001000833058) (lf 10200743953) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15369576645) (lf 53332690051105)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766697) (lf 102266661453876) (lf 106114751766697) (lf 106114751766697)) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 4093878293) (lf 3424585) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280873) (lf 128657222615126) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 55528894275619) (lf 3506545) (lf 55528894275619) (lf 55528894275619)) (lf 4362592287) (lf 121510733373595) (lf 132507192107217))) (node (node (node (lf 109961364504713) (lf 1157561459784024256) (lf 109961364504713) (lf 109961364504713)) (node (lf 7315365933) (lf 1786001) (lf 7315365933) (lf 7315365933)) (lf 12027736550504854511622) (lf 123709890961617)) (node (node (lf 10604445847) (lf 3375401) (lf 10604445847) (lf 10604445847)) (node (lf 1387141674337476628) (lf 116560715481146) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 15906480331) (lf 132506789388457)) (node (node (lf 4228128799) (lf 3359063) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559963) (lf 131956428636256) (lf 105016045559963) (lf 105016045559963)) (lf 120960776315076) (lf 62129856929895)) (node (node (lf 25841275035683) (lf 3441021) (lf 25841275035683) (lf 25841275035683)) (lf 140200551866527) (lf 12839492374438441746460) (lf 9445818464107210014896))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 17046839422) (lf 3154468903) (lf 3154468903)) (lf 44535120437257) (lf 15772475619)) (node (node (lf 88520954929289) (lf 3473717) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228177943) (lf 125357211287616) (lf 4228177943) (lf 4228177943)) (lf 7449862223) (lf 7315742763)) (node (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311931) (lf 136355146301546) (lf 68723839311931) (lf 68723839311931)) (lf 122060287959190) (lf 110621361574202983892762670)) (node (node (lf 26940786663461) (lf 12080021509) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 69825498701911) (lf 136904835801273))) (node (node (node (lf 1234000593027235859) (lf 3293455) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1450033) (lf 139648178307096) (lf 1450033) (lf 1450033)) (lf 119310502109321) (lf 1044961022799544484)) (node (node (lf 7969822190145161576584) (lf 3375425) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639529) (lf 13422788680) (lf 8120639529) (lf 8120639529)) (lf 62127843434569) (lf 1941613)) (node (node (lf 123708011454621) (lf 3539303) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 123709622493337) (lf 140203773452463)) (node (node (lf 97318121808009) (lf 10200743943) (lf 97318121808009) (lf 97318121808009)) (lf 1663173) (lf 140202833862863) (lf 8389369917)))) (node (node (node (node (lf 565253) (lf 141304358969537) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 12080783412) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 1585320401457348640)) (node (node (lf 116560313417877) (lf 3391779) (lf 116560313417877) (lf 116560313417877)) (node (lf 7084346957107568115856) (lf 117659824472116) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15772377291) (lf 132506789404901)) (node (node (lf 10537361557) (lf 3195211) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184537) (lf 139652339056726) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609906966672) (lf 132507057873101)) (node (node (lf 55528894341157) (lf 3408249) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 999920078253801626) (lf 141303419363537))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218155) (lf 15302008932) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 123709890896033)) (node (node (lf 1253401) (lf 3506473) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 125356808634426) (lf 101716973740197) (lf 101716973740197)) (lf 14832738501) (lf 136905372803273)) (node (node (lf 6375596055) (lf 3490135) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (lf 120960574849172) (lf 62129856897103)) (node (node (lf 56628003282983) (lf 3359103) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287591070) (lf 123709890977949) (lf 9445818463007429755056))) (node (node (node (lf 113261375897744) (lf 3227913) (lf 113261375897744) (lf 113261375897744)) (node (lf 91277957943850287122169894) (lf 105563317338136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1477224663142154248) (lf 59930162274341)) (node (node (lf 88520954912905) (lf 3408183) (lf 88520954912905) (lf 88520954912905)) (node (lf 170428060712982) (lf 136352327729216) (lf 170428060712982) (lf 170428060712982)) (lf 14966989007) (lf 131407546245291)) (node (node (lf 53330676293663) (lf 3539297) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 16107143280) (lf 35738221977645) (lf 35738221977645)) (lf 123709622509781) (lf 132507192090799)) (node (node (lf 89462576903014139050622984) (lf 14227767301) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744817) (lf 69825364418639) (lf 136904768684216))) (node (node (node (lf 29139004465171) (lf 3178773) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672361) (lf 109962437656616) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 1270031589472165906) (lf 3506497) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 66524816023605) (lf 123159530176596) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192781) (lf 62129722712109)) (node (node (lf 8265006124671624773776) (lf 3309933) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 136904298930377) (lf 9372022478413690945710)) (node (node (lf 101716705222793) (lf 13422362631) (lf 101716705222793) (lf 101716705222793)) (lf 1859787) (lf 122610245099679) (lf 8523735135)))) (node (node (node (node (lf 581639) (lf 141303956250849) (lf 581639) (lf 581639)) (node (lf 128655344107691) (lf 12886089792) (lf 128655344107691) (lf 128655344107691)) (lf 1026937276964864197) (lf 123710025212121)) (node (node (lf 2080579607) (lf 3195173) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 126455917625396) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6241787981) (lf 136905372803303)) (node (node (lf 12684894365) (lf 3211601) (lf 12684894365) (lf 12684894365)) (node (lf 1116998273120764056) (lf 15705260138) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 186923151433796) (lf 132507057823949)) (node (node (lf 125905692598437) (lf 3506553) (lf 125905692598437) (lf 125905692598437)) (lf 8523341855) (lf 53332555767885) (lf 132507057856721))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (node (lf 12684992677) (lf 15704662122) (lf 12684992677) (lf 12684992677)) (lf 15503843527) (lf 8302034753247350751392)) (node (node (lf 10330428900450345598996) (lf 3440943) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916265447573) (lf 136351925076026) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 9150666052579048063176)) (node (node (lf 12819112095) (lf 3342685) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221098) (lf 15301836900) (lf 855787295844221098) (lf 855787295844221098)) (lf 188022797295686) (lf 69826438324327)) (node (node (lf 6912598055) (lf 3473791) (lf 6912598055) (lf 6912598055)) (lf 35738356162593) (lf 123709890928797) (lf 3080313))) (node (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 14630977560) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 1603340847750348836)) (node (node (lf 119307280490633) (lf 3522871) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543157) (lf 117661166649416) (lf 4362543157) (lf 4362543157)) (lf 16040714443) (lf 131407411962027)) (node (node (lf 53330676293657) (lf 3457381) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 17046683772) (lf 68723839311901) (lf 68723839311901)) (lf 123709622509769) (lf 140203907735759)) (node (node (lf 10920724719606218129416) (lf 15301640197) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197630113) (lf 12913288357382309134366) (lf 1024107))) (node (node (node (lf 46731190542357) (lf 3375385) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494582086001678942224) (lf 123156577386536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443769480) (lf 196819494158374)) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953443865) (lf 131955623329876) (lf 35737953443865) (lf 35737953443865)) (lf 101553901350691461298487312) (lf 68726792478797)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 851282596235411612) (lf 9150593986187843240136) (lf 62129856716849)) (node (node (lf 6789194545579406164104) (lf 15033171975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 140202699579551) (lf 141304358887647)))) (node (node (node (node (lf 79791760533807327459983364) (lf 1157564758855909600) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094042157) (lf 14228267092) (lf 4094042157) (lf 4094042157)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 47830836371475) (lf 3162407) (lf 47830836371475) (lf 47830836371475)) (node (lf 33538930286629) (lf 12080611380) (lf 33538930286629) (lf 33538930286629)) (lf 7315628109) (lf 136904835915945)) (node (node (lf 14832607389) (lf 3424597) (lf 14832607389) (lf 14832607389)) (node (lf 4228358203) (lf 17047437438) (lf 4228358203) (lf 4228358203)) (lf 121510599237829) (lf 1080994218401956012)) (node (node (lf 125355869667493) (lf 3309947) (lf 125355869667493) (lf 125355869667493)) (lf 140200686117051) (lf 68725987057693) (lf 141303419314385))) (node (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 9445746396616225063072)) (node (node (lf 88520954929301) (lf 3326257) (lf 88520954929301) (lf 88520954929301)) (node (lf 828761849185206420) (lf 116561118134336) (lf 828761849185206420) (lf 828761849185206420)) (lf 5302214727) (lf 9150666052579047833768)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610110881991) (lf 69826438291503)) (node (node (lf 15436415143) (lf 139269) (lf 15436415143) (lf 15436415143)) (lf 11806208975238779502624) (lf 995415378645057692) (lf 25233924152))) (node (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 128653061865496) (lf 12819226791) (lf 12819226791)) (lf 128106595147913) (lf 130307766132901)) (node (node (lf 6789122479188201341064) (lf 3211583) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 126457259802696) (lf 4362543145) (lf 4362543145)) (lf 8781650092566125297862) (lf 1071986469458690218)) (node (node (lf 123705863954585) (lf 3408231) (lf 123705863954585) (lf 123705863954585)) (lf 95509714830349899919622172) (lf 119311441666201) (lf 131407411994799)) (node (node (lf 128104447402149) (lf 16643981317) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 123710025195679) (lf 876603))) (node (node (node (lf 83418980732527781374738436) (lf 3490073) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 131952670539816) (lf 132503030849709) (lf 132503030849709)) (lf 13893214411) (lf 131407277777063)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (node (lf 106115288703145) (lf 14631485526) (lf 106115288703145) (lf 106115288703145)) (lf 132505178595529) (lf 68727060930637)) (node (node (lf 29139809902627) (lf 3408241) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244527) (lf 9150593986187843141784) (lf 1657386792661942320)) (node (node (lf 8560118009301034123400) (lf 16107044871) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953940561512800755716) (lf 9371954918371161129118) (lf 140754603065566))))) (node (node (node (node (node (lf 73733) (lf 140203706269886) (lf 73733) (lf 73733)) (node (lf 10994736881380318609451) (lf 10201735192) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14295867589) (lf 53332689952801)) (node (node (lf 98966516727957) (lf 3244321) (lf 98966516727957) (lf 98966516727957)) (node (lf 132503030833321) (lf 105565196386356) (lf 132503030833321) (lf 132503030833321)) (lf 14698537163) (lf 1044962122311188646)) (node (node (lf 6241361941) (lf 3457353) (lf 6241361941) (lf 6241361941)) (node (lf 136901614280857) (lf 131955757547606) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353737) (lf 110016824881924623630434348)) (node (node (lf 29140078370853) (lf 3539313) (lf 29140078370853) (lf 29140078370853)) (lf 8523358271) (lf 122610245001371) (lf 141303419363561))) (node (node (node (lf 109962438246537) (lf 3162371) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879686315) (lf 15033171985) (lf 11879686315) (lf 11879686315)) (lf 13893181639) (lf 141302345474265)) (node (node (lf 14362542231) (lf 3408169) (lf 14362542231) (lf 14362542231)) (node (lf 1387139475112755220) (lf 117660227125306) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14027432133) (lf 136904835899593)) (node (node (lf 6375612447) (lf 3408215) (lf 6375612447) (lf 6375612447)) (node (lf 103916399648939) (lf 136354475212896) (lf 103916399648939) (lf 103916399648939)) (lf 990910679573102740) (lf 69826572574827)) (node (node (lf 2751782947) (lf 3473789) (lf 2751782947) (lf 2751782947)) (lf 864796144299262110) (lf 12839492372788570325020) (lf 8892402629997261095088))) (node (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 92369177608216) (lf 4228243495) (lf 4228243495)) (lf 1477224663142154308) (lf 1892579)) (node (node (lf 119307817394327) (lf 3506485) (lf 119307817394327) (lf 119307817394327)) (node (lf 1396149973103722518) (lf 126456722931776) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 100949364644900102929465414) (lf 7449960491)) (node (node (lf 1318945) (lf 3473761) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 15704490090) (lf 33539064504365) (lf 33539064504365)) (lf 118761685827734) (lf 132507192090855)) (node (node (lf 22542605918217) (lf 12482723845) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389105) (lf 53332690001951) (lf 140754200363224))) (node (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 98967321215016) (lf 35737416622121) (lf 35737416622121)) (lf 128106595131529) (lf 1062975421309026468)) (node (node (lf 7969822190145161560200) (lf 3408193) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8120639513) (lf 139651399532616) (lf 8120639513) (lf 8120639513)) (lf 62128917192783) (lf 62129722712165)) (node (node (lf 123708011454617) (lf 3391851) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 136903762026697) (lf 8855513644349823500462)) (node (node (lf 128104984289445) (lf 12080021511) (lf 128104984289445) (lf 128104984289445)) (lf 1859781) (lf 140202833862815) (lf 68726792364093)))) (node (node (node (node (lf 73735) (lf 141304358904033) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 12482723857) (lf 129205167055019) (lf 129205167055019)) (lf 125907840344261) (lf 12986944728738600452128)) (node (node (lf 1237015) (lf 3457315) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 14631206964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 136904835916005)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (node (lf 136901614182553) (lf 15034171488) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906933904) (lf 132507057873069)) (node (node (lf 88253503491431971867082756) (lf 3424633) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 120960977551514) (lf 141303419363505))) (node (node (node (lf 1286289) (lf 3227907) (lf 1286289) (lf 1286289)) (node (lf 11879686309) (lf 15435874321) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 141302345474209)) (node (node (lf 18143619768341) (lf 3522857) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 126456320278586) (lf 101716973740181) (lf 101716973740181)) (lf 15906480325) (lf 136905372803241)) (node (node (lf 6375858207) (lf 3539287) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 128658162139236) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 6912548903) (lf 3383707) (lf 6912548903) (lf 6912548903)) (lf 1144019321196232862) (lf 121510733455565) (lf 1859763))) (node (node (node (lf 1187857) (lf 3326217) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 109961363914776) (lf 11879702699) (lf 11879702699)) (lf 1477224663142137864) (lf 195720318328900)) (node (node (lf 101715631349909) (lf 3424567) (lf 101715631349909) (lf 101715631349909)) (node (lf 1396149973103722518) (lf 12885917760) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 16040730831) (lf 130307900334251)) (node (node (lf 35736342732825) (lf 3375461) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 139654083887216) (lf 35738221977629) (lf 35738221977629)) (lf 119311441764553) (lf 140203907735783)) (node (node (lf 10920724719606218145828) (lf 14362001413) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115557105825) (lf 69825364418591) (lf 1153058409375531192))) (node (node (node (lf 46731190509587) (lf 3195157) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 116559507521576) (lf 62126769446957) (lf 62126769446957)) (lf 7969930299079227113608) (lf 196819964190790)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638497305) (lf 125358553464916) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192777) (lf 68726792478821)) (node (node (lf 8265006124671624741008) (lf 3342701) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 864795044787683500) (lf 123709622395033) (lf 1974385)) (node (node (lf 128105521225897) (lf 14227767303) (lf 128105521225897) (lf 128105521225897)) (lf 124258371551428) (lf 140202699612367) (lf 8523604031)))) (node (node (node (node (lf 1122313) (lf 141303956250817) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 13422362641) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 141302345490653)) (node (node (lf 47830836387863) (lf 3227941) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550840499) (lf 128654940913716) (lf 12550840499) (lf 12550840499)) (lf 7315529805) (lf 132506789404873)) (node (node (lf 14832378013) (lf 3342673) (lf 14832378013) (lf 14832378013)) (node (lf 1116994424494424216) (lf 16107913328) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 186923151433748) (lf 132507057823917)) (node (node (lf 125906229469349) (lf 3539321) (lf 125906229469349) (lf 125906229469349)) (lf 96114251527134608856825886) (lf 68725987057749) (lf 132507057856689))) (node (node (node (lf 1679517) (lf 3293443) (lf 1679517) (lf 1679517)) (node (lf 15906218149) (lf 16107044881) (lf 15906218149) (lf 15906218149)) (lf 15503909063) (lf 9445746397716005191840)) (node (node (lf 10330428896601853558792) (lf 3178801) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103915996881045) (lf 12483264570) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 14966595743) (lf 3162463) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844221082) (lf 139653278580836) (lf 855787295844221082) (lf 855787295844221082)) (lf 188022797295638) (lf 61030076833871)) (node (node (lf 88859811084653856798556166) (lf 3506559) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738222010417) (lf 1008927827197329612) (lf 25233924152))) (node (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 123155503644696) (lf 11745452199) (lf 11745452199)) (lf 114912455614601) (lf 1603340847750348836)) (node (node (lf 119309428007061) (lf 3391803) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639465) (lf 14631370824) (lf 3825639465) (lf 3825639465)) (lf 14966972615) (lf 131407411765419)) (node (node (lf 87045020344130017658339344) (lf 3506533) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810925) (lf 136904298930391) (lf 140203907735727)) (node (node (lf 97318121824421) (lf 15435874309) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 123710025195735) (lf 1024059))) (node (node (node (lf 46732801155093) (lf 3408153) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491191824) (lf 125355600674856) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443753096) (lf 1612349146650951718)) (node (node (lf 102265185861787) (lf 3227973) (lf 102265185861787) (lf 102265185861787)) (node (lf 66524816023593) (lf 136353669906516) (lf 66524816023593) (lf 66524816023593)) (lf 114912858317001) (lf 68727060930661)) (node (node (lf 1306066984232058915) (lf 3309935) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 864795044384964764) (lf 8265118743802991411352) (lf 62129722499121)) (node (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042054213) (lf 9371954918371161194702) (lf 141304358887615)))) (node (node (node (node (lf 79791760605864921497911300) (lf 1157564758855909568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315267629) (lf 14362001425) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 5838659603) (lf 3211559) (lf 5838659603) (lf 5838659603)) (node (lf 31339638464533) (lf 139650057355316) (lf 31339638464533) (lf 31339638464533)) (lf 14027432139) (lf 128108608430249)) (node (node (lf 8117414157133615939732) (lf 3473749) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341803) (lf 125359358771296) (lf 4228341803) (lf 4228341803)) (lf 121510599237781) (lf 1067481769849749676)) (node (node (lf 125356406538405) (lf 3375485) (lf 125356406538405) (lf 125356406538405)) (lf 140200686117039) (lf 68725718556749) (lf 141303419314353))) (node (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 1015825) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 15504023779)) (node (node (lf 84122774184073) (lf 3375413) (lf 84122774184073) (lf 84122774184073)) (node (lf 846776247694688404) (lf 117660629778496) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989323) (lf 9150666052578913616040)) (node (node (lf 12819095703) (lf 3342687) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 15436054630) (lf 1548349) (lf 1548349)) (lf 122609976533143) (lf 110621361578709332567834670)) (node (node (lf 126455515512999) (lf 1187845) (lf 126455515512999) (lf 126455515512999)) (lf 11806208975238511067168) (lf 1008927826794610844) (lf 141303956185305))) (node (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 131951596797976) (lf 16040452263) (lf 16040452263)) (lf 119311039013061) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 3277119) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543129) (lf 128656283091016) (lf 4362543129) (lf 4362543129)) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 123708011454623) (lf 3424615) (lf 123708011454623) (lf 123708011454623)) (lf 95509714816837451367415836) (lf 136903762043033) (lf 140203773485263)) (node (node (lf 97318121824393) (lf 1015813) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933327044768) (lf 123710025162959) (lf 1702429936700964922))) (node (node (node (lf 99516339658901) (lf 3522841) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783081) (lf 136350717116456) (lf 106114751783081) (lf 106114751783081)) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 2214830101) (lf 3342663) (lf 2214830101) (lf 2214830101)) (node (lf 106115288703129) (lf 123159664394326) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353743) (lf 68727060930605)) (node (node (lf 55528088969251) (lf 3441009) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 9150593986187708924056) (lf 1657386792527724592)) (node (node (lf 8560118009301034107016) (lf 16643981319) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940565911115702276) (lf 9371954918370892693662) (lf 140754603065534))))) (node (node (node (node (node (lf 172037) (lf 141304358969585) (lf 172037) (lf 172037)) (node (lf 102816082665643) (lf 11275477032) (lf 102816082665643) (lf 102816082665643)) (lf 15369609413) (lf 53332555735073)) (node (node (lf 116558702772373) (lf 3277089) (lf 116558702772373) (lf 116558702772373)) (node (lf 132504104607917) (lf 109963242962996) (lf 132504104607917) (lf 132504104607917)) (lf 15772278987) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 3490121) (lf 6241624093) (lf 6241624093)) (node (lf 106115288604825) (lf 136353804124246) (lf 106115288604825) (lf 106115288604825)) (lf 8265082710607389065360) (lf 110016824868412175078228012)) (node (node (lf 55528357437477) (lf 3252619) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956079) (lf 122060556427466) (lf 132507192074449))) (node (node (node (lf 368645) (lf 3187075) (lf 368645) (lf 368645)) (node (lf 11611234469) (lf 15033573472) (lf 11611234469) (lf 11611234469)) (lf 14430052551) (lf 123709890961569)) (node (node (lf 117658348617879) (lf 3424553) (lf 117658348617879) (lf 117658348617879)) (node (lf 1387141674136010772) (lf 14631256122) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14832771277) (lf 136904835899561)) (node (node (lf 2080595991) (lf 3424599) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648923) (lf 15033401440) (lf 103916399648923) (lf 103916399648923)) (lf 120960776315028) (lf 62129856929871)) (node (node (lf 56627600613411) (lf 3506557) (lf 56627600613411) (lf 56627600613411)) (lf 1144019871287689390) (lf 123709890978005) (lf 9445818464107209818288))) (node (node (node (lf 1695903) (lf 3178761) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 98966247473176) (lf 7449468967) (lf 7449468967)) (lf 12101424440460528091144) (lf 1925347)) (node (node (lf 119307280507017) (lf 3522869) (lf 119307280507017) (lf 119307280507017)) (node (lf 170428463513638) (lf 128655746220096) (lf 170428463513638) (lf 170428463513638)) (lf 14027448523) (lf 13355938164705535279146)) (node (node (lf 35736342749209) (lf 3490145) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504349) (lf 139653681234026) (lf 33539064504349) (lf 33539064504349)) (lf 999917878962077846) (lf 140203907735787)) (node (node (lf 26940786663433) (lf 12885426181) (lf 26940786663433) (lf 26940786663433)) (lf 106115691389089) (lf 69825498701903) (lf 140754200363192))) (node (node (node (lf 29138736029715) (lf 3358995) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 102265856147496) (lf 62125695688745) (lf 62125695688745)) (lf 128107668971721) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 3440961) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 117661971955796) (lf 35737953542185) (lf 35737953542185)) (lf 53331750395977) (lf 68727060930667)) (node (node (lf 7084274890716363292816) (lf 3441003) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665309) (lf 119311307448473) (lf 9372026984762365821102)) (node (node (lf 128105521160357) (lf 12482723847) (lf 128105521160357) (lf 128105521160357)) (lf 1663175) (lf 122610245099727) (lf 1711436585126035516)))) (node (node (node (node (lf 188423) (lf 141304358904001) (lf 188423) (lf 188423)) (node (lf 102266259734699) (lf 12483436602) (lf 102266259734699) (lf 102266259734699)) (lf 125908377215173) (lf 1585320401457250336)) (node (node (lf 1677910035) (lf 3522851) (lf 1677910035) (lf 1677910035)) (node (lf 8855301943827497320592) (lf 123157382692916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5167996997) (lf 128108608659657)) (node (node (lf 14832345243) (lf 3440975) (lf 14832345243) (lf 14832345243)) (node (lf 864792845361676440) (lf 15302606948) (lf 864792845361676440) (lf 864792845361676440)) (lf 1744981) (lf 130307900350669)) (node (node (lf 88255274378863047984037892) (lf 3449251) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 122060489179290) (lf 132507191877809))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 12685025453) (lf 15436226662) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 123709622460577)) (node (node (lf 18143619768329) (lf 3195179) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996995733) (lf 128655343566906) (lf 103915996995733) (lf 103915996995733)) (lf 15906611405) (lf 132506789159081)) (node (node (lf 10805829787) (lf 3195229) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 131956697071716) (lf 102816351084699) (lf 102816351084699)) (lf 1761367) (lf 69826572574799)) (node (node (lf 56628003266595) (lf 3408255) (lf 56628003266595) (lf 56628003266595)) (lf 1581121) (lf 121510733455517) (lf 1851570))) (node (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 116558433779736) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 195720318328868)) (node (node (lf 119307817394325) (lf 3473719) (lf 119307817394325) (lf 119307817394325)) (node (lf 170428463366166) (lf 139650862661696) (lf 170428463366166) (lf 170428463366166)) (lf 13893198023) (lf 130307900137643)) (node (node (lf 53328528777241) (lf 3391845) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 16644014200) (lf 68723839311925) (lf 68723839311925)) (lf 136903762043093) (lf 132507192058063)) (node (node (lf 10920724715757726105608) (lf 1785861) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197728433) (lf 12913153249393488019486) (lf 1153058409375531192))) (node (node (node (lf 46732801122323) (lf 3227925) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446953) (lf 117659019165736) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 196819964190758)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279119913) (lf 126458065109076) (lf 66524279119913) (lf 66524279119913)) (lf 101553310987325458780586000) (lf 59930565189709)) (node (node (lf 8265006124671490523280) (lf 3162479) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 864795044787683484) (lf 136904298930329) (lf 62129856946257)) (node (node (lf 128104984289417) (lf 14362001415) (lf 128104984289417) (lf 128104984289417)) (lf 1613893) (lf 140202699612319) (lf 69826438225983)))) (node (node (node (node (lf 40134926082057) (lf 141303956119745) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703019) (lf 13422960712) (lf 3288703019) (lf 3288703019)) (lf 47834058006599) (lf 123710025179345)) (node (node (lf 5838675991) (lf 3309861) (lf 5838675991) (lf 5838675991)) (node (lf 12483723443) (lf 131953475846196) (lf 12483723443) (lf 12483723443)) (lf 6241755205) (lf 132506789404841)) (node (node (lf 12684861589) (lf 3375445) (lf 12684861589) (lf 12684861589)) (node (lf 1116998273120665752) (lf 16644784248) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 186922681532436) (lf 1080994218402152652)) (node (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 53332555767837) (lf 141303419347153))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 15906349229) (lf 16107315312) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 9445746397716005126304)) (node (node (lf 10330428900450345598984) (lf 3211569) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 846777897163571364) (lf 139650460008506) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 8855486620552901755048)) (node (node (lf 10671579287) (lf 3211615) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 128658296356966) (lf 855787295844155546) (lf 855787295844155546)) (lf 188022327394326) (lf 61030076833839)) (node (node (lf 127005338443943) (lf 3539327) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568176) (lf 1008927827197329564) (lf 25233924152))) (node (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 125354526933016) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 128108474425541)) (node (node (lf 101715631349897) (lf 3178813) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 123158724870216) (lf 3825639449) (lf 3825639449)) (lf 16040714439) (lf 129207851638955)) (node (node (lf 87046200935750735069642768) (lf 3539301) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 123709622509721) (lf 140203773485287)) (node (node (lf 101716168335525) (lf 15704342533) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 123710025195727) (lf 1040491))) (node (node (node (lf 46732801187861) (lf 3424537) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 126455112319016) (lf 97318524526761) (lf 97318524526761)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 119857371906203) (lf 3342661) (lf 119857371906203) (lf 119857371906203)) (node (lf 66524816023577) (lf 14228095060) (lf 66524816023577) (lf 66524816023577)) (lf 132505178595533) (lf 62129722662989)) (node (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 9150593986187843240088) (lf 1657386792662171728)) (node (node (lf 8560081976655523119240) (lf 15435874311) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 8265145767599913156766) (lf 141304358756543)))) (node (node (node (node (lf 110512261243017) (lf 1157564758855778496) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 14362484822) (lf 4094009381) (lf 4094009381)) (lf 12027664488512367419398) (lf 123710025113761)) (node (node (lf 5838725143) (lf 3227943) (lf 5838725143) (lf 5838725143)) (node (lf 33538661720085) (lf 105565599039546) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 1302559) (lf 3490133) (lf 1302559) (lf 1302559)) (node (lf 11584834534455803985946) (lf 126458870415456) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311307415701) (lf 1080994217999302828)) (node (node (lf 125356406571173) (lf 3391869) (lf 125356406571173) (lf 125356406571173)) (lf 140200686117023) (lf 68725718556701) (lf 132506789224625))) (node (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1187964) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 15772459235)) (node (node (lf 101715094462613) (lf 3391797) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163456660) (lf 14631305280) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 1925227)) (node (node (lf 14966579351) (lf 3375457) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026805) (lf 139653412798566) (lf 35738222026805) (lf 35738222026805)) (lf 122060287959238) (lf 110620845065368920025317422)) (node (node (lf 15436464295) (lf 10200743941) (lf 15436464295) (lf 15436464295)) (lf 11806208974138999439392) (lf 1826911) (lf 141303956185273))) (node (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 136349643374616) (lf 16040583343) (lf 16040583343)) (lf 128107132035269) (lf 1062977070778040516)) (node (node (lf 7969822190145161576596) (lf 3309887) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120705081) (lf 131954818023496) (lf 8120705081) (lf 8120705081)) (lf 53331750412365) (lf 1062978719843958954)) (node (node (lf 106113677893785) (lf 3457383) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 123709622493385) (lf 140203773485231)) (node (node (lf 128105521160359) (lf 17046683653) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 140202833862871) (lf 8389501021))) (node (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849705) (lf 11275305000) (lf 132503030849705) (lf 132503030849705)) (lf 14698520779) (lf 131407143297191)) (node (node (lf 4093911069) (lf 3375433) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184565) (lf 125358687682646) (lf 136902151184565) (lf 136902151184565)) (lf 123709085556937) (lf 68726792429645)) (node (node (lf 29140078338083) (lf 3457393) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956091) (lf 122610379350219) (lf 132507192107241)) (node (node (lf 1400875) (lf 1015815) (lf 1400875) (lf 1400875)) (lf 13758963909) (lf 1843297) (lf 140754602934462))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e40a98c29138d300e68a8007000a345c05c8153138e307460188c29a2f21e4601c83f1805345662a89c71a2a30bc4e84d158016001c0028153017221d443b883b107a24644a185171396153c5fa85450b7e182c2c883e10a45344e67e89d29a2316544ee4cdf99be1462687c91913422502660ccdd120530a66538919123e20ec42088c5185232b648088a5001600240028cc1039e11344e084ed19593436303844c98071f142a28415001600144548905089227246018c969a1713b42264d098b7e183a683cced19f934163898038915b210c45648a7931e229a681c00b0012001c16882e105ae0b744e089c3138e315466a87c70a9e156435389cb1392274c680cc5917f533fe2e387f099fb002c004865099f7103c32f4cf98e261eaa5b4cb69118133de5b4891a99eb1ca43364cf3883619ca678cca7139533be394866e99db33344524ceb8be233a63b087fa99cf18f4672c42f0d01338e669887499c3096c0254cdf9236184466ec83d1285336e34987c499b310543364cd799a6239246bc8d706b5325e00480050d62325a66ac2ff0f91334e4d088be985300240038c289983002c0028cc1089a334627689d8999f17542a14c1d8012001c60e87c8980715646014ccd9342253a665c9931993252443d4cc78bbe1ffa662c6ab0f8932fe46489ad11c5300e3e28c03197d330e41e898c99831a4c3568cbd997a275265fc9d50d6232f60d689c0997720f44c687b499731ac46244cb782820eaa65ac5f1009532ce14a83349963002400281ad03a62754137869313b132be37a864e995b1ab44ec4cab89161632654c28907b9329e00580070a2d32963a984fd0f4d328e4c88ca1979a19ba64fc5171395327641f88a89937179c64cc4890b1d325e0e789c0992b1a6c649c3090f8d32462ca8518991f1d343fe4c8d9316322e4d0899e99131554643c8170f8932162a787ca9907153c3e44c759192211463a4c8185fe1f1a63fc5590f8931f65c588bc98f70e6c5bb4c798a96177c2a14c7780120014613cc27039d31d645181ce9817302c4e44c7385120f7a401c9bd100631c62f885f30095200e4de8549086e19fc025839f100531be60482a098db122c2c74c6b88922722634c5a70b11231e42188c698cf0c2414481fa98cb15546034c638a2e318648c883b18bf262c3db4c5d8f72262c4d088bf0549316e420891e98b3145c62bc9531302247262ac80b1859314e1528c51923e313e4a488c4989b2404625c9a11231312618187ca988f2eec4614c458a96310e2a185d5139d31064d689aa987f30dc4e94c3d8f7630ee3368c3997fa262261bc00b001219445eb87b8986b2634619c98f12f930c62f48548985f2024616c9df18571f444ee489f930e227a614cc1d0f8d309e60d88a8984b00f4259804a9847002400382a4984310bc6054c1f881e11d260ec2ff054a270a47dc68d0f8920be4dd800b000a26e401e885f105e23ec3dd842313261124483c841120d306e41f89910f7530662b287c4982f107429984c30cd93056493898f1361304e17f88150f8d304642f8c0f930e23ea606c41b0891302e2a6854498131ee45eacbd5117d301600580051809301e40987c4980b112425a844c980710bc2ac854498030d241504bff85aa06b41528673117a2ff64d6895897f70fd43284bf9901215bc3e44bf78df61bf40154bf58a9e150a5f9c6630cc212b438a803897db135c5f64bf18ec6135c0254bef8e8a1b825f6c25f00952fae40387fa97d3128c1158038973f2e7c5f3cb2117cb1f4c5934be38e462c7a5f0c4a30b192f7e193858897bb081c19b4bdb87460e840254bd987de144a5ebc94f17ab26844c54bd3813e2f4604e8bca979f233c5e6c98112bd2f2e0d881b316db2db40014bc9904e027c42d803c978f019428a4bc582ee19925e1c3a30be620125d2c06505492e7e5d28b9e97832ec44024bbf87320cd25dec9910c9a2eee41f89529773025c1644bb787ea144a5d9c1ad058d2eae5d58922973f2e8c5d98b9f041a082c5138b0d01e603c45d88b9d0c8e00e42c38bb5895e1b625d9cbb30b1e2c32366c6cd0f5d2ece5cf820d161a289c5d18bb18bde17b40254baf907622fc1514bad8c861eba5d5c845122d2e9e332865f0d4e06625c8c00303162e425cfcba317562e7c5d387ad0676289c1d183a100962c342f6858e97572e7c5d387ad0676289c5d08b2907460e84025848916192e9e5138ba116522eac5ce8ba697572e845948b9f174a2c342f7858e97531b6c3708237094600e25cfc647161a289c079848b0dc22c9c3e88b9e974f1b845d2c48b16192e8e5948ba18fa22c9a5cfcb29173b1d7c3ae804a973721745ccc02b105720ac4284b978e4619ba412c82500052e56323848b0dbd2e4e0018b91805620944cb884e971f1ee41638b8d93122e2e4d688c897072e0c42d4b898a662e1e4918b85908a26243d94b83932e24425c0c4150a652dfe422841b16fb25643364b7b89122de62f6858696ef0a541af833496eb10bc29f4b7387ea2b5a5b8c42516df12141f64b6d807a20a44cc885c96d7217401e4b69907a268a5b3c3e507c61b625b2c47308e212942854b63881214a25b0c0810a512d7e16f87b696bb020415d4b5b832a198a5accb5716b20b8c16f819514d12d6616882b716af0b6416f8a8496ab042c07a803f0071) (ReplayFast.packedGroup 6 0x262c4c889d5107620fc4a789051a16276434b84471a6718f40ca84090cc534460e58803137e0c0404689bd1a92272c04080df0a4e14a40a28115095600e43dc8191131a0aec15f883d052a0cf447389c506f20ee2621c803137e310c2ab89d10aa2272c0e5800b000e1ecc4c5883b1232344428c4c43811a310c0e58d5313860b646998d538396002c0038d531a8a272a6a9cd53100626fc04689bd0102037c29385290a8604542558135007205ac0c88369057d354e0e58803137e0b441808d2e9aa30bac3db4d4f97ae1eca6a3c25d03f530fe6a389c303960b6461f4d4d84a61e826a3c1cb100626fc6a685671a8d31163718c449a9b072c40189bf0602007c04680e10102351a6a5c28303f9352665389191076262c5af4c2b839630ac6a3c9cb0016001c6a2c517123234d641d8d2193161eca615cc2b039634d461581cb1a4234fa6a1c9b11a7b330c3d94d2183961ecc0e58c2b05be271c40189bf1a7a159c4e4856313a2264441f89051a1627644078d209a77002c0028d3a9a8326044824d3d839630ac69e8d3f85b2270a69ccd39181934f616881cb100626fc04689bd0102037c2948527022a12ac01c8191057e0f4416f89c69a77112469cc905107e34de4c887b29a6b0b8c4e04d33987e270a698c74f0d0130ae0e58c2b1a5f31dc4e14cb18dc6197a61fcc77039530ae0e58803137e002c0038c2b0f6e262c4c8883b107e24644828517139615442b389cd139230346974c2b8396200c4df808d137a002c00387b7131626344c8883b107a20fc48c8943120a145c4e580811962273461589df1a62038406f81450a5230fc4e48025181a27542938591095618b408a89d10072342c308819113b2137415f874d050a08dc34b87a4987f072c2078c3e9a63072c40189bf0602270468b8d2f93aa27743ea87d3138a275c692c295175932c6005800703961edc4c5883b1232145c65889ca9a27002400282fd0602271c4e081d3039e09bc0d689d90d162752668c4150d1132c640189bf01020234656c54507c214a2606c00b000a3032617c7b7194e2fe6625898a9357182c4e842c18016002416084478ca2274a160c40f0a51072e40189bf13b6072c16882c10f8e34bc3e442c193b6072c62a89c705820b4c4e142c193b631544e381cb05a2111c3de89ab058227324d5c9db039631544e382d1088e1ef44d589c9185e27440058007000a2fe44e58cd10a2d26ae65c82db1381072e4ed8803137e072c0048007135634bc64b89c3054a22fc41d87c9114a0c2c18689c71962270264bc3050f9126ae0058009000e254c4e182a5118a21043e2891f1355254e18287c68397276c62a89c70016002400381cb192e270c15288bf12a6230a64bc9db18aa271c0e58d130f7e1ef461789d1100626fc04689bd0016001c64b8517139602040708cad0049344e0058009123224744a9c83b107e22944a98d130ca227644e986a71a4a27025fcc9db100626fc04689bd17f2348669089de8397072c22349ab8ad2327a223c9db18aa271c40189bf0016001c3e585690ae215bc2ae89cb139227444e68517122e211449189ab088e277c1c287d70b86275c29987f1082a106c39089d5197b190c34044478016001c40189bf13b615a44e58517123220ec480855d139a15bc4e885711392001440389dd13b232f42768531088d072e4ed8c55138e200c4df8009000e0c1418689c313820a9445f883b114a23940e58c2c9a5f002c00285690ae215bc4e589c913a233446534d2d908a248c29942c185820b6c4e086a70d3632e44e989d51392106c67e8d070ce5334648c891d107620fc480895319a21132695c74717d532c60048005196132a64d088a483970024002880713b209bc0e582c319520eda668cd1319a1305660a8532924f263c4934d29975614ca693c9ad124532f62b4857113962724653859509da246c66e8608995b1a9c65c89d3139233f46668cac992f32e434c8cbd192d32c665881ce9a4b00240028d1a9a4708cc15d4d1b84de074a683cbfd1299325e3528d07192d344e34f8d1297f30c145fc855d01022fd406f85270be604540b54d079a0e274a401c0971005311632989d291bb21844b988dc9817106c3364c038c7e1eba401cc0313b60b9460189db0f6e023460189db000e00144c9884110f602e409087b7139a346c4e380ab001600240038005131626444c9883b107e210445f8919120a21ec15285170172270c4e58c4513a234844ef8d2313aa200c605880f13b1348e68b8c371382274c17d81951a3227143ea89dc9a431f643eb89c513ae347e14a8d1d8c8e1eba68dc7b70016001c002898b132620ec420891910f6145c05c89cb02a631144e84ca9869e277263bc009000e3172635c521057920be17d8ca8900727344828145137a275460589d918422724417802313820bec144869707ba07ec1ce8802905f24146028c77035220ba605cd0b18d6302a639c2fb18e524d64cb89349a17002c0028d0a98d7002c0028415085e31aa648c00b000e324268cc29506be0ada68bc1ad18ed219631e8682907324f4419c03d107221922e7c861106624e42e74c03812e300a68ac7730c1d340e276860e985325644d688fe983b1eb436d4c03811a27346818c0313a215546214c039a2a002c00380051806153c2ac89cb1392145c48c883b10ea)) (q (ReplayFast.packedGroup 6 0x1b8c3264dff8cda2ff448b4c11982200f26fecdf319bb33743d94dfb80ba015c21786990ab211ca6fcc5590f9537de03a82a49beb1ac46ce8a069be713b430448cd931e23326f8c9b112bb263c4ae4def83120a846238bfa9bdb01d464f4deb8c861b62309c613006200b42de85d50b75184e021803f1bd6184c2fe4deb806200b42de85d90b7537a607e860a9bcf06c43374de58836378e27685331246211449f86089083365442089829bc300bc0cc4ddf925625244684919923220ec4a0860a9bbb106c1fa8bab8a662eac2894c7787d20f9423746138c2631da6e4cdb5140931de50d8a1f18ee28ec6e485bf0b2237745028db785ca1edc6db89889bbb016402b80e301ba0b440328c9f993e1eda6edc2f702a61edc3058cdd99ba263263bc031005a31dc30a85bc98ef31dc3e44dd5948637463e88a3e98ef372450f8a1b0b7e164402c805705a2374430a8dd51416376c50280dd061a019450387c51436287c6ee8a2b03120a9463b88c49bbb1a943468a17145e106c694cd290a29376e6ea8dcd14153756168830506060bfc5028a071426025c29a89231252211441f88a3122e257c3e28dd5142e005c6ec8bb714553766346869f145e28dc0d68dd784de07426eac05d00ae1a6451781ad0a2619cc1f78dd3882a11b26e8c031005a16f26e7c09702a614d44918845127e182a6e6c0751b8a14526e5c1530c15372601f80a89b8f349c4c44dc59b6e245a6e1c845124614d26ddcdbb0545370613787789b7f176431b4dbd8e4219b26ddcd27117936e620a846e9b6f21144918db5812e14d26d9c5bf1b631c843fd4daf9a9e2fea6d6c3030f8d36ae0a4860e9b53302c5174da79a9e193a6d2c7bb17ae193a6afcd5f146523b617b87b89087210c4764da3835a281a6d0c83d12a2193a6cfc7211b3b06b43374d9b83861de26ccca271b2f13b43bb4d9589da1df26c9c1c3076d36461f9864c838b071405a4d8f812e02d26c6c0971b170de41644d898b220fbc2954d87835a19ca5c6c7b9171a0b22377c6ef07ee19326c2c02d010e0afa6c1c8c9135a21ca6c0c9e1137a01340348073172530ce61988769aff15642a78a1707ea286a6bec6e50c9935ee29b843f016935e60a68071016520a64cc88289aef1c843b98d09100935d60a88b9b973600f26b9c2e5059535c620a85369adf025c29b4d6d80ba016c018802f0e9a1c743d24d6b843e08641df4d69812e0b2a6b3c41b09da35963bb897916fb26b45be4d638706027c1644d619ab628ca6afc7d7148535760a583830779356e3e98a3e9ab30c0c0fe4d5780e20a8a6aac0750a2d2e165c289589aa7054c3074d4986ee0b1a338c67112be025c41f88cf059534fe175833f054134ee3728d129a7317a4511484f909e00aa69ac2d10f7134ce2df86369a6306245fd4d2f87360f6a68bc0750a29344e1fa864c9a23353c3264d0b85e21eda67ccc590c99209e2ec8a22904b209c4124cf1883614ca65dc7b300ea327e4c98c7798b61452631ccbb1345311603a82a2985f34d44cf436f87ea193462b851286db0dbc019836c985b140c67c4c2b8952129432f4c1b886e34c2602c43517931a044e8c6850ea206e24e4c7510f512706017803100ba1c743d549bb8c7a198a4dcc2ed002e02e24d5cb0b0a9e2be2482c4d3098e1ea2223c75309f61ea20e5c30702ca038a013c1cb088e27041718026915315b431c42c1885a1a02013c1cb1a5e072c60d8803137e072c4d589cd088e270463189c9185e272c04689bd004a0b044e382fd010203842b189d1004e26ec0048005137222a448281cf03a63014685823d04ea2f2445a49ab839626ac4e487b3100626fc046800b000e001464f49ab8396111c4e082e31356072a606cca9117d0b0640189bf137a111c1608025011a072c4e089c919e2273417a8c2f139631dc4e180811856036c0a28009000a1ee44c8883f1152074c13789d9001624142248415181a27540e781a1131a20f447382c3185a0ee4344833d0f5a0ae2615c1cb1856111c4e082c1139233c44e68c771386002417a80050f72264441f88a903a609bc4ec800b120a112420a844d09ba30344ea8263039e06844c5883b129e200c4df8c2d0d0e1e9c6898c4499e3072c22389c10582272417a8803137e02340058007000a1eec64fc98b132220ec41f8919120a112420a8c9f0aa21512160c4471382072c16089c318ef0bd463b4c638396200c4df8c37185e274c4e5840f1887159c5b049ab811a002c00389ab13aa308463189ca987f1a5434142c18396111c4e082f5100626fc6a489cb0ace02043dc898b1076253c1604c2d8e9a30b24d5c1cb088e345c4e04447888e072c69f8c3f1392310c4e68c2b19e2271c0e58803137e002c00480051a721ecc69d89d5131626344c88531107620f441f8919129e250c4828ca7089a272c26e8d11135533c622382df0395111e0e58d2f187e27240e58c43139a30ac40189bf001600240028447138e30bc4e587b91316264441d883f129e2414606844d13aa13746788d118ac6274468589d905121a5c3d58d33188933c60e5800b000a1eec4c5898d132220ec41e883f1232250c48284490a6233c44d5c803137e0c04046808101be149c0a281650b2226aa223c803137e310c4e68c3f1392072c6a48d111396158c4e88d491396002c00487b71a72) (ReplayFast.packedGroup 6 0x30ec2a68a1709da28fc2a88a050b221ecc4c6898f128618440a98a131baa38dc7448e348daf1b5c19d4e898c261b343ff4e87807e00b407a4e7d943630ec0168031147e16f42a98557142e39f45024e85886a3a0e05185489cfb288c309803f005a16443d987d3131628cc4d0894f1cf628ac31f8cbb14161ebc14a80f518d939ee37a8d129877184c61d8a2f086a14fa70fc3f50a3130ee73e808d147e184c29f87d11486387c3da8989187626b439088c91cf6201270fc61300ba016401680311c3e0b7c2de8a13102218e261dc41518753a064c0895f0cd939fe18383d49cfb184c2a14e7b86ee0b2273cc377077939de27681530c2139d60c482a49ce714cc3368e71979a24a2737c05d00ae39b620084749cd70a5c3d74e699cba23a2733c05d00b61b8c37687a50e8a28ca732c2951805307e3528c1e9cc7371c3dd4e61832a282a60fc05d00ae307a72fc77b1cbb26044bf4e5b8836396627684449caf1ecc5fccbf90a25395634f87aa989f18f40ca86910cc5247e48f8c4f0545394e3ab8d609ca3025c16e8db5070a377c1644e4f9716245a726c2c917a60b1a42fc85f007936a6390874d1b51392e04b8e49883614da720cc3b0f6538fe345865e928f25244a34d39944628fc3668613108a1ebc1958d38908b28fc41dc6471c551b4e2368a168d9b184c018802d10761b34403880b1012201450985b90b7a1b4c6b0483d87de1932369ca3f0c261644018802f0da60ccc3d682951c2e282c16986e30e3e0d3c20487e7134620f446082a3054201940bb85290f7a198a369c6d30d96385c3d746cd8c2621143668a3e9c7720f403288c10545318e372864e908b184c4028c6314760a545058845102228fc509834f144638ac14a8a0b05b2184c2c88e170dc61ed4646cc8d0fcd211651d8613108a201270bc48b172a0cbc2c74845852a282c16c87ad0e42184c018802f005a16f42dc8d610eae122c517858f0f6a0cbc4c48b95108a1c7c4ac84091bb333641f6483b8c2600c4017802d147e20ec14a832706ea20442dc8d398b1e122c715483b8c2600bc016883b06ea203c69c483b907620343098d389b931bd4326483b8c2620ec4038d39900a318e3d7804300821914323876490770d7c51f88230c261b3671688048c2738fc3098e1714761b3451b8dd51a72287c2df8591008600fc6ec86150fee1fcc51385f70afe1604509883b18c624fc42289231b9232a602c8057060a15a470e4c6380b2015c304860b09da054c50b8a050aca0c1470e483b942628fc02e805900ae00bc0168a0b06ea0d3c1698ca918c626744cf89a3108a20ec41e892312822304304860b054613b40a98065142e28142b2847301ba105404685389bb334e450f8e3f1426385c51d86130b7e16446ec8e410f8937662c885bf0c2634e450f8a3f1c2e28ec6ea8e3f14261b3451b8041005e32a45058dd9067a0d0c5078295144616043d78e3b067139160bb864e9bb332a45058e45140e0b6c1378e49133e20ec472897b076e0ddc3fe87211bb21de2724c7e71bb31bd46ec8a2a99530d3c1698e45140e09bc65482a1117a22fc422883b1246229447281cd076e391e16185349c8b1a9c34d86b1145628bc50b86f508361f9c696899c995306246548a2b142e1a345178e43835a106c299883f925220fc4af867299531a643528a2f145606b437a81890fce0734654899e9bb339043e287c9192e1a9435382d1140a285c5038db5002e24b44568dd89c8315a42b08a051b9e289a71fcdd5147e38dc69c8a1f1baa385c51d880b0d9a28dc02d8059005e00b41ee83db05a20bfc184830b067a0dcc5058a07140a1ff404b87211c7e26744cf89a3108a20ec41e88c912f6230416582a1035a05dc0c481c3145e28ac3bc868d0c7a1b8c3304e3f867a1b3451b8a3f0b221f9c3e986e30dea28cc5118a2b0c7e15fc3d783250dbd38a62df8db49c2f38a42c887b31312211449186cd146e16fc5138dfd142e34e450f86130b7e017402c80570a6a14cc6da808d082a28142b38e1701b938c616c8a0a8d9b28fc6ea8d390b22010c020803f005e1b3430a87f70fe6201c40785f71476284c2bf858105be1edc4c5883b133e38c43ea8a0f052a0cec3d78e3b8c8e0842718ca3f142600bc0168a0b06ea0d3c631c7e70fa61f543718a33141e1b643d683348d9b164469c8a1f1baa318c5098a3f00ba016c71d8a3b1c7e1e9c3d9898b1076267c718833d069e0d0c3e98a0b141e28cc51182950b021b3419c4e3f9c5a28fa71dca3f1c5a38ea71ecd27127d38ee02e805b0f521a4c35686ab145e281c50b81ad05b6106c3fe867306ee38e64af883f119e0b1a631ca3f18c638de1cd8e358faa283a631ca3f00b601641ee83db05a20cf4718899d18c6211451d88c906120c2c3fe8a07140a1d3404b8a2f1c6706b41654e3180ba016c3f387d30dc638be51987470f4d318e1688c629c5b1d1c715c7d3146538a63098e278b4e288a712c9ad12f1388e3b486d89a7334e46ea4e218fa2290a70fc05900ae0b4416c82e5141628142a88e1d8102039270dcc8b1281386634d8a069c2f14842364e158e4619b2709c3770ff936f620a8dbc9c17019470548419082251a708c7791c1f1c843fe4e0d8622020418b4e0b87de14a2704c1890c9d381e2ae8c969a87350c702c3850fe1380e34987a89c03))) (q (q (ReplayFast.packedGroup 6 0x293c3548df915ea3d1454482d90f6a26244d688c9132226044af898b134222fc1d78319143227b450d87e9101e20445798f531e82068416582c701263d8e3378f618e561cb446ec03d11ba0e527a9cf5307aa1eb478f8403084e0cdc32f83ed04561b3c7afc4a30e353cbe2ad801f01c2038c03283d3054a05dc0fe446995ce286c79784691e723d5e3fe87ff09b217cc2ef8bdb04fa0f5c1ee836302d13c8e35885590f9911a67978b6515ce3c8c2348f571e712e0e5c1803c9ebb193c7adc6f515ed3d5e57a8a4f05ca1ed44c8898112be25fc4c589a1129e2bb450d880f15e62bdc37a864f02ee3d5c0fa81a11e4a19ba7abc26304fa1de43908f55978632d4402446988d23ce2786ca1b1e1a012c2f58ae89e63136402544698d5e2bcc57a8a4f05ca1ed45768af70dea3d0c2348f309e4f3c9c57b4f53866a3c7c1ea4f43884e1512797caed16ca2b9c2ad801f1eaa2bdc7848af51e862b9c50d8f2f15f21ffc2f88f5317b60b6413e8a8906be0f5a7aac55b003e038c33483d307a23c1c57a8f550d5e07ec0fe81a1037e05dc12a8f5705b22a247acc29506653d5e3da8edd131610544d08471129e0fbc3284f558ab63c1c78c881b1a0a150a7a9c6f50f6a3cc67928f2a96cb2b9c7988b651e713d461448af29e9f21444498bf7031e01c41524f4d867a05dc1504f4985b21ed44c58989134226b445f88c9059606840fd81f907a605dc5d280e496cb1aa450d8b650ffa1ffc2f985df0be22f6c13e825d07ae0f740fd8363018605a25b2cf4515121aa40468669101620444078af515e62bdc16c87b5131626444c489a1130226b445f897f11920b2c0d08b651e7a3d247a083d50146098c13e804717861de43b286e30c7e3d2e201865e9e830cf41e78f409e931c845e180a296cb2bcc50d80a10ab6007c5b281fb100a098c3908b9d0ef23d1e3738af09e8b065468c4b658be214f45b24f4395e60a2435783d703fa0d7c1b0819e9e5f1bd47974f4185423cfe0bb81f49e7b04c40514f3b8fa22bda798caed1e623ce679a8af69e5f1ca47974f37884e14fa79ac7d115f13cc65738f311e6734143ff4f319e462bd4573843b075e203c5798af70dea3cc452782e50f6a262c4c889a11302253c4bf895f0c9e05dc77687210ef219bc131823d03423b9c0fa4f31901e2bcc57b86f5003e3c94797c7b31e57262c4c889a11302253c4bf895f0c9e1de433781771e553cb62f488049e57098c794c1a103e53c9e3e98d1d15e13c963908eec9e473c2c5734f2190e602da789c4151e253c7e097810902d13c760ae8f1b81e6050a78cc01f02ca15b40714f178c9a1ddc78ac3ef1e2713742364f118d4e1f1a787c7771c4b38944ac4f0d8bce2ba2785c6b11bf13c2635887cc9e0f1ac43e54f0586be0d8c0454f038ffa1ffc26c813f00953c064c0872112be19d277fc7210cdd3bf62e185349b87370c4c44efb991625ea77cc40d0cbd3bde19d8333021a2ea277ac2d105b22a24779c35f07a93bbe53681b715de1eec4c8898112be06847778cef15f13bbe53681b715de1eec4c8898112be06847778cf315cd3bc601e8ec1108d3bbe12e825b1ddb2014682c5e915d11c6638a8d048e2f1c5c01b87189dd7286c3f387d50fa616445748aa315e216240798b9c9dd31bd43bb87790c9e139410c8271007a3b0445a4ee795762bdc4078af30e422b4450c89ed1dce29b434e86a915de2bb437a864f0cda1ddc3bc84b5043209c420f88b511f3265c47c4ee78e4206b4577868f15da1bd43bc83a98386193a1d3c3a9008a0e9a772c41b0f66371c29c4ee38b82183c770c4b50a653b7e27687230dce1dda76ec7b5187330e43394edb955e0d0c5634ed98952141a76bc2db1dab0de41634ed38d5a36b2768c43d0c113b2e765864c9c7306b471c4ecf8eaa3b361d087fc9d970fd456a4ec98ab23312763c54f0a4d3b161698ebe97b7012c5ed85f30ffd3afe0c48ebf1c1133b667681ce9d872c4c3ed8aa69d83265c42d4ebf988e0a8275ec41b1cf93aee58b856515a939f63368d070c9920ee5178dd11486288c51f802f006239f438f87d3146620ec3ab8eb989161b6275bc8050ff60e6c4114e7d945e37445218a3f0c261d3473e496f932e25ba75ac18506960a82759c51318ae1942758ce710a6538e671c86749d5f0fd42228c4d0a253ab637c864e9d57170c7024ea98e523812753c8070f893a96137877c9c6f28fc3e88a431c6e3a92369c05d00ae105420d86d29d4b28fc51186130fa21f543e98a43141e28cc3ff883b0f5e0cac6364ea38e1238aa4a8c98f07de25443264c1f8aca307a750ccf70a25246e4c7891a9d3f0cbc3d74e9d8eae1fea744c98f12a121de4c7887698773a2461d8a3b143e00b4018854f0aaa16f2744ca3f1d323a2471a4e9b90161f22744ca230c26287c29f83e70b1e0cac7448e209d3328fc74bc83b0f5d3a5618787ca9d27205466a4e91931e240a61dcc3b143d3a3e2a68b74987730ec6ea48d391de234a61ec2df18793a2e31f865e9d070b7c1644c3b9d1630ec51b861300ba016401f880d0c721fec2ab87210e9a28bc3d989911302257c33684151d053a2e61d8a370c2600fc01680310b7a1ecc4c8898112be3a2c390874d145e19b420a853f0a923a362a880a29d17184c51f8e7d8ff638de69c8e349877288c73e85a7144e) (ReplayFast.packedGroup 6 0x3d1454486a908d2286c7888af505b21ee44c58989134226b445f89231e6209f41418f031e9a057c0ac80390096103427a846f082a135c3fe8af90b8614ca7a6c3d917820cf403282a29e630f5c7a681fc91e726644794f29803e3dd26bbca1b0e4235dc4004f0595da07bc2348f05149e3ca4131828904fa2bcc7ae8af505ca1ee44c8898112fe3cc45778f791e713cc650d8f771e762be43fe87ff0bca3cc27aec1ef1e313ca62348f05149e025c0f783d707ba0cf41af814515120b5c78c8af50f72262c4c48993134226b44a488bf119221ec15082cb1e5605dc7944f198d621f1a782caed03de11a47b18263051209f45798f6d15ea3c0c78c87b3132226044bf8f7715de1a747bc8af91eba0f647828bc09ef31ff439087570ef21b945784f7795ea1ecc4c8898112be28644e589ed1eee2be46778cf5083a2f4c5b24f77943635dc3ff4f0383de3db400f8469143602347818af916ca3dd62b6816501ca3c141ec4f6d8d621f362b887cc9ec7007c0f78469075e0c6450c89ed07ae0cf41af8a891ed62bd416c87b3131626444c489a1130226b445f895f11920a840bb81fd03e61a7435781a115de2bcc1658cef058e027c7b14f6b8d623d4a6b9c10b01152f0600f80da91bf05141ea41ef9e7211a40f78d7317822bb413e8283079e3dac7938af50a5e1ecc4c9894910f626244d68923119226444c0895f12fe262c4d088bf1e8a2a2416c828915e60f4c13183af063228644e589ed0fd2204457b8aeb1eda293c2bb809705960b241228f711e56053c0a4839511b6237c4cc893b10a2218c5fb803d0ef212e43be4f7183421fa47b586a9063228644f68f7115de3dce21486849ee33dbc3bd866d09ba10542394f6f9ec219ac09685389edb2a243548a1b003e036c03282a502ee07e40df84030852022c2378681006a13342854f6b8f5a18fc1088332978335cc1448af304fa098c7938af50f662f0479c4f69803e15c40714f5b85861fc25e0c991130225fc50d8af70dea1de43908bc09aef2ec45744d7388d235dc3548f4515123d6c19e83d11ae53d9e0fe81fb02ee06841508f6598fa0b2a7adcd771e8a2a2435484691432272c50d83d5028a3c9c57a82d90f66262c4c48993134226b44a488bf119221ec79581fd03f605dc0c981a105420a941658103012e0274527807b02be21bc01c8987091a214c015835515ed3d063438aee9aef11a45768d771eb60cf41af83d1151235ce57b8d7315ea3bd43d9898b131226844d688bf11920a847a08177034207f4165801f012e293a7adcaed1aee11a41ea81451e4e2bd43d98993129221ec79581fd02ee3d6c79c4f5d94360564025842d0fae2bc432187590d013d6e4c589a1129e203c7ae8af297832f045744d77887628644e58a1b0d621abc57a8af30f66262c4d0894f133e22fc6bb833d06be0d8c1e8836115122bdc77a80390dea0a8c150848d0c9a1f9c0c581051e5f00ac429898711ea0fe26bbc4690d622bd43d98993129221ec3578af30d3a2bbc21d83d5028a3cac6bb8f2f15f135de1ea814510222bdc6bb8aea9e57005400f8a4f012e0b9405b4d77931626844a786f50c9e05dc326898d131e250c4c8898112fe28644e58a1b03e63cac3908d77100a1df42df84eb0c160fe42cd88f515d2261c5d8885304aa00ac199818b052a2a227a4c7d315e107be0f78f4515121aa404684690a5e3d9413e8283079e02a40528137027e007c7a98af51e9215b432084031eb6201419b82110d96197a7b2c1ef1e8a2a24354808d08d214bc7938af505b21ed44c58989134226b445f88c9059606840fd8f41003e0f5409880a69e4f2bdc6b9c80b1e6907be6b9827d05060f3c234852f015204dc5bb8a89014a007c1448af315da07bc0468f5315ea3c9c7a4856d1eb72d9457c4f27815204fc09b8f27100a0cdc5778757042135ce6b98f389ea715c43e54d7395da07bc046880b101e2bd45798af70dea1ecc4c58989134226b44a788c90c9e05dc0fa81fd0342007c6b98a4e9dd31d5c40241ef88d214bc34e86b10d5e2bbc5798ee903de3cbc7938af89e5f2bd439487b31eb63caa793caf515ee02a437a87b3027e3cac786c72110093ba63588af50d3a2bbc3578af3011a11a429783af0632070450c89ed1e762be44088af715d61bd43d9898b132226244d08981135a253c4bf88c90c9e05dc68c8a8905b20b2c16481a1036607cc00f80a7023e3d847744b6595ea2bac2e18dc30f6511a6573846915de10bc34e8b650c7a3d146fc868515122bd40d081b705b2351e3da8989135a2324165808d1e192d965738b65143611a4577869d1a8d2d96573846915de10bc5b2827d1e4e3c3678685489e4f2d941e7827d15ce11a4577869d085e02347938af51e5e293c17287b5131226b446480a3026e0cd43d686851e7b06841654f2f9436156c00f80a108e6012c265853e96cb2d9479c4f278d3a37e25b2caed15ce11a4577869d085e286c4058af516ca293c17287b5131626844cf8f2f1e4e1eb434087f30a913cbe4078af315ee1bd479e8eed07aa1fcc19e8eea96cb1a74217855b003e07ec0db8f550fe614fa234cae714362d9423486a91e5e351e79c87fd0ffe3d5c2f8801f17b609f46a34f2f9e5e3ce413e8a1b1eaa1fcc21385489e5f1aa47a28a891bf22bd416c87b51316268445f8f2f1e72)) (q (ReplayFast.packedGroup 6 0x5643ff8ecf196925660f78ad1072a2bd42bb8d0515ee34243718e1115120b643da898b134222fc19e82a102ee0d8450d8363007217fc4c8898112be25fc4ac86f50dce2b9c5768af11c523bb631f86d9093e1992682c3d707b2098c14481451a0a2bca684c1ef15a20e5457a8e1115120b643da898d131e250c4c8898112fe15dc6848af30fa62bc4773c7470ff934262768d950eee098c39083dd100205146844e11872a2bd42bb81ef15a2286c1af8b7707ae0f640978263051209f40a28af30096341457585e30ffd341627687b3132226344c0898f12fe250c3bd860f183b1c842df88008aef15dc60e43fd87fa1132612c249048e0b1a2bbcf3b0aed23760388357054515de1ca8af503de2b446128307149e0bec5448d0b131226b449188c9131a263c4a182d1075e0c6450c89ed15f2204457584ed0aee2b9c04b82c9059609142bec57d0b8a170446e457d8c1e14e40a4841711b915de0f78ad110222bac2768c25060e0e542be8af715ea293c17d8a891a1626444c0895f12fe262c4d088bf05a20ebc0e08a19139615dc7928d050ef61ddc402821d0dce2bc43ab8aef1c22379c0d98ee68b9f173c01e4c2595ee309479a4857805624ec42b4eeb9a7a25f2612c39515ea07bc568881115ee2bac3d98991130225fc4af895915ce3094714c4ed0e421ddc3738af10eae328e6058aee984b0e5457a81ef15a21ecc4c6898f128613b40e08a1b100a16fc307814515d22ec413e8ef51dde09841068f4892b30e5457a81ef15a22bac3d9898d131e250c4c8898112be25fc4c589a1117e13b40e08a191396286c68288050e421ddc3bd86e70dea1bf437d826315e22bb43ab8b9d1e8a2bbc5448de705b2256419e82a10546063c44b893b10ae00ac2cd899f81fa18424acc3d502b204c42be8542929f1e8c25487a8872b0e547938c92920704d41ee43959e4e2bdc1ca8ae703de2b44353869b0d5a2bb45778af31e6a106c57b86f50ffa1ffc390866d12b226b44bc877709da2bac2ec8ae891b7025c16b82cb1bbe14e2432cc8b124921764c7890308950e561ca8f388fdf15743e443959e4e3cca0f8c08d059507be0f782d106122bd41838a4f03e23ce41ca87b9131226b449187ee905320a400147ef9c521ffa1cacf3315cd07c679c81ef05a20c2457a82fb15121ed44c489ad11920c1c52787ef012e0b2416581f115da248c1d78319101e20445798af715d621743da8989135a232404b82c9059609140d08aed0d5226444c0897f131626844cf81c1072a2bbc31e86830fe61d5c7a3894e872b1ed44c489ad1192025c16482cb048a248c4c8898112be25fc4c589a1117e267c0e08de71b6a1fa450c89cb0b7e17144028395129e236c4cc8c2490bb203c57987e903421aa41d78a1913da1c847b7886515dd1fbe0f7830915ea0c1c52782fb15120b440f88aed0d522b9c3f781c119462bbc42e8f389dcf30941388999116d38464c489ad119226444c0895f059619d46a3c08d19cf10542a3485d875e203c4088af315ee21745754ca38d5210bc31e8685034206dc6a3485d8f6a26444c0895f12fe262c4d088bf133e28644e589ed1436379c42d81b31dda1fcc4a786fd0dce2bc45ce811f184a266442e88b7007a09c4272877a984b1bf47a7494f9432272c708485b99461ed23f7c7211e4a2be442d8af30fde339c57747ef8e662bc431f87091e9507c60f782d106122bd417d8a890f6a26244d68923119226444c0897f131626844cf8307149e07040f8894f012e0b2c16482450fde3ce41d78a191396203c4088c2515e62bdc57587f30dea38463bc87771dd613ac1ab8355197b09c4415c02b105622da3f7c1a1012e1c846128af90fde14e420a866b1e8130967148804929f253c60ecaf3101e3ce25b2cc1d066523d64c388f4929f2b9c0f785771e71216e39087290e4a2bbc578842f197915de168830915ea0bec54487b5131226b44648991130225fc4c589a1133e0ebc0e08a191396204457b8aeb0dea3bb439087f31dd61de43bb835706aa13ac234c02b10a2266445b8271072708fc11e82c683e307bc168830915ea1ed44c489ad124623244c8898112be25fc4c589a1129e0c1c52783190d3a1abc0f88aef15e60e4c04b82cb059211a457c87ed1b8511a629783af143227b43f488111ede2bdc2bb866d0dea105478b43938d5e07bc184839310362b9c34e8aef03de0b441848af50f6a26444c0895f12fe262c4d0894f08760ebc50d84691eaa1c8433781b31dcd11a6573869d15de07bc168830915ea1ed44c8898112be25fc4c589a1129e10ec1d7823b1a0a20143908ee70cdd0e4e4088f3883df3cac1448af30506098c7828f4515123c0c52782d70d5207bc2348a1b1e222bd43dc8991130225fc1c981e31e5205141ec83630072103479d866715f21b8c70843938876070450c89ed13963c0c52784691e0a07bc7888af51e8a2a2416b87b91326252443d80971316268445f86a9131226b446482cb034207e40bb82a1067a0f640a280b7003a211c4cb885b0592091449189911302257c4bf8f2b05122bcc141827d04c60ebc50d8f3115f22d941c9815d18493cc6788852f0ffe3dc430d85769e573c147a28a891e06293c16b8469012e1aa40f783d707ba0cf40a28f671e523c4457a4f298f72332c7954f0383de3ca4575801f1e0a) (ReplayFast.packedGroup 6 0x3fbe331865f046a06627f6cc2b0a0d3fae13783b6868b0d140c282a09fd309bc4874fe784de1dea7f2cb4109da2b727f1cd0f0a253f8669689889fbf0fbc0bb89ba9fbb13845cd4fdb883639ca7ecc69f0cc13f5e13782e7076d3f5618587ce9fa70e3c1644fd18c7a1a343404fcf95ca09bc6ca4fcd88120fb27e5c63d0cbd3f26133877a9f8f0bbc3da4fc58d261f1a7dac5691f693f0e276844a9f831a643e24fbf80aa01443074fbd8ae21f227ddca2300953ee613788ee9f6f0fec00188f69f6b0c2c3e44fb382aa3ec641b88869f5f000c47e4fad8b263eae1fb8512994306b46504fa99f520bd41758a649f5329a41778a849f4f1ed47d2c2e305b229924cbc33f132d3e8e58d8b0d0b862bea7d0c2090db93e7e1f085449f3b132c26a84729f3713ac2728b9a9f3314d404b8a5a9f2f025c29c4f9585ca0b8c5224f9385f2005c0e94f91826a05a27c7c57d0db13e3602484d11f171b84495820e9f131a543404f878faa3e163e98aae9f07135426883ec9f03132c2864f7f8fa62c4a7bccf791efb2d1c3768b349ef704ec07a4f798c9a2cd27bbc6ed0c993d367a68b410dda2cba5aac63f135a2d527bac4ed002e112a7b8ca811b0e2cfa7b7c5f509b217ec022813f0ed219e42a24f6d89b21da42fcc0450bf917d62fc80470be93da63c287910db13d9e3ea8f638fa22ada7b0c5351ebb377c1654f57880211b27aac13f01513d46322868097c72f8c590402580ae00927a7c2db05ba29127a6c6e70dea2cb27a4ca3b00712d5631f8409091614ac36c892b0b1a1c3c5aa4f47812e294a7a2c5290232148a4d6c6130b5a26b27a0c7d5154d3cce04080de9e630f8c2028c058db224ac38f49ad8afe16bc495803893430aec15c82330335266e2b289998d321f2a4cbc2e7130f0624150498186f20b6c1db49738c7e10244a4c48b07d924ee2b2892f8d4a1f2a495c6d904561b82487c15305e60efa485c227033123be1bc82db035a0b1c470ccbf076d235616d81ad03a236d400d48bb830e193a459c6451809006e027801a8033013c00c401d809e007200dc00d003500660068018803b003400e402b91c200aa001c8e1000522be47088ba9133238444c48a191c22282426c8e1109900f649d803c906b24ec41a485592e6215241bc973106d20c64b98830905b261c4164895930e2252437c98710dd212e4c3884a9137266449748939332242a447c999115d22364cc889290db2664436488b932e226a433c9a110cd22264d088d490c326b44304859935a2162431c8ef10c5018e477806290fb23bc43e4869929224aa0bac98102e91f764cd87dc898b243c262424b9166092a0bac88d02e9219e445817490c7223c0ba4861911205d2031c86900c521664338062807b218c01e485590c200f2015c8590055214e429802a906f21540154003906e000a41ac835000520c64188002905b20b40014d7785ca35da795c7291ec12f4e0078bd29e5300445e5487b8c7e21ea6bcc2e91af1270602d89c09e4f1c8c6054f25861a3db278fc6a719253c5e1868f6884eb014c13a4bef8c862fba139c05304e50556028815482af01440ab407b800e01ea138c05304e10636004818c831f00240c741b5802206d220fc013083d108e00984228843004c21043fb80160fea1fcc00b07f113be02a84ee8037001400d4019800a0062279c05509e513c602a84f0803b001400e4079800e01e2782c2ff1a313c0e17d8f449db3017476c450d80ba1432283c05d0a0d142e02e850a8a130174284428d80b60a32145c05b05150a4602d82908527016c149416780b2059a0b6c05902d905be02c816e82d301640b4428f80b60a3a0b5c05902d53bd602c8f1e9ddf1a9c3e54eed83220842760c15305d20ee2714c11b0b7a00dc1ba4e11803e038a6bbc0971719342627a846c8af318dc31881650af1341624486d8996b136426587a899471e8c26687aa97ef122432187590db12f6e6da8a4e973b122426d41ef83de0e6c79c498f85ae2ee24c6c3e10d0925fe0ec846e92cb007c072495f834210543424959832607f2491c6cf0b1923064c788c0919326844b248bf83aa1a0a43dc70f0db2127c32f485182760cd22bec70b0e1a00e22bbc21905411106760803c83df3cec57c857703de2bac57483958bb21ffa0f7c39515ea07bc5688af912b20c1c52782fb1512342c4c9894910f626244d68923119226344c78943132226044af897f1316268445f82d10aee383c50d8023075e0c640e08a1913da21445798289173a2b9c04b82c9059609140d0857d08820cf4150817703ee1a5c651444187b605143ff80b70b7e110429c4b9d8ffe3b3c2f88bda90a3293c1d78a19139613b43bb877b043a0e4c13888b71332214457b88dd17ed25662bb839515ea07bc7088a8905b21ed44c58991131226844c089ad117e25fc464895915d6331c5738cb504c609f41418f511aee1dec3bc84dd15ee1b8c50d86f50dce2bb45788d0502ba012c5ce85e31001341631f83d9067a0d8c150803902ee3bb45ce85e50c6e12ac3324cb594360f5c1ee833d02ca0a84527802302ee025c79e81f292b30e5457a8e1115120b643da898d131e250c4c8898112be15dc0f78ad114362bdc68486e312b22bcc14483dd028a32d45738d050e421d346514d0590021e9c2df84dd0c1d32d614483dd1eae)))) (q (q (q (ReplayFast.packedGroup 6 0xee408080fd0a2946b608381030a2946ae192820ea35309a46128778a34f0e6c4088394a34b13b430851a380de0a8a8d0c20d0db5467e1c282c6a33b1444152519b85de46660c48da4a32f050409d8336a32b205c66a5193920e23aa4dcc18913720a928c8c1f903fa093c147518f84de06b4894866ea31b15748c5c30d0f91462613781cca30f09bc8c2c1ad0399460e1a78dee930f0d3c4c351818c6e1ef4319517f8836361a4c0c26f130145f603a8dbb1b6945ee07280e1026205aa7f1c3f51fc637ca48cc1531232345a8bcc9251b6945de1fa8eb383123aca8bac34f0c22386c3f35173873645c640587fe98a33144289516f87ee2e4a8b6c7591f1545ae4a583b8a2d305bc0b3861b02661ffa8b3c13502d54596380916386a21f9a8b0c18b0c9d457e388870f0071457604082b8a2b700d4019871c907f20fc29b51599852112a8abc1ad012e106c00b8d6f125224b464e887d11a6074405b83b3059945563558474a2a710745b651519896145a8a7c0f10b1945363e98b46a29701d448f8516a293268c744864ca28f17047cb5145812e298a5d7cbaf1195450e5678379156d450619a8229067544fe7048ebf035a25341a78bfd171619bc16582c702523caa89ec3431f7144ee3bb8243986a1ed20b9c24302e6080a89cc1950cc136860c48da0a223444432651379b8244d6666897a829b0d4c0a683bea2670b2488c8383088144c687f85a7225f4224655512d826a059a895c7d5173e2aa25c8c183172140263219008a237004c5cc911aa25338943bc512785fa3462892c5f10ec22012891c80b0fdd4486034911f8b2a327a88ec1370145446e25f812d16d5446616482450595445e03382a2a22b007c2384f8b8f5a3e2a808c2ef2021444e3a28682a2230fbc291510f87de4322886c28707b5442e0328c08a2130a1c3d34bd580ea342c5ea82a29cc7398c29a510780de20b2882c8171f69440e43e892ca2031bd43bb4fe19fc21ed2622c2e9188943fe2d3852698c7062463150fd8bc2177402550fb8312073a85cc055217143e602c805d187618da81cd039031228a287bc3f1088943ce879805900ba184c31d50f592f61dda879c05900ba18e2878c013001e14da877c441108e006a876c02b1229421e31e9086a1d70cfc7f550e98abe169c8344b758aa62dd2873cfa90f69439634987caa15f13b46f98ff10c1e166c85750e38482091c0e850e197321bdc3be50df85e6054c1de50dd8df21de286dc1a70cdd428685086daa1b3162486bd0890a5541e63479078a1ab212c42950d3877e252e421894aa16f42dc22250d18c12049430850cf89d612643bb503182ee40c2866c151020a182a865c40f218d4326032852aa18f15342914ba582ee2e92862c5510a4d42368468156925f15c449750c389da29aa860c8b904e21dea85fc2ed188942f65b482a2a1771bec3bb50b980a61dea7cdc0551f3542de69388fea0830ba482050b58aba1f2a859c30b133315c44cc50b189da1dea7ebc33f1fad42be0a48b9aa15b132428550ab882a0fb27bdcf7b0b1942a62b29068a12342442c350a78e12197a852c86f00f5428e48586dea143242c330509f8b2e427603b8514a13704841644fb18c161824090815509d63ec284cc33f1d81425e2768df30202183a274c4e90dd21dda668c1a119a1425600b8448a12742242c6509182761632847c155211b2154443508b8c1e124c305508982160212211c0170846112a7e1c013001a3f0c4f550878d1e33926abd00716d50d1e1a38d56a10b05ec5b641c7838e19d2841c019089542063988fc8a0ff1c0445d4b8f835a2e3a83ec49d0a0d406e1a1815307711cfe505804a8de71edc4c98947132232744c58c4b0b2a2dac220803d209a2e6445a897500021bec3798495093209d439f86110a323fdc80d507b8b2a2ba283cc63d19f5049e3db8b1680c3049c03080eaa0ef138420b844aa0eb04b42e08b6aa0e71684838c8371261302660482a2a0df0b5c5224ff18b323fc2836c05f0a6941ae270860e9007001c0028803016941a62078522a0cf05ec5c950658812148a831c8c3193a0732830c1230c15417e0aa8ee2a0bb412418c8f66a0b701bc28a50598f921a942ba5057898214ca82ac44116d6401c64f851307ee213c0368828a0a71a54672505187ea395a827c05f059141365b59007193e01a4414504b97c62c8a824c7d916a534368038d16937323146648c5b1186350403a801707ea2edc68689b8a08f22940e650458036073a821c3ef1cad410619f9026a07f15c4815503d923e145281dc55b085e151281cc04f00a6074a81bc241048e073281ac85f16d6401c416903380de327a818c3ef0cc940be0378516a05b15647e0502b8d4a1f123f7c30b0fdd40a62ac8474a04f01d47608cd70545409619f902382960ee2810c0770545407e09a83daa03b005c0e8501b8162074280cc63f0e22199280bc0170899405631e868b0cc1404e37b84eb0eed40460c48c6ea01f062432a500d80f621bc42f500b950e37cc54b50098e8a1a02803c5970b262e62802c2ef068931f663e8996a007314428c4c5380ea314c68b50018b263fc27ffcdf314d53ff6382802b12d93fee2a787c493ef28b44fb8b9a9ff30624705cccd19a6194470582a49fef06ac0d38b6c9feb15442914ff38f662c5a7f8c4e70c11) (ReplayFast.packedGroup 6 0x5c1798d1a99630fbc658531f9876287c51f8041007e010c3e98fbb1466175498b4e87908a16243d782951d0d4c760bb81cea637021c15e5319852a0af225bc4b709861dda98bc48b0b0d4c5600e80b8a62709bc1df5311808200fc0218fbaa61f0e145dc530d80ea2812985cb8b17714c263728da6a60f024c0a480b6a60b08741db53038f662f5c328530189da285a97fc41d23aa19ba97ec607077d4bee5e6899111d94be639191bea5ef1bb432752f586ae31ba979c1bf03e54bc63d98a3aa5df0d3c15152ed81fa43b687684f0a5d7244c27852c7808200fc0218595258e289a974c6f51a214b9e2df92b8a5cb1bb496c52e38f8207ea970c7c10f7a07f296fc1bf03ed4b7613784ed0ef625f44ae8d9ca5b713b41fa8777226a193296cc59506dd38be02e805b0dc61bb471752d78e8e28ca96acb8b058d4b4e1f28522a5a30d3c1504d2f80b601646974df5945e1db417f83031426281c35b8dc11c4a37d2967cccd12494b3696387fa9b7f38dc6df50f9943e177c87c52cb87ba0e6c1b952c98e421d5c3bc86e714654b1e2ec8fbaa58b327c03292c381520372960c63d0f5d068e13381a303a11cc61c887310fe14afe1f7865ea57b02a407152bb9a4e33c295cc5871f754ade0408526a56b11cc1f084749de7016c02c8ef2a5671c3c20386d909ae0fb2942c691250941164c48b8b0596027404b82c7025226445e68c9d0cde106c6129153088205f44239044a5631fb42e847038fa6322c62585950a26416c03b87030fcd4aae15d82b7022e4aaa957c295056e4ab61b2836700714aae11b8038a55320cc4bb52a7841a0ccc12f86daa54b0c0c1828020a5470d8c078811ca543153c291529f895e046c01c529d852a457294dc10901ed4a66282855f0c614a5e34b9295836e1a0a6c8c6ff1b214a4e2f99291873e1ffa947c8b904e14a364058c949d1f3a3c610928b827e028a944cacd1daa2ad2943c643052a3e2c25183e307ce1a0434481b9189e4a1634b871ea507141440c863a8cab002c004865492db334c6458c4b05d60d3c929905b0fa631bc91590210e0708845c88499005625b438152818f6a2f5c6be527f810603da687c07724f2343c28a527d940a012a93dc2d3058d4956275859324a949e60a885970c1549de08b8084a4eb1c8c54a527394ca2a4c54b8a851f722a0a938c58d1f7536664ad895d199a25f432683f5143648a46cc526f80b6015c0fb87c303e549b61368b9a9a63062c698526787de14ac0a987b71326332493347dd807a1f72154c07502a60aa405c8d0d109200726dfcfbb00ba01646df4f498b1a184c2c74e3f87ce0f8420a85ff0c2600fc02185bf085210d450b85f7143e16347438327065e0cac51f87ad1e921b8c36f8a330dce1bb451b8e3f14553d2614a85ff00b60164017802d006249b451b84ed1bc6165450d852b0a4602142b480d51e920f545ab88231c1e44ea936cbef1c5549ae08d810f066d44fe16a913ea4b71eb492d526985b2025c46e8db5059244648ec82cb223619ac8674b85970a3c9a933c065248520f66a7883ca4cb159c04251ab845246aa931c227041d498608883daa4bf04540b4525d85b231ba92dc7570d11496632186889ca3170c72852578b9a0e243f852558b861822929c34f0fcd2e461fb8b90a49f059c31b5247a492491c81b924ea4a314dc25f8534a48f193c45d9246a49f3fdc5b581cd043a2e6281bc1ab206e19ba926c0950a6a04940594d338a6a34cc059524b839202d2924c187248f05f45c9524583060a92921c09701654906355923698b301d462c523f8d5a1f3a91ec61f08d948ee321875b234148e63ab87fc9a630d546374c5987ea316469852378ad61f12154c34b03160aa291ac5eb0a8548ce72e8dc0a4630f641ea879d103548be27e87a0a45b054c059522b8fbe395a914c56110121f22913c80b0f8d48961fa92238b2a144a910c587243f136436c521d8eba17b4402521b900a1e143ff52199c4a1dea90ac2452429485e0b882a0a42b08f41db44f3896a13ca909cc4b176d48464c5920f999a39ea699c1451a6548361bb83b8a417201c66d52099026336a903c26f216147ce04691f2a40b0e84199520386960a8410c83b6a34b01bc031402980520d3415183bf020a469413952018ffe20143a68822a3ff1d1c41151fd8aa214a28fdc6970d05364e86a8018858b0b4c4d189a91182233442182a11b260b128fcc20d0dc147de12f83aaa3eb0d3c1db4d6385a6358a833c18520cd40861a69020a3e7051406e4931906e24c42d151f18b7e1fea8f7c69b0f952f561a78bd4a3db0d3c03a8595207941ae2e0906a9af701d48a582a3117a23146938cc91af5247e03a891f1a2d47ae3e487c50d4e0c3a8f4c6f50fcd26e603a89b8a3cf02d46c182caa3cb06b420d88daa3c70b2c8f0cb8b127d477e40a86ab0f9d47760dc8682a3b706e434451d98f6e371e6e3853686b70d6c8ebc83711b147565e98534a3a7234c16551d1878e18d28e7c41d0cd941862e29060a39b027c29a51cb8f7247264c48b8b05950d6641b88d906b1471e2f787fea38b17bc8e1c0f30b1147061cf88110bca1ffa8dfc1ad05c6216a8dec253051946ee1bb91b98b7e2012812c37d204946de1788bd499ff1cbc67f51b58e5e172c3f851b3877a03fc1db51b18922124c28951afa35a)) (q (ReplayFast.packedGroup 6 0x4b2444f5345882a10bc29b8a1ea5930b7417082e51426281c9468a3a913f21146e88a43034230fc51b866922320b24964837714364d1451d93470f7626444c48e5d1a4e227c50f842f0d0a1a2434e87210eae281c51981c30dca1de244fc1710776289c4f0804d137a14d492885c510be413444f818703694d164228dd114861a647298682a59321146e88a4305920ddc9a48177259228ec3dd89891a4e4d146b052c9908a37445218c3f146e017402d80570aca1a643e284750d0607dc40583ef140e28fc509826f0dea193489a92c8a693017402b9347147639b62b286991cd94d1e4228dd1148630fc51b87bb1312349c9848a33268b1d5c40286890b7e10542178f97143d30fe3a68c3e9843023404b8c21143d4d0e666864c98eb31d41655341802e0bcc0a9826f09da183c4a18945114e3a4472e81d3202e192c6ca533f8ad243928aad15507c211ca99ec3f71cad4cee10e8223077d4ce624d84950c214cde0838b98a66b0ba48f653338dea28dc3498e66a6630bd43da532f8df2213a990c2db035a19bc4b188d3233d4c4602d8057005e07dc0fd8303033d4b362a885429c4f401c4244d5b8d364bca413c5c31772377c7cb43bb9baa0164713805d0776286c6ad8a170abe209c31952c782020ee287cc7d5147d43ce03282a30102282a415c82b04e5356e51f8e350776286c6ad8563140a43cc30c90f91ba2290c4048a3b265e4b343d98989171626445e692c7264220146058e53145d356e6e88a4321e62034713805d00b218cc6ad87f3262228ca997c3bb1436016402b82d105ee0bac5028a0b0ac63872996c2950f5d4b1e51f8e2b258e43cc51f880d1c414c9e4b7884ea58f1c8487c83af21e64b1c521880914761ecc74c898b19a64c9a966c3bb1436287c2a592cca65304b47945327947e0ebc71383bb14362114020803f00860a5439f8b57069e3cc486482a2a58f1c848798e270776286c42287e9103a158496353119c4e0eec50d8845258f148c798c4091e6143e650990f310223752879ce27147e017402c8637262217647104e278776389c50d43bb947e0eec7104e2d8b3a0fc42894dbf80b2015c016808b01c90eee6df80ab147e2114716880d1022202451b8a1314764c9c879859f0b3a4b1c3d989911312265472e8b8b1a4e210c87c8a2f265214d429b9251082a0eec096932d1ca61a22996c1a126570b7c16643bb8fd228fc2ff932b0ba24b2449a880506ee0eea994d0f9145e38b451f8dbf264e202451d880d146e0164879859100ba4b1c319856d142e1ecc4ca88431312349c4c58ccd0b3a167c4088a130fd202ac2ff8845009a26f4994872120ae20141bb809f26560eec49a85d10a661054340932d106e221c0ab82df07794cb61a886fd1a260edc51582f50d22281a1ddca3f0bfe01344de8881109e055c1a883baa657278402689bd24db09a49365329a1f228bc7168a3f1b7e4c9c4048a3b101a28dc02c90f30b22017496386330ada285c3d989951086262469389911a8239742ce859f1022284c3f480ab0bfe01344de92c5109e214c41b89351096221c9948533082e027c51f85ff13c201340ab844104d24b243bc88050fca0ddc1dd5329825614c42e884e308963f9c00c52c58dfa09b43bc50f99c5a28fc6df9327101228ec4068a3700b243cc2c8805d258e18cc2b68a170f6626246938991179a1fa42ff841b19e214dc095866d13c2013482b872d263d43ce7168dbf264e202451d8811142643cc297805900ae00fc16f92c4a1e736fc99390f907de38b44048a3b1022284c4068a37015628fc2ff804d137a18642b68a170fa60fc41fa87b3146628ac4c58989132a312c5c58d27108614548798a2f0eae20141bb82df235e4ca4503826f076e0ef41a7835110a620dc437888700f2055c092906ca6532114020803f00861a4462786830e7e068493d5327943e155c96650f99c5a202472b8a3aa1e738b44048a3b1b7e0fbc87992cd21f21eca966c05d00b2287c61d85df0c6543e64c48d271316312c02c80570da6145429b8065011a0372879ce2d101228ec6df804d137a155c2b687b3143e285c4c589911312106c6258bcd1a4e14cc29b85150256017c60b8ea39e5219ca716cdbf015628fc4f0805900ae01344de90f321f215bc2b68a3b142e4ca47168a370fa6395c3d98a3307de0fd44c58991131228ac6258e5d1a822f345c58d270a2a01947518a2f083633c429b808d0256017c06d92cd0e4219d46f381ad1e522094271884721054b361688a370b7e28bc42289e1009a26f4400837720a21b8c25b8e4ca0a3197c33281e70d753a8e020803f00861d5c9664e2da65236fc879856f147615b450b8e2d1d4628bc345905114553a8e9948dbf21e615b450b8a3f264e3a8a994ca3f00ba01642c892c70c6d3a8e02d805d0f4e1b8c1b78ea314554c9e6df90f30ada285c87c841b0ade28ec02e805900ae1c84739866d0b7e256c4b08bcd0c6e312c43489910b2214dc3dc8515011a0b44958c06501b538b651f805d00b638b43d44e0380ba016c3a68e029b7f374452192b1008200fc0218dbea64b1a343e35323883634b447f531f906624f42e850578986415a958d31f140a28fc2ff89e1009a1f4452188111012284c51d82f711da26245c58d27012e36d488c8bb924a204b441cc83925614c861bb8bb89a37) (ReplayFast.packedGroup 6 0x1cfc1788d31030620ec92985991ad920ee0218041007e1cfc51f8029145e1ecc4c58c8b19a60bc446e86f51c1234c44c88e5d0c9a37445218a131a1a20ec24b8d7f8faa1f9c507833d1a5d20ee51f87b31316334c17888dd1a621bd4326804d137a00ac47b8d7f10760fe26bfca3f0dea00a45178e090776289c3d9898b19a60bc446e89bd009a34c45cc8849003a213c4c98cc913c21cb439593070881343637a83bb144e01344de8d9109da36545cc913b116e33de3968270984328fc37a864d195e05dc0558041007e010c71b8cf70e7e38245038c211a1935b64f0804d137a0ba41a7911711ba2e4a67bcdd1148600a45178a3f0dea19341f78caf02ee0eec513864900ba015c6b68a1302a63664503826f20fe05f467b81ad1c32285c6bf847508da37d420a87210ce61ff44b183771086437a6bfc3ef005228bc02e80571afe1f0c50f846f012e105441f4cf78eda00a405586490776289c3e387c90d6e159450d8d8507ee165419e8d810a2a33dc8f44d999ba2290c1dd8a2700b6015c18181f30f8e1f240d086b11afe285c50f84ed083619cc4b08d99128e30fa6b6c1771e0a38d2686c05b00ae00b40fb926f0d62285c1fa8a1b010a149a610c029008206fa41dc029145e0eec51387b313222f343378e5d1a261ddc3bc84e5047a0eec51387b31316334c03a92451326332462589e1009a26f4704864f03163434826884902924c521d4c415008200fc0218a1f0a660f9c9734029947e0eec513802914760ea450b8c210d3a281c17c8695146e1edc4c58c4b1076286c4f0804d137a165437a922307ee369c8908c9f00e64922610c3a9142e37445218e53184100a66e88a431ca60ea450b8699108a1a046e88a430752285c6fd8a1f00524b2404b82cb1bbe4d12610c84508521a0241dc83b14760ea450b80291ba2290c9648c212392374452192c90f6d20ee1d48a1700ba015c73643a9805219246e88a43005e00c41d48a37107628ec6b68a131c32281c34d8a3f0e3e38ac42287570db20f9c3404e198776289c0a984ed009a26f4179801704de4d040e888ab193a229c664890711d225f405c90170896243c86f877d0ef6040c1f982230492446a6b6c83b14760ea451b80291ba2290c9648d6d140e005c70c8d6d140e3744521880b00b60164020803f008648e41ee8a3305fe1cfc0c48ced18c538666e88a430736380e87c8a0e9adb37449468a429a931c846a48804987f36cc307483b9ac20ea451b8a3f0dea0eec51384ed1ba2290c96487b71322397489d877d04821afc1d48a370dea0eec51384ed005219a46e88a4325921edc4c88989132635045c58cc9128e20ec70c82ca90770eec513844b09824c1c98843a99ba2290c055864900ba016c02b8041005e1d343028a3b0752203c5098a3f05ee1eec4c58ccd1076281c34b87a51ada399c327817703fa0c4c9438bac913f35ac327483b8752374452186051476203c50982f70f76264464e8a3f0052005c0e7818914161f543e98a0f1a4a28ca1d4cdd11486181451d874d108a017402d80410f521a5c50391db082a005c17c83bb144e1ee44c88989132635046938cc908960ea499b4605900e380a014cdd114864b241dd8a27113e285c0d0884500ba016c41d86890d06105401486970d26281c51d81a50352005c3dc899113263504664844b09c2139c4b880b702a6181450986e3101e1e9a4b8c9e1009a26f4049808f16d918161dd8a270f72262c66689e1009a26f40a4814f16d622ec5cc43a9812e3e5c30280b6805306844228dd1148620ec34484150d064b241dd8a27113e285c3348649009a26f451b84ed187e239c4a1897d075228ec35e87b70382262c4c88ccd19a6350422283f312e228cc372930922761df49998219048e06d444e888b111a2e6445a818d029e00a413849718342211441d868912e21b8c1f386d892e3374452186bf113e285c1dd8a27146e13b40d0884510761a2420a92c9075228ec3db89891a4e19a489d824712e205249889147266f10d450f533382e2193a988c9e1009a366a4b8cdd10776289c44f8a17146e13b461f894312fa0ea451d81a1108a290c41d8689082a4b243db89911a8244ec12388e7088a0fcc4b88a131316333432486830d7a016c02b860f0b7e1fec40283c91c8a07ca70cc3bb144e27840268093015e183c25b8d9ba5521d0a4b8c77d14861afc33483bb144e01344de815304da183c30885bf096e20143a1837712e24cdc1dc43a9946e30fc4be889f142e0684422883b0d121054341869b140e0ea46cd9333147d366e6e88a4303422114341869b140e0eec5138a1709da1a247528a1310161fec71f8d1c87530eec5138a3709da005c2258901199a28cc37283a90ef930fe1dd8a27113e285c27681a1108a3744521883b0d12105434192c91d22330c22587b7002e386451d483b9ba2290c964889f142e0684324866910760eec51387210e9a1d5c51b8a3309da1b943bb897d198630fc3db8a0714761a6c9884c3f802e0eec51384ed1d1221dc7488cc31a76405c3db8a1b07de28ec9508a1f012e432405a489f908a374452181a1259230fc44f88d111a621a44ca87b714761a649a28684987f374452192c9108a068461f8a37012e287c2178dfb0d0a1a2451d869d0e421d5c3dd8a071466264437293091cba366a44fcdd11486))) (q (q (ReplayFast.packedGroup 6 0xfc39f8649005e0b4c1a7819f1ab63afc5034d5b837a00a4502805b00ae01041868d5b03f927068eb835c837b06f451d8029140a0eec020803f008628fc4e0876d0dea208c717873f1c6a0b441839199140d38d60218041007e38bc39f81bd077627043b68823147e1bd451d80291ba2290c513805b00b2015c02689bd1c060e6c1ea833d25e2262c4c48ccd1916334c5c587e70c9e16542cc859b02ee06240c58837140e21c40f981a105b20b2c151805f00f538be0de83bb13821db44118a3f005228146e88a4305fa38d46fdc39b1de535fe1fa81770a32317e03282be938328dc51f81bd13822114020803f00861f4c5198fbb09163da24e0c9c11ba2290c02e805b0dc61bb496b87a4938328ec6e88a43037a203c50987b31316334c6458ccd005228141dd8a2705be317c3f385910b2a193450d83ef1381317e6e88a43037a203c5098a3b05be1ecc4c5884500820d3c5058c5f140e394c517874d23b9317e6668029140a016c02b83011c8a07f20deca3b1ba2290c51f8c5f1afe284c6fd8a0705ea1eec6e88a431312349c5c58dfb140e0bd4020803f0086394c51787d314663eec0de8e2e9ca706b476e8415035a26445e6866f098226245c58dd1148627840268041007e26f4021904505963eec50f808d186138be42287570d121fec20a85bf0bd214cc50f41bd834206f41638377247137ee16f87bb131626246668b8b0052281418083bb144e1b3402d805900ae193c0bb81f303420b2c04680db00ca020488f8a1a98bf0eec5138a3f0d9a00a450289e1009a010401f89bd00861cfc16c8c5f14260d3c3d9898b131233346458cd31716349c3279253031616442ca85990b36213c41b864d0546286c43883ef00ca01ec292805f0aa2287c928913298bf37445218043008200fc39f82d9147e00a45028e19060e281c6fd8c5e9c33016c02c802f005a4b2c1ef4dfb999a1b347044d999896144a6b0c3010ace02044b249c1a1e614aa014ca3f108a010401f80430faa283c3d782950e7e0b5c01446cd9ba2290c37a8e2f146d00a60218041007e1cfc6b08dd114860eec5138029145e1b345dd8991147e1ecc51d8e371382255c42188c7129a278402689bd1a5e284c0a9834f23da3b041df911705420a8c50d8377047e0e0c0c180651d8e1ff450f872122a62df26b0c043008200fc39f8dd1148600a451786cd1776264451f87b3147627044f0805b00b20134017802d06ea0dcc3e98319073628cc1ee87fd0e8e0c2451b8a0718431bd489f49c18d9a2eec4c88957118e374452183bb144e010401f8043147e1ecc51d8e37100e202c51b8a130dea270439f82e9069e3afc8f682a10546281c50d817700ca308429349c1908a36143d746cd9ba2290c1dd8a270d9a28dc51f89c11ac2201c4078a3b14261ecc17b8995108636645078df586f2406a6cccdd1148627043668a371ac2203c4038a3b108a36649968a0a9b33284c51f8d81869e49726b0ca3f1ba2290c717864e938328fc3668a371ba2290c4f0804d008200fc4de80431ac2284c40789c11b021cfc0c4818b0306281c35686af1476285c3d982f11b22262c66988dd0faa213c50788251a5e0cf488b4d81947e37445218d6114261b3451b880f1aff38d41af8d2e9adb10748a34d619ba2290c3668a37147e35841dd8a2702a621140268041007e26f40218d7f0f5e361439f81890316060c174834f1b3216642cd8b99116e360447388c11ad936661a783bb144e1d1c92989a71352251c42183b906ee46e43054d85852a38d26bfc6cd146e37445218d610e8e2114020802f0dc61b6c6bf8a0b1a3a0a541074d7f8d9a28dc6e88a43147e38bc4038a3b0776289c3d989951086262c66982f70dfe1c040a9804d137a06241a788dd1afd36061dc83bf047e09ca6bfc3b9077e2e6411f88b704e534363a3880f187f0e6c3fe49c19ba2290c324805d00b61ea43a389c091df0bdc41dc073193d1b360148a2f147e1bd432683ef195e05dc1dd8a270eda211402e805710761b3450988231c6e1ebc4778a071842148c50d92d9142e1ac423a4c2180b6015c97048ef831209bc5058295141e0d0c47746cd907628fc37a864d195e37445218041007e010c4058a3b0f66262c6458c210fa61f9c3ea8a33067a087c7dd8a0f07361b3461f85e9262d30fe02c805b1ba2290c1cd83d5005228bc51d87b31312349c5c589911cba262c66983ef0eda192402e8057143e0ea461f86b508de392c50b4c3f8776289c0268041007e26f402182fb24d21cfa610c83b1ba2290c4058a3b147e1bd432683ef0776289c0558041007e010c2c8859514363eec295806518420b946bf4c21805a17a47438084907728fc37a864d07de0eec5138dd11486010401f8043184228ec3d9898b191620ec61f8a1305ca34342c8859514363eec29580651afe17a47434d7f8776289c3d98993199226246938a1f012e02cc3018db49a1b1bd46e88d7f148530fe6108a3b0776289c51f87b3132a210c4c9894713122e2c4c88e5d1316322c37a864d195e278402689bd02a60bdc6b58c3f142e34346ed91e90c2212dc1a991a91f3613ac427812b2265343617b83ef0776289c2c885951436431c9338a1e987f0eec51387b31326251c37a8dd1148613b461f913a90770eec5138a3f0f66262c6698c8b0dea32bc020803f0086) (ReplayFast.packedGroup 6 0x16f44228041007e010c0de8a3b1b0a1cfc16c87b7131626246258d270fa21f4c7dd8a430a2628cc245858707de0fb42f483a8858b01d416b82a2837b36140de4275868626020dec51f140e0eec5138245143616540148a2b108a010401f80430e7e37840de8a0500ea0b1426f866307de400c422851f1bc200a45158a07037a28141228a1b0086010401f873f058a137c33183bb144e0bb48f680750b2a27844de90bf18ba0d540bd81b91a2e245c48e89211716327443e840307c2285c3428017145e02d40d6808f1ba20b1c0e88835047e22e413a44df805228ac34f86a50d1a28dc50b8dd1145d0b161dd8a270b2a246c68b41bd8086010401f873f048a286c1dd8a270b2a06f450992531346246c46082c4837b0c2c0de42c5848a00b4045851f1bc2010c020803f0e7e281c50d83bb144e165401885bd005228ac422805900ae0b540de830b14260d3c9298eb520420a84151817b00de0b1406e87c317b2198a162c9a7128e0eec51389e1009a00fc4de808d019202a41628381070620a44128b6b109e137c3048041007e010c2df853f1f7638ae1f38586837b00b4045805900ae00fc0de451f848a286c1dd8031005a16f428f4c5d85ae37da0decdbf037a036a28fc043008200fc62e873f0776289c2ca8029145621143e887d30faa290c5198fbb141e122c7a48587065e16fc2f486e1143e1fcc6e68f11061a2812122c029145600b4122851f147638dc62e8e2b010a380a715c029145634e6353885c98bb00a451586a700b6015c6ac4a238102184e18082ba8a3f147c12280291456211402d8057008200b420486130a5e30ec291852b0aa202140ca87af055a4bca309c029145610243d882450776211430985230a56288c0ca80810cc61aa42bd4a23805228ac20486130a56148c50f851f145e0914020803f005a010c042856701aa285c21c841b0f6626445e68a230d4628dc7938a3312e63eea511c51f145e091402d805703f619c60d086728c2700a45158409048a211430986a90cc639bc2b38a051cc219c472989a28ce316443e892530faa1f9c5218a13141e0cf469c8d2e8c27288c28f80291456010c21c89731c55147e122802914562114020803f008638842048c4f0e7e147c51d8c5d0c261ebc14b86711a721fea62eca3b0086010401f80291456313c39f88450d22198c0bb852b00ca3172338c2d90ce1394e6618d0a9ab306546ac4e3f85b21cfa717c2fb056d317616c8c5c8a3f00a45158e370a3e380e204852a8a3f00a4515802d1c0615a428f8c4f0109380e0148a2b0d2200b471a8c49061a021242ec5690da70c343e546cd870a49ea302cd69140909161228a3b0c0a28bc50382e30f6a26445e680291456010401f80430fa6361c5198fbb082a25ca302c2451476281c0148a2b008200fc02182e30f6a262c64587d1148619c436687e70fa61f545198a0f1806181414a8a13069e1cfa366c24514760eec5138a0705c61f4452186710f6a26446a08e5d005228ac4228041007e010c3d781b90d061a24345868f082a1f543f18a37142e283c2768d9508960a540e4925d0e7d19c60148a2b0776289c01780310e421d5c3a6871b146e41e4980913a8c0b0eec5138041073606e44028e3f24b5091650380291456211402082450ce228bc3468605082a06e43424605940e09143388a2f0d9a28dc3028e208d9b281c1228671145e00a4515868d0776289c60f8a170d9a281400b8845008213b42258e9112fa1ddc39091dc8ce3153c50f83bb144e00a45158c1f142e1b345028017083619c451b84ed10ba3742338c0291456307c50b854f143e106c3668a0500ba016c34f86d3142620543e387a905a21c840d686709a5b474c4b146d3805228ac34f8c1f142e106c3668a05002e38dc1dd8a2700ba016c0a982f30da6290c40387a90e4219b44b08cc91c5d1b4e1dd8a2705e6054c20d80170b8634b443988ff0172443c2244245805228ac50382451c6a28bc70183bb144e00a45158c1f142e1b3450280171c6e13b46e88e91202e112c1f786d32542287a6e8c3bb144e13b44a1897d1d4a36543bb8a1304ce09ac6e84e358d1a1f2a6e8c7210776289c4f0804d137a1ca43958a43215e202c8f84245940e1b3450280291456307c50b83bb144e27840268041007e26f402182d11ba21a7c34687bf146e28bc276824514260bfc39f8971128625f46ca877704ce09ac39087290e5642bc8f88a4292e306b41dd8a2709da005c45388cd1d2207440e782cb0896099c0bd841912e109161dd8a2709da005c02689bd0489374616883bb144e00a45158c1f142e281c3668a05002e01344de8dd1146e13b471a8a13048b054c1378ea512fa260c4c288a71d22251c42181d103a6405c22586110c1e0efc1de814d048a087c24b911a9c6b388440587c49c5f38dc05c80b700ca025c7638a1e8d9b00a451585690d9a380e51b869f1ba33a9c7104ca9902a3f52366c043008200fc654873f0ad200a45158c1f142e38dc1dd8a2700b2015c27686cd1426356c1858a4301c602343e5868d145e1ca43bb897d119a0b547194d5b90163ed2366c34f05ce3a944be88c121e6149a014ce9900520a5470141bd8aba02a2014c1bd1ba2290c51f8029100e202c51b8a130dea356a014ca3f037a00a45028dd114861b346ad8a13061638626adc0430082)) (q (ReplayFast.packedGroup 6 0x278402689bd0e561cb43b786090c2204940a786f28c0b287c6e28721141e284c5058a3b005228ac0168a170d4228dc3dd898914861a3c5178723146621144b886db17161aa450381ad1baa0bf43024dd5808200bc6fd820e9b8b282c51d8029145600b450b868f145e1aa48df8a06948700a4515802d142e1a3c35086a9140e28ec5178a371486318639491be941728ec51f8c61141530ee2978c3b005a285c01490cb145536a61c782c69b47019415c4a0f947e017451d8029145600b450b87b713162654625884314161aa43508a07146e09d450782951d31282e01886e3005a285c0148a2b108a197c6d1840f143501760148a2b005a285c71b8c1f0d4a286c02e8a1f1b5224bc5028a3f141637146d14da9805228ac0168a170d4a211451f80310dc619841558e9880bb00a4515802d142e1a9402e80570ab2100c23a4da3805228ac1dd8a27108a00c42ca86e3257e144a697c34f07530b4c150402d947e00b451d83a912e2394c4038e20805b36a450f8d2f14261ecc6ea8989171600b41d48971005228ac02e805b008200fc0218da30f4a1a8c3458a07145e0f8417a81ad059602346188fba9b4736a46ea802d0f6626445e68c3b0752010401f80430e421d34517866f07c6368c3f992b89b470ea44b880291456017402d87ab0d46368a6d4ca3f1c420ea44b880291456017402d87b313222f346d487a50d1628bc20d86730f6626445e6802914560ea402d897100ba36a43d286a3140e1a2c0d68a2e9b5336a41d44d75870a06b493d43a992e200b44228041007e00bc02183a9146638dc1f187af0dbe083c197927087530ea451b4d5f829635d2697cd2f005228ac718802d108a016c02c8041005e010c1f189711abe3a6440a8a37147e00c43738a3316ce1b7c3b4820f23561a3414a83290cc2066418483d49abf34bc0148a2b1c6200b44228041005e010c7298d5f16ce1da434687c70cc20bfc64a81989abf34bc6af4e53805228ac02e805b1ca934be718802d108a0f8c3d7880b1a5e25c440580291456211402e805b0dbe28fc51980310dce395451b4d2f808200bc10791ab1a5d38c60168029145610241dd8a27147628fc01683ef143638662ca8e569bc313b489d4dd185b20a8a6c2c17724b930e61f18586805b00b40148a2b108a25c432f4c279dd61dda4c0c01705e6074a41ac9530ae9071e27687231e1e3c9a016c029145600b450f8835147638dc34f86a70d1a28dc5038a2f083626044b88a0b038e14ca5d2cbd90a55071e0148a2b008200bc4948d27179a3c9c0e38ba51465282e020803f008616fc7438fba930320d451d8029145621144c0802914561a9c6f041c78776289c20d84ed11fe112c4bc88451e4e28cc36d8721038e1dea41ac029145620d4348868b146e282c32d83a9146637540148a2b108a010401787570db6242c5d2ce65041d0ea61d486e7147d282e0148a2b108a260241ac029145621144c08a0b0f6210ec35d802914560654718802d143e28bc505802914561ec421d86bb032a079c0bb88351486010c020803f0e7e1ecc4c58cd300b6016492e833d147e30041a78a0f14260e6c1ea4a0b805a287c517841b005228ac3518a0705c61eec0d68c38906b0eec51385c30f760c9695d8988805b00a4515802d146e1a7c3518a3b140e0b8c0168a37005228ac34f8a3b0d1628bc3518a07064a282c41a81ad174a02348e54ba5805228ac42289710cca016402b87af05620aac06d4835805228ac42289710cca05dc51d8a05002e06b46134325805a00a45158a370d3e28ec3dc898b19a625c42978c3b108a0c9450d8665174a14aa192c029145628dc34f8a3b0d1628bc3dc898917161a8c50381ad058e0ddc4c88bcd064a284c6ea880f1dfe1ff2192c029145628dc34f8a3b0d1628bc3dc898917161a8c50381ad058e0ddc4c88bcd1316467c5218eff0776289c28789e1009a26f440285e9147e41ec4b6402d805228ac1928a3b0d4e1a34016894312fa20d44b88029145621140178ba6906b28bc50383bb144e14bc61d92a1143600a451584ed108a278402689bd035a20d450282e1002e28fc01886fb0dfa16543718df30c221994092814f02ee2e640e788ab120e112c20c8b6b0e5a3f226abc72d1aad20d60148a2b108a016402b83050aba039441a8a131d4a1b8c3328bd985621eba41ad1231ba900b61928a3b005228ac3468a2f0d4e281c4ae802d035a0b6c1708a13140a448c6778a42805b0c9451d802914561a9c346852f18764a8401688cd114e00a4515868d145e1a9c5038845035a20d45028017039e05dc4c0c66512e328fc3718030906b00a451586a7140e1a3451781ad00b2015c182855d0a3f07c4071402d919a28bc503805900ae010401f802d00861cfc16a81ad12e20b2c502808d0aba137e04580dc864b34f41dd8a2709da0ea41928a13128614bc61d8a3f0dce28cc26f8df30c1e16540a98a1b1fea281226fc52f1876010401f80430b7e4c5c7dd432587521b8c51f86e7146610ec51f876d005228ac422805b00b2010401786650fa2290c26f86db041e0e6c6018325052a0f540f3890a89bf21140148a2b0cca05dc3d8805b00b2010401f80430eae1aec82881950e7e38643fa83d5067a49721d4c031147d09163e3880b1c4106f634f8c1280633a5c1228a1b0776289c2ca8031005a) (ReplayFast.packedGroup 6 0x4c361dd8b98a60f1bb41b75301895a12bc29552f38052065489c8663095a4aaa978cb4d070a2b22973c1ad163d4b8631a8639094e142296bce15179e0b2296ac0290bbe331c3fd83a317da14fa956c02925594b2e08d8370a59308dc11a82bea58f1454305906d01fa02b40aa807910da220a876c609219a43b295fc53f0a92156c05152bb832a0aea95cc4d30b1e30c42c392b3821e44fa94bc0a30a8549d61d0833304b22012428c14110a149ce1c2838f159a3c1455a4ced99da194246bc41909c2112a10dc2d5035a0624328894d12ae2ff45c588ad118e19bc33982c7059640dc0e682a1054a1304094821b0762040c22088d6a4e31eb4937c6851ea249a612e81b88b6300a42d885b30071438613790df14c20c141db833d147a27fc4ee81ad21c22ad414a82b702ee073496a88a2a1c335741db91b3058e0d044678e5d179a19cc33784c10e5a3e6c8708b6a9be31fc46f8866ea4cf16b42c6525b963649663e88b18a4932d2c922c7d1169948fe36f86d904b2083a86ec26d21b948b68e986dca3e30de48f6c2df1c9947763a386dd23af1ff48e9c257041d4726014840f20d2197c3318f45095e08d401c51b9a2362a728d5c96110d2170c678517d8612205491f4e7188363c9c7388538a2af00a424180390b5603bc2c451538d361a0a8a8cb99105201b40748062a28f1d8c402513f826e03d2891c3f5088944860788338a23f10ac29f4a1b8d5e286a88dc7d11535443e39689d4a1f313943bb50f3835a06c40c650eb86a209b41db50cb932a210c4c58c8b06a64b1c3f350bf909e46a422050b782ca18e2857c7530ff5423e35787aa83d7455401481eb004141361868964a007131c83e4ff7871e0b3a7fac5090c613f362f7873e9f931e8c112828a8c3f00a430f81630afa1e9a7e3c14b1f353ec62aa853e9f1b0fd473e4f498faa2a0a798c73326413bfe1858309148e29940d68db51ce219ba779c0290d5614142b591df06160c2401091549dd70fd475e4ec585a6362a75acab11556299c5568a0d13ce308274ccaab0312299a74bca8515060d0c9394e878b1e161c08780f49cdf00cc2de4e6d95621bd45554a3780521ffc51b87fa9ccf2a145238a831beb0b746fa4e5987ea3962730ca8d24a62afa72acaef1526284e5098b1e9ca72a5c93a8a929c7f41ec5864e3782ee068413181f4937b17144de4e319bf6163c2c3810f1c43129c2de4dfb898e12742854dd587c6163c2c3810f095616f26e2c0a10a8536fe03a82e92459265e4cb8cd721d534ce2f88ce18eba1fea628c75f0ff930ee20d83f509da307e85b8cf097ab097c3b24baf85a6025c03a81531772360c0594b91812e01d416b8bb9119623446258cc910d214542c88d3294872ebc5dc4a3f8fa62cb251dc25103f528de09e8bec946720243fd4a2f82ee32ba515caff157a2c145378a27869e1bd47624a1f803e07f250dc01f03f5285e12e80409427296499a8ac48e070a7c38149b985da26e223dc64708f5283e16e930e94171bc48b045b78052042c01c45b58b6a00d42db4703800e1c0a503cfbf1f612816004924893ef00245c849e185b6455a4eac01322a526f60088ff688f711ec959497185ee2f52422c2d722f91bce028908e8c0b0f94798451993aa27da1ddc2e71d690b0626c8f8c83e31d4494b405d8eae496202dc6411f99016612a820e80970fbc235404385820106014804a807f00a467040318b2a00be5fc87ba805b2d4c77e8b08805300bc1d7805d005a285c0148a2b108a00c435286a90d421a3c51d8a071f5228dc517826f0f6a264464e8971035a07340bb866507de103c230803e806300c451f403f805e010c020803f00ba1cfc1698a3b14361edc4c583af062245446df930c80af02cc43e8920806300bc0218041007e017439f802914560eec513884500620d3c37186050cc2197c50d804d82ee0fbc2ca8c51075100be0218041007e017439f802f009a0b5c502404d805e0b440148a2b005a285c026892f147500be02b804d147628fc02e8029145600b450b86a5108a00bc01886e30332198202bc029145600b450b804d1476307c50d8a130612016c352805703fa05dc0218041007e017439f83bb144e24bc51f8a050b2a314a026c02d142e00a4515804d140e1aa402c8a1b12e2181202cca13009a281c51f83bb144e00a4515802d142e1aa40218041007e017439f805b00b2015c01885950dc61ecc4c589891896334c5c586f30a32281418381fd03f605dc0d082a500ca07c45e045198086010401f805d0e7e00a451580751bee14640bb83ef0ccd1bce0218041007e017471f404d809a28fc1dd8a2700621b8c3028a1b0b2a00a451588450cbe0fbc5fc8043008200fc02e8fc70e7d18160168a17005228ac4228cfa809b013451f42458b8214ca026c029145600b450b86a1146e010c020803f00ba1cfc177868f145e1ed44c48b8b035a0b2c163812913c201343ea82448a3f103c29542459e5646fa02ec05d1476091428f824505a200b450b80291456016c02b81950d5207f228fc2e3140d09160148a2b005a285c5078a130a3e1a9417f8245147d147e5078a13005228ac0168a1700b2015c51d8a0b0d521a843478a07146e28bc3dd89891716181461d8a1b147e06b43798a050ab60bf428f46f38f76264c4a391bf00621bf41dd8a270b2a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc39186e72251530655987d5169d52fe5a894a30f6952d656e8a79166e2c0ca5a8a5aa97b1f5455654bb8a9214fc2ae911ca9731f545a954b7a29a2d4a8e8c3c923a152d620d9094a967200c4df54b1968e1b9c5a654af957a2ae45628f27159152b682e8ab6a95701241d254a9a8ba0f8ca36941b07422de402054a7886a1512a52ce991505528e16c8a9ca9433af459f549f8faa2ac2a4ecb450e662cf2a4dcad9165a2cac57f947b14ad526654b8a91150e29945478a852682291aa4bc45f094a141aa4ac19d0471524e56e943da87a2cdaa48c69b23b53dde5eb8f76a91f06b45cb548da0423ff2a45cb5705a62b2a5c6cb8d16a1522659a8af915ca2d4c7be92d91651521e22f84a50825521601a803706e1520e561834f152152061a78ebea8ff3e1ca3ecae3168a2cf45848b4b28f629828f2cb3914f62b7c52e91e5160951ee04b8e70a7ff3e1c9ff547995c62d1459e8b09170a2d2aa36c14128d951de1378ac2a8eb20843e4547385b24a027a6cf4d16662d143728b4aa8e34d7c3da546f95024cc4567546d82721622a35cf670fb22ad2a34c8230ff5519e12f82570db551965408b51153a0bbc5408b3f171e2d42a31cf672811518640c87a6a8bf1ed45a8545d9f0e2ad43ed8b44a8b7050409c858aa8b33d9ca2a5457821603d2a2ad05d1569514e5858b3f19e62b92a28c4610a4d513e5998b4b1afa2d12a26cf272897389476f544995262a2c54a8f27150d511e40883a4a88b038407181110115510e5588ac9152e2c8c8208a5ca8832d3c5a58b4514fe4be459e52e7a5ce29caa0fd41f161550fe230844f0a7d50f66788b02a8235044576543b8ca23ddc54a818914f1501e3e89406878b0f241e287a6a8730bf48ae5437901a18c2a1acb511c332d4c57c8e19165150bea178a9ca8671f4459e5431a6062ccaa17cb5115022cd40c49302a85b466c54e5421a8322b8ca108b4aa8570c0c15b421b966627fc51e8b3d14fe086c54d542996a62c242e18b26a84f29045008a81166a2cfc6108a9ca84b2d3458285c31645508e20d8b02a8432d4c5848b45164e2cf48d58f26a83f2ca45728af9167e16546f2541d9672106c56f541ba81250663e8914ca82f2ca49118af8a82b29ec5978b4923362a5aa07cb430fae2d427bcd409281e3de2a09cb4526122ccaa08c5951639503e5dd89910f6650363e88b50a8170adc15e8301010d50265a994078fae2d127bcc7d11ef1501657f8b051afa2c0aa01c7d3166d50063e98b02a7ff2d2c5a78b0915c62cf45c28b44a7fb2a6c9fdc7d315294fe61758b8ea7ef1f4c5a153f59e9a33349f9c7d30c9a2cb29f8cb4327df1f4c5a753ed852a42229f5cf29058d4fa601c84831f1d4f9e14a86db0e1615f4890d2ad22414f9612d83aaa7c704dc05453e181ca3bbc01253df83120b9c0e753dd903242da9edc6a119f54f662ea8b0aa7af0e2c1c68b6aa7ab065417d82be82930524305812b016d4f4e0d587370cdd4f4637a8da6a08b0a2434b81fa982306b44c88bcd0cde13044c48b8b208a0b2c1638c25083e04a460853cf87c61632885d10b0a554f363d387a1049a0894351828aa7970ffc237849d07d94dae01c936726d522a628288a8a793157c9d953c78f5a0aea9e2c63d0d021a2434881b884870bd41378242996339746a08777196211129e1c551256d4f060c882be9b2705440a98d92a77f22d413853bd81fa1bca9ddc08123f93f1e7e383bc8487090c6ca53b98d121a1c31e86bca76f18f434886829fd70bd47f553b587c611ba9a9c63d26a54ece31e868f23914ec663186e5226d4ebe5308b4b1eea2c9a88fc54d223d4eb60b483dca757060c41253a98a523d1404253498d3a4d229bac04108624dd29a4c761269147ee3a691faa74f0d3c1dc53a5802e0ff29d1cc0f10a54e867c883daa73f09443d3539d828213649cdc25f00814e663228688a72f1d6c3ac8040a72b1ea43d0823105154e4e44a8852a723122c91f538f908e00729c6c8230ffd4e2e08c808689e71124279844c851f07ec0fc822d051d4e263ae8804a70f00e42088522a70b2b8c9c1c7d315b9332e17c80170f76332c05a5381845a0a329bfc5630b62149a9bec76126f71d8c0205379804a15cc0705377804a038a9bacc710a914dce2158546a2af176c8ab53719b9a025c6fb88450b2a165c2c98dbf03160d6a9b7c24f051943de8d890f6a6db0e7c3fe4dc79b8e1eca9b5c07d05714da63ce879104714d9e1b5836900714d962c4858701e2120c01c536392a6325c2b886b699af0edc66b82a09d93205476453618a9e14fa9afc2e505be292a9aeca5b05ee2b1a896c63b225a18c29adc5650d563a9a9accd5d1f35437e13790dea6af1d8c3fe535586c60d8401c53538d1e010a9a8c2b71c1a0af2982c2232609069616d81a5233d4a7e19691d2805300a494f52a580524a92955c02925554abe01492aea1fb00a487e515f8052457a7c7c0291f1d31c60148c708e3300a438c4ef780523bda2bec0290af92fc60148bf097d300a45f44bf380522fca010c0290041008e014802297db00a45f64039805200e25d4c02917514d3e15082a50ca2040c24c8852a69b062c327822305414d2e34a874f269310b43435347805216bc2d68038a68b020499bc1150a4d4c56119819ea6230ba488b530f846a0af25d8c0291761) (ReplayFast.packedGroup 6 0x58465e98ee4aa831d544079540893f161c2c4849f01e200e2b07d3030c9a1bb4aa1501196862cb454a901114f1583626a84d90d11582e3e995bea96b2cfc5408ae516162b3c4f08a62989b1f4ca5a8c4d2b7d5826ae48c292a11581e0ed8260aa87550c53f5605966629fc8cd8a9a8af320642bc4057812e015ab01d40116115806ae78af2abff1f4c56e8b3718162c0a989cb41158e4c4c53c55fd9a4e1f4ca49549ba9362cbaa1cc29506be50e2afdc5d9283557e67a695f50c9a2eec66689a512f657e453f8b3d16962d1456687231b8157e63e987e7173e57de2ca8af0abeb28fc59955f39316312cadf55f18fa22ccaaf7d53d0ca24c0ca6f8af5169e1654592553daa7a2ccaaf6c0f30bb6162aaf5c0651a894c6e1ca941aa24f0a541af9127263557a632b87aea86f1764a1b55e78e8e4fa2af2c5d72bc7506c3b4c6d92ad61da2af0d3f10f66262c4c88c4b1a8256fc3e995c88bf301242fc55dfaa92149aaeecb3d169629fc56695db8e524c82aeccd9d14c9575e5638b371f7229e2711d56b2442388a75ac7d51d6a2a0aaeacacd1dae0de416d88cd11ce4382ae9ca75227a2b0aa3dcaa1155a51ec55851e5a3ca2a5aa7cc7d529f151ee5528a4928f62abaac3caa1156a2aa45568aa31562561c55255d1923a35043ea95c8aaef55dc58454f7a9ee2b32ae7cb4b0b2a2c8aab6d56d1679573615e82b7060a021aae5c58d212203d21cac80907293b5e0d68ed6ab932cf45848b4b164e396c571550f87de53042c8950eab8f1f54ae2ca67237e2ab2ae1c12916d557062b192b6820304041df55bf968a2c849118af0ab7b17542c355bb8dce1de2adcd3671c5d56de03282bca5f32d1c59f92f9150156d64838982ab672ad4554859515450dfe556837f158956b609f95acab6304dc2a455af8fb22a8aad6c1370b154f369e686daa4631f643e88ab483db48c40f683daa443122491055ab84f208e290fc489243d56a67b39428ab4f2a741758aceab4b08bc1b955a3954656863ea8af6ab3f043407a559d8912175c2c3559b95762b349118ac0ab332ac43ed8b40a8472cdc56e8fe528461112acbd0f10cde305c0d9803cab2b008c18981f2ab272c046da8a589f333e64581559194ba50746b7558f8ef608743bb558d949e29b47f48abaab172cf4584958998162b8aac3c4ed0836488c6268444ab0b1f5455255839a82396aac0c7471001308e61189c2aaff2bbc5738cf115a1498608b9260aafb3efc512557b8faa2aa2abcc7d5154555de57e859515cd4e4e9c9818caaeb35140828e56a8ef51dc53a55739b6a298aab8c379157555be55e8db5149555b62ca8b1eaad71b6412c86deaad31f645555567aac61ca4ab2c7d91561558e3ec8aacaac32d5c3da555f8ebe3e826e8cdd1152155763f387d51cd9556e774864317ee48e42f787f300ba1b6c12a8040aab31d8c0db8688a8233d341f783e30b0e17649f894e10f66262c666944f0c9a5042aabc191056d55562ea853eaaa709f41eb55519b6a2982aa7c385153d55262c395490b1955363d989891a4e552c3ea8aa1154a33c4556554b96122cf46788ae2aa9304eca2b5547871e2ad2aa2cab506fe2b32aa1c1891535550614087a6aa7f17bc02054f1956a2d3c53f8acd05c60de4a78553d96622bb4a088e569ccf2b8c59e8b4f1612106c9af8edc8e67399c54747258e661ca43928b36aa772ce456f8c0b16091cce59c87331681532e6f98ab8a45b532c9165525aa4a4d82190c3a107360c82a9cc295033954dea6887f509b5532ea6594e507ca0f8ca95941aaa6b095c1288238aa575344a9555338b1e043c2de54cb87ca0f8c36f946716ce0cb42c7814129955386a6f94e115da2bcc6be8af0a9c3537ca708e57168635f45a45531969654be3e98b40a9a30e84a68552d84161b7aa95c58f2a530cac3d755278fa629e26e4cb35169a37245a955258bce0102a72c14129c9548e2f4952117da1fea9a1c7d313164d0c596432185220c843d755218bd214faa69c29529a5547e3e98ac686430ca41908238aa3b15fc36c84d90ed1546e65f90de9d2f3a5c54d4cd590163352a8cc57f0ff21b62a80c7d52a01545e1718b8ea9b7122ca6d551596522be454e8acf1232298aa89c5ab007154463d98b50aa1f54043d9898b18961f542898af6aa1b395c57b550b8232046c15e54e3808e538aa24d449152d54265a28ae316122cf47938b4aaa0f4d9c9ea550584be1feaa81c0f50b1d540672b8aa2a9fb0f1c1e48638a8b72acc3ed8b42a16f204485b4b9195ee2c2454d8b9114c148b6a2e945b29fa15fc9168141075a0504a6854ff9ec62ad2a7ed4dd28b553ee3ae8040a9f32b3454d94f7867e539aa7ac7d51d6953ce7d48f4f159553c659e8b4f171e29faa77c7d5156553b63ea8aaaa9d74d9c15c539f84be4e7a1e2c3c5057153a640a9108a9cf2ad45668b3d16963ee453f54e582720f8c2c754e380920eb2a70caed1cae2cc2a6fc9551776316c4c887b30a262bd2a6ec3e329b7535c2c754d995ee395c5a754d7821e04e407a54d586521ebaa69d2ad057953462f68040a99f086ca66c7d12953509c5a6545ba8b652a41f18587273a5322a65c4d90081532636e832d0b19531e0a08040a8b7516ca5454c596a2530e3e88b4ea8b70f8ca2d922d0082161c1f282c0a45b097c7d0922ca253)) (q (ReplayFast.packedGroup 6 0x54f65e78ed69cab11940ef8a7d0bd215fc1f083e52a7a3952aadc4ed15c55476a4f8b4aa8434d5419b4e5f960a2bf45698a6f157a37cc276826f1cbe2512799cadd1642379459b4c4d95422aa46f28aac94fb29f42f785ed245a077c1ca949908ca16042bf84ab07de3ccc2de8033022a046c62683e508261ac434c80411eee55aca2e914986320cd414a95f904364fec1a7951e989b1194255922d03be29f41ca8f330b7a17bc2f694990afe0fbc32b868d0d4e1a94020956b28ba58240128115023249ac12c8f550ffa1ef406e8c4c9e6729f42f683e10bde48b40ef8395293211942c085bf0b220fbc28d85af0a42102479986990d36556c1f2802500823de43b1880b0d12459c12a8f5501ba4524a2e5179a68229828a4cf4d066e0cf48bc864d229145e64aa8bbb128e26943f3960aa2932ccc57f8a570fce322c8bc4f33a93229f42048465268e14842d7851b03be17bc2f6922d072a16042bf85bf095616441f7942107ca100402087af0d6e557c14b830303223a6c15f8f5522ce0cf47999148a84345043d6952d08023d542df83ef0d6e01041038337067a4d548b39149061a037a8a4cf4d28fa526c8a487e694fb52640ef846509565794af485f914fa0f9420986992a3a506a53ed5e90bf20f84a4c81df07ca5084b0f8a7d2921587eaf48465268e10040ef94210d3600941f285210a365794a4c85bf245a2e5490f820b045208942fe813f026a0374afd9617a4622d345948b3515ca2b3c540934114c5582e5938ae31be62d2aafdc3db0f7e0f52a10d5e9080252647b68b67284157a6232857f07ca54f432e55e5a932077c232857f0cae1a34af28f6d0db2506aaf2c1df0d1a195ca4c84650afe5792a4cc1df245a5264403962aa933506c23281df0d3e12ac3559499082554e65508a6b15b63b5c55c550d84b20954344543581960f527bcc5ed0bde4d5c02041df83be50d4232859107de3de49f8950d0f66262c625960aa92f037418b4f79a86a57ea0efd43528ba1024200943507ca0f841f781df0d661af47bc8e67aab22ec20efc4650a3650d41f081df2a42506a0efd22d08ca16049a39141052a10242d385210b5e146c20094350b7e0fbc7aa95390bda2ec4a4b87552a8209ec103916704c20cdc0d0833d2bd21a5c0ef81e127e203943d98e671312349cb1255e9804a404406e94f32c3e4fbaa9cd41b286b0f94232857f07de487cab5865d008254e42f78591286a1f44a6c553988ca15fc1f2956b243e01042f79499972a4d1c105945888cb0f8c2328586937326e454d54238ad24ada8decdc114fd3dde40583db237a1ff2232c4651eed4fd604389a0a637179c2f580409cab17aca924a7d89b21d9a32ec5d70bb60102232d31b07c6163407890912c4e16fc1f2961914fa48b41f7962d22ce588c2f685e9008258dc32e84650d621a6cb0493f512022e7c3e9942288cb19747a6831907ca0fbca4c846108ca0ffc34c80392bea57e4103864d067a0ccc4aa8ccd052a54e462d897b27c6022c10d823901ba395413196170ef21c8cadf54998d6e00949ab87bd0f7e1ebc95e8295293226e49fa89252c4926e65718af714fe2ccc59389b914c119761f7865d08061a3435384072bd2009401c8327065e582411c82530ffa1ef43df92bd189958de2df83e507c20fbc2048401080a3d343d78039052a0c9c197963304ee1a6cb0382390fe605dc0f387c90ad25824a4d864d129a255c5fe88c7289234bca57d4af158d58b698d83e30b1a03c484896270b7e0f94b0c8a7d245a0fbcb1185ed0bd2202c3fe80412c6a4d5c390962d0d625824a0094031ce6106c9c1562dac5a067435b83ff2b5557deafb8b20ac6b0a541af82ff2c614c6e1f183e52c3248b498d8a7cac67081c35b87af064e54e411c8253049e1a22b18c333049a0f5ab17cadd14f22a545788c5914b558b632e84072b574d54ad58038ac4f0f8c1f296192c4e5172b15c5ed0bde1ff4b14c75500813dee01a8f7aac4f29f41f183e52c324244a0d95f38bda5786b098040aa7b55aca0d4a7d87c629f42c3541184724da43cf86369ad335a45274a7d94fa3dde1f183e52c32517253ec3e307ca58642c680f121220f84b1185ed0bd2176402095e114fa504420086b32ab21af253ec3e30b1a03c41f296192c4617a42ec90910bda0104a4b95e107c248b41f795410eaa459c7bb86950d2e1a240d0825527c6589c3d785732a7a009414a808b01ba53ccaf98b4f15c22bd453e8a9923062b2aaf9c7b32c3e57cab13c697191e0f8c2c680f107ca101401c96272bdd587e3d9898b131233345c5960f15fe35a452b55efac3e4da27bbd5e10b7e0f941f796292bde05dcb1583ff1eee2d3c3d992e59312349caa54f77aa7a3ddc5a18ae115ea4b945924f778f663ddca1e562b8072081c13d9627047158a6af0875507ca100420286b9007209dcb039627864e1ebab12c7d31f3157861f283e107de19742018409080e00e410396252bc21ebc3b18691064e4ee41278238ac4b081c32e827b04720c9caf4562387c60f94b0c941aac434ab4199561faa720ccaad5c2072b55587602081bb04c150f656e8b872879581e10396070471586e26584d90f4d586684892212ad60102b0bca97160a2bccb008dcd14b958568d58c0aac27201c7674e9f9d3e1b7a773c8071dcd1b5e3d685850dad) (ReplayFast.packedGroup 6 0x1502b3ac63f0916595c98b96738b1e043c8af4bc58dc62f12841c84b2105435eb0e934721ad594e0419652ac8b07b4a3553d982564f62a32c08d1b8d4f6609280b69bc3169cae04c6185c6299a32dc65908c107b6b22865b28361c3c8af81ed01e20a54956950b12460ce20f6d6452836457c388870f2cea19640f686a9298a03c43718cab1f4e262c64585910236544c40d8de118c251941bb967324d609341464c618fa22cf453f8c6116953786b3c87d127f22f2e1c28acc83db531407886e327b24d540f693650b1a1b3c2449421232e2e361cb804083db1aec2c881150b5e544c0f7881b0f6607b44c5898906ee0e641cb8c4b1716378452089df14022cfc5728a9d29462d34594804120b62e341638dfd096604ac5e5567b83622db26f0c7d11bc20b6454d53d98dc62d5c3da898b1312322c693967b2cfa2cfc5a98ae5159e2a741a7925326ca16fc8858af90b2a33c49ec8b9eacfb1b8c5ab967b0f6a26246208ea90b7e4d92754d2490fa22cf47548accacf71ed44c58c8b0b22544c6f0967996a62b3c9298a9c9bc31f4459e8ae316962c9c3948de0acef0d841158332aceb5914384941aace70f5c1ed815f062959c603e8316ac3b4d1c2c446a3a4361a8435185e90b7e5872b0dd61b15c55876b0e93f0accb25746c3561da87a59943d9561b95a2165456b4ca5a65a077c3328ca50d4606643519645045a59acb37921b2c361fccb0e566f874259b61d18040acd712145bc561b88ca486c09d961b2cd33b3c02056618bda42bab2fd65f06693296b2281df0cca32949969660accb1f4cb328b3d2ccf2b8c20d8b08accb26445e687d3167a361c53f56618d4659843fb83a107461ebc0209663865612142c74ca583be199499686a32c8a32940cc86a32c8a08b4737966107420e8c0208753090a1e9c264805aacc31194b2fc581243532962ec9513045a486c1d083a3194a0102b2ec90b0db5596e2e28cf0ac3b0664116890b08ca03ccb0e5645a83659140ef96598c7e595e24583ed0db2595626b8768aca74d1c2955651884e0fb2b27c5890b0e03c423f8038ac9b2d1470a8b4aac974d1c932c52b24ca148ab24d51308cf18dc2338634864b0c943d956478cca1196485846503314dae17e936aac8b506c35181df1cca18fc332964392162e52b20d51326c958fe93585bca3431d2c8d055138b52544ab1ec7d115c558ce1f38548ac4f12243a486d8ac3f169c291561785f22982afdc5230a5602042bd55e98b5a534aaf2d141268d21860bd81a710c1578e24280409cdf00dc73755a999660ce412b8210a90f14fc2ab80a2a7f32cf453f8b4f159a4fe454d437584660dd2916c2070862543a232c233066d077e23081df245a578c232913f9dd25172232c461290e1a6434d802508ca12ac8a485af0d1a0f8c0ef858f2bc644fc290851b01ea04bc06e8045008e0f941f093610b4e4d1c349922d2bca2e5411482252bf656a4b0b55e58d2652463b39490abc71184a43846509564524346869907ca0f8c0ef858f268e0f8434d86931d3e58cca48950f0ec2506aa43d22d08c2077ca438ee9100a0f8c3b091472a1e5172a99c0f30081543e02080f30b1d54065728b2921622d32a43d45907c6521c232950f268d521e23284ab03be16441f783e307ca3754a6c85ab007254b4a0c46578a7e155c7424461abca077c91684610cae0e546ea4657aa66579423284ab08c239541f283e303be37542c785ab2bc51186af284650b220fbca80922d08ca12acaf2865703be37541f084610b5600e41f1858f07ca16441f780f32a5a5384b0f880d0082503e3aa880088c3119425595e50cae077c6ea85ab07c6163c2098461290e0f942c883ef2a6603d4023812f0c72503c7b48768aa67119425595e503be37542d5803907c6543e1f295e88caf543c1f195e503be1194255922d0cae0e54a99465788ca12ac0ef95e52c4e0f8ca878e550cae163c08795e2ac77043c2c75639871e450a886d10d007158b65378d9d1601543eb1384652bca543aa80d4d92a0253baa07d4d92a02503ab13d5e503be1194255922d2c4e58b41ca83e32a6558de57584ed15a158b632b95e503be1194255859107de0f8c2c7810f007254b4a6c87d32c1158ae95682952b99589e23284ab07c6077c2c7810f0cae57a401c5625835a29b2b04cb431cae2bc2af2c1df08ca164491683ef0a3616bc29093470b4e5824af287ff243620143df872108120f849b0962507c610042c786b7227e03d40238045025e1d9406f8b950046089411381f30342589c5848ae3167a302c61495c8ac4f53b4a5e866f12b63334645864d0fc25572b12d60903be10241f093612bca48b44028721243610041f783e307ca163c74f8f4d2c4a1f4c5848ae3167a3af45995625965a2b7459b8ebd1605588e4608d2eabc703d402395e2ac43082c5ca560ba9a60a541139620ac131024b059608ac3f1d4c400879b09b5582e91695e503be486ab04c4010d6557a6a96941aabcb11949a3941b07ca0f8ca969458a933082c0ce828726aa08e28a4c68d0d32104a72ac69f0d56104a53ec2290dbd077e0ef84650b0215fc255922d07de526453e85d50bd2179c2f58e552bca1a94358869907ca01043b494630b7a045408d926b22920934afd55e59caa29f42f385e903be5264232857f0956104c32b868d2bc5))) (q (q (ReplayFast.packedGroup 6 0x28044ef8a410eda5144371870d0afa2f5c08c8af90f66262c4b68da7153a05dc98c56bd8b565aee2be9450ad73194462383a8a03f050480f56b784ae0cd2b5ac1df09615ace46982ccad63081c199461f87b60f5c30d816505a200843dc861f08d95abe66684609f4315f43a58fa0ad5b4d541cb83daad570bec0c881f2ad530bac88554c380aa01443084107a836041ca61514f8e1a15f42459347229d041e0f681072be15a9e5e98672820f51ac08387d1167a1ecc4c58991199a2f3423096838916594407885af0b1928762d39682809f01540278a1d0836112ab52c41b1f2d5a169aa9690820f041ca614d4f8a065a12083c6bf03da041c357876d0fa2277451e8b3315c62bdc6a783f51b5e1ecc110898b18962edcaba849b1ff95a8e0d9866ea6631c3499856a186ca0644a4ac295056d353e6a79494a81700cc14a83650322502a2e7c12d0b9d13ce37686ff0fca28c44eb8add15e20fd42cf91b717322124489801909e5542e084858883cf0464a8581e70571317e0bb8c5ea723191c9c84c73903231cab28c64709160fb46de8f8eac3f191c245892aac2f1f545505499966652565718d1315ed5146323848b2c4e4684a87534d81e2163a890c295224200e281cc50320714cc61b282850416064411c53218c122e6425a891319b9473e28890ec820f041ca614eb98c8e3ae26a3c02b173224546a34dab8e72473a6a3cb6b09e236aa66ecb6b09e2052c306410783da041caf84bd7a68e4d920b1c64709165942083d41b02c6041c386857d03da1ae410e905d268e1b8c1c485cc8c3f2f5c23045cd9506466c533438981e232aa10ed3472ca6020ca284107a866506c0b1932103be08740f686b90fd61db408383af28d61f643e889dd147a29fc1c48a9b2a860bbc8cd87b5131633346698651269a0a94150849902060d6a1c4cc432c2e187a083c6bf0fa22e844ee8a3d14fe2b349988991179a351c0838a9b2a863372083ca7f159a4cc44ca88431326251c17a8a3d13fe277414c85cd188629846ed815321160ee40838388a643077c0f690230d7108760f686b92836058c3f5821d28651fae38584830a02102c2d684b0843b506c0b185bf043a1c349a3961d0b6e353c230852a843b07b4a0d81630b7e51ac3e887eb14fe4c84566821d0e921d2c020839901e6587ca4c961c843b4d542df821d2d424d94143820b29295a86a4c9346ad3f014402983bcad3b0ef4956829506ee5a4210ec5bf255a0a5498b93470416087436e56958b4e4c5a0b1c163286533768cd82f52662262c6668cd305420eec328834d09323ff22e5c4b50cd908762c1833882c707b4af885cb043a058cb4a8cdd2af95a560f686b90fa21ecc1718991179a27fc4ee843b260b30446c3461fac3e0ddc5c74389931231043ec899510861fc498287391381058e171941b03da1ae4282968502c6176c2eb968f0712187ab0fd367052a587c5bb461fa8d61f44566804110324d543a58281072e187c1ed568f8fa228f21c4c76d1e760ebc3da8991179a5a4c4c58ccd19fa1afc1c4416383da1ed44c88c9d28361ae4b4a968f0f6a26445e685052d0a1f440b18accad374ab414a9691866a587e19980f12c3d5a3e79d87b5075e26445e696931316333467e85052d0a1afc3b683898fa20e2454d85cd171d4ce64c98947131633340a993390c221244326421d843a50cab42c70b03be40e282ad48d1731087610e85cb8fa229fa10ec7b30b965a440f686b905c60872382c4f10c2108764c8898b199a327421d87d1147a2bdc59387051176061c10e91849293191c4a4470593222f346a396931316333467e8c4b0b86171c2e490552d0a217a2e5c7b303da1ae428296910b7e506c4c58991199a32745e684610e0a40e4b4787d11a8e058c56685cd05ea172a0b1cd9f02c5351e0d5873b0cdd17361bb9545052a4ab419983350416066c2db82bc8b9726445e696931316333467e89951086312c2df93051a8e2c242e58af716125a642e691af17354c164ca884313163334982569995ee0fdca6c969789361932b47c5052d2a0bd417c8a112d1e280ab4ac053009e06b40e841638a0a20640b1870d2211058e01c81632c91587e1058038a0731c2c24189698b5212c2382c991179a5a4c4c58ccd19fa327466985bf0d7e1db481c87d115362bdcaa182ef12d20e248cd90370ca21c8439c8acd0932587c38285cd16115a4e00980110ce540e650482ef20715a460f695f0ad1f15b49ee568d890612c26a3c5531a8d5a1660781a6ac3f206428285532d0a18c43869512a047157cb0f446187de380423049c1973227048118b6aad17089c0cd5305a60a22ea6a3c989171626445e681ad0ce6351c16650558b9241520d3c1a7083e19caa46c3f70dfe19329a7d007220f054430844bd897a11e24b4c18905de1ed44c58ccd13222f34669919b21b64d34883438983120bbc3da898b199a19448cd849913222f3464e9037132a210c669934f0e721c141c4930529191c16177844112d24d34382534f83120bbc3da898b199a26445e68cd32336436c1dd9107a69e441c1525689825e5a1e0848166a533169c94c5685903214142a985d52212544c31852f783124bdab41c54b0a455a066ce8a66acff2754336567d96822c847f28776acf3176c2c456458faa2ada0f6c1ed2c8a52b22a0c5d50aa6) (ReplayFast.packedGroup 6 0x312c6458461188622ba499d2c9268d22be57c859523d20cf45e382be8ba353143d985ff0062002c5a681ed166a2d4c37a8b3f13be2904a6286b503821acc4c589911312264c6668c4b1916334c72e8bcd1a4e33246e48caf08c233dc5858933153a062c72383af1eb6298c17888dd127a305c4578af90b4e157c2928065249a17446da4f5b96a60c1c0b2856d003e03947ad902315f13d6e0328a9d0a2a1f8ca518c089267002c5a981ed166a00c45a6898b199a32bc0bb86b51266002c67b8b0b16a607b459a8b3f00622d344c58ccd195e05dc23089951086264c66489891a4e26445e68e5d0bfe1bd450089df14825314359843b0d6a0704567881d0faa41f455b8af9291a305c7ad8a6305ee23bc86085350a660254048912d258a0604887512d909e2e6422089130e5a13bc89d50c18bfe10ec2df8f7d042a35ac0a2964891df167c4774f7d909e2e6449a88490ba200749ec4f5b860215b400f8f5b0b7e14d4299808d082a48f40714f5b8ada0c0430f92ae99ef07b40058b351316333423080311efa1aca49ed1b70fc632ea457c937127a2e6445784910eee33dc3be4e47953a277c5208acf2b4e0d3c9298c09092e0414288907292670bec428cd191ecd002e0f6800b2be1173e01e8f9b2181002ea6287b30062002c2e792490fa226246208991179a2cf4a148b090e5233bc7ad8dc28fdb11840b145cf83da00c435994c50f66262c66684612259150620093ba88bf156c79b400b83da57c4a19803103da531435987d100161ecc5a58729132226245e68c411a4e33d467787f1082a117c723810688bf17542a9853e801700c40f694c50d662144005408b8c66117c811400ba98a1ecc0188f3b0fa22d2c3948a3d13ba002c0f694c50d661ad44c58991131233346258e5d179a2e2c2308cf519de105425f92f51536150408396990a621fb42ff830702ca15b400f80e508da019404584dd0a2a03ecac789308b4724cc2d14541947a27fc2ff852f0a82023492381b30b9d4bd62df92f48fdb298417287eca5eb0bec3ec8ab51afe3462428c8510f65491e16c82c8801707b401886b3298a002caf887d10f66262c4c48ccd1882118489694291d5144b60b19406801700c440e81ed298a1acc005907d2be21f445668a9b10a2354283ec55f0b4e378487f85230106117c896400b8062002c2df94c50f6626246208ea8801750cc0f695f120fa00c40f686b31e76002c98b9406801753142c89513042a491c08387b31cae262c4c8898900160fdc6258e5d179a310428a96931b5649243e88729217233bc5668a9b24ae416c03b884f104a06bc2205247a98a1ecc4c88989179a31045c592490fa233d45668a9b082a0bac2a08ea9011a1fb63f682c8a0fb41f4a35522594921f54530507d83da00c4a6286b50f66262c6258f3b20fa467698b941aa0fb0a542c885a92a26145495681912b6d3df60b1941a9aff064466ed5132c9d187e2d484ff0c61041e3e88b08806307b40838b3516a22d4c30f86af00621ecc4c58ccd08c23d9c5a88b35167e2d4c5728b290f66262c625922515f22d4c5a887b313222f3466e4d358f4e41f436e4987a946169cae092468063187c08380310d5e2b9459f85d516162d442df83248c3f041c5a9861f1ecd21464c58ccd08c2408a30fc1ed020e2a045a98b51130e187c5948d3510a134f697a8f2e9a6b35fc59a4cddad065062428c0310b7e07b40838b35167e2d4457c85950f66262c4c98ccd128e11843e9860b168e214454e82ef233921463d98993128e26246938b8b13222f344c58c4b10a203c4b284851852a0d7c4288299075e16fc6598377072e0b8c0d68041059a179c09092c71615187e4c3810703da1ae45a9803116a2175c2ed88190a0a01041408cdd15022cd430f942c99bb0a043718f7d0e96518230fc5d70bb601041cb8b35052a0d7cb18861f1a6a10544c88bcd1ee1261e0f686b90876041c5408b53006216fc59a8b3f16a2277c520876d159e34f4a3782f51286262c4c88ccd19a62f34230907f19ba2ca4b5d942f14c6310c4c38a9ca85f376c0a985990b3650bc30756bb8b7e277c5208af9291a165493c8609285f2e6448984f10972172a66ecb5128de262c5678b532046175c2ed80410eda2be4a0c8d4f19ba4ab4b5d4cdd966a334c5408b5105ea28044ef8a41153a50bc66e896cad770a546a7820d067244842c280f11f4100c60838b5300623d9a98cc567256d491e1728a628063041c5a996bf020e2d4c0188af9268e5b04a0c40318b22041c0188b5303da2d44a51919d966a2d443d9898b153a484c57286af1502466c0c487e118dd00c60838b5303da2cd45a880311aff2cfc3d9898b132233345e684610fa65a0c5a34031820e2d4cb5f810715f24c641af8b5303da2cd45a88591233a2ca43d9898b189600c416882e315021abc5728d7f1b5d00c608381ed166a2d4492386af15ca0fd4018524783da041c5a886b908762cfc59a87b3150226445e68a0113be29046088f70a33b2d4cb5e94188e0b213c5cc84411226052c3824cdd831246720d3c84f1732491c47c8825122633742e281a6a633041c5a993192d763d9ab60c70d28a15aeeb608b530fa62d1c08d96baa63307b408393192d832d4cb5fd31728314c665a98acf166a2d44a5b87d526322ada69ec1071a7a2d4298cc59116a6)) (q (ReplayFast.packedGroup 6 0x28c44fc89d7158e2c8456e93a71b2249ec0d98d5eaa172cac6788afea86f302c568516987d639aa5dbcb2d15e22edc56e44678a0a176423394370ada542c8b456198bd257c4b30921b0eaa579e020955f8bd254d609e81392c66163aa8cc03128b950be59b89d7158e2c8453c8a5b20fe50baa30cb3d15ee305c59986ef147a27fc4ee8ae32932552c20d8c0b07ea1bc42e28673048e55d45cd4c99958e2c8452d8b6582a6490a0f3c33f2d5100c6005874703ce1e44018800b2bd21fec2f68c988daf0c1c1ee40318016079c3c880311d9e1d1c5d887fa8b9b03c42d78caa8063079c3c8800b0e8e2d942e681e70dc600c43d9898b199a1b5cad987d529e21abca4c45cda8c2079c2be800b0e8e1e44af886e3006254642df954d0d5e17343ea94f08b9b173455555198b1203bca64cc39266151860f3857d0dc600c42c885af0daf1b5c3d9898b1916312c666949927b25184a7687e72a322edc14f8a88a66353242c441e783ce002c99892f50bde17b49a3857f2abe0102998d3170f6626445e681e703be16bc998965116794cc60ef81e726621ecc2d78991179a5944a5e5519999a53b432787d50fc2497454154c9a8ae14aa36bc6af0dad4cc60f3923dac424d1c97a51dda94a17b428347eb806a00dc8ee41e780161d1c91e95f10fd6079c35787b31312349ca3793d9294a16fc99854a58e8e1feaa30cc4b0a2a55e291ec7eb03ce1abc00587b31312349c9ec923d243616fc2f4946f26634cc49b4ccf116794cc667894bca5eb191c2459618a47b002c3f587f723af536c98b47eb80163434018800b0e8e1fac3fe87472c912d962ec87fa8fd71d1c40696210fd62d94a3080f123ae48f25b2c7471c522d948ebc20d1762486a3f5c7f728a1079e00586b903ce1fac9c88747101e57a488484fb193353243fe47eb9a1a002a0f3c03103ce1b5ea7887d5294a2a0c6c08a9e83cf00c40f3800b0e8e1faca3080f10dae17b464c800b0dae17bc2f687470fee475c91ec6db0f5a0cea8ebc20d00811fae00587472a2638a43f59661193359bc3fe47eb80161d1c3f580350906579c36e87ad253e597a3f5c00b007203c436b87f70afe5a443d68f688daf002c90d8c992cdd079e00596210e8e06741b681e72cc21fec3fe85ef2a6a01020f3c00b247a39bcb10836d033a4da41048bb1262d05b636b921a8063002c3a3816d03ce1e442be870d0e1616bc83e803107ca0f8c8eb41e782da077c0f387eb20fb00ccb2947eb8d5e077c00587eb006e120c2d6946120f91fae01c828526621d1c3f5822917291fae0c88239041206fc3f582bd09163e2a3f5c081004607cc1568d1c83cf05b435c87eb03ce087610e803883cf002c0b681df0e8e588495581e70ffa1fec3239518a5575afc29541e780161d1c0f3921b1d73191c4d641e780161fdca6d416d80163ae43c8816d0e8e57a43fe9661299105b600592f50e8e3ae43c895f10f662624693898b19163334385870d0afa1b8c95586af0ae65a340f394992d060cf4b5f95f128de1ff43fd91d30b7e17bc29a808d2d7605b408e85850c8e1b82b5dc3012d760382b5fc48b2a91079e386857d0f221d1c0f387fd0ff615fcb5ed1d30dc15aee0f482bead1b1d1cb4d9649874653443fd52ab80161d1c75c87910e1a4aacb2456838fce59c63ea95b2ac93191c24591d7a3ae1b82af8c5e90ff54aae385870d0afa0a541b3819b255659c415e51dda3ba00e2af4c39f0bde2002a64c39d008151beac28b089d73002c3a38eb8a8c3077c3a3803909065a34a64879b0ff950ceb108038a85b0e6c400858116ed4f66b0b8ae283cf046c3d681e6a3bb120c8ee4c379f7e30dc83f8c1721d94a7e3fb929f0b1d4bd6005923d8e8e176440687faa25b2f3472e872d0cde08f43bc510f854a192c28b50d18e5a1dbc8688b6a93ef01bc4fb50c18242055a83ed5490a553c4e32789f70c99168e3da898b189633346d2864d0316168a723c84d11ed248e16f83831c99168e1fb89f70056168c82d48af97a633ba428c9b10fe117462b3852283db1ca4327894d199a2ff44bd866d1e261dda018c0f112464482005d4c50f66002c0f68031298a2cd45a68b53167e174459486b50d6622bc4288a9d178e2be44c58991131233345e68d2708c21f5455b941b02c6391c5854f5b9e520b2a723c64709160fb420a85330cda16fc3908cf792562f5a5e3c6f50b2a1ecc9e8898b1896322c28a829f0fcd21465a68b3516a6531417d93d102ee2142457c00b0ba22ca40188b4d03da2cd45a986f513be2904a6286b308762b3c4578a9d2b4e35446d2898b031633346458dc924a616542cc859b1e5d24d647a83f8915f002c2e88b2900622d340f68b3516a62cfca6286b30d6a07044578a6302a61ecc17b93d11316264c0bb8ccd199211843ea8ab7126a2c2c5e38af924860194af4852a978f1ecc4c58ccd02a61bd417b89951086227c4c48d27171626445e68e5d1402277c520859511de523460b8ddb0b8a42fa49ac7b31316333464581530dea0bdc4ca8843113e264c4a38cc9132239744ef8a41087614bc49a8af90a9a14a486380650b2202e48f49339003a0d4c86a493585ee1bd42ca88ef291a376c4278853096e24d442585d3127b00740a448af8016174459481ed166a2d4c0188b4d298a1acc35a83010f664f444c58177199a) (ReplayFast.packedGroup 6 0x1e4c4ee89ff167a2b3457b8b2714fe5a6429a927927a622ec60b809f1735069e23382650d5e06ac3c281a705325464b2f800b2c320c643e987b3132a210c4c48d2713222f344c58c4b199a1e4c4ee89ff147a2cf45668af7164e29fcb4c82f527a622ec6ce8c170e4220041bb91af13811e4e3e98b0888cf0994357843b0f6600c4b1942658356002c3c287b31312349c4c88d412c3200c4746965f0062002c3c2961903561ecc4c88d411312349c7468bcd13163334a3041ab834e1e14a8c800b035617642d38c69253257042c380f301e21ae40b386370f261e1c24e8801255a00e41968191282106ae0d5800b0f0a54640d382952c32119c35782652cbd13ce04f89d484cb1ecc4c58993199a33242308c43062e3e544d087d304c9119e35c87b31316264c6668cc92cbe1184afd93470b5a1f4c0c896a129a60b44180826580ca5b020d5c00b0f0a069cb0c951900621db45968b37146227e44eb8ac716422c0c5a287b3131626444c98ccd179a33244a3846108ce10ec3578c4314f250bc9ae8a5b20fe17142e0815304ca16442cc859b0a562e640328b6b016606ac298867284cb054c4c58ccd20fe26544218993128e4ce430884f11222244c2208b9904ca0532233cb030d7257ec9a385ad03225a84a6982d10602019464c41a780161e14b0c80310eda30dc23385bf0bb213cc21d86af034e1ecc4c989472afa5b3c4c544f380161e1461b84670bb216fcb0c80310eda28a2233cc3700161e14018876d09e61abc873898b0f36119c2c8940b2d911e6e3c284f30d5e10ec61b800b2c3200c43b6879b034f1f4c59990e71326251c4c48d2713222f3464e898b19a633347d487d32c1e27744ff8a3d167a2b3457b8b2715362c2453f969914164f4c73a8c1700de144403b81a68f37439c4c5876d14625b3a279cc3700161e14b0c80310eda1ae40e0879b0bfe13ccb2f91230fa62b8a891c7b31316484c66687d313ba28f457b8dafa9325a641fa86f12aea24c2279cb2d166e2a5451889d715e22b7458187b31b5e0fd420d898b1322062cb049575199a312c6a08d1321ee13cc4984e8d965a2cdc5908af115ba2c0ca49841b07ea448c3009608986f30dc3578e8c986f002c3c29619006246642ec85a70b0e0f8c61b8b45152a2b1c1a796a8a333002c3c2961900621ecc3cd85bf25ca50f23cdc00b0f0a5864018879b186f1f4c5668a9b05d659423cdc7b3132a210c4c48b8b13222f344c58ccd165a2cdc5a28a95158e2c8456e8b0318160bac3908d3110020ddcb5d85c12c911e16a8c831900621db4005880d0f0a16fc2f4919905321e6c3d9898b132226244c98995199a2f346938947108655f4a85843b0d5e30dc3e989dd13fe2cf45998acd15ee2c9c584969914fe49e429a82f527a6305c45d8b992b86270245dc6f1117530de3d98993128e26246938991179a262c6258ccd165a2cdc5a28ac716422bc453c8b032bee523417a8c370a29542e3d989891a4e26445e6898b199a50f4a30950b15b11e6e14a800b0fee17a42f785ed0f22077c3cd880d0f5e0fac02091cf2bf612c4357821d255a081caf751cf8b0257928ccc00b0f0a17a42df880d00621db48cc87b3131626444c48993199a334c5e68d27128e55f4514843b0d5e3ea4b6787d313ba2cf45998acd15ee2c9c54d8b092d3229fcb078e751416305c8e756cf968a2a544fc89d7158e2bc4afb896c94531ecc4c48d27131650f4514961b2aee1f4c9b4519980161e142f485bf0062143c3d9898b2d9a10ec357940b1f5233345968b45152a28c44eb8a79287641fc69ed19903121bfc69e56cdad764b963e992e4ad97302c20d8ee50e6a5a9ab5dc9891a4e524a3c2c0310f0a10ec35787b32c66597c4c88bcd0d5e10eca6cc7d313ba27fc51e8b3d159a536453f563393222f345968b37146227e44eb8ac714f2536616f93049d1b00c4746940ba1ce26445e6965f0fa62cf454d8a7f1b3a1b048cd4e8d968a2a545dbcac7069e40423c2c00b2a321e143c881df101a00c435c94d91d1a58cc3d9940b131626444c48ccd18962f3469396bb176e597ca30d2132aee1f4ca308b26976f57dc5db56bb97863cb42c4858707420cb4020847d224158ce00596332bf53a36a6c800b2a321e1440680310eda2d5c3da898b1d1a28a4afb96512c672f0c79683a12cd60102afbd5f716893a36005951916ae536401885890b0e03cc1f38e8d2ca258cab29c7d315355946b5d87b4ac672cb45a28a95158e0bac3d98d312ca53a36b198e8d0a7d536601885912ca21ecc4c58c4b176e597c909c7d315ee2b8c1fa94d8945328a490996c9968a2a5451889f913ae2b1c4b68af09453274c51489f516662bb4561896d1521484e3e98af724262b8ab28c6b90f22077c3c2800b101a546401893470b5a0854b2887b313263324b2981912d42534c16883012d8f0194b62d6bf2d871f4cb60cacd164e2c245b28a60ad7f32645815653932a210c4c48d27171626445e6898b199a20345ab96532d771f4c4ee8a3d167a2b8c584968d93222f3420d867318161cd44c48d2717a63922b29cb3716062b74b29841b0ce60b0c724565f8fa62ccab29cb371606305cb2456518b5a4d1c35c800b17863cb41bb83a12ca24eec0c894d3252f147494b565196ae1ed44c48b8b00160b240469374ac932cb459b8b45152a)))) (q (q (q (ReplayFast.packedGroup 6 0x10745e9437184be557c5f692b90081022e3d9808b167a002c35c8811159a2ad451e89ff13ba00c4359899113122f345c58d2706e22c2460b91f086e326245c58991179a2cf42a995210a861054046866d0e4220141bb8e82811752f4a2e800b0d72204404580310d6640143d987210bfe10ec9478991179a154c66c952084532ea41148370a51f26246938b8b13222f3472e898b191633343ea9693155627145588a0d15462a7c7368aa5225a523460b82df23da0e0c419891509de1df413683b1217e167caae500580161ae44089005251e1eca972c133027a038a947c8051312349c5c58991179a0ddc3ea9693138a283454f8aa5182e47b2802c031200a1aca42cc98917161f547418a9e8d73517435c87210f66262c4c88ccd179a216459e8b330cda11848cc5213a2a21be46d391dd84321de28ccc4151291442610f83588d7300c441186b91bb344240054bb585f653aa42cc0311046022c3d9898b075e33346258c8b0faa2aac4e28ab1141a2aa455195b327a22f1ca4685152aba087c2e7c10306b103a62418bb48117517401886b301d2169c634855f0b9e04bc04545cf8b4e5322074c50f0d7200c4359843b0d6a07040058823075e40146ec8b4b167a2ad487380e90b12161c24188050e421d7c020811f01de00e410a806a81d32cf48028ab516960ebc287843b03824d1c10a91090e421d7c020811f00d72c2459387b313222f34599866d083a3974809866f131228f44ff89dd1bce06cc5e98f290b9e1104074889111e221641fc806b031a50c2884d0e71009376600580310d6a1acc35c882322123764a5e512385060f526ecd005262e20143af8041268e085408f8721075e07043d98991131239745e68d271bb21b8c3ea866f1562283455281b30ef2565c9474dd98b22262c645955d067a33349a3828303be376436a823902ee527c65794ec9bb326445e687210c8e3762884c82321cf0e7483fc39f00814016a1f81629ba70e74af346b98d7251726d7c01f1ba534f6a098b4a8d7300c400584890d7234f46d7871f16f640144088e6ea00b002c3ae8f95808e52ac4024daf895e161a69ec48900161d74652c6470db11dfe57b8d1715351ae6244800b008e2dec2c7816d8b5e03d2018c00b02da32945a780310d722ec2018c00b0062329469e877f0062002c6d78ca49ceb1d541ce8800994b05b4a6049a188361a8e76b8bcf1b0d05b6018800b134232942f685ef02da1a8c73a4ecd9d9a01020b6c16d00813a367a2852b00fe15ea73ad66900151a8e00587f70d45329601889a1001639d469e877f8c8232943bf966f100139d60058031134236beb308d3d8f2219046524cf78e2a1c64078961c993318fcb1349a18016268401886a10bd216fcaa647eb8c7e1d1c38487eb23ba1b6c9e691092a82083a61bc5890c6e3076097810901e930460cb93472bf52686005921b0062196c00589a128b928b6095931e94532bbcb128d6893431d1c384879e92270bd469f9005204a05ec81a48bb8b1214ac09c94568f3f18fca3386db24c619923c4c35f28724e8235cc16d27ed00c6018800b0d721e245d893f102db05b43c88ece82db08343aa83a1234205b436e47898016486c00586b907420e8c02087892cc11e6e244821d2c762dea3cac48919ed1e2601886b9169e1e44a2893f68d7300c4a6045799b6a048437942658b8a3ca210ec57d2c4d06ae2df8608834f16442c64031806257d40d5800b034e203cb0c8031043a1764a8c839b04ca15e435787b313222f343ca4265901e20043908b3716061ecc4c88bcd04ca302c53c86af15b915e62ec880f242616442bc87870ff508760d3800b2a320e6c0d5880f0f66264c4a389891a4e26445e69619006208743c987890d7210ec3ca85bf2afa1f4c4ee89ff167a29fc29982e318211e5640787d3167a099453f47898f260e6c40786af03de484cab6961b19e23074605421d8f66264c4a389891a4e26445e68d411316312c666880f0eda2cdc51889d715e22c0c5a28b212bee56fc746948d0a2a0fd43578c1714f241fc13285bf0c164bb430441ab834e002ca8c839b043a06ac40787d3167a29fc3d98991179a09942f685ef2cd109966cf8800843b06ac00581a7101e586435787b3132235045e684672a320e6c3e989dd167a2b8c5848c0b08361c8439a8673100216fcb0841ab8016069c407961900622cdc58181ab0bb2169c94c858715ba0f8c3d98991179a302c39095e910020e6c99841ab8062002c0d3880f168a2cb428787b31316333423081ab0d7210eca2e839b04ca0d7ca1c8b771dea0f6c3ca87890f3e0a1c400942d043a1e162c284b084cb1ecc4c58ccd14f241fc4eb8a31152a50ec1778d3c8357002c0d3880f0062586458187b313222f3459b86af15ba302c390945d073620042df96ba834f0994b2f8265034e1ae421d87b313222f34a6c41a784ca002c0d385ff0f0a06acb0c86af0f66262c90989911a82333423387d313ba2bdc6d78ae288cf28b40278a1484cb002c3c281ab2c3200c43b687e9165a2cdc51889f913ae2b1c5788b030f662d144c5899113120b7c6668bcd1a4e523460b826515ba1abc9828a7884cb106c60583f51a2619cc12387412aea1c0499341a780161e140d596190f66262c4c88989132633345e68d27128e09943578467034e597c2df87d32afa) (ReplayFast.packedGroup 6 0xabe6a482af28b954e63928723168d0abea3586b7080251ac01386b70aca310c2948523268e51343238d1d29b6122cb2b82ad055e163c11887c91dea0f54410544d8b4e15842914d499a925172909caf1289a2b426a4d55f004e3524352865b2c6654e440487fb0eba484aaa6c41b035a5532a9ec1ad0cea54f456456338f3e352290cc4ed04de486433a513d94e644f456055e5abca2a8aa26caeb289a2b9ab08cedb155d45668ac866caabf557ca2e543192fa50c2aafcd490cb651acb3a4d499a925844aaf9454ac2335247b3955f804e51ac6ecd5190f7a1ffc6ec87fb2abe34cc9cd55d58ab23cda8cac3f515c93526a3580271a9217fcaea8ab513ba28f45a58b3315ee2c24a2a88090ff61c844988ae30d6215ac53f9195159a583ea9e8d9c92630fd46058ebd12b61be437b8930abab53b46a4802728d657543588f6710121fec390949f0dea55e43ea8aa51dd62a82aeacd4928d6009c35b856b1ece20248ca87fb0e421f545588e6d14ce463c54f4d49a8d6009c6a48b3315ee355c35895d528b9355e5938b09169628f44ff89dd15c60fd420d84ed1876572475785c10b8a240447f8ccd17fa2fec3268c0b0442355aaeacd49164e2ccca358b4b156a009c53f94552bce57526a4d45d28d6009c6a486b10faa2a8c5508aab07ea561aaf7cb0515fa2b4c57386f525b135263e8946b004e1f544e28ab114ce2adc4f38aab1cda2aa4ad981ad2bce2a7c16d95e9119a25746a48d9cabd30b6c13788e712fa268c6ae8dc11d4a47a48b2872d06a63e6aaf3c80b0ffe1fec1ce839f29f557965798a6d227a2aeaaebc7d1167d571eab18b3ea8d7009ca2e8d2b28d652b2ae1ccbf1dad565e705895aaa9b35bc04b82e12d6624b2680c3f505720adc03281771a015466a8c8542a8d7009ca2e8d2b28d5550655687d51679542e5fa950b26c124c662589310a250e3e1c78aa2926324c428b55398aaa333ca8cc53f2a170f9c95954f1966e53ae3e98b3ca95723344ae94aaa9b32ad45718a7f13422b32a55cc0b2a715266116823307b537663fd8dd90ffd05e60bc8800926304144985493a51e57a26eccdd917a94ace2c392b30b1d518604b82e10595515e1bc9040a87f14544fbc07713ed50f644c818c804f009ca60543b9b822a12a18cab114ce370454f542f952a34fc563542d96722b2476b8a7aa8272c0c5dc8a5aa8232c840a98a5aa817190473553f797aa1ffa9ebcaab26122ac29d0c2df158d4da6580872316092d965548a9f154a2d94524535d8a2a2a8a99cc047090a540a086c233021a00e25c7caad1562299c54f826f171d4c9e27284bf0c114c1624b9696a5db2d0453c8fe7158d3b6e76d95d6863b0c743ea9478a58f135c26983eca51f011c0228764804f009ca2e4c61808e52aa18ecaad15622a845528b85155d05e62d388ba804f009c18e81790e4231820bcc0270e420c74ae3408ba2be1b242d5928e804f002c0bc80270cb6201404585ab262d4ae635995130b0d34163ae8d04863b009c0bc865b063a544c98b5157aa26455c2c3528f81de162a6ecc4d725712e7621392be82f305e4a2e479fa62e39bc1b84179804e1e7c35481790e422e746304dd3a37e29fa630ca7f237e2cf25cec02702f21e7c35487212b8d2e3e8c28a6690c7089c5ca479f804e196c01886bb063a0dc21c6c11f00810dc624593172ce64e4218ec193203105e6a2e80270cb600c43cf86bb18c20dc4018879f14fe0b8c59e81ad0d762ad45938a3d13fe277457b87b3173a53c45c7898b132226244c9899516120ebc1c6838b18962f345c58d27128e0b2c04e8c170ce64f5c4ea831d1ba6218c0bc90069ba706b41718b8b05960274693838b071a361c18e89d50a6221849634c618c7e374a3cfc3710062009c3548dd90f3e2b8c59e8b0908362c9c51e89dd0f66371c4c88989013e02745e68d2726d217047514371a8ba009c0188371251e1aa45ce87b31326251c9769671075e571c3ea912b18c2279c5568ab1141a2a948308f2aa5db00c494780270d52002c411880106ee31863ea8aad14ce31845c74b9d8f3e10ac7188b9ca51f5174013865b006237643cf9213887225223cfc00b0ff61e7c4114dd98c7e012424486b3041e1b821b8c00b006251a41b88dd8a00b28341ac4dd399b241a422b897299b316bc9a3915f2032089c36d4ba99e56302a3cfcdd31e590dc600580270cb6011c99885af06e22012359c48912550dc6a2e808ba2be1e7a035d01928b9009e00587e9011601ac2ff802713ba27fc51e8b3d0ff61c841b887b3161226444c48bcd1a4e305c33786b303662f4ca2e85350ebe010408f931e80d7022c018800b004e2d2c4ee89ff147a2cf45998ab5164e01ac57b87b3132226244ca8e5d179a349c3fd8721202619bc3368de703660dc4584841d17a614d42e2921316d50dc61b887fe8d671d74a2e406b804e2ad40188b4b0d6a0704359800b17521c843d9850f167a2ccc5938a3d13fe277421d898b132226246668e5d179a2e2c23090130cde19b420a8cd9161210748f88bd3036601ac1c68e4d248e0b9454d8c4314c101ae5998a3d13fe01ac22086f911e20fe43264cd98a9a54825d4c08b0ff6002a42cc4891809009e045800b0ffe1fec1bb872104be0dc43d9945d0eba41fc4c88859179a009ca5e866f0faa19b45068aa50d73)) (q (ReplayFast.packedGroup 6 0x22a47b14d7b85ba36325fdc0270f8922a640487c483d73d240138bfb05a255e40f58ef305fe0c241858c8911522aac57f8a9114ae2b6404b83491af522a63ea8a8314ce292462c8aa083d73d24409802703d615543e241eb9e922fecabc82d1004e1f545558a9f03d615bc182830d11522a0c5339183154107ae54f8aa5155a204c0138a4922aa2a842b5850503d618e41ca8beb2cc204ccb14515587ea106c4f08d6f14ce24941818c4b1aaa2a0a454c8130a0a22a406b915483d7204c28286390c620454a898167008e01140f587ab0f521c343b54bfb9e92204c01387cf0ad615542b780230faa2ab45518aab14922a94550841b17f62a7c556965f14ce59d604b81ad107d2fee40987cf0ad62a842aa8aa50ade2924011841b012e35bc4f0883f124a299c0d08ccd17f607e2b2fc28903f606fc12e825b0f5218bc1ee55e585a60b5c5254f49a8b231f4b2f8f49156a2cf457b8b27159a2d2caf2945715360c0c1828a7f14c20de4ae190dea8af2b345938ab5067e515c530830d29cd57967a48acd16662bdc55a965f004e1f2ca7b8a6120524354b2f8f49159a009c3e58af7166653dc5309029164e054c5a58df92ca22b8c2c88e6f09da0fd4965861119be250c0328e89057e2fee0bb8bfaa1ab0b741bc8b3d164e054c5a58a3d13ba2c246ab8bb9012e10ec46588d1119a312c66488e71f5a02dc87083b9235e00741a090d4a9ef2cf42ae85711aad40a655a8a9b164e515c57b4f49acbe3d24b3a8303297a53dc7a496750606597c8148aa9227b44f45915029acbe3d24b3a83032bca0c1495280272d2e375471890290faa2a8473692d8ad2f57943ea9671ace22922af2d5e515dd59d6a76912b004e1f2cb2f96750aba15c4abc94bd0b2a57bca4f8eaf2c2d59d6a5e9579004e597c3ea8e6d14924b645508df92ce32a9454f8153156239b44f38a0d138a165404b82dd2cea55748b283532ce2250c308860b09ca13ac2e2884f1f3644cc89688ceace32a9404b8a0d138a246c466892726ba0b2c1648db524a259c2b3acaa5012e28344e289a3134e246c4668927128e4d7416582c91dc636d4b38c06926513d26b3895791e9255eab38d65f2cea59c27a4cf490faa2a7c99a8a48aceb0c3475a56738faa2922b38d12b2cbe009c3ea8aa3155639b454f8a8325b24cd45508f531491597ea2c96599a565172a9ad5350081571e56795c71539521655c9307158d0436aed82b90576521408655db8216021aaebc7d51535571e99a8a62ab6b50a4566891914c10abe58e8aeb14e60abc52a555f959e450c531904115395376aeb8b3ca8d744ac593544ba852552a757c41b09da3abaa21ca8915220dbc543543ba87629929d7cb7d12f21dea978caf325e2510a9acd05d14ce2a7cae395db2c9145de54e8ae522ee2a028c9cae515f24b6c5944ebda6b23a92735c7d91501009eaa0802728b901ae54b8a8f150e5124a258a94804f009c0358e3b8c7e39aa63ed5e728b92386470927a921f2d2c1378b2714c24ebc8c9890e946756d42254027a8d6009c63e9458804f009c519806b28d638ec2b286b128b23af45a58b3314fe2a6caa18dd905aa579c7058b4512b6523a75ed46b00d6009c75e8e3b946601aca3580272cb2557c71d8ab516962ccc5718b0915362c9c276965f159a0cfca6e8c0b12b625844ae8cd3120e25f41d495c90c961ddaa6ec06b1c762a6c013946b1466596455a965f159a0b4c19f837916122d2c51e89ff13ba1c8439587fb100a1ef4a3694dd0a52019415188bd17163932b2fcb09147a27fc4ee880b2bce356c3ff87fb17aa5424530837709660b5cb394e3ba9da597c0138a332cb201acac286f52abe1f545508a831552106c2769671153e0b4c71d87211e1d38ee1a787fb100a1ef4a36859129ba47a42948e3b134551b6a3694c8ace7258c4698e4cace3202c6ad95e70ffe29245578377012e0b5c96b4bcf979e263a787cf0f1815597ea35949eacb3009c519946b1ece2d2c5998ae316a62c2420d8cf512b646ac6668b2708c25132aafc5a7289a53241f19090946751aca2c8c7d146553deaaf8b2e9bb353dc55a4c7d9bb2009a519c06b28b251ac0138a330d62596455a8b3314fe2a6c16a81ad28ba579c5668c7d251159660138ebd8d623ad2519d459004e51ac51989dd147a2d2c5998af715c62c246ab85ff101236c44984a33a9da5164013946b293e1bd43ea8aa515462a841fa95871d7a1c8451956518b12161c1f394baac9355945a6563b95e62cbc1b78adeac67277451e8b4b16662b8c58495451261574e12d81beaa8b2d2c3948b52a9b73d9c55a8af716a62c9c5308acd15365514820477f8efe29828b8c4af0e3d35265798a7b165e297454b82af831201d45ff41ed96662d4caa181ec80d7009c6a482af0cb6536c8b88d49268e0abc32d819700d552ae4ae94ab2c5954f65588b0514f650743518ac8a9b751ac1578d490cb641f4a2e865b22be59628b8c52311761ef43ff42af855e3524a2e8027060651ac8b883e303be161c202871f0a424b228b8c0270d62542c83e8949267210e2157cd49004e51ac35b82af22e25172a18c7ff0ff631845ea517188021594621852329b6252440284150e4245c4a9e9431156a29fc5308acd05c20de471c5431aabe19b437a895d0faa50c2aafd5d3155554f6558953d14f5) (ReplayFast.packedGroup 6 0x1fae35585711d4d012e3f587d5154a51747b38aa32b662aa42df8a9f1a1e0d3cb73863f1562313448c8a490d4a15c414c85ed0bde010411d903f125e1fcc168830d14ce21ec13781ad0a1623841c1804b2d061b8c850404b9562299c54f834f207a01bc50689c513ce268c02588a70e5642145c756e7941a279c7368aab2aba268c744891b20b63c4ab72c4a90a151fae3ea8aa515462a7cad98f67155216fc48c8a49069e17b42f7880700821d543fe825128ba0b4cb7287eb15555b966ee8aa10d563c943d18a670dc63afab71c6ad0f451fae81f87ea82b715b40ad8634912b16ac8af42a7909e214c412889500de0a8c15382e7031d5b86412888111e25b6424884ed07f55b7e7d69161213b2e64803909ca2c31be48b056a38e5a5a8aaf4c08b15661f540458b4e91ab001c46a50e185b64382a9cc6f52bd154de2429536a79b1c249e64d9380a2364a9b8c76d2a7133ae3ab8643247233ac3fd85f326e14fae3ab88090ff6190c2f187fd02824dc601f86890082095c1f386e0a17f0b2404f809d27d5195632a90be85530ba415449c1ad3e27026a3cfbf1a8d43b616b937091ab3efc876489f99e22352380c701113d3d7e3208f5e9dff0bfc77f5537874654da813c2e9204d01ae334806a91c30b4c470552b874654aa9e6c63f279940164e290048caf10d432b5631872e58c2ad4c2952b51364e0028d92a7c324bc9f04d0f8b2e343a66cc63f19b11e6e2f6879aac6b0e5cb1a560b806e582a7d0c0331f415aae14196aaaa7319a4a9c55558a965552a68c14129a158e6257871a9fab0c64b1c437d875e0df273ac5d51fa912f64078e74891f123c25e548b8532522aacfc48f08f14a6e193959e825f04bc94d4029846e00a2b6ecb99109e2dac0d78824a39b17148e656db860e287ab6ccd170c1218442e28154adaf433c1fd56d589ca1822029c05100a60efab69c0770b2e40f2b68c5c50296182a0d7c72d035e19bab67c72d242a19bab64c72b16d51cee5a48a3913fa2cc43728f12870f0e1c39d87f08e6f1cdcb5156bb8e063602b43c7d5159932663848c98a307460c57b555f95f22adcaaf8b28acbf2cac5778b1f16722cdca9a8adaacb32f4c337554d95f22d3459a8b0b167e2ca47578ae4aa6b1b9496d41eba13232fc4c7408b811607ac7ea9458a0372b3c5948a6322862a04ae1901aa8af2bdca2b8a9aa2ab1fec3ff96610eaa54d27afc65f1ebe0fb2826c19503fa07e413e81bea0933b5c53f41eba8ba1e7c0f54bdb97b62b9a4cecd9d14d9012e4d1899d12362df491184150095290e1e581fa88bb01d416b8a428117022c22e91549c635984873445d88ba3d9a63ec5712099117663e808a821b20548be828908ba1eaa045c1eb021a553455a8e3101164122ae8c9e114fd561e2b78d58aa9b07ac0868e3101163d9a965cac5157a292c55c954d14d1428e2b783050f9d022e1ca88090ff6097c045965f074939360bb83a88b1718dcb43858a8117009c40483950ff6097ca1883a50c7e022c32f866107c64b2a718d40b03d536e631f87090cbe19841f190a29ab30c343e7437dabca0b74523410d821a5154726837c98bf0de40a9809705ba35ec46888cd1992239c05b90df077a005453f82631ab10df60868b3d03d60df4ac38b4b004e36e457b8acd156a517471883052ba229fca7382db04de3b5c0d6833d1196233c6258c9d0a2a317c0e655d18c7e0dc2718cae3161229842ba89e1189229fa6dccacd16122c9c57b8ab51c6236e4b548a609b73054c04b82dd1af6232c4688c4b199221a428980b70a6e0fbc00a8db8ab0f2fac3aa87532cbe01021bec10d2b0e51521bdc33f02a601d41749041188a40f41be837b117a23146698d27128e239477183bf16d609b48035587804e043457b8a9b167a2c9c566965928ae1f2c5a58ab5161228f44ff89dd06f22ebc530857115c620d4726d45d16d3164498b483586f20b4c19f903d1bca01dc2e085c5106a239c1db826d04d22dac5cc83f12ba2144a41ac8cd1c990436a5e8f67021a07ac0138b690faa2aa454f8aa1106a2ac43e984ed155e561c31f83ef0cc6197c0bb81950dc6299c16d8ea5171e22b44c248359d4e201c41a4b69821a07ac01387d5153e2a0c1a7945d1a5618fcac383ef0cc6197c0bb86e307522da4b414371a2721c441b856b3aad64b2e93186de821b3d9c0f5965925960434b54c305125d04360f5879f004e07ac7189431021a1f0495292b4a5971f5454f8a83069e2aa45519659156207ac0138e3105a64cd4524892f0ae20c3495a8a67002a09bc0d681d111c2228c1bb8bfd1b3e2012086c02729ca4b2c08687ad01ea00d4019810f0e365aa42c352cb8b12163c73784a10b7a4b2c38d811905721eb4b54c3e30cbd53969478805027253942c4858f1cde128438d96998c82197ab4bc30d125d460eab88abb149e0b748c1565f900e1ffc01387c729ca19043d782ab0cc5460e5758ae71576293c7b1d01b1e9332fc6bd41eb9e9207ac7b18fd528a9455663e94549ec707ac584945503d62cf45998af7147a27747a485ff004e20243fd87210f8a15ac57189312cb22d2a0f5cf4903d63ec42aa85430faa3d8a7eac5550a863f547d84f639ec63f564048a369b1b205c2b78fd483d753b4abc81eb1e92009c3ea8aad1cda3d8c55288090ff61c847758aa10ad6))) (q (q (ReplayFast.packedGroup 6 0x5bc439f41738dfe05cc5d18dc916122cf457b8acd13ba27fc51e954516662d2c5a994291a1e39cc86e841d124e2574457802c82e71bfc3d8804b06320a745848b27167a2bdc56689dd13fe28f45998b4b1aae5bd45a28f4d17b61c8c4b3897d20261de43bb826d04d2139424785c51a1e215c01588b1121a11e4363820302e600043378d071e25123e272872316d63e6c447889300ee343c84f8cf9091e245c3638bfd02e62e5a88ad6f100812f6e4ae88c110ee246c744843b16662cf45a58b27147a27745a2944f18c638541f78a7f055210543588a6129ee445214ec6ff0f62012c14e96f5147d0a7637f8bdb0f62012cb7b86f5053a268c89587d30b2a494cb7a8ac6853b1bd4744891b195e193414e8ac113d228442ca943e853b2e7c37a8e891c124cd414e95ef14de2944b7cc5710da71ac4369429d8b2a249c48d8e890a2a427c82d90f105395bde3e98b412deb2de4b79d6f12dce0102b78c0450bde5ba6245950e97b71ec40258abb15da2bcc1a787d315e22de45ed89a323d21644b7380410bde4c5ab73c75f041a191cb38c48b0dc12f6e3e98af10dea3a24493895d1b42193453683ef17b52de62f6921d09121d745bc858f1cde45c419686dc97b72bbc3d8804b2cde2f6c40296598e4246643364bdb8b7e55fc3588bdb0ae21b4a92bcc0b20260fe286ece73083a250c4be89b124aa0e1c92b844121ba213a6e4c7d117462be45008a41159e2cd45a68595069e1bd43f389a31d12246c6e4943f195d0a761a786f523d232bc78989a9053a210c0294b699cde45c237fd65923721bfcb2c87b1009659c45a98b3d15ee2ccca03848916d216442c680f10c8e08725b4d429147a27fc4ee8acd164e2d4c584876d2dcd1bfeb2c91b92cb22da42fe85bf0eda1bfc5848b53164e2cf457b8acd13ba27fc51e8b33280e5b9c2c8848b21212da6b2c91b92cb259c45848b53164e2cf457b8acd166650a4a038a3d13fe27743b68b692dcf0b4c1c28ddd2dce250c4d886092da20e1c3f887390882244427891b1122e2e2c85f56e792362334493905b1ac649ec29981b32dd159c6b2c86ff8fa21db459f8acf0dfe2cd27a9c6ab1ea51bfe57c8b29069e16545208a0113be2c2c169903d2da659c44a189a32da21f9c8b296e70dfe213c2e0844103660e0493d88cb19a61c0c15056e79bba182424a88d5097212d4739567195f22ca42ca903d1482280448d88c1282e27dc15056598f62012caf9c8072cc259642f795f2a69b12249a6821cacb3201cb09962dacda1ffaad0c56b0d4a1f3aa7fc3df04a20f62a2bd45701161764a7f55738d4e44e2a2bd6e7011538c64078e310ffd429e0ca941e8097012c8538b4ea83f07f40fc824f037d360e0a982dd1af6360c92150a7809653ba626c63f214d012e626804aa6bb2a045319573035a0b8404b8f5ca3bf507c5a64c4d989a53fc62687d528a931368ef808a913f2574b1644f3896a2352025d5410096227c5418aa515522a7c50689c5011616fca2b8ab109e62adc39483850fe226c4493895d1dfa14cc20e965889e7515c5588a9f154a022c2df85ed0bde010411d95a114ce13cc55595b3189a2aa2279caa5155228344e289e7156a56cca9c8e891236249c657935d0a6a14cc0be805f09e5568654f8aa915622a94ad095b3189b31346e796a9149156865588aa515462aac61d8aa1197215c4b388ab4a8af2a945518aa9153e022c2df8ab52b66373c5248f670b7e17b42f7880700820dec3aa82510fd6515c5508ddd1555227e025889f2b415bb6a478a68913f227c82e4f1986063c62aebc92512b6552e29a90d597a62e5a778cdb51bbe35ea44fc08b0bde17b4aeb85bf0faa2c245938a3d13fe2b3454d8041169608ec44f8a7f21aa552c5718929125a249c20d84ed1a82234c4a18e730896183c6bd872b0032052c778489f84de3b5c16d88cf11a2233464e8bcd10d2239c60b889f1aba3bc286acb2716122d2c3588cb90ae2298462f90d51665575e82e8807011616fcaeb8ed32dd95bbe37187a2addb5bb43ea94d9a9b22c22b76c8070fd61aac3e382d10faa2c2453f8a612dd706b404b8f608097012ca6056e983622752784c3091e1157a64228a62a05715ac8154d598d5a3562025d5e900961764a7f95e900965b9e2ec905cadc7025c526553584fe5b8a481c81506120a2465a85fd0282240aa73d2630db5515e34f903f1db31ea476c87a280975504af4804b23be53fc82e91df8bde17b4020880b073a1ff43af945c98a30e746284e01861615c48ef4919873a0dee40387550ff9012eaf4837b00962ad241ac571003e1ac47ce85fd027e04d478b437babd2380448c804b0b7e0dec41a8b08a10b1c8ca9a4835959a20d484250a19f7229aa41ac33f05322c9c4ee8a3d1696515c4ff892f05a62b8caa58835124a24a46698d4105461444ae45085867e0a645938b4b28ae2ccca738c3b29ee3c1c571437babd2012c7008919164e2b344ee8a3d16122d2c4ff837b14c1384e1868f109acb1c8c3728d649c0357a40258ab520ba57a448c804b0bda17bc4038e010d3e3a9c3e38b091c2615c418694d89c0357a402588070bde17b448c85bf210a1fac584804116662b8c3aa83f519e21ff4492825104ae51746668e011a69421640385ef0bda384e5938acd14c2010419f90270eaa384a48cc04b15ed) (ReplayFast.packedGroup 6 0x14541a789be913313b444c49c7938e27a65bf8916938f427cb0a8a411402106c21d82d31816256c4b0896319a6241c43488d321ee33c46b185c1137a1db4401834f0b2a40f44dfc703075126f65208a0113be2d34936950081231ec40258173012a0e344a1897d134626c404886771d565a5c5724899a4da1dea401cb532852381233bd69715c6586c92987d30dc64bfc56e4091838226f44df807505d2054c33b891712422ff4693887d118e43c44018dbf0172024400e8847104a19bc0b88df68cef070432489bf00ea0ba40a98d171aaa164c44c8961199219dc05c489982a60ba403a81c10c9219dc1fd80b911ee21d444c8cd305d2379c6228df70696063a4dfceab14c526f632489bf124a24a44968c4b179a21f441f933513c626f24dfc9c7122e24845fe887d118e20fc1a785952da219bc60b8c45137e280c79482d32345271e35389c712c2332441f93350b2a488c92987d307de1b8c7458a5a938f57cc8788649137a0ba499a81531aaa2d2c41f8a3d1dc65b5c439809711e22e2c89949bd994e224c53091070b2a488c6f3905b1f6d0e3604a81731236249c4ae838d15822a1450889e9138e2b34acd859507de345c82d8a4b271e29a48e390db1592209444088f12372106c67886750b8226f28dcd05b213e19248dc96d709d6260c4a396d8a71f5a5c6058ab8a5fb1ec45cf804a9c8f211c427801b030a074a33bc01d1c8e0fea1c6c09502e60e3433b895d2bb13dd620d8f748cef257448d8a9b151e165428a86772d2e302c54346778382270c4f2895d148e054c0348c0b12ba21dc1be8de7012e20949c780b6871b05cc04a838d147a2774466867714fe0b9c97e81ad013a0b2a33bc95d10ee20fcb4b9588871b0e343d8804b02e6025433b8b9ea7a71b8c37392ff16414b9e1f784488cef246c2ca905b124e43c49118c9112ba3a4488391b90836013c33b51b98c92379c7db489394ba584c4039661130a49f233bc9270a66170429b812b1236416c653895d1e5219da1c6c38d23720e345d18095071a246c0b98ca725ce249c4668892a5cf246c91183ef2832492486ec69f18990e363d8804b1b5605cc1c6895d012a4374a0e93d325ce19ba9e9c91b19224f4aa0ecb4b0fd656229e9c91b0b2a488c82d83ef238e28d453d92fd92ba436c46681ad1ac619d493d838113a9471e34f86411fdd43763d8804b02e60e34460891b012a329c86e8a55164e43be1a78c44a1bb21dc41f895d1236165499a922320b629745018a4507de1a7cb09880721b63134b308a5b24fa4f4c08f967e871b0e348dc838d02e602545d1891b194e249c46690dd112728f45a9942911254376353891b24460fbca0d8c4d249139a699a87d114c50e3604a81730f62012c1c68dab952e584c40396610e7e26162f783a30ffd0e364ae838d2d2e384c403941d0cd90e364608877107e0d3c1c68c4514a920fe530807505d25b021c6c6a712364cd49118a5d07de31343e98a5a812b05cc3d8804b15de2aec54490dd012a239c4a1897d134626c41c6872b0e522be48e38af724a62bac2cc859b069e261441f8a6d05ce09bc97e8ea4907f5a5c41f498595d627b450c89cb15a258dc6ca926d0296225e2e2860e907f27b450c89cb149e0ba40a98ec1077e0e0c936438d95762bac86e838d14da37048e38eab15f10e365758eab15f2471c575838d149e1ddcb4b9636871b054c54482e913da272c57b91c724a61f4c96293a70ef21ddc2cd8af106ee09a47cd96e7243a0e3204ac7b1009605cc86e8a89114e23044668e91124e20fc3d8804b15de1ca457c91c715ee1cac3968897157629b413782e7069e2bac57780951b562b446ca897b130a55fc645884324a6180c1df4dab815629b417389ed143210ecb128d6321de074204acabb14da09bc173834f13da272c527958d11ca23a46458e5d24a623743be86010a6a0eec04a8f9a912f1ec402586a715de1ca457c872315e25b9c3b68abb112e0c34b4b8ad12c6e106c22580151ad306fc14748978e42293c174889723762ee244bca4f1f2e19ac6b4483f82e61ec40258aef112e2aec57c895d119a2bbc5448a19139636ac41f4897957643745448af7238e39a444b51038b3616649364e6995d617142e0834f12ba23044f68a19139639a4527910314da0b9c1378dc11c3625ec301934f9916494a881d697286d39a6881834f05d2054c70d88dd24d9386e3bc8e69077d267627585990c12386c92948979576257444b899ca38f2bdc37186e7269d225e5758af7238e225c0a8859b0c16250464592530fa61b8c9a7caf125ff18fcb738d052229471e4ae89271432272c9628979226f4bfc5be4897869e225c883c6fb220713ac2cc87771df6494a44bc1c11432272c3248857112e257446083a91bce063a86ecaf315ee57cc79a508bacc23c4eb378dc9a38e01022e4c94312fa1dec13483b30b92171c5b5934f24d90ece4d8897d1286183c3f883b30ef5351e6538c5719f9341e8838b9897b7333462596de92cf36fc8818534915f054c8458d46912714cc20e883e911f44dc704483f870a0b4c85f46ff87063e6a02bc1532da23e6c03980570a29099604b8877124e25749218db524a219bc03482648553246c43b88c10551123e134877888f3004c0078011107d05ce37f87b1009605cc54d87d1153a4fecb738b79053b)) (q (ReplayFast.packedGroup 6 0x3c5cafa86ff2c0258ea37fc2b900ca1bfc28a8917123a2ff45dd8caf2a111bfe680961a84cb1ec40258b9f0f62012c0038dff175e39e47a6833d2bea1bfca9894f106063a2c3588cb90ae209943908723158e2d1452d94110fce0b746e789a90b7e210c906880484cb015c3f389a3134a3a244ae8e5d195e19bc71b877880af11e46a38acd147a298416e81531c360994134826d1286015c3084e8b86de4e0c5b346ffaada573cafb87231dd6586c65c85711a8e11e45cf85950b2e2b3451e8a6105ba054c70d826504d209b4473897d07721bfc3bb4e799bfe506a734cacd237a2d2a401c7d1100538963a5820d27cd200e4018acc9bff1ec40258d1f000d37dea7b8b329b7f57745a94dab81d200e25f0c71f22e22f826aac64126591c4e3898ef8975f19045d74d0594da1fae39187ea981b18243e98fe4975f1ec4025932d000d2dfe5b38b3c93d300d44f44b6796962b8c0e38b4493d300cc38d49bf95de2bcc9098af6937b071c55c49678b2a373a4a5c033032e2fca41fd2ad007203c4ad447eba91e38946e047cda0b21f1a39fcacf0e0f1f4456646778c7e1c3c241847b0ed10a763e88a6082e70a5495692af0572065c03e8038812b1a943e640558cca077c33040078f62012c0b9800700aa2c241c6940080ab001c027c1071615001e0b987b10096001ca6e8b3d071a500a003c7b100962e7c3d8804b02e6013c0038acd00aa57cc1c68ac90e462b1a02ac7d1159d001e3d8804b02e6013c39080950e0e1fa433b80071b560d3c14e80550b7e17042e28beb146a27ec41989770fa61d0214ec2410492091c4704055869e1654169903d0fd21c8414e88c1119a249c1d48d6321e214cc33582c706ee1f4c3fe8055100e250451a8702853b1fa439089432da218243e984dd00aa27e44fd8807279901567df86090972014e9548740800f1ec402587210c921c8c0038a950c7e5b9c02885ed1f990146b7388050ff60e8c39f86b309120a72003c72b0e5a1654390834f05a65b4c81e80070fba246c46689270fd601540288053129618423f5d0f11ac6488c1a7859505a640f4037800710be23d43f585bf100a0ddcb3d927a8fd716546f283fb093226723eec34f0e5a239c4a189a300a6494c3b8876f0dfa1bec1db8609173211e483a46778e4219dc5a59613100e2facb30953e8cef27fc51e8a9b0fd21c8418c87230e5a1cac33b88cd1ac61f7233bc9ff147a1fa418c89430cee5b443ee467791ce2a6c3f58a6105a627fc51e89dd0b26165c4b3867714fe09bc0d68d5d16d6401c1dd818520c519de4d18943038219dc276883e92cf16fc2e28603100a49b473c483f883633c4307892902963504841885e8fd7025c5d791bb12cd1c1e04a8173009e1c1c3f587d1153a2d3434f883f1346246c91183ef12d74374a0d483f8b2a494c37189e928311fae0b9804f0e4255145a9949d21ba1c245b347078eda1cb4395872926e2551454e89df1402290431f834f0e0e246c46088cd213e488c1f783a91ac605dc5b586630d4a1a9c5728a811c5a4c32383c595069e290450089df1286268cb68925316d60b4c37e86fb2da62e62027c1730f62012c0278acd0fa22b3ca8f838d8c7e092cb3785ed0eba1acc24487fb053b4a7c370424badce068e90e9114809f013c97e4091a2820842027c7b1009605cc048804f071a25f40d18a651b562a6c6e093fb0dc618fcb738d050539068e3d8804b02e60244027838d12fa250c473809503460b4c125834f0b2a014cb6996d1207a001c23c8fdb181617044ad8c4b19a638b41d488990e05092e20d8a7f13c206b49038a610cea2d2c4b089630d3e3a9cb09880710d2234cb3087c719e20b1c02080c901b216fc1bb8f1a834705cc048804f071a025416989a312fa250c473824b069e165492987d300a640f4b6886e308f21c1c0d18d9d12b6334c4df470794d629e435289e8849719244ee8a7f147a27fc57186a504962d2c40387eb0d870c3c3e3424b85a625f44738dc104de35743bd89bd0496247c41f424b89d609bc0d6834b069a215c7cd896b07021c1c361824a907f139427582d304de3574b6983b70702110441f8f9a937b165c303933b11263e6a0d1d3350b2a0d3c88392c5217211e4173826f2da640f43bd800700de3e6c5cc884f2d9e21244b1801b104a22b40d14091871a26c40488173009e02541c689a312fa250c5bf843b083658545a98a81069e165492982e7035a1f4cb6886e30cea5b4c5a3895b0c7e3f6c625804d0b8238b434f89bc96ff02541c689b1134605cc4018eab0b2a494c57287d30dc61a945a389e98c7e01324e3c34f1fd120fe1dd8c0d1c8d013e04a838d12fa250c3d8804b009e28244f289c3107e2a1c4e38dab153613b42ca87770c225b446f986fb02a2170444c49c7950e585454e483f809e270c4f28095071a268c4a188e702e61ec4025883f1b565a5c54d8a470b2a054c308837d1126015c37e916291270e0413483bc907f013c1c689b101233aac54e404d869e1984026865e809f05cc04a838d136225f43d8804b0122271c5bf89e90836329c84f8c0b12c233244838869107e013c87b90f119e24cd42e085c51132224a5bfd615142339a45a949c78836271c70988071bfe106c653909f1816256c4b0896319a6241c43488d3009e43dc8788cf11ac6170444c95cf1696) (q (ReplayFast.packedGroup 6 0x992514c25303f509961328ba2936720848c680068ed312b420945c99b7e06f40038769174620845998acd167a2a6c4ee8b53147a27fc5a58a612a8a01d417485c915c615643e6c6b10f89172627692db0dee1be42e4891b1182443a3b4c1c101560c344108b33159a2cf44ee8b53147a27fc5a58f232a8a2b8c5d1826b87ea13b496d86f70df2172448d8e91089a00647138512837b3ce45cf81bd1042001c13582650c7e40fc2ae80250f8a196c24583ed2cae02548af811501e204642c7853d01b909ae0de88211c2609963e895c6837b2084003863f0cee2b3459e8b2716a62d2c2459545012a16442de80f10b1e326c2df81bd0ed23aa470986e3136648cc53f41bd95362b348f58a610ab201d40a98ae309da337c1f7853b07d9025631f8e2304ca1632003c7b10096001c04a81bd07362c241259400837b013c04ac0070f62012c04a81bd04d60a54782835f0f9a0e6c02b89bfad160cca3e6cf3904d6001c17f87b100960a541af82b9037a2054b1a8f05012a314c62b83392bb6380451487cd1a0226fa62bceed2d15314e7828851033630ee386962094532ccc6808ae284d706f43d8804b2be6537479c87b100962e7c0de8095000e1ec4025831904d6165442887cd1452170c54e8a8103120b548bb8c531c02298a514c5951bba21444df8e010fa24d724dfc7d115c9214640a86ad192509ae40a8a9b16662774a1485b71c022b8ca2583f5124a086c7ed8ccd05121ab439096ef0c9906f600387b1009606f4782835f05fe09ac405839b244e58d41eb81e5270109aea6e8095000e06f479c8ba305fe1ec4025829506be0ae40328f0502ee09ac2ca8515123a2eec3e68caf24911f363e88b3484d7001c0de80951e720bfc3d8804b052a0d7c15c8f0516662d4ca1495451aae09ac7b5968b14fe0ccc0d683771be109aeaed8a6116ee36d41bb892710a106f604a80070f62012c13581bd10160e6c3ff94930ffa17b43b28253137e1f345f349bf86322bbc50c89ed03de2a245768af315ee21f66108a6c8f9b202c1cd87ff0b7e53c4405839b0ffa1c8418c87cd061657d477f8d470b6e16543e98d048b6f28f42db8a608f9b202c1cd87fd0e423a6c1eb83dd06c605a47ed8df70ae24e0a135c0950f62012cb7a81bd812a001c5d18f39037a16543d8804b06321f4454e8b3f166a52a44ef8a0114822d34aa686f506123dac531807505ae373468b8cf9207a17042e2891d07ee0d5c1aa912d173506f604a8f391746001c3d8804b06322cf454d8b3313ba2d4ca148a3d13fe2d2caa28c3b15c616dc530830b04d606f453f45b79b6a24944968cd310fa43b20dec6b11e7237dc3e54095800e02540de8007012a0bfc3d8804b052a0d7c15c8f05032e3c0c2db880b19aa0e6c7bb80cf0f9916de00387b100960254782819705fe0a541af82b928360d7c14a86772d2200e42db8399072e0464020810d8912163204ac7b100960254af98007012a0434a0d4479861615d2086c69f0c7e326486e87091b72205434f8289021a3fb43d54095800e025423c880b1e3e315c5778a8915e62bc453689bf05aa523c497896311a628a262bc09529e21ec40258b9f000e025423c880b0f62012c1cd87ff0b7e1ff43908c570b2a1f4c54a8b411e6624bc682cdcd14b5315e78f8a9b14fe3f6c571892f14c20b54b754baf835a3d8223cd41b012b1ec4025838d1e720254a6e426581e2457a04ac2650f62012c003863f22561f4454e8095150206b45d7848b08f2457c078858f0b7e477c9ae892f861624ba5d7c7d1153a2a0416a863f0cee4d54b488377058e232c4678c4b179a488ca2983ef0d4a3fba04ac7b100961f4489585950c7e0254245847922be03c42c6858f022a16fc7aa91df1b9a3c5c53140958f62012c00387d1225619dc9aa969107320e5c02081bf091202542df85870b1e290e07885bc812b0c24353859523be37345318095003e290a132cb270f62012caa28b4b13fe28f4a148b5313ba2a6c31f826b14fe0994245847922be03c42c685911b9a3794530969715c511e62458e171eda1b62135c2d5035a3d843378fdb1ce6025c04f895b12c2258c5e6841d1896251c45689b3213e495439884411c8e09ac4274265800e50a45a987b100961a9c132915f0e1e0d8c078969106720ddc36787f10b1a26c42c88119022a246c493877f18fa512a132c63f0cc2064c33b935500725a4495380f107320104244921f0b1d001e3d8804b000e39e45d796032be65bd2003c0070f62012caf98e7880af201c7694007975e37fc7a68265000e2bbc55d8af31a0a2bc2003c2651bfe2ebc3d8804b000e53c4a988f4d1df254c4afa8f4d052a315c168830508f2015a62bd5f51c6e3c6c722833d056e0ae40bb8065195e315c28a4e45abea3c6c74587e700ca268c15d8e891c8911e678d8d471c6e1f4c23c8ac714b628c453c835106a6373c8c795390b8217143968e8920aa2daa78dcacd168a1fac53f4057a9e23d34afa8e8b2bf2144477c80570fce26a442187d3158e50449894057968a1c8c02b4e8ba9e23a2c77ccac117c6463c5394e8b9c6e145448b891b17fa268c3f38b45291e29fa71bd5f70b2a1c8c566918f14fd09961328dff0dff2bc43e98af684cb001c1818dff175e1ec40258f4d052a0994a1582b902ee064441f95a9006a03cc9f195db02d6) (ReplayFast.packedGroup 6 0x82c8af86de9ffb15bc8c586b70f893fb679185bf1fda001c2ff8d499e7235243e88b3f16162b945a68b3519e24b3c73d4feda836122c04a4fdb804607f27e9cf1b0cbe128c01c4f6d832e58aa791c0071e463db4a0d4fcd8dea0dba7b6c64709164c5c2d48413180a252496384389e47506c003863f262e16aca89915f091654b278dc663046a197a788c0f32cf13526b198b3c99f32c2459e8ae32ba22982509c045008e5ba2157c30d1ddd001e0038387055e1564213952090fb3c6c5a542af800e0e1c2f4808b22e60abc40391548cef0e6c3ff42af800e0e1c2f4808b055e0a5439c87ae855f001c1c385e90116391467c96510cee2de47e68f232bea3d342c883190d7e3c449fd855d014630c420a84d71e5a0ddc7b6800f055e284c57742af9a920abc7e98a1910f93f4e745933529093f3600383870bd2022c67c8e451e2215743de80a32be2135c6184f6d8dfe53c47b693fb1f9a3e3496c904a9f9b2b7c55c8add05a64b5a7b6cb2716962b8c8428b449e4701241d98eff81464dd267cc007070e17a40458e452ca219dc02083a12dce3cb47a6872104b2597c93585bd094233e420a866d12ba25f45f3967d0fa63dac57b4e45808e2f0cb78928e8cef001c1c385e9011659447378e451dfe19dc79191148cef001c1c385e90116594473786769e47300c90e832b19353c4621895209dff5b9c33bd6390c8219da722c007070e17a404586a70766150c0118e451dfe01240df828f0f8257c426984d719f13bfe2f4804107423cb43ff8a1704a64b8a722c0472de253921c3c38728b12e9e01a80330e3d26de2ae853e9367275c4fc8a3117350e1e1c3941a8cef1ebc14a81990cc2196c5d34387837a001c33b8ec9000e06f44db86772baa17ac2ac8319070e34740b1892f052a0fbca674677800e19dc4d98f110e16514233bc677000e3ce472285e70bd63db2722ceff0cef001c72286771e2217ac2f381bd171a001c72286771e2217ac2f381bd26aa010410683370916160404a4f11800e3c8cb2849b7837a3c447818851283626dc77f4fbf995e2cd2788cf11136e506a7bbca9b18ba29824dbc007037a21442f585e706123c2c0f789b71edb2e8c020820d0c8e122c5ca86e10dc61c847b587d1169a464c59a4f6b96662d2c96d8ae2936f001c0de83091e163bbc35389b70aba19dc0119355283e064c01c80f126360e5c10683369e233c44a0d4f43837e07ea799c047008a03cca87821109425082788c007037a0c2478596511cde3c4479980231dfe1ab47764eff9dfe001a799c007037a3c7c40a96510cee3c8e2de8f1781e231b2788c007037a0c242ae8e471dde3bfe6ea96510e722da4b2b4ef9a0362ada73ccab520922b320dec1bd28b1391e35683b29aeb0a54ae680f1115d06f60de941a915f5adc19c42a9967a2a6c5668d7514fd06f600382a9037a22bc4d9c64709164c6c3a591f8915f37540b142a98552506a39cc3eb07d233e2154cd1f037a0aa40038739159e2a0454e8b53069e2b941738af91bde391c59a4739a83606f40038e4505520c643e886bf95ee2ccc57183f504350aa60de80070d7e0aa457c8b290d5a156462483b313650aa673c8007037a1ab435f8559189210ec0e083b317421f44154438781463d0a154c76d15ee2cf44ee8a6115362ccc5668a3d13fe0e141549027128626c41a5834d0a8616fc1c387f10e7222ba35fce790d7e522468f81bd0d5a1afc5a98b2915f2001c1d995c68d7f1afc74fcd1f283533e6a5d858e8d7f39e40de941b1e76001c35683b317421afc3e8876d13ba298454d8b33159a2b8c51e8e9f00ea0e141fa85930b2e409c1a58ffd19f13bb60cf941e9d3f27745308a9b16662b345718a3d00ea0fd40a983851c3e337c813891d09ce0d2c1a68bbb1ffa193274dc91509e13a2e5268a5b260e295a73cc1bd000e391ea0d8e458c7e437438483e323423a7c98d858e936f3c4435683b3004618fc86e870907c6468436c81bf0f1a07ea135c47308e2129428541bd837a52b413581bd26b10e3ea168ab086ff0c1485a426b837a022c2df800704d615643588cb90a764bc4aaf8e45136226dc46088cd12ba210c723837f05a21f2a1bfc38f06fe33d420a8545011a0b247e9954e9c8f2aa45758ac114aa2a3c19f8c44871f0e3c55d8a4f151242645514e45aace1f64aa787f08a771ac41d9c30d216909ae0de94ad000e06f404585bf04d6008c722941b1e722e8c41081c11d5226c4744956907660c0c3e487c70a7611844a44e459c56536a135c821038202ac7098ba304d652b271bcabb05ba293a715c6a70606429a713cd47158d0ece97883b306ff0dfc56243b38766389a4dacb1d16462b5c69d8b2087671f643948aa115560fd42768e0507664b6c4da8e910dee1be44a38dff089909ae1358e278fb22a7a135d5af2ac655943ec826a9bff364c307426b8e5227144f38a0d154209ac5554df79542299c9a08a4886ff0dfc52c8a9320822ab20dec1bd283537c63e98b209b73084419b4d57968a2a6c5668b4b276229fa6a3cb2128223f943074d0587ca11c2680cb2116822b7452d934114f1324e16982db14c9315e16982c898a7133c2c74a119cba233a2a1c53f0a860f9c2e4d11d0b1d06f668f81bd1e710996715853e837b09940de85c9063253324d9ca9d14222b3a132c5c91366))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fec39083a32cde1d7426984cd1e9a162c5ef8bdd0b22510c92989a312361bfc28a80751d15187e1db82631c9a08e2195c007012a1764045839510121fecb3784d30437163c19586410f5d07b601b85a926c9025600380870baa3ec4213941b000e021c2ea808b1f620f9c2aa82652a2648b404a8f39082a1ce45ca86e10dc61c840f687d1167e2b947c68b3483db2b8c59e8f8d166502562ea8fb10aaa09941f385ab204e544a043c00728ae001c04380951de6001c04a8817010e15ac78481ed052a3c141af82ff2c6a4e04ad083df05725a2c0b295db067107b60038095102e021c2b581ed07320e5c02085d709f253f43e441ed812a001c043856b102e3c24317821b1e9a07b210dc095000e205c043856b1e1218bc117821b0bae01041068b950dc607b618c87c9061607b210dc007010e02542b588171e1218bc18c861f2d0a1f2470b830b0dc607b601094cd167a2d2c10d83ef03d918be0038095102e40ac0434627826618e204ac007010e15ac04a86ab180d13f68fb90410755025674f8094858b2cf45a982a914fe551465088ce853b095cb38410796662d2c5668a9b111e29fa04ac319012a189c04a8007010e13f479c843b0bfe07041629407012a13f400380870bfe10ec79c81c1058a041c31785bf1d5226c44938db505390b1658589df14822d345678b3516a62a74531837d0dea0d3c8a5891f058a21141fb859f118623145dd8e5d1992458425b8f7c8c5f13f408393170b221f445668a610efe393c50744fd812a0c6404384fd0c4f53346df44fd800e15ac3694095800e021ca0d863f0916100cb2b8895012908be2ed8a12811318fc2018fee810f001ca2b80871a92001c0448399072e010432e941b0e9230b427e40899a9208bc31b8d49010e08bc0038049087202241408813129e1ea4b56862f0f8908be6a48007045e19743b580410e92506a30dcaff15b22cac8bf8a74851758bc596422f9a92001c043822f0516506a27ec4fd29d23372145cd4f2d0a1eb432e934d2dd108be00388131b1a19740528f1d008213f43d4828719b9021e6a48627010e506c3238e248113506c6a78e551291021e30d80891a92001c409865d010e189c14a822f0f0e1dac1d5828b0b5216ac95689bf2c5508be0038d490112186c313865d010e08bc28184fd00824ab414a80f31e220ce42d5968b2b9908be14a88130d7e0eac117828b0f4e16a42d59513046a58aa35fc29510261afc09991810c7216ac2b787c327e91afe0798295045e32cc8a0833b0f4e0d9ca898be92bd9189e044861b06321afc3e88af915ca2b3c59a8a9d15020d3c6498dee85173fb42b78630810f186c0448d49000e204c14580870756011c0798627052a4e5428192ad06723f2411587a0810f001c6a488130516428c14a861b011208bc361876b008213f465187491fda456ca8980872c151b0e14a894f0f464ab4b4d871d22b608d4ae6428b8c363524003881305161b0a62ccaf716662b8c54d8a7f18b229825efcabb158a2af455c8eeb15852f765848af7167a2ccc7758ae2851735248258006845f0a2c112822f06651dae023862794261daa30dcd49000e204c35695870046186c2eb85db008209fc31383030f9e07ec30b825d0f51189e6a4800710261ab4ac3861b0bae176c0208023011209fc2ed85d70d5a204c3e286170f521eac50b81f7046a067a30dc0071a92204c35695870046186c13f8627060635fc0fe46279a92186c13f8045000e204c35695870046022431391f727ca54d44a781f7046a1e86a8993650e39189e6a4861b000e204c356958700461f1431380f10f4215f4a0d47a1800e204ca9a86378e96506a313c6270b12544c0148bdc8c4f09fc35688132a6a1eac12c83750c462f7c19b4375808a012412c8a1706760ccc0fb80f106e9186e0038d4910261ab4ac380230c36010427e8fed2a260a14651823525bd186e6a486ad000e204c02380f30c3604cc313876b1a9a35d431b87a10f5208c4a894d758c4659e26a6c6ad180d189e0038d490c4e30b638696408c4f001c6a488130d5a1f14313828522ad189e00380f310261eac31185888c3703cc40986ad2b0e02940a187c50c4e59e2044c0071a92204c34f8d750bae176c044861b008241646a691f704a2095c61687a30e2a44826a6d05501e2576c38c960b0072140c6a68c2ca0ab0a54659833b255a0934616504184a21ea230dc00720aa3522044c0071aea176c2eb8d490d3e204cac380231c56010413f8c2d208216ac0789063067a1f14044861b0239418e6a480071aea16fc409869f2b0e008c71585db0bae01047b6940720932be458595e915393db6384863f234135d66a4869f000e204c6ba84fd209241547f685a90b56544c7b686c2a09313f434f88132b0e3fb42d595130e320a146514fed8c6e5a242c44d75800e35247f6904920aa418c0208d750b5216ac7b695129aeb204c83a8d75032e593a841c2072c9d41d695683670a06493a831d05520b31a7c40986c2a0ab1a7c825c8130ade1f12824c0070d3e204cac38023008209fc61690410b5603c42c4504184fe1a7c38c80392a6a064c50b81f69fdb1a7c0038813008e01143e28a1323861dac2d586230e321e826a4c0071a92515a791c3092aa535260038f230b7e17fc6a480071fda544c79185ab0afe409ea0d901b8c7e) (ReplayFast.packedGroup 6 0x3526a3e91e529363d346a48a7314ee353e53c8a6b038e29ba6a4cd4f1a922b6a6a7cd9d00d6256c6668e089a932cdc58f8a9309da318c89a87769a531adc02d865b0afe14ac29192610f864eb266acd5b0802159466a93a89a03330440596611232010266ec41b2ce9330640585ef252126fe3ad929490b31d6442c432b865626fa317c08b0c5e077a4dbc435136e3a1262cc48b1d0d243e3ad86e0821f163c2c3810f2671104e04581dd082617bc1d191731dd20e543d0c0f3074617bc0228091052a16243d08e6f1b71104e4878412982b1914341490f83ba022c405839b1ef245ca44ac7d31a022b1a41acacd14fe2b8c8bc8b268827077448785e90152022c20986990d36009434685ed00820e84b7393570c8a1ef43df932d1829200e18289988f4f0e849ab44138826077448785e918b202a42f6808b00821d8c1d08f510ffa19141f3868319424cb40db80250f4e20d440147a78f4e163241ac0f11ae620d48b3889498b3077448785ed0116010462ac76308523d4260ad445051731643e9828a921f022c32284130116077448180410116375444749038742451a45fcacd14fe243c57148958f82036a41ac0f11ae605ac06e48038aea3a522dbc4a70a15162e23c8b6f228e010223cc7611129104e0ee8395011617644048ce90c6d07b601487a483bb022c60a808b012a0774401804503da176c2f586931206205434981b90d0a10a466d84790f8d07760f688032836022c2ed81dd0d1a1a642458413212219e473791710db107760f6809510060504079941b16ee04d409f85eb0bb6022c2db8c03091642442c581dd07c2198c32f8fef22be00a4184926b07aa1b2c45f41dd8d0a49c41f68309080e3bbc9aa85bd0aea0f5408c81dd01b516de0f688030bd602540a080f316ee04d409f85db0b7e16dc660841507ce42442c88c551069330640185b72836104e24583ed0826424241ac025106a1f4457b8b0918b234a418592b098ab07bc41a87d116962ccc5718b271cb233046f944138956104a2dbd41b091607b440185db011602540a090910b2203cc5bb85eb008a16fc2148685037242cc0f78c950b6e2c2c54e8dcd14c516de18c87d1173e315454d8b330b6e2c22401c08b03da506c6a7880319ba010466e869b1a91200e61688029a9f022c66e865c9a9306e4b06476b8b0a11fca104095811607b404a8693185a16fc996941b0e8a40243418415034235242ed85eb0916424436c85910dc61dac5858acf153a2d4c299886524a51dae3e88bcb0ed5352666e8040985b135426c8680906b2c2c5948b4d1bc62b9238ec533160918be2569148812b022c61680950d1a3524a0d8cdd0082122c8488b690db2077c33c8948812b30b40f6808b1a92208431788030bd60254214840312921c72317cd49185a07b4045862f100717f421a861a8c5f506c6a4932d03da03cc0a0848b21222da471486d9066a1c8404588210f8a1f1c24590910b2217ac2df8f39106a10542148575061a397c299862f124a249c62589b10a26200c8ca4835811649c42f585bf09162524848859109563ce420988351a9e2c9cada8a9a9a9f1f44a8a409181220cea6a4c08b03da1974a0d8cdd8eb60834b38424f84a6093c34146178c2e18743e24ca184aa09643414c2d83da022c024960d09aa1364340869b037107b604581ed182b190ca0d4bf796162a744c78a628ecf355c59941ed8ece022c0f6941b09121d6495c41ed811607b43b3941b0e8a59045efc20b0e1a1b6a0f6c1ed28351ce62458c0483db1d9c04581ed2c82284c39c8711091601043ad8c048ecf022c3228766971b19fc3d247a19c5216223b5cb0928522a6c56685331bbe49ea317cac30c5e2c723b3c7670ed6506c0458693269a022c5098b6e8ecf022c322876b0ece598c3d747678f421d9a422c39917191d9e3b5952901161dac5ef8bf70ece163c1f3884529212fde045868d0ed631b4196931716d22e525efc76b01162dbc509871d01e62f761f3858e96df186c01f8bed0d051d9e12f8766908b096c344476b8ed6022c3498645108a1d3c44ac4330d012116422881501161a4c44a8a0f1cde3ccc30d804108520a043a88ed882df02940b78142908b022c3498895141e21141f3950f0b1e1d4407886830b7a093c25784a70f49283e2c3858901e626fe1f3861a912b1ce478b857c908b39bc04586930d0a1a043a88a17042203cc99687a79c520cda3b5c08b0f4246743d388450ed5223e2198b6e908b0124737868d108a58e432f84ab042258fa422c75908663f423d3d41b233a022c3d38b690e711e9e39c915f01e249ac367858e8f431914045477f8fa62b323b5d41b16d22fda39cca132476010238ec6850d0209743b346c3885249c2317caff166a170c60a8eaa8c371a1450b86808b1710a42018948812b022c34687c711f618f42ba83051c263fbc04a87ae8657134c267868081af1a0c26b8684812b0f84938408b812a001c2ec808b072a0e8c40487fb17da45cc195856b0f8a1f2435286ab2cde13e43ae86310c721c5c2d581df02ce035c236432b800e02542ec808b2be6001c04a85d901160cac40487fb0e420e541d191731cea3ff4317966f0eba134c2668f4d0b162f7c5ee85910b5216aca89963b2c5605dc0c886bf1d122574327861a8d7f25f46e095268c6f0e84020462f8bb2)) (q (ReplayFast.packedGroup 6 0x2a945568aa10da229225bfc87d16fe09d24decac9158e1b9c4de4c6b8aca42a420791c90b5a0fa4285846a97f7159465c487d94ba2c8c5828ab10dab3d246fa436d9e9a0e3c1b68ac51592292c5638abd14d2025c17096ed035a34b21c7cf4d10fa2cf21b6c36d2c220e3c13aca5914ee2c045568f4904e90e3e391918f0faa299a1b6ca5d16462ac41c78cbf1be9041e1b68107049631ac08346d182a6106c2768f9706eb38f4307436d97f6194c3e68375020e0e5472c8d3519b21ffc3fd802706ee1d7c3e287c7074a158416881390b1e1624b0e81eb0d921b5436885910b5e146c7e98ddf06da3524131823902ee3824a76949f0dea0c8a704c9a31352230442192d10e6535266a488e91cba53b4a4f93d92af61bd46ca4d49a3ea1cca66cc1070bda17bc66c8bfb0ca61f3401181071c1218fc6a487ae9c130ddc1ca85d91a6a39645fd87cd1c1207ae55a8acd164e298454d81eb161138261ca8ddf020e1fe41ca85ef074a3964630803f04ae094469a85d91cbe3ae470486e3172938260118d351cb22fec1ca8e750f8e07cc0bb819f046a077c29580651c12193c4ab88c710861ccc1be82a49ceb008c69a8bfb020e1f0c0fb819f046a2e5272fc7c909160b4436e86e30522148c294859100ca397c55a8acd164e29846c18b089cbf377c1918e25934626a4460884325de1cca69ace5917f6041c78c8dad004e17b42f784391a6a33666f787fc97f7041c5fd8cd90495372620d84ed275d33660838bfb18d753443fd875d2cdd2fee63585610bb22fea635c1071c4a0e546358dc9004e0dd474b8dd91cb2041c3fc8cd9183253d26e4c7c50f8e15a41874cd99b9215a43e286b70cb633642914dc99d2e376418787c70d6e196c66c852b00ca37246efc7d5153d31ae72c81071c4a31ac6ef92a51f7a008272cc5e92a1538963ff87fd243a17bc6f7c75f008131ae0838375072a31846ef85650f8a009c2f787f9074a095c63586050a4531ae9a385ad0afe26b428586dd0f5a0fa42368029046a31aa6efc39518c210e408391d71a6b0e542f787f9074a095c148894886eb041cb30935b0e8e34ac2f785d906ea1ab476c827f008122560a980971c350dd6af981071a5617649ad87470ffa3894b30839506ea095c1288d350e1a4d1c14885230a5601942b48ddf112a37266f78b7f8faa187e5528a671542337452443238faa494c541429187c60f943704107872a041c02380490bda59843ff87fb06ee2fb439084cd09a654942c3858f0b224d1c2d38dc904360c8c1968f4d0e2e0a4472a861f0ca715a48c5461fa112194c2b289bd0c3e2c9c5bf8b088c3f01ac1a7837d24a6268c4d488c11086187a72ac3032d410a4638b8291047206749b180211caa15947ab4e55a9e23d344de887d1c9f393ca0049bd959226f45634e4f9caa37c46b38a5d1c9e2d0272acadf231e29aa727c1c71c53337453d4dc9820e17b41ca96612861041e0838dc90eca54fc3fd4dc99b923896b0c8ffa9b93041c7898dc89c370b2465f93a69b93041c1ca83751c36015c6e483a50ff204e48b4858e9c370e549ad8f8711290dd65f587fd0bde0e92083c375020e3b3ca2e4e09963a295c5558d8315fd37be52c8b1f1602360c5564ddf958a292c55e8ab91aeb33745344895a9b22cf21bac5a7289a176461c4107820e1ff41d0945c820f0e54390825f04b21ffc2f483750ad2194c03f87c901a201941688c970f8a462c44a87af1aea40fc7a68717020e077c29185910b5a1604285846d082a0a5c19b833d0fce268c460895d054619b45494d7588721adc32d85231ae715fc02d489587d2190438b86b703be592c23680370a15194e3e285291aea35fa1bac3750f5e194c2b28c190f8a1f2438b81df27520ab4294465386ea0114390825f142e094c12c87ff0bd210e401187af0ffe17a42df839528fa22546ef829500d635cc38b949b0ca6077c9d483ed0f8616140f99315066d194e7a680230f8e07dc1688177033e4c540198337010a160429583ef0ca625344ab8bfd118e4b44a574d738d4e102478d8f5e9a9338ac14b48958b7e35cc14a8d4900b610242c2857f0a56143693b833686eb097c3ff85e9072a22543e6825f04b2190438b83950ffe17a43d68895004614346ef91cf06660cec2c283751b5a5ad4956437584a6097c1ba927703be14aa6efc5bf0bd251fa44ac3e90042190438b88950aca09ac0ef846d0b6e148a44ac5bf28fa190444a949a8f9b15943e6406b80d62a4a6bac7c50cb614a26b9d47b28fa35cc76d86e7137a0d0c7a78cc0937b2b1456089bd157935cea9e8b3899833b6c3738cc114b229dc58f8ac504de054c70d4cc19db644f4a55897d1dbe428455c4395901633041ca8cd5008234a62f68ce89a03333427690f499ab0e749ab4c198d4a30621caccc110160e542f691731bbd0e566b9880b1ab633046808def00820e743ff85e907d21ff412987210b7e0e546ba864119aa34a46408d489bdf191c6b943958b4e15842ec839523a248a26efc7fb1b7f134c7434db9a4c202126bfc71703bd35ce6608d730bda12148b98e869ae733044058d7318a201026b9ccc11ab635cc1849229008235d6184880b073a3c8c13e87ff07ba044c7c84d739a0233046ad880b00820e741ca87ff0ffa16fc2f4872104a6335421c8d29190235246abc4091fdd) (ReplayFast.packedGroup 6 0x1bec5818add14b6504420d80970e66386c2e085c5070226cc6bc8ce311b9196e5f382d313d50db60838807101201440d1806b072a26f4169834f004a54bc1b685690cb61b9c5818add14f2106c0d68d8712b6258c66988d310860a8c165931300ca47ca32dc65b04de1f4c5908b0315ba365420d966512f9196e6a78a72851f0b4c1a787cb0cb60a3a0d1cd5503c101460f0839500a228eca8f405180a207840838807101228ec2b283191e9a068c49986d32bea500c3f587d313f228c453c8c2115291fae6498b2f152e520453d41a38e2e15940d193a903be1f2c1688f4d27520fbc51f864d12aa2eec66489a50fa6296c5819411152a490c92980650b22149a0d1cf4d17f654bca018f4f03462cb43f58a7483471594a9381ad231e2f8c39189d713f2296c58180970596232c4668ccd2a721644888405183c2041c4038809072a01444de824b0fee1fd4501966e80a3041c02883951012201c0d181e11477278c515d6e7142b0104504c5ed0eba280e323879493e705ac088933693c7011cb7849739b0e0624acb41a3a80624cc035952f05a62f9c1a787171e9a15a40d1830d0f96077c147c5230a52164403281eba17a494a0d1cf4d145657d475f8a6b038e29e2028c1e1020e201c4048395004607ac0e089732dce06fc1478a3b00a22a4c52c8b1f1602092c1be8a1480a32e7cb73837d00a229345698a8702a6068a028c37d2dce13b40288a0313c6291c5288a5708361bd4787872b0e5a27cc8ba859116f65bc493e49f38dea13b40a5815110be212c00c844b120223fc7488ccd171625f48b089e59b221952028c4ed2dce054c028824b15fe2a2c1d186f522ea01042c88b7a80a3054c04b80510dea5bcc54889f3243901460a984ed00a245d42c88b7b2de501460a984ed152227944e18a091e1e28a43908ccd0c9a0fbc323848b07da014426a843894775b9c52e8b23160a2a5c0a982dd0347025c70d837703450a3e14a8e5506061ebc9a3828f0f7a4b4a4b9c973280528a6276894112f641ac30786111b2a17148814973820e201c7a6880912e60df4035952f17ce27ae9c187d314b62c0c0a9841b038e359c04b87330e4246ec70d4973820e202440381eb03c254bc6f89383100e3d34a0081c714b639549a388071012106c0e387330b7e593a399cd471c7a3e5a0f5c1e1020e201c4048f4f03d61ccc4b989eb14b22c7c5808a93049628560a9809713e70ddc70d49eb820e0c6440489eb13e6289458e8a8f184229ca4f5c99d13d629145378a7514d629940a980970dea386c6b383771e1927ae18c826f147628a44f58a15150e308456c4a3b9406278c5238c2114ad28a60d6801703a2228c5c582c706ee092a4ced6e7176125cea01836d8fa60db2399c1e1052a3474083880703d63d3c4048f4d0e66296453b8b1f16022b6c0a9826f002e025c6ca8c33016d1cce7a681eb06da1c8c727436d94b62c0c56e8cdd14f107ae59c8a5d160a38a456f41e183c2542c0f581e1004e15a43e5830d020e20241ca880712663a5c6ec8eb512e60db471d89bc86db07ac0f080270ad21f2c1868107100e0e5449988091d2e376475a897322560d3c1b68aa5155a2ac45508a67083609bc0d688e106ee2014390921886db07ac0f080270ad21f2c1868107072a201c49994f883d70784a8581ea84eb18fc8e441eb83c2009c083880710120e5413a8ab5167a2d2c5668b2714c22c241bc815305ba35ec04b81eb11a2233462f8cc911ce2ccc05b90e1002a29fc51d873284eb0e546ef827512e6041c404836d225525ce2b281e1004e225632091c886db041c40381e1004e09d42b287cb05a20db45fd889506ee20144ce928f1d0e0f8c9d4436d8aca07840138107100e20241ca802106da4ad46fd85870b5a142c368cc61243909d61ca8ddf020e2024abd86d104ea502a30fc6411e3509d60838809100e008c1ca8e2b04ea25cc90e861e92e7318430fc43912e509d643e82751e9e5844391861f06863302368c1071012201c43e802303c20e5466c8b7f0da2201439087d5154a2ab46b38aa0933b0a5c68e4733804e0c0c4ce8805004e36fc0208a1714511b4666c802706ee28ec36881390b12164419189a910861ccc1a78ec12ce51b461bb86d105a222563ea8aa5149222545414a3b804e0c0c368899d808a35a2368cc61074a00fc51d41e1820e201c40483950bd217b42f787f70fe61b444ce89330ad22a6c59e8b4b164e2c240208dd9061a0abc36987cb16662b8c276841b1aca2d1424595df0b5e4d1c8b38b6103c24af25b0c20904ee09824cec9330ad244ac4ce86d31d6a1a94635499da8ba15a42df848b0faa2a945568ab11542106c4ce49338ad24adc0408305126615a41828b6103be1f2a4cecde30b22577a368c39517260e540838809100e16fc2f487f328ba267431f89ad21521b4455a8b4b164e29845848ae302a635ec27691e10c1d1b4608388092af6041c40488070bd221f41ca85bf0fe651744ce863f135a42a4368499d933a2e4eb438a9e933b267455a8a611de22c224cec87d19b244ac65f85650faa27144f38a0d154a2ab45248aab05ba054c5d78a83069e26745c983230b22149c6da80651b752e4e4d48e251c12210c03880671ad6060c5c94baf812e159465c8baf14cd336643e8e6d0dea2c7452b86d515fd32fe89586d18faa))) (q (q (ReplayFast.packedGroup 6 0x3adc3b08903142a54cc2c44a1587361ccc0288eb70ec2240c9a385ad06c2010407994210b1e450411283e724e222fe45f857b275122fe0ac8e7e8fef014475b87611206208c789473380a217b42f785d9117e1ccc3a68ecd0082203c3fb81ed2bf614ac032864503e228fc5228b570f6e262c6698a2b142a2b1c3768acc948b2d0c59886ed169d28fe51f8acb15862a148cd8a68947f4fc45ab87b71316334c50a8a2b9666520c6e84a159f4e262c6698a151536550c1524a15a7f6265e1a78c0883db4d1c2d68581040e09ec28381ed066d22fe2ec85ef0bda014431e8f1b0cc6186c608819917622fc43f5c1b7276d1cce39987eb073601442ec85ef0a56148c2bd80d5019e2ec4322832b0f5e093c2c6929b07a91fae1cd93470b5a1604a10820717611cce02885ed0bde176441188be83c32d0c5908dfd15b906765938b0914fe2ad43f58a6080a306742b280510d321f14404935b03c21d842168f5083c3100429185ad0a1610a4235419d80a206742f4843526c10676028819d0c861d5c51d82af0bda17bc0f0804107c2543414842afa3ae3ba20f0c19d147601443ab8643135a4aaa0cec051033a078431e868d0f5e0abc204866305560a5a157c0510c7a1a3499684091e36198c32f8fef268e075c69c852b23f627a404241e180a20abc39981e1033a01446bf83e10c8a1ebc9388303052d1cce0288733241607841f180511afe265c48189eb8c8a11e4a87499783c235fc02888998bda17bc3e1c3e10c8a186a399c051033a1f04694898526f63b320f0c05103c20abe40386930e9a1cca0f0c1e100a20abc49982970dd10abe1578529033a01449d482ad0dd319143d74395836e1a1a157c1e1289a067402883950ad21f043e18f4d055e1ccc39086e88e6734a43fd87fd0bde19145b746e99f0e22620f0c05103c2201cb30874d130a3b320f0c051289a06741688395132e240c37485231e9a16444f58933061a1ccc0dc87bf03c22d2c5668b2715c629fc5998a9b2a8613b47528e0b12f50786a8f952f03c21c8460a49eb932e1ba41ca819d00a2280c4f54a1183d62a3a4f5c38d061d1ba60288903033a1f04374499780a251340ce89970a4614a403289eb12660c3450894d11ef128462c085911e9a17bc2f685bf033a0b4402887bf0fee473c02087ad19420cdc19e8a1117ce1f9c5a58ae316662a6caa18df31c162502508c9a3134e23044a382a320162a3a4f5c5230b024d1c294839513d6280e18193a893d70c3c15689e386ca22bc5d849978bde17b402887c1117f3b343b18bb08b170a54a698365044e0ce20cec19d08120674028832124520e541f189970ad2146c84888bf0b0e17b4190858b0b7e0abc0d18b9322561f546fb8aaa917f06740288321132e146c61c83e1117d265e6bf87ca917f01445d8876307423de43de8f5091332b345938b0915c62ad453084ed1af628443bb487d900a04e42c7883587ce3d420cec19d28b91fae7a490de8ecf1d847ca4321900e3f12157cb4b10fa2b220d1c83516650676028819d0c7a1a3471a932d1e361f1c2b48fef268e435c3f993b72cd617bc0db8040833b0c842f685ef2bc20abc190876700a217b42f7858b24520e34028819d0bde16fc1ca8bb10ec60e849ab87bd0c8a0cac7a886831942093c20a81a10346424c29541a38e2e3d342c8934704720cf445f87e7134626944d38e89114e39744a38e2703462b245918dcb14b9068e3f5864d0346532c56041a39e9e068c752826f18c607442218a868fd72c746f98ad88ecf1f2429187f7239e0a549d4458b8d361f1c3f98041036e19148a9432180a20c841c7c74d17d50c86157858b00a248a41c68051072a0c8486b42afa45201441ca8569055e47bc7a285ef004a459c95e43218e2e00cc0ce838f0c8a0c821c7c903100a1d841c780408e67014448186e99a523c4a2c5c05124520e5434d858b0c8a11e42d78a0e8b1719142c586bf87460e3e079816e871b191499641eb869e07aa157d22900a20e542b4893321ca47bc2918f4d004a164414792e5100a1c843b3952f2a3e078635f8e8903c225ec645925327f50a3e4f992bc83c359f43bb8779287651dc63190c314e5068e7ff8a72820f2b3453f8b33156a265c54d40bf85ce2912028c107100e20241ca81e100a22b345938a3b017e17a42a79361082a3cdc5a58b3d168a1c8c571854309da38544ae897d0eee481c7a682af14fd02fe08381e100a228ec4038809072a02fc2b2838d0aca2c245a58b3d168a1c8c5668a3d13ba3d34599838f17f61b4c54d837d275229841f7944f1cfa25344aa841d17fa2e2c664866f1ac65b040338f28817f041c4048051164e201c5a58ae309da2cf4584841b072a2b344ff8a3d13ba54245b38b4512c2258c4ae8f4d0dd21bac3918cc9128e234c4be81a322b2481c54d8d9314fe0b4c6b1861120d634e4b608105113101460f080510bd22fd408388071c8a28ac9b084150a9e0e542a1826507ce24cc2c887330c821024a9591fd1e5a019405f87212a3e54bc3f58b3715261b9c14747eba7f60d3c16982a31d02230a399d36107c247f40328f4d2a3e4fec1b6c34f24a60b4c85e405180a20db42b2838d8d4a22521b6c1e100a20e341b6465b93c628521b6d403020e201c4048051034601ac1ca89bd03c20b4c1b68d392a5e196c9e986e70dfa) (ReplayFast.packedGroup 6 0x24402880310bb217b42f781ed0af601020f6c0f50122014401885d9080a4d1c10a85910bd216fc5d8823b03da28fc3d9473581020afa0f6c5d90bda1d541d081ec880b5174028840527e115ee3aa880f05023b62202c0f50bde17b4202880f2cd110162bd93cf0812101414a83e50f5d101607883ef01ea024402880310bd217642f785ed0b7e2d5c3db898b1322264c6668bcd128e58a4abe887d080a141c01c8bb104f61e9437193f28af703d40488051006217642f487350a56148c2bd807f0e325a6243ecb3d13ba2c2457196cb16891cd62ec85e900a257ec07a8091006217bc2f685bf0a56148c2bd807f01aa034c39a887d007221f42839629111e26f614281fd046a1e9243ec0371dda223a3cac7d30ecf2cdc5818add22fe29e239acb3d13ba28f45848ae3168a2b3454d87b308363b94175898916fa3b7439a8bd288cb26f456640f5812217a42f6843908ca35cc07a945c8d7b0c04979427787b256941ee40f588ca102407a41c796862d245a786e7038d03d62328bb10a5617a402885d90a4615ec069807f01aa02442f684390bde0e8432080f507da11fc7e9882300721aec3fe819304ee285c0f940f58c8203d2232c46500a202442f493fe88cb014404885e90bb216fc23285910ece1ecc5cf899113262f344a38c0d2a11119602880910bd2176435e84648f0b4d0c3d94465812211945d887ad00a253442ec8f810bd257ec295852300ca15ec03f8f4d0e2e071c3d9898b1322334c5e6950928920b641528997221605dc4de833d2b561e1419a476796862d2459886e5038d1196028809129a2119439085e90bb23d340e387b3132239745e6967d0fa65422232c051012217a42ec87fd08ca1af61f78f4d038e1ecc4c58991199a2f34a02864d16562cbc56c8f271659071e5708b0716862c945a481c7167511962328bb08a4b26243918b7c88cb01442ec88230bd202442f6843901eb0fb42c2847f2842081c7468038812302442f480f51dd2475c3ab86430bd2240c3ca8bc3008103d604885e90a4a18f407a874d0d163cb460d887d16dd03d6048852501ea1d843b1945d0c7a1ebc35e85e9052a10d42a484092a1e11fc02080a1149a435c348846481eb149431e80910d7a17a43b38a0f0b5e03d434884350d011d9e35e8b548a4b02442f485250e9a3cb43b3804510fa1a5c5b04767812227ac292874d2be2203c5db85e90ecd2ede3228f2d007e10d43444a0f9e5a17a4a3649eb8a4a02443a685e912062f0c02084370a7e15447424525a8ba024435e85250bd2014448189eb16aa1d843228a0f268e16b49f8871d130a0e8c079882326aa508421a82250a921a14046813103420f5416891ca96ab17a4399c0511d6d1af621a95548a4b51740288525012217a456f8f4d0b5a3adc390876127e201044c283a301e61ecc411858f13162644a108477119239740ff86c72cf9149604885e90b0e16241f186bd0a4a19e4ad894c88a4b17a429246bd8bd21af2048c733012204262d385d9262d0246084873301220abc399875701222d52084c7330122042415747398eae1fec774864300a24d1c3598adf20fe208a084c7330eae190c04880510bde2ec44d68739142a07c40848baf8916190c4878f6904ae48e239cc7330c861d5c4d6809109163dec39c49e98c7a0f8c32f89e91fa508e614183d503ae08e207ac05115be20145b081b9008203d462993b896ff2c246bd8acc96cf19640ef4b618272163c32283e723b52b7e3b1914714bb1fec52cc39d1045149645d880482130094322832b1ea255242c683e10a4a03d49f195fb062215ec08480da947f264c4a393d91f0e55f44ee89ff164e2c24566860b0c125b440a884e71fb928564078cd4917f1d8c0db8c148e670244a2e432f8dca309a048ca3b0e6602443a6832f1206486c3fd83a30f22077c38e488f94ba4fea38ec645111e0102197c73301220cbc9a3857f0e9a1914a688bb1191e081c13d879104c2077c33e83ec865f02442ec87330d2e1a2c3a6805129a22ec4647880f0f3a1e440ef95fb0c8a1ebc2958065065e16141f3868904aa28fc19b8a45067a3e94808910b2ca50cbe32283ed0b1a19f4197826081231ccc028871d1206024431e86910d7a4d1c2d685a71d6e1d84232c7af052a01442048041130a0e8c079882308ca508411586648d7b240c2c4966b2a6502463998d7f0e3a240c52c873300a21af438e890300a21914447950f008211fc4c283a301e60244b0e829510464d5414188be8e3b2ec450a863d0f5e0a5402887330d2217643b183a126ae2264204852b0a4615ec06a807f019e208c54881990cca1c749f84a9186c209e41ea471d8b7e1b8c38e858508fe2fa4a10471d852a3e9c4c48d27132239741f6858d082a19f4197826104c64e1438e8a910ef9285639980510d7a28541f083e51ccd28565d880510bb20e849ab88990e661af43b18f810c8a55641f3858d01e22852548c4ed173d29ee6ff844a942b1c5c41184b126aa09f4b03803891334d1c2d68581040e508441147338e6622644f5c90307c627aa44cc8990e671ccc4818a150e9a2014537c3a308f311e40204a5d8fa62eda23cc64508f128563998a15120629662d38c690b0e294607995e2949b18f432f8f1b2c72593a50ac0510e66240c75b87610fee0e6c50a953316ed285639980510fee)) (q (ReplayFast.packedGroup 6 0x5b9c274934704f2082413087d5034233cc55244e980225b9c02280f526620fbcabd84ed088a106cac24325808a2c24ae4841b07de4cc49a38279041219c4130431d80a203d4008875f28d10c5e24b844482f3024418b801081eb01440bc80f5002102be3d98993128e26445e68d4113fe2c9c5718b091696302c20d8ee5212e13b4395844b0c1e048405786f2862f5b9caa04179862e00442df85e9063a05e44ce9616862f17a42df8011063a05e44ce8316863b024459e8011133a52f218bc3252b0905e65718325161103d65d880d5adce5302008c0f50022169c2c383e72aaa01449f88011062e204407a85a70b0e31a418e840502f20f8c60e8c372662140c3c780ef073e00e41ed836901a905e640885a70b0e0f8c0bc4405897a294218ec011062e02448d3831c862f01449f8945d01ea00440488405062e37842749383012203d40088405062e37842908b371606296c3d989890b93349c7254521812203d40088405062e37843e984e9959a542497d8a60880b31a407985a70b0e2034af183a1281d0c5e0088b57062e02442028b3713ae28c45818add16822a545638d51069e262c4c889891812334c5e68b8b00ca358c87f856314b6302c04b93110e563d6a202c7d3062f03d40088091167a2b8c5849479101a1ecc4c88bcd019336c4605401180a24fc4a2e80c9002210149a380f501220c5c1cd84672872582c7229296862f004406482950f5e10142d692ad268e03d402883e52776150c28e94d30572064418b40c9802210149a382150b2203d404880c90a4254642a88f8709d1162e141895889d32cf44ee8a3d13fe2c9c5718b4515362ad45308d0b05e2262c4c8899319a639745e68947068e13a47188b4a89d313b43918dfd09d242c470a8b970c222e6411e8419024a2daa290c0c900a2101400885ad268e16bc2c880f501220e6c1b084671e5a391439085210e421d9c3208409258e3c6c02086bb0f66064c4c895ab1cba1b8c2c54521964e2b8c5a28b4b09da1ecc197899113262ccc72e894721621ddc30882630dc60514320840920a20f52064d45d00a2101400893470b2203d404885c900621b042908b570f6e26245c58991179a35044c58c8b0122014401880f528061f4c56e8b2d152a2b1c44792531b020a14371864b0f1a05dc064478d8e423cb43d2837709ba49ec3358444819319b4337841503420322360c0f5080a4d1c04880110b9201442c88b3d164e2d145668a9b05d61ee44c589911312334c64e8bcd17161e34360817716660ea40c993f914fe0ec48c246c1959a2a6c1758ae301222cf43dc8993128e26245c58991179a262c6698ccd13fe28f44ee852f042a1fa43c68177075219446d3834d07e62e6442789370d8219b420c8ed1226604ac2e9478d81222a6c566805100621e341bb93f924f6491c14281a1011a4b34aca478d81222cf40288f2d0ffe1c843c6866d0cde367420a81a114fe03262a4853f2b2a03240fa45c980a2208c75b8e450ffe2f545f6952309a615242a885c880a70a140c881fc8023517420285ad268e03d4048801107360d842338053052a0ccc11395b90f6626445e6879528f1014e028809101ea10149a3801108ce0e6c2c880528ecf3d343d989911cba162e3e9967c88cf0e6c035c80f0ffd014e1b083af0632014ca3c806b08ce1486320851b88123c6a233c2d90f6e264c4a3898917160ebc35d828308ce1f4c5908fe52826184418388de88cf0b643db89911a82119c4c98947179a1f4c59b89f916062b745908b4120c22ea2029cf4d0f66262c4c889891326322c5e68d27128e5424a2494030fce5a4c5cf87d306ae2c0c56e8b411fca392460b841b1ade44b4308809f0de5004620285ad268e16bc02887670a3614840088295255a582c2c594d305720e8c9f1819102d60094a4b401180a6024428789e506ee0e841d1801093cb0244028882301ea20043908b5713d61eda3b3c051080a16b49a3809113ca00c402992ad052a1d9c3db947105a24a723b3c991179a2a44a0187d316062b749d0841b0ece28fc76e4a91967a2c245718acd08360b7c6c38edd14fe28fe0d082852aae06440fb83010045014e048876d0fd22d5c3db89911a8227ac51f940308ce547c5ab87b713222f34b4989891a4e2e2c3e98b03152a358c60b8c2500a528fe59e89dd147a2c24571968d168927ae4c88bcd2bfe562a4f2c051080a4d1c10a85ad0122143c4118465147e0ddc1d083a300220a5495689e518222d64a69806501021eec4c88993179a3324a8487d32d7d27967a687b3131626444c482df199a39746a08bcd1716349c233950921961f4c1648b3713f22c0c56e8b41165a027c60b89e4802311945ab89eb0f6e00444c58991131226546698bcd1716210c5f3950928925a7ca01834f274e315c02081b305463b0407e814b00be12cc8064a3f81ea1ffa13bc02501b503564078589183a4cc4295852301de422406a8276880b03d42c38589080a2944a2e4a0f8b0e29442c449eb8f6e26444c48bcd171649eca24440581ea161c1f3858913d603d42c383e3008a4cc407a84050b0e0f8c02895fb0b120e742958523211203540678a912c9d27ae13285490aa24472202c40501ea161c1f18045266221f63aa857b87422012202c04901ea0244028882327ee1fea0f6c14b24d903d602893f101ea) (ReplayFast.packedGroup 6 0x3d62e890d881a3034407a8259052a4d1c1b28225051e11a402040f580a24fc4008840101a20a5412c934706ca0a3c11285ad00a203d41c680111886010488f8b7107d21ecc75b8993099a332420581912d4256e4a6982d12d8d0a3e1d096b084b303d406882950b0e1624079964f06ca578c841920481a301449f880d108d203d40688011081e0964028845b051e16b49a38eb70e421d945ea8641040e1ffc78d88230d5250847d385831322016c5e684150fa619b459b44698022103c3208b7088b70a3c9a38011081e2d145a58b3d0e46374c354861e851f0044207868f1499034602880d127e109662c480f124c908961d180f3228103467a680d107de1e145a28b4b166651cc54d40d181a2089412c8f4d268e08542c880110876143c22d93a9063215343d9828f131626444c48e5319162f345c58d2705b2500c92996930fa628c45a094131f3204b4795445b9e9a2d145a589dd147a27fc5938b331536298459e872305b2342c42d913b250226444c48993036613942758bcd1a4e3324b2683f911e223e43388441083e019c926422584b23d349a382150b2203d40288eb70e420894147c7b3131626444c48993191639745c58cc90fce4fec929835705b22e7c3e994b314622d0459687792026466c234422581ea014412c8eb70ec21c844818f4d0b5a2d1402087b3074603cc4c587f70b1e2324a10847703fe1b1a068c25901ea00442b3852901a20894028801101ea159c1478eb709ae133435d428f80a203d43b28eb6844b03d412c80d1002209642c885af0b5a159c024850b1e9a1c5c3d9898b1322322c5e6822527f6494c3e98b41165a2b1c9e881772b5508967a69605167a36bcb2640d18022159c2d6934700a23adc3b0850b051e0e8c07989850b1e208c1f38f5728424d540ac80d1044a0f5222bd25d15350a3e481804084b303d42c480f10b0e00441f192648457054c16e924281eb096407a945d0b024d1c14a89e281eb517412c85810b5a4d1c00880f5081e0a3c1cd9421239e089c11587ad0cc90a3e12c801101ea103c14793a90afe4d1c008840f0c823c6c22b805a851f096407a8011081e159c294857f0bde17a402886412392016c354845b1c1a0a3a12cd45d01ea355412c43158f6e1fe49af947113263324b614259a8ba03d4008840f0a5641a42b390890b1a2ec41f3805107420964207850d049a081c29590690ace499493b811107aa3d7c354831484b301444118011081e0e8428682590ff91fe64c98cc92d7d1e26a3889931992262c6698b570d5207d40fd8177002a0a945458d8f148d1dae20a8f9681eb014407a8b4300a24fba07acbb1002210043b580f50ff21e24a2e8899852a473a3c4c76b0bd2004407a87f320fa310c12987f90a560194a2e8789068d1dae07a876304b200443fc87210ed610047a6945d0afe16042d68591239e508419b87ad16ae0cf43da83ed1316264420a8c8b179a1f9c3cac66d16791dae00884010ed6517225dc4bb2b3d1dae07a825900221fe4286c5230a56159c844850c81eb2ec407a876b28b91e3632286c08ed701441d088990ff9125e24b84910c111cce34e8c548d8310a41f646bb88d611b400f86b48ce334f44ff8b3327562a6a07ac0f528b9102e35a802108dd03d65d883a101ea0a5420592ad0666081c41f440b8bd2004498c82951e9a1c5c1d085ef006a102c0b4852b00ca1ba43d9899113263974664834716ee0d7c2c283330962093426e83d505a20bec3388b4116062cb452d8b4514f24f443be8097249519c63e984e996962cf45998723065d0d1e3d9899319924d7cb6240f5868e03d4274801108023d341d085e90b7e148c932856701e21ecc2c694211316262423b81ff1192349c7cc86c726d21f4caa844e98022102c01b80352c950d1e02881798742208c3fe40f58742004402887fd1046100421486450d120fb412a876a81231c8c5cb8779043243ca008c0510122530451d80108123004407a9695012205e4008874701ea475c402431d8e12539c330423d827220120bcc01101ea1d1c504966f100905b60cb9018812303d4008809100a205e411e831d004e13a433887b31322264c5e689470d7605b436087212c2e1ecc4c88e5d068d1b0679687fb073e208a0b6c01100822dec0b68c9a8d77004407a80912a3215440118a61164e2b8c5a584ed0d76011c98b8591268e06fc3088153159a439cb558f2d1b3e29fa35dc01101ea043c020467181225502192c63f1e3508f60bc80f50022024418e802709d254642a883250e421d7402095410f66262c4c88cd31cba2f3411e961700221c8404880f5004e0d1e3ea8aa9156213b43bb86e30a4239b211ec11f1536277451e89ff164e2b8c5a58ab514c213b417883470eee1b8c11e8b330a4318fc20cc4090cbd08f6276958f2162216c809866d047a213c20c8440864b13a418e832502f20044796839f00822deca6b8c9a89d30c7427480910022550433896170faa1ecc4c88d4108722aa45528ab1083613b429084448ce31ecc4c88d4108725724290c3ef129113a607a8011021f12240874325863a03d400880511046475c3ff431d82f2004418e875d22290c7607a873282f305e4008875f00a257c452c8f2c82f30044b7393d901ea00443af831d073a02440bc87b3132235045e696e7064a527c008875f073a)))) (q (q (q (ReplayFast.packedGroup 6 0x42c0f382b316862c9454c8acb00960c645a48b3b0e46004457a85bf0bd22c1c6878a3913fa276c21d823b1ce605a4625802b0c92080429a8929125a39745e688d3172e107416991330362358c47889d52dae40ba100c64918961c8c739841d147227f44ed823b17a6027c04e8b9713aa2dac4b0896312ba23cc4a388d312fa5b5c1ca85130402401a0b4c7231ce6107451c89db2bad00ae5a48b310dca2cec3918a3913b63334464873b14161bbc000802b10ae2434458820302d10ace2f481e70b7e0acc5918b0516822b2454b8b391aa2262c4c8898913262f345c58d27128e14cc2028534868f0e544ea8b6b04020d1a202c5e9160a107400889d913f628d4579823b0b7e2f4c1ca86c50cdd0e5620e8c4b1a1e358c04e89d516d6219c0bf8347a00e2e648d88608868b10748f842b38bd2079c2df87b3132226244c98bcd1a4e251cabe82b31386394c549913715150c4e20e91d4856700442df85e90f66264c4a389911cba262c6258cc303ce08ec1598af116422c0c5638b37213e0bac59089f913ae57dc5a286092da21f749628f9a856717a43c981e706261ecc4c58c4b1312349c2df85350a66329c4c989472afa26445e682b329d50c4e00885bf0f66264c4a3957d1312349c4c88bcd0bd2272c5738aef0a6614d4159c6b9172d079e0bc945b02f2042c00885e903ce1a3c62a41e783ce566213fc7db1561079e2df87b31326251cabe876303ce071c13f8a950fb62a0a13fc7b31316334c625827f13ae27e45638b2d155e50bc84f82eb067e060c0c58fad109e3024037882484ff1ecc4c48d27047609fc34e81b70d0e1054299828f8fb62a9213fc9951086264472e898b19a63ea413f89d313ea2aac5618a751a1e40941a289131f361c9c7f3427fa6121f6c74c41798ec605e20f5c69d0729071e4c48d271316333457e81c70d3a06dc29984150d0d079e3d9898b199a2bc45448aed18c61ccc53641c796422c745478c6314e5042ea2e85e90b7e05e43b1810a82d31b1c25d864c8217071c232947916be57f44c44109963e2b5c6788afc81a32aec52796371aa501464da8aea8023004406880510bb2203494c40cd8c86010a028c0d100a21d1c32d80cd262e014207ac04500923ba43218b6e819b2ec402880d1019a004402884012dce4aaa066d3470afe3e82028c01108020344028880f01ea004462180cd268e0a1ca2e8369052a0e6c112925f07b5033606680d100a2203c00880f5188641f42c385891dea042445d847f26ce4432084c40501a10146008840100a2042400880f5188603340f581e728b5042600880f51886042c2d69347019a014406880d9052a4ab4112828f03d601043a98295255a0a3c02084fb0212534c234822d0f490426032851d021211d2085c0cd0b0e0f8c066858901a2042c3aa87532a665172085d45d019a03d414a852b00ca0044863907d2632161c02880d101b2042c27d847d099e11bc01c92ad02130084aab82d10211042e2c480f30c6e201207ac0110802517406680d10216119c07a410b80a2034400880d919ee190467d40f582d20334068810b01ea16bc0f5827f0ea61afc020427f80a2004406880cd01ea042c0b4827b06264d1c06c804109f60acc13f93a885670084212846e84ff13ec4de84592bc6136a085c0cd00a2004406880d90ace042c07983a304f6163c3ff83e70f1611aa085c0cd01a2004402880d902d2283c2d78591021509ee1d188048217159c0b5804109f611d4235801f082a10b4085911f0622019405480de8217042c5ab87b71316334c515888f15362cf4aa18bff14fd05a60b4945c83d700442a6854283cf51c44c48b8b244a3e1c2e8416981a2033443e410b95322d3c5228acb291607aa07ac0cd01e9036634a8030819b00442008bb1019a0364a2e83a111310366066907d0bde0044621816901a214ac06c880f05020e741ee82b307b50366066852b0022310c2f4805100ca0d1c9f840cd802210045d880d10022033435086412392198c78d8567268e14ac93b819904fe0364407839d1b7103669a3852b28ba034413f908900ca01442f4801107420cdc18982550f124fc2066c0d10eaa0044028810b0b5e4d1c2bf827b0f1a00c40f3880f073a1e8c01483d707b63e4406c80cd0a51079e08585af22ce079ca2e43158622037a0f3c0d102164d1c13d857f0b021d542f4801100a20e8410391cf1eaa0cdc13087ad0f1a0fb401481a1006210543d2845108aa4ea407182d127e23b74a78410b81a217a42df801100a2148c932852b0ace00cc032810b0b1a0fac1f3819f062a079c4078281073a498218ac52b00ca0044291856701a21d5402883a10a1a1ff41268255101e3e24189803103ea53cc084c31527e10346068810908b6100400845d196fe2ad2234c029261d116e068845b08d21ce402885d10cb61c844a484150c3d19c60228c588ba30344b7385d08cb7587c9a3461fa9821ecc4c88bcd0cda55022e8c65b01a1135e3af8a5d100911a622d931701a1116e22d80d117621d7c75c445b81a24aac4ce80d083cf079c5928ab315962c1c6c18a5e83cf1ecc4c98cc91312349c5ab8b6508b6079cab7445b951e291c545822b1509034606885a70bb2161c1f180d120460042205c01f03710346068945c86cb1a3c31e8f1a81eb03d4008423da51e08f212cc3071c21) (ReplayFast.packedGroup 6 0x5b9c08494c1000607b420a96e70bd216fc101c16b0f6507b65d7900883c30044ad141098006190c00885e92dce16fc411923904b6519c02e86e3082a05ac3d98b0715962acc5a7853306862194b4140038022000c084808b10163352084d3f10bd2580c084801100060e7411d85bf03c21d5440782810062253c3d187a909ba1bfc08982d10f6e264c0f68947164257dc304411387ae0f749aa9367046e044c1b941ed875e26244c98d27128e14d487885330fa607ae59e8b27083a18243078db5013e165c37941e182120044001823b0b7e026ca9881c7875e071c4fc8b21166e57dc056c7b3131626244c98c4b1a4e251c28a85350a66182c056841d02424ef20e3c7b3131626444c48993179a349c4a385352afa05a66258ca702d104462cb8de90a2904262f4960328ba4fc43d9809b0022000c3b18a150bd20e741d785bf021231542df89891a4e14cc20a81eb0a6a262c6258ca71326251c1d7868f0e2e3d340ef8111282a58143e98a95038e16545968a79213e0bbc6988cbb140d044614a8110821304240bccb412bee0782084cbe50fa62624693853321e214d44c9894704762d2c571909709da105c2bc860e8137004437f40038bda004400187550136022c1bd88070d26096c1288cdb0d0e3b6422889c881a3165493c96d108820d44427409ba8ba4fc42f496030022000c068843b013600c43b685bf021205e43d986ff0476262c4c48993199a312c6458d27128e329c299853521e255f40f687d316422b1c59695f724f252348b2932083db08ec5a28acd167a2c9c59992790dde107404e809f16d627545cc86f103d905e63208713129620fa084d561002216fc001876d0dfe034421d823b131626244c98c4b1a4e251c299853521e255f45cf81090b2a488c304860b092e12d427881211705042604d80110b7e1bfc4c58c4b194e2624693853321e2264c4a3957d173e14d45c5823b168a2a6c5668b3d1a1e107404e809f17a60d1a068d3f10bd2026c2df96cd0f65026e001809b0d1631542f4800301361a2c31e80110bda17bc30d841503e216fc1f081090f5e26ec14a82ab01a205e40b59471164a2c1c5658b4f12ce297a0bcd183154504262f685ef0006026c345863d0c360f840f88fee8137000c084809a82d72624693853328dd026ea2e85e9002216fc37f809b16622bfc5618b1d15b22ccc5af85951cae26244c98d27128e3b44299409b80221bfc04d8add2bee0fd4b04409b8bd21e4c04d85ed00060e842f7875502f21f0c0b593ee82f3004404d800307421bfc76787550f22077c0b58b2515c22d3c52283f50b2a537c326416b852a16fc3d989891a4e14cc20a81118c8a1a241f682550b0a0cea04dc0030136042606c8c54813700442f480030bde026c08440d1804a17a400885730bde0342084c311051600942b980d1a57a05ac0888f5526f1026e34b88be8007000c008802b88265172001d3f10bd2580c015809b0c92000c14c8011047616fc0688af10f6627e45188b21158e042459b40d181361924001802b0532004411d85bf01a22bcc51a89fb16462b2459c87b3021326444c48993179a349c4a38c170a6a33c493c80dd8f66264c4a389891a4e36d404f809d16d621b447980791a8a125c1fd40d18bd2000c0bc85bf0f6626246938993128e55f44c58c4b194e26445e68e5d013600ac11d80d10f66262469385351316312c6538991179a037421d87b31312349c4c88e5d163e2b14ac9810909ca1c9c7f3877b14ee098c0ca86a90602287a084c7b31312349c29a809f21e214cc42f8c0f0841034687885330a6a52bc084809f01ba49e456d9001082e0344375851882f3000c00885bf15de1c8c720841d0f6628644e5899113122f34693954a813717a400180110b7e1ecc4c889931cba2f344a3957d01362c044e68ae715fa2c0c5829369157a2bfc84292791c2a0cbc80986e509ca1de420f826d2745026e00885bf00061ecc4c989472afa26246938991179a262c625802b053208ec04d8ca70a6614d4878817916822c845638b37165a49e460b8fad0403027c04e96dd13aa1be40f6c1811b4d05e60bc81e78fa62d2a0bcc00300221ecc4c48d270b7e00ac14c809b0a6a262c6258ca71326251cabe8991179a000c0b4c7d302172cf406ecc1721a9026e3d98991179a39744c58ccd15d62bc455d8af315de2bb437293091afa1c8c5cb92571b821de499988f704da50f2001c00302f2516a001c17900062abc3ea8b44800705e413f81790bd20a3c0bc80030fb62a7a001c17900061ecc4c48d270b7e1d8c29984151326251cabe85ef0bda026c31e8689007e208c9ab40d189da105c6ca81ed0c1d026e3d989891a4e14d4299841521e2262c6258ca71326251c4c88e5d199a1d8c06892790fb608ec55593d70dca34ec3778aa103d6299c5028ea5030e026c7cd40d18fb62aa2001c0110b7e17a43d98993128e55f44c48b8b0bde17b45758ae715762a8c0018aed01ba2b447aa80d081bb18f434784290c35034631e801115462aec57587630bd216fc21d8dfd09da15cc06885910c1e0514ab882df058e068434493b707ce0094aa480dc8007272c3d98993128e26245c589911cba262c66686e51afa1f5424b810b07f223dc6e189ed13960b7c1bc809d058e4ccc001410b9bfa425c6ca85a504da41c2015c0110bd2)) (q (ReplayFast.packedGroup 6 0x1db4a2e82039046000c674804b1e2507be8d98fc682f31074122409183660e0416340138f66264472e8723217226246938bcd182e2e5c5c2898b1896329c8e681b317a62dac29a888d033a1b949848bdb0121003e009800f0a6e27ba0b4c441104a027492840f58026003c6e389ee81a30fc45cd40ad95d62dcc58e404b80060114008804b01161d8c209914704b602b2025c003009603441ce88050ebe4fc2068c04b169e000c06883a129dd03463ff88050eaa208a025c04b01a2000c33840d180965172063cf851569018655483791581012e02596e7074201843aa8f2d2c050186b739531173e000c1d0801100965b9c03096030ffe208c79682530092011450b8721120603443d9898b132226246258e5d179a2e2c85c80f50c82031c5a2932d27f6044600895f700060b6482d89d7002219b4337841518624afc0468179059212fc99440c78f6626445e687d31c2a510420a8f03186214fc05180c7060e03140f983d502ee0cf422b40f58f6626445e68f4d0cda105495f87671ed503460f791bf14d9018600189032dce53c2025c0110a5e03d4030804b2dce4fc2030c0f50022000c0b480270222568c11184bd2a82018489587d5097a2a7c5af898b1896488c1f787d3189a2aba030c52f047628f44ee89ff164e2ad456682df06f21edc4c58989132a312c4448b8b1a4e210c6bd8ed5059247348d781b1013a275410185c108822154068887f109e018406e41e782ee0ebc1918195171d05ae3ea8aae822303d400181690a5e004411d81e704461db425e816b2a820444147d12b29da377c3d9898b1896488c1fb83f50b2a14544c48d2721e217142e08ca71326251c5c58991179a322c3ea9165141a1c1416f806d80da08047ad4111947a27744ff8b27156a2b342e08110851725d43a04223800605a426b945c842f52346578bc7043e1f5480241e783c205a600183a102d21d5440241c78dde282c84e41c38f66262c6258ca7235a213c111821f1b4d05a6008800301ea5b9c10b81c30c9208eca78828b173e05a45a08ac72dce00443d9898b189628c44c48d2721e2329c4c88bcd1cba1924001823b182e15ec3908c0b033a071a0b4d4f103ce1ecc4c48d2713222f3460b8723170a05a2145c01101ea5b9c10b87b3131653c44c48d2721e2312c6538991179a397400183a10386192411d83af104620043908b9f051628c45a08c17181619bc336819d06250a2e3d98991179a53c44c48d271816305c0f381698f66262469390f11316312c6538991179a397485c819d02d214d20e1c31904763d343d9898b1896322c65394f1173e0a2c1d781c3146256fcafb8b4516822cb41fb87e71b4e2f1c8d691088387079c3d9898b1896329c4c88bcd0e462e5c3e981c316650a2e1d0938c84ff547c5664217adce026a07ac00315be240ca2e8baf01e908062e28531013a3a8a0e1c7b31322397485c898b1896333498486e50dde05c43bc81c3043209c465e88b7213e07b6446818c83d71ecc4c48d2721e2262c6258ca7171626445e68b1f144a2aa413f85331b8e305c516419d8b8a20cc5b588f72dae395c300958f200d044616f87bb13122e2c8f841099bf64ed206ec341076e085c18f40d190aa21c43db898b19a6164c64f8b6d00f205c469f40ad8c8a1a241f38e868007000c5d840318f6637f44c589911312264c72b8c4b179a349c4a384970a2a14d42998db520da182c04f841d01fa1bcc01881af1f6d00c604e841d013e3ca43d98991179a262c6258fad04021cb4337400381ba00442df85e90bda17bc11d80032dce1d7c018808b0c8602b41bd9239101607b43ea8aa913ce28345588a9f154a56cc08484150a6624944938c4b1916250cb6a80d082132ac47e8861b15561a647f18aa081bb000c018801101160354056923910160dec321875f2dce17a42df8b4b16122b3455a8a7f06f20b6c137819d01ba1054299892d11a6210c16382c91fae0ef40d0808d153605143418803060a1ef49bb40dd8022022c32185ef0bda186c317894881ab190c34d89be815b004404586430ebe0a72018c0032dce17a4a3781ed00065b9c2f4801101aa012c084839d075e1d7c11d85bf28d602b440782810062253c3d187a90226137416887b51312264c69389470a6614d487886090b2a07aa056c3af047602bc2ca87d513ce02b455640af969628f459e89dd13fe2ad43d9898b132226244c980af18962f345c58d27128e10ec2998535182e2f4c04e809f03d6275422084eb05160a6408887b31312349c2998991179a305c29a820101b90a2e4ee8a3d15360b6484f82c7109e0c6c0bf845681ab000c06a80030bd25b9ca3787b30006190c3af85bf1312349c299841500ba0954b3841ed80060044b7395a2821300442df85e900065b9c084804b03da05aead1946f17261db411d816b2a82080c009841d0f66262c4c4899318962e2c4a38ca72afa47c20b5caa913ce28345568ab52b662d7c4c5899302d6312c4a3841d0836488cb6886091066125c74d41ed847655040f687b3131626244c9816b1896322c5c58947002651bc20e8b93194e55f48f880d1994e2aa45588ab52b6649e491196d10c12125c7cd80d10dfa5a0a0f6c1ed15cd09fe0098345163d07b65518abb1432272cab882df0f7626245c58d27058e0b240d8809d013e275429941098006) (ReplayFast.packedGroup 6 0x1b4b7880110f3d01b6030800300960104036839f04065bc400893171cde45c49c8406d80c2000c02580412de2475c0f0406180c25172028d5311e9a1ecc4c58991199a3974028967d0eee1f4caad406b827a04e45ee8c3080c3004c0258003002259b479687ff00c21d94407824480c3000c025966d0022071c900401380da004ca6040598912190c5f786b31ed20164341401380da51bc009806d00c21d7490e8489015e18fc03540af8022004c036806100061b441d7819d0eba48743fd83c90796203c05787b31316312c0e187d501d5070e0089578815f000c013804b0eba48741bb84890966004457b8b3d2a2e29fc0578b330c7e1acc370926300b207d2057cb27167a2d2c3d989891a4e47345c58991179a39744c58c4b199a265455a89ff13ba28f47d696a3015e2dac1008dc7059e19ac108419d8006004c036806109121d74774864300d71accb5e406180da51bc02581c320fe0044009806d00c2070c0ce80030096079cad1954122561f54101863f03ce009c1d78ab10f6626445e68f0d0b2a395c1f789e7138a19246f3806b1506198c0ca9680833b000c02581e70022568c1d790e70406000c0139541164e1ecc4c48d2702f22e2c4ee8a3d0c7e19244028721033a545c85f8a7f05b20dc454d419d96961ecc4c88bcd164e262469381791cba2ad44ff89dd147a0e2c605819d015d079e83f8ee88387004c030801100da000ca3795a303d6009caa081e7164e2b340e18ab483cf1f5431f8aa92b662a7c16f8b5f131626446258c8b193a488c1f7865f189a198c37181e683d7004c03680610c7e012c00187570ff6208c345831c81d703ac55441e1900a47fc3ff4061802201b402587e903d60184873806d28de07ac008800300261fa4025806d00c2080c3d9898b189607841d7946b01d61f54008806d0f66262c625954128d603ac4c48d2702f2329c4c88bcd1cba33344ca80f5000628f45a58b33239a3eb4b5180af16d6080478682119bce454437c91dd0c9d03ae55a95b301d61452101c80f2b0103ae55587b31316322c666955d1562040c10b4061a8de5504ad180611726568c07581c385be1edc4c58989132a312c5c58d271086329c0078179239a0de476a969f17a20b22075caa9138a279c5068ab52b66010455582df16be047c64f898b1312264c72b8c8b1a4e251c1fb916502f2080c075838116d611045cc81c324f247a41474203978e5aea0f5c06d0026000c15740eb955227145068ab52b662aac5af82df131626244ca8c9f18962e2c421829c80c31ecc4c48b8b163e2b0403081eb05be0aca06ec2c9013a20c40b4887f01d6037204dc64701d101b6009800300da1d7475b879b0f5a3472036c06d0746012c020406d8496004a035c2d90405004e9f8945d2c060044001806d01361bfc1cd8013042201aca974211802201b404d86ff00260e6c1d7804b173e088c129835f052a2ddc19980f1224e065c10842538b2a1ecc4c589911312264c6258bcd1716349c4a38c910a2a53c49fd800f02f2530c037803105b247347ad85310cda19cc396967a844716543b68f4d0f6653844c58991131233346258c8b1a4e14543e994030fce05e45968103239a44b465783f7043e26ca009c39b000627fc5938b45167a004c0358b4a8137026c036416990a6213c4168169013a446204dc09b28b9080e3db898b1896427c4c9894720665b84289409b8022000c04d804b07363adc3b081c7808203cc2c48e6f1e65026e3a6880f0ff501b69f8945d2c06088c101809b04fe01b4a9887e905be1edc4c589891326312c6938947001e071c5cf859524464734a6187d3166e05e416f8c9f00ca1edc4c58c4b194e26245c58991179a25b454a809104a50ace0d982c684a70b7c3248b6b10be20cc47989770e82379c416809d18160b2c1fd81ad091a29e40ca94d2838f2cf412982df0f6e26246938b27147a003c00181c706ee0aca188c5912cd50ace16f87b71316312c4c48d2702f2329c5c591ec838f1d4c402406d84fe53c416f87b71312349c00781c705be1edc4c58c4b194e26544218993128e26246938b8b13222f346458c17173e16549118c9f0fa628c4596896d1f5a45941fa88d500da0a768d7829c80db0b7c3db898b1896322c2ca91651f5a28c464f89891a4e47345c58991179a0e0403689b2838f0b7c3db89891a4e003c4c58c4b194e26544218991179a3334a7883192a62000c51e8b27168a2ccc0bc91cd0dde1cdc5b58441038e070c1298753100a0ddc8d783b7138208643788da684a7012c00882458f420102101d45d2c060044101809b00061d34402837704461ecc07a898b131226546258b8b1086329c1228a31164257dc5a28ac7274214544b691af152a0a741298b2c853b322c6258fad22ca20dc43882c91772027403c42458efe026c001874d100a0e8c02582450d1611e2129c63d26590916001874d100a0e8c18c804b173e1f4c3d9898b1896329c4ca88431312349c5c58ccd06ee28f4599804105be473437784b3235e091472b93030c9a35141109007106e2dac46c8393076e0a7c1ae424580820ddc1f783f515c603649a5842d09f635dc237840b14c1088ea2e960300221ecc4c48d271716262c62582230eda208c37f94f101ea329c1228a3116422b1c0bc825306ee47b2129c0030ffd09160098b9e8447))) (q (q (ReplayFast.packedGroup 6 0x1fa406e8ddf0faa0b7c3da89891a4e2e2c4c88bcd138a28345528aad182e42fc55682df0f6a26445e68aa51312349c50689e7182e17fc3f4837707060e0498f853505863c3433740dd967a2c245668af7147a27744ff8ab50f660de416f898b132226244ca8c4b111239745c58d27108646bc94482c9036606c404f809d13aa14cc98f84b701ba126424d802e81eb000c01596f30bb20aba057c691227100ae9f8802b28b902960c98bf28057029401580030bb226140578cc702721fea057c0a5000617640e180af0cee2b1a057c1c3014a00ac4c280411a522cdc58180af05be59845a080f50dfa079a07acb37168200445788b0316be26544218989171626445e6898b19a6312c16f83af096603d40f586fb0fbe1f840888c9f2d9e0e0c10089b2822346bc16381b3038d03d659b8b4105be3d340f340a5815e00ac08881c302d603d4079804108620292088d45d0006204405781110286070c59b93a100222bc45818003101a2d043d98995108626245c58991179a262c6698811158e12cc0f58f4d0dfa1bec3ef87e1193e5b3c0e3820180ca2b1c477902101fa296c54a931306020a5495d41eb9606079e0088af10f6626245c589911cba262c6458c4b09660c448d48a3113ae1f9c1a98351038e46c43be83b1217d071e51889f913ae213c4d9809f2265050e08887610006176440283770966011c408880d002202bc01585ff03862bc44eb89f914622d045818ac727422d7c4c58991131226546258e5d1716210c8d790eb2cd6164428981c70c7a4d4c0a18e2d15b9071e5a08f4d165a0fdc16491a9013e26ca0a1cb5f132a210c87589891716050a0e1c7d3015d050e5cc88832d3e050c04f809724da055c1de4143a3b2334416641118006203401585d902221d9413d8040822302bca008011015e000c4068811005601041d180f30bb2201439087d3158e2d7c4c589911916397408881c30b121a3c34885910c5a2b749769609028610f4a32411180062044563880d1e9a47142c8951324a6089414a8a94815f00ac00185d9015e044466387fb00d604e60208bed09a6548c618858f0aae4472088d45d005602bc84581110006176433b81388223000c2ec8d290ffe01041d1945c815f000c4068811022204e407a80030bb208f40578415014904e65a58b45167a1c8c3d98991179a2b344c48d2717162c2472089ff13ba28f400185ff0cde107439b831323da0e0c41c4111a8ba00ac08880f501e6010421b80a4822300440018af7101a2d2c5a289ff13ba28f44088acd005617fc16f87b7131626446668cd31192397409c87210fea1d8402080f30222070c7a687171666513c89d83ef09ba071c54d829519660cec95681ff12d211dc36341c7a042168a0e1c0030bb220344f4858e822300440018af7102220340e18f4d022239a20e1c003008203cc3228811101a1a445b38e690dc64cb4b2341398022000c57b8b0910222b3416f87b7132a210c4c48b8b1316312c666880d16962d144ff8a3d005617642ff880506ee0e8c8d7804109660b241638bb9013e06840b78a7f26924edc09c416f84de06a484683bc82732b8c69d8b3282231a4434e8f4d1666344c571410faa0a331a015c02b28b9042e3b187fa805700ac00185d907421ffa015c02b27e103d600185d90b122f74312853e805751740158003102201142ec83a112063cb439080a5082a03d45638c3d166d03d6001880d1022176448180450056029420a87d3015f2d1459e8acd169614945af40a580061764a438c3080574fc4a2e96030022000c2ff880d102200ac37f80af0bb21c840528641265a2d5c3db89891316312c6538b8b13222f3411d80f528061f4c5188ac7152a358c4cb8de700de27545be40f5800617642ff880d1022004401580af0e421bfc052864104761fa451e89dd13fe2cf456687b31c8226444c4841d265a2f345c58d27153619bc6b1931f0625029607a87b31316312c65389891a4e2e2c4c88bcd1cba322c6668f4d014a042c93a833d0fce1f4c2cf859d14622d045968ac727422cdc9628c1712461952085c29516ae1f4c5188b2d158e2a546d3864d069e27dc60440a58f66262c6258ca71312349c5c58991179a333451e8b45167a2b345a58b3309d234ec60b82df0dde042c05240af80060e842ec8804814b13bc89989108057000c2ec890328b9004e0ac86d68007004400180130116104c157802a80c3588c4d140518d3636b2025c0a502de050c08a858880570044015801380a2530402580030026018408891148027004c025801100c204e488a406180a22d0c9f7805180060184028810f28ba0146030800300a202bc088c75d19323ada057c0610026070c1cd8f2d0ea654c402880af00260184023800303860e6c95f8f2d0ea6004489284d30b0e164437f8641265a1ecc4c594f1186202342c780e727fa26548d28989171626445e68e5d18961c8425990b9173e071c3e98110838f2774571866f248e4ca46fe41c38026000c028806103863cb43ff87531045070e00184850435067631e868b0d01014603080130022014409ccc9b243a2de4078832d0afa2e52028c013000602bc030804700224afc09c87210ea6014209cc013000602bc0308f2d1d6e1fec008966b090a54dc2c784f7148502be0308431002501b614a82b880c3000c025804100c2) (ReplayFast.packedGroup 6 0x7ec0c882b5056200fc50b825500720cc425486dd28b90a7600183870016161c71092b4842f0a7400f83070182038404080650446072c10b8003070e002c1618283007213d423a83ef298a351479c42c3853a030400f81cb060e03840408003070e002c11196db0322109468293cb00710a76111801f0d3a10b423984f5007208960c882832db5085e02480c104b20c1c00f82170d623c941e98f42842f030400f830701c2020403281cb04a5084e0608259028a007c18380e1010201940e585bf04263e7434e86b1001651ac7f9898b1326312c4a382450c1638fc57b4213818209640ac801f0396083c213801f018209640ac81cb0a8a083e2fb80030bf9030610982cd041e028414e82250d62002c060822301ee007c161831104b65aac01c83ff0902109c10b83ec862301041d6842b06be0a5419c820b00720ffc68442c3873a010421582c2859b084c11286b1053a002c92d839b28b90b0e2f8853e84470c1c03e815f12c9085e107842701420a7411286b10016030400f87ad07ca2e7423684cb008200fc1ce96ab0bf613fc9b54213844a1ac414e820f0d521504050800b0d5e0304183801f0586109c23684dd042e00d401b84ff09ea127407b804107da09f43238b9d16ee3d3410985bf059a25941ea833d056a07cc0d083110446268c4ae8cc30f662d2459d8b9716850c465a784e916890b363d6814501764f1c15c817703b60cf41308721059a3334645864f04462cca166c94112f61ddcb00860d1645085e0608307042e25940af823c842f0c1c03e80bb042d0b0e18382c30176057c1ff823c85870304183896500fa0ffc10b421b8016094a107c20f1ac20564054420f853a0894358800b01820234183801f041e4af40a2816515d251ac58b8afb0f66264c4a3898b1896371c20a8b191c7e488c78a86108017000c005420f844a1ac435486af053a03040468307003e011c0228159027e2594032807d05861054227845307d20f9c10782cd216e086a166c2cd2a1e16d2166c0270b69083e09e8217006e04fc02293e30c6656b4258871716ee083c3708721059a0914ad142cd922e2ff47a08794858704f410b80650d620ffc23684ff094e1274ad68253962e1ecc4c58c4b15d2091613d8514844b0304183822502b2259403e829d003e4ad409b813d04a6507c23882b103220ad41f483e7007212a419a96b328b9089606082c3048a0894020842b015108960608245053a0c1c00f827d03f6109c11242c3853a0304183801f00fa02ec1298471084e02a2129c3ff26ce00e41418252853b0304183801f0d3a06fc14e8041085a11cc2668d0519ca02a214ec69d060e007c060813d02b22594214807d08e611c42528217a6ce448c01c41bf836e09f40fd40c589ea11ba060c0c1037e031410b428f86be48c2062c1bf0d3a030418380c5057e5b6c1af83c1079e48e4a2e40cd8f662d3a062c1bf0d3a0c1c00f80c506be03340ea828e819b1a740fd81b7019a0e7c09f913e819b4df4066945c818b06fc34e8307018a156c14781d5053a0f52147c6451ee506fe2ad81bf051e0b0c1cd93e319650b0e0df82b380060abe7a08b18853b0e7c054428f837e000c00f830704fe03142b3856d0ae20cf41af829d051e0a244078447143620bc1cf803e853b000c357828f9fe6262c6458b19044738fcaae41bf860e03042ad856d0ae202340df82bf06be088a13fc6a92099088e5d194c50f6626246938f67005906fe04685710ada156c0df8177032a09fa0dfc0c5060e007c14486af2db6094c9b381bf0a0231da0dfc19502ee156c2b380c10ada15c40468307003e09fc3578501044606fa13fc04f174653143d9898b131233346938535005a3bf47df9424837f11bc1f783e3095a12ac13f82890f4a07ec12e81be84ff3ce4a62941b1cae388c13dce3f1631094e7a1824b8092011413e81fb007e0f52122c307003e2594239847102be129411ed367278200e2111c427060e007c11181fb044b06fc02280a884471054046822307a631f410d4223811a36b410dd4c51b8e013a10bc69d0c8a10a4340868504ba1ba4183801f052a4f2c9b382bf0322075401c815f01b60f5409e83ac842318f4347865e8407133426c8638840310247a241eb881241f458d41e78daa2ada0e3c083060a15a49a280e48387070c8f7808a83870c2458d81dd22862b3c1818a9d15f20c345318ab7067e11745858a9d159e298c57c81dd156e0cfc62288bd17163b140468ccf2abd06ce2098b1a82d706d4414889c82872a745fb8a63119a239c76041398c7e457c3328197247e128401c412390c64e42088d2f90e4a1f64ae2410fa39a2c2a07ac12321350376001940880d7000ca0d402b829634546ae401195f2465459a4003800600ac008808b08264faca2e402b80061764015806b008e01243ae8111100a511c3fd406b80d62d3ca7796f3005501ae01580030bb203d4670802b01ea01ac06e80030bb25bcca52949e81bb000c2ec802b01ea5bcc0358b4b0e8e475c400406b805603d400880030bb23a74b79806b01ba31448e0804080d7000c2ec8cc7021e01ac02040f5805603d400188110092044402383a5243904463ae80030bb2587cb2040f58006203401596f301ea5474008800310225bcc2ec80dd0222000c2ec848b2565044600185d9199e189498b40dd8bfe)) (q (ReplayFast.packedGroup 6 0x43942a7933f0d260c841988c13009e0d043e88acf1b9e298a1a0c37314c1012e3d886931826093c8728321267e153c02583451619012e87286930642093c025834106f71d14a0d437386f62b321b8c32316522b3c5a98b0b14c62adc7a78f628683153c3228f510d060f84219907d0682083c3d782952a050d0602281b880971a4c41a83e321ca153c99f86930642093c609874f0ea20e341d3834100ca14ac2c1857f009601021a0c54f24622ca4567837116150cc612783410d263124198854f04f6104cad9805720b90cc61a086931892015c12783730ad209ec209833086f739445a943738d26304c1a080570e7e1a4c609824f0682015ca35837316a62c2c53182dd071a0c8c7b18ab686e70e349184341849e0aac3498c1306820dcc0018321100e3a9c16883051ff62c6458680030f62166c2cc8ebb13e2273c5878a2114a62afc5388afb002e054c04b80b710ea21e44398877199a35045c588e720ee1c04899884e86e716441a083730d260d1c29143738d26304c12783410ad2153c2b2837306f644ac2b285690a1e1f445678a811356298c57281cb1e9e054c00b80b710e62e2c6bd838d156d069600b815310ee233474880b7034a108c0478fae86f7298453f8b27159a2d4c5848ae324e6054c16e8017012e4c2c790437386821a4c2c8864517920f845d2437194c6360c55b43459636294c55f829d05ba0d121aec7d116350d1e1f283e117910d1675d8afb14a62afc5388f47002e4c2c0a98f208683093c197800304f50cfe0018b0c86634174ad9432fa8b2104c92d425b882a209a127c693102636b43228bc907ce093c3a2868303723284370424f8d26204c6d68645049e4cb4a31424f90261a4c3a686830372096c127861710010cb66b78a528647450c7ea954e863f2c3c58c86ed16250c767a38afa86372b8c1fa8b3285570c6c1f082aa863718f4349819d06360c72155c2ab100e25aa155c63d0d2636b43e3831d07c226ec15587ae849f093c4e4431d8c7a27440ce431b9da61e0489c43118d5a3122161c54f058614a41f08cad01460c1e09f853e8587153c16185bf26c20b361f093a8858742242a787cb06120b441668307118a251c1888b53164e298454d8acd02a60e1416183b886230c1c462894711862eec2a787cb05a20c2416687d113be28045208acf16522cd45728a63153a0d3c0a98ec11fe2183c3058383070213842cd84410e02213a183c54f0f960b441848065056a1c1c2a787cb05a20c2403282cd056a446c844802305460d3c5938a6102a60e1415283bd02ee098c0fb81a1233e23444a382c2859b019447388c1056a446c03288e711820ad4475894721120a8c38382c3869e2c9c53081530c16496ca0d859119550ad65678a9d25de2d4a14ec385157d09fe3368b1084b3153c7cf425387c24d82125c9491b7a587a10dc21b075108e637b932e846716545a941c383862c6a112c08b1635086e1a78b52842f249c725421183662ada0e5c50f0ad245144d5419f88e211d4264850b094e42a2097c815198904262ee937281d71a6c3e340cf83f607e4141819e818b10a4201846e8027007c18381bf05124114b6d804102b2004c11a8227046608e4972839f018a19fc22889bc818b4024a0d4013803e00fc1448307208a5b6c06281590072067c214840308de033c00983df027a045c06d40cf8f2e0842062c035006e14040cf840d0e322e34237403f84b200fc34e80c50852085a062c259018a00e401f83ff0852072c00f803f0d3a15b4084878c818b00fc34e822481831eb41f6403f81820c1c0678065178205140e585670ae2156c2b6803f001604bca358b170f66264c4a38b191c7e182c7d18c7b1e8100fe0608307019e01945e0815904b208f400f803f03f609f41ff80c5008100fe0608307019e01945e0815904b208f400f83ff01d600fc062c425018903ae0e585710ada030418380cf00ca2f040ac821b03aa03ac1258259047a0f5c111881b04ba14043d2870b2835092e0e5855b0ada088c024825d04b6083c40240eb819e019410d81d501820c1c5e0815904b208f400f827f0396159c2b8855b0ada0ebc1af83c307a2088c024825d041e253c4008f39298a1ecc4c58c4b20ba03aa10dc0c1060e2f0415f83cd2db5033e0e5855b0ace15b42b880cf082a094c0018f39298a013c5d187b3131626246258d270a2a14cc2ca9428819f096412580cf0092072c2b3856d0ae2007c10d425981820c1c03e815f1781092e00f80450396159c2b685710437086c111821b04c60a2412980031e7253145d187b329ba262c4c88d45189639741f7851508de58042ca84dd2a8a1dea111c307003e3d0a067c1cb0ae2033c111800b0082030400f830701b609f412582b52db5088e0e585670ada15c41294217860e007c02982170071033e18381cb0ace15b42b880cf047a094c2b6855b041e15c400f800b042e04241ff8587094e11ba10bc01f0a02084e1ff846e83970304183801f01c2072c11180650102085c10982590586000c1c3800b0539096610b80c104b2056400f83070d3a06fc02042c3859a0a7695a847104d6129402980388427030400f830701c2084c04080650446072c21483e7053a0b0c166c6b104a50b0e0608259003e0c1c07081cb04460204109821702b210a41f3829d025e010413e92b5283e) (q (ReplayFast.packedGroup 6 0x69e3218041065645b2089ca631b6e2c2a02cc6e905f601640d38113081212b48ad823d01020ac40d5411380b2069c3d682fb189e1c5c1448113094612bc360852b01020ac47ed411380b2069c62787170512456c3d682fb26ce08f401c808100a6008c21486c10d020cac3c0811280b307c434e8691095a1a5c38b92850c0a016433d808100465aaa0f8c69d03e200dc25184af0a5602041588023018207ce34886970e2e0bec33e867903e609f494341f18d221a5c38b93670d361a7434b82fb00b2020c040803900460a0cb5581a1036e19f44a480c1090e01040f8811303f20e7c77491c11f220f520fcc52303f2152c40d411387be04cc08941f9852a57ec0ae83d506ee2c5c3d9898917162bec0fc8a63012e0b3a0fccf471fee2a9a0f8c5b92382496a0d3c0590562020c040864305f606ac0d38039050607f401184290d821b2434041ab895a100401c80231a95069e32189bf006e128c94383ed0d8219fc01181f880b3190c02c89bf260203be17d92c92a0e2ed438f8745250d0166348869705f64b248b8871f095a14aa009cb531ece136c02c84d316a203bc3d986970e8a0a243d484dd0e164d542be8b290c8626244c98b8b128e2c6c07881a7120a1b3c801801327ce0cdc829837717ed069e58d81a7163606ac2c740ef89b62d4c2be870b0dc6134c3a2864316a2070456782df28be262c6458b1b01e203bc0f886e1041a10b41a78a9d2d3612a41d541f196a61b8c59487090c861d1459a8b5105be517c4c58c8b163626245c5857d01f61db452089df0d9e4f9c54e92531a620e4c2cc882a81df136c2be86e309a6190c3a28b51159e0b7ca2f898b19162654421870b00b21a5c26b81f116a62ca458d80f1159e1b84106842d069e2a74b4d83ab01de011c76c44d789b615f45a986e316a22b3c16f945f1316322c58d80f10e16016434b879903e210b41a78a9d2d3613f4254c1410b1d10b60d387e683e3122c58d40ef86ee04f409983b7077a0d3c0a98a9d14c60c0403e8bc080b32d4c269881f09ae1c24386857d0d2e1d143218b5103e21a042168b1b01de12a49a6805881df1ecc4c58b1b189601041f380ef268e0044a0b442d8d2e1d143218681082a2d4421684e889af1a5c14484d709a61d143218b510f4a1a0420a84c90a0e13a6009905314c62c2c172809723b1135e3a286430e161e9424e86d889a71a5c269870d09ae1a5c32181f109a615f43a2868109ea13a402044f587ce2c6c077c0ef0b1913a6ace8b1a89b71a5c26944d7aa26496a269c7450c861b641f3900887b74d541cc83da897b1ab42b480231e8512ee3a8874f008110b62168f888927124c75244b18c86444a254c0492c1a30b434b81b8894f190c7c744a580062c5224dc3e30b0e42441079221095a2162242d54927da16321e5c3cb0c6111fe9a3931888fb1a9c91344798d5233ea237d1c110123144234c0410bc63382224cc9d1a82375c4af844888cf1a9449d840f18324a9423a86292151075e330865f03ae2632232cc470c99116e63087fd09b21ffa22cc0650a2a2ba2135cf9d04d5115e59f845580062c42229c80b18a234cc205d293081511464c09031202d113e2b18522888f1a4431e868488633ac433a442b8d5a319a211c693201110762b2812e8817000c7dd43e98a4615fc1f642ada72e59c2154c3e90f910966181804a834b0e1416487f1011a16fc6738c3c83470cbc593834104b20aa40d186930559068e3348a7f0a5e2b3453082dd16a60e1459389ff13ba2d2c41090df205a23ec4738ae3034613b42e381a484b30964181831128e9101620d91ab19e9096612c83f1861a462c1f4c7cb0d5a208212ccb270682515458c941b04b217ac5094259a752028c12c42a9967a2c9c1a0854f14c22b345a98a7f035a0fa454d830f05520b143e588cf0d561a7c64e8ae31666005c9ef43e996a6506c68f9230855b2c9c1a0854f0f96153c1568ea70a4e0f94a2a42ad8d260ab4181854f18ca3a9c2a78e8f2752102416142ad8c8a0ab40018b18855b01941f482ad0f5d0fa653f82d114c20c3c40a8ffb0f8a2c242b28561012e2b8ca148017016a479c43981a11a4e1dac34243e5a4b6506c9a386430e8a2f7a1a0c341161108ce1198af887a714f409f861a87a3000c56a4307814610d418343cf849e2c621e6c63d1fa249a434243cb822a059a1e1cc8d0f650f0640b856b1e110eb6014811b0c8e12ac1f18a7d00710e9e40a856906161fbc700933f0f9e45f45858ae5167e1a7c540841b12e62cd21d2ca210006290209cd32d081204e4832438f84de13b400b81530c22250c4a288a71d2239746eb844b0cd642c219fcb6728990cc62b481c712664eec95b84ab0b71093e12787d106620cfc59443318fa2012c1828303049e1a4c60983310b7e0e3c1d2852f071a0dc21d2c7d100960c0c34988b316150cc63e883310faa1f4c55b8d25168d0cc61988003100e2bec6758f7e86631f4402583050662298c0018a5286631f443498c1306622b3c0018abe86630cc46e7439580060c7a1c3c0330b71079e56a83f5161d012e025832103ce0dce5a987d9156a0d162098b1883cf012c190804f8fa206ccb22404b849e51ac99f899b00461a4c025805321ca153c190824f1826013c2df8fa328524d1c0f387d52c9e2a920f3c5c3159e298c1c681e6809f) (ReplayFast.packedGroup 6 0x2ad459e8b2714c239e41bc951a8af32afc5388b150d4a09ec2bd85791dae1f5446889470c3d17f657785fd15d511a6404863b07460e8423446bf89da3a94538465980620aba31dc8090ffe1ff43af84e888434b2c7a08cf8875300c492d435b8a9e3fec32c8f44846708cc59443298b2a345a021c9bf0085043e394810f164d05c65a98b27167a5514087cb092c2a2b8a018c00f0057000ca2c400f801e05c4209400fa2be03c4388800f2a2632aa007c003005650340b8802b00061c2473286bf22be1b8c31f835b001e1f4459482330785003e001800f0fa2528a007c0f101f600c46558141067a16fc0018591021e22bc0208c9b001d043e2bf85910b7e000c194800f0dc2097c98d4031867a16fc0018337041a1b3c2c6931b0b22003e3db898b1312264c6698d27128e1f44611800f2afa2d3454e8b291616043c6fe834f00623734210435b80063cd20b8d15f01e21c440b8402b9cca1c2435f915f01e21c445a58b27169e00ac57b8171a68e32aa015ca3d13fe000c5a98a9b13ba16fc07d817105b21edc4c58989132626546698c411716251c4218731075216442c9835b070a0d2c7028cff200e00ac5b5435b947a277418c80fb159a18ec10f835a8c772a6c16c8f77054a019431d43a98c16182407a84e51f360d2c10f8c5d0de505c62df8a3d13fe000c5a989dd01f60b640b891b70f6e2b34530898b1312264c6698c411716251c151873100ca18ec2c8860b0c1203d427286f282e30bac3db8995108626245c58c411316334c1c283a90e6249ec67f83b9240605c40a590348d7f3c5c8af464585fa05ca021c0410eb2010a084c55302110e461c88c250fe11086299860b0c12055425a888111f2108231dc15f2545178e31a863b0bc614221b5c07f0b5e149a098c3050ad2009470e836b026202a4156c2ad1c0d17b62dc84a1095e1b64b2a85ec8c5b0b547fc4519835a0b5487d44a5894a49121f4c4a524910cc61cd83d88657384c34689530a310ab6182855d256e0cc43168e1c83c7157418587cb0c8a38d433a8435136e54941f4950d03be0ab438b4095812a0cac21a81e28d7710d41e646b982822dba350c08122f51a56356830922fa20541448565097a012476c46858a9e0c4233fc54f1ff619f63e5867b861220821a0c341164d19e62b4830d23dd19d62ae80a1246919c62b592088cd7205c64a465b959e2ca47e78a808c7310d47a8406b80d6185a31bc1a11ec1042e3ff8ce9021659b2266c38519ad034613380d1202d059e0b383cb840613341e5463182ce04ce09992e0817f18c452580bf148d18c631882ed05d229a2318ca8505e629920b3d2e10b8e059a314c5f1215d187e5a58acd14c22c9c73b8ae28c2f3dfc58c4601959a40a453045fd95e62aec5368a4f15a238dc1c745f78eba37ba2f4cb4b159a298454d8b2715ee26e457180750bd117be62d88aa8bdb14fc2a2813f1ede17ec26886d88bd3054c2768e7719be250c4a28877196210fc05c437d86fa579454245d9886a49ba2e8c417088917364678bcd193a232c66681ad1b0e06249ef843f0ca109de13b85748b97202c61f45c7a5c200d408a8ff487bf059440c83de8b87000c53845b782ca15b431d45a5908239da27ac15305ba13d22c4cb3500062c3a118c63d0606065405781fd046216222d1c555115116260ca91908b0b09ac29f457b8d1a2c422bccaa9153e29245338aa11e9e0e3a2b9c141041d15363538dac8a4b022c58c44e98bc613a228cc63d1fde0f841e6450d860a15bc71a450789b2083a27ec817190113de31f87091fb109461ec83df04a20a3227ad16b1ced13a62f2804089bb158460344db8aca09d226bcb350c7e102432f915f0b9a2c6a269c63f1aad12a63e587c90d562082243c68508a30f847f744378e921d2c02044338e56172c3bb442d8ff61ff476794c687a701fc08d852686d715a4182808101c10cae21b8c2d26c10c1e57c82cf8ad20c2c3e542b18c0a587c9a392a081ff03fc379427da40e2b3a12bc26f1d4a1b8c228423d8b6e4ad20face15162507ce5948acf1cee2d320f8c56120c9079e59f8acf15023b5c55b41e58c8a10d429f85dd03c715141e9853e83bb16c49c341db8cc2197c0cb84110071069e31e868f034d06de11a819a834f30b430d40ef860e529a06bc0d7036e1a6c640880b01aa190c02c81dd0f5e069c2459091095e4e2c07741b78d3632040d5c80b24b5035e06b936709460d7c01481ab2b96036e1af82ae81af035c06d81db08660f9c0d5915f05f606dc3ab875b0cf219fc02081f5050645c4848925a836f0bec0ed80d70c8606dc34182b707ce10cc32182fb052a1b844958f8b03f207cc13e9434836f076c1f381b71c5e0a547c541db81ae019402c803f0356457c3b4864303b61a0434d894915d22c5c0f38d4483b7035c02c803f0356457c3b486c905f6036c0eac0c1056d036e3218bd881af190c17d82bf01ae056406d939703b5036e06b815902ca0bec0d5823d09464b2421982fb0082095c13e80d507ae206c7748435041d035e17d81ab047a128c15f915f259245c432181f104fa07940ea81e30d06035c06d8757008256b492d41db8d02076c34442578c8607e4487804083e30bec1ea81f1057107e68e98257073201020f8c643052a572c8e986e10eae496a0d5c03500660dac03e93d50e3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f522a6c54d08d201aa2a6c80901921c347e082b30e42000c2f48f41159a2cf4b078a7e8567202408582b287a32004630863087771bd458c410b8ffa1fec1d084e8819303249f5806a819315540018afb00062c442b5800300d62b5420d85550ade000c39b871701921554085856f08de17a41bb856b1012000c49688d314a635ec4c792cb0a9a2a12064c10b0bd215ac2b7800301922b645958a57083635bc4968ec311a635ec2378ac2819315bc2b5810b0192000c1e88ec31a5616fc1dd40c980062c44001856f0ad615840858b15101217fc1e883bb0b7e03246668cfd1e821fec5108ad515d21c8449840c9800620242b7856b07a20eec2df895b01922b521e8c92d11a6042c2f4856f00063b0c23787128217042c2aa856b0ade000c1e8896110d22bec5888ad508361cde18e85368e67564458243d18e2e0e8c1d08041101213a43fd87530e42042c2b585552a7615ac08585550e2e0e8440484e90ff61c8400183d10e662b4a1e8c10b0e2e0e8440484e90ff611a4001872107a21cdc6058b368e6f3c9c58847339622302c57d44558006115458a831d162639c456a473185aa0b8452347258372121a1e8c56b07a11c7e028926e8e23202438847178c7601aa389cabf1af6294a388d35709d21ffa085c80902161e9c274470d8ad61ac445447078ea658b2382c5dd223d18a640396130c52045a161c6ad0d0a391c16146ff8a9e3a4a281c0031625102e40c82890a0a423a1edc9190c52102a0aec15d10321e3c28183da8df3000ca0c44bb903212ec91784bb00820a043d146f787de3e0a378c80f0e9a30fa09bc13701ed1bbe304860b092a357a376c72b0ede341c86846eb8d22002a2b9c4d10ae516162ac902d085e205c2c28021061247ba374c56124111b5e73b844912891b462b08c868d9f200c09841db8d8e076a0a3c383028e0ef2365c5651f81112617980170c7a32742248fdf1a35038628a8065060a4f840708145011a478c30846c98d3e301a333c40f2dca142c333803703311afe2b48ca88cb328dc9b045fd90123ff22f7c5690f9517a655a85c7a8b2000c7a045a3977a1ed22bcd3052679069639481a48a13349c8e644db8986090422044cd8b3e20ea11cc64f030620a20f7c26f1aba46cc0f7844104723a9202cc0592271129e09f939688fb10f42894439964e13b45a5416f85b605ba1f2d6932db904463b68110821f043c5a942458a1e09121ddc52f0b8d0e7e16984cc871f000cb2b42598b2a0f0a06bc25901ad0df61f2945886f31d1425341bd800606f2043c003010d0d6e3ab8dea85270bcc1c7420180622c62072c03124b602fe371870922be03ec01886c5011209dc07280bf0d4e1c3c454880908de18ec234856b0ade0ddc63085091e822e4205fc27b04022c5457489cf151a2c645888b0d157e2bec14b80bf2d2e268c4d289a715aa246c72e89471bca530c2e285c113e22b54716926d1b2903960188b19006209dc149827b01121a9c1d986c50dc6496c229835b151a0df414b80e486b700c413b8ae8852f2afc99a8a528527022435380310b46496a13bc0890d4e1b1413b83b30a9e0a3620493a884ef022469c915f0d8e02240b086c50062457c07d87090dc609dc1be8b15161a2bec4e78a21151a2c6458889f115aa0c7455f8a5309da0d3c0a9821722ea386c47389430b320e0c1df906b24d909de018808904030c2423e925a8377135ca5641618d4e136a02dc03100b62c6a076c03116350226018805b24b501fe5e58b5280b71964018816100b61b148af80fb0e121b8c04486a500fe114c55f83e904f62c6458680bf134626944d488c1119a3a4472e88431f86324c61186bf23522a1c53583bb04de3af2072ca8f14aa2b0403a8a1080ff022402d81610d8a00c4388870f0e121b8c07286a500fd02fe9298a8c815317bc0e6406182ee2a3458c8abf00c2494a044c6c501121f14405803102c2016c13d86e30c7e3fbc1f78ae91632144c48d89a31cc10226018816100b609ec36287090c7e0224054855d0f5e114c2fe81bb0f7a08041bc8eff0c7e114c05f8709006209ec8af86e317860e8c0768fef0e421b2c1f785e9066e0cf475087e6840318fc3af8fef052e0f8c8fc41bb8062058402d87090d8a02a42ae8453061e1c441498d330f8e15e40dd811707421d7c1068260822f31c4b1640a98112016c0b086c500621c448af870f0e121b8c054807f01cb202c628828d01c902a621c8575101631440af830b051a09441ee8117073e02a413b40e5901645cc2e59355203e141a044c6a50d8a022203fcb1907d22afc586827b14e22a3456a826f24a63bec6ca405b80b61a9426d405ba2be016c2a7820080b7457c01886c500b6202c1ad856900fe009436480e50f7e134a364d15f0062016c405835b0ad201fc99b44399d2e3d046ec435b95f610e41ad8ab888732b545388b1113c2294a210ccf915990d6e5628d751495016e8af8c1906b610843fe875d0d9210e402d45e394fe2c245308cdd15c5171eac9853519e25b8a210c03116323d0431f966f0eba1fec26894d50dc10586234846f1012457c387870908b610840b0856f207e00942e385e30bbe179408c92c288431b14234863b06ee11bc404803123d6155421046c78b6607c2210c56b08411b16018861f980615ee14a82ae86f32c5455f8a711e82) (ReplayFast.packedGroup 6 0x16c567826f09ba2cfc0d6841b03662cd431f80890a6e199402a83ef1f46307a29bca81159e09bc0bb890b039a1b6c453872112fa09f226ec05b00d617f40988a9d0376192435d405b80d6048c2fe81310ad202545a994ad0632016ca5486431636122c26e85370b5a4d1c0148c0504161d643ad950f232e010229bc6430936148a26ed2f52a5a4d1a02dc5fd026201ac54e8a8105aa02541858ae50ad22c2c71a8b3f00b606b420d863f081214a4332806502ee242c15284a58db63c0446143a781022d8a04ac09516a506ce0d682d5031218b48234095804a06cc22a8af9055a2a7454082d5094a025456783a703c62c6a04ad4ad075e129401281b308aa2be41568a9d0aba1374346863d012a2c6a26ec3af0d761a4c45944a5804a06cc22a8af9055a2a7454082d50aba2b9459f905d09ba2cd4a1384a5031218b41d388a512b62b3c28c8f71069e10fcb5c44dd804a06cc22a8af9055a01ac92d82770c7e590c02a44558a1e17f2209c08b08aa01aa0d9c1b3065d0ea634686d686472ca46818b4c859b054c17980b684ab19240dd806a849f153c37f93a8836706cc0eec54f26c24a2c2a241b39502298c572801702462ca420a81b3169a13b422588ff17fa10d47b841b3836607720f5c62d12b507762a782cc83672d4c5408a6305c2048c37f824f167e3be468f914c82472a040d98ae502462d3419786e9167e07740988a6304ca1ada0eeca81153a048c5a6832f09ba1a7c59a81890dd22cfc2b0881303662b943e482d103ba298c9d4801707de06b467641dd865e048c5a686e9167e137434f8b35150206240d98ae50ac22d4c4098fb5159e0d3c31696b9114a256c28c843f1ee1048e0358537166a18fc12a81230c3218943de83a90cbe0f8c2c38b1a83772cd434681ba824701ac29b8b350c7e0c8c1d481dd1636104c091805483bb07ac0ee81970aab102433243a980d614dc0768b34864701ac29b8b350752095440b8acf15022a74173826f00d614dc59a863f06462c6c20985a725e90c8e5a98817159e2a741a7832309fb015458d432382ee0c8c66b42558a6e2cd412a85610c61095629b8b3504aa1554338425583662b942b78a6300d614dc59a863f15022c2c12a8acf296a025c346932508920c3c4948d710e3d09560d98ae50ade298c0358537166a18fc54086b7167e1a3427e84870e4a3fbc12a83e3121d1ade66e8b0a8adf14dc59a856f0ce323ec112453796a606cc3b686f50a6d16161f78ae5041a0a44390875b294114de0358ae51ece496c20985a72b3a51340b383ef07c62c2c32695ed129a01045fe820d05221c843ad8c0b167d06ce0d9925b01161176200944c87170b6c1df42119a3e01aa0d9c56b0366084447d41b395022cd42338189053219c434c8b530bfe290450081b305aa1aec2f486d11b1a16141a48c0115f2298c585904908ba22f404b812d0716349c928931e88cf01ac3218a9d29724cb42f44211902e2b3c2b586b7153a119cb548a630d320f3420a842f1616025c29b892d11a635ec10846b796a6171c0d9c67100d61a6435b88170d76192426b81b28d772b3c5a68b531502289c59a46b78d9606ca350c8132481199e60c8627125e208231dcb4d1b2e2ca2318c7c5067e2c6a317c3031ddd189e60c893b10420bfc184802107a1116e1f7845a8bfb06cca5645d98fa62c622a6c2f3002e054c2768cc9120e251c05c90171cee01946c44503a8c22c2a264c2ff244d071e1828569038e1a82237d545167911a634686ba88b71a347e541f383e62b9222ac6430f5e176424584350c5e0302210c54f275108663bb877d0432090465e43d1881e1a942b2847508e2132433343c7ad361c2c2d692f4834f40ec2ad80a1034e14fa1d9c7fb0ffa0e846384253a0ba104c2f441678aaa03240b38fb10a8a1784051416787c2513409940c98aaa059c64b80c9256e4eec30a825281930324209813282cf0ecc0b3869b04c9059e05f855502ce0ecc35b84350a7e175492d43b38aaa02fc64483b3078e2d4c0f295dc878f02fc2aa816707d20ecca2c87d106320794a1341678aaa059c159c1e504cb155405f925b0baa09942d3808a82cf02fc0b38203867e496a0b3c0bf0d1a022c92d4133817e496a064d459017f01ac159880902ce03243e4830b11521a9447d86c908d218ec05f863f08b6519c0994167901203240b38203056611bc47d85df11521a9436485bf0006115457d420388de202406482b30f9223ec36487fb0ffe2f541e3820282cf0acc06488a90d4a202447d86c902ce11a431d80bf0c7e3184a3384e90c61059e15980c911521a9440488fb0d9210842ef850307a24a3c0b345038192202496a44219012032415988fb00062c440018abf0566032445486a7000629c415980c911521a9c40488fb0d9210845818b0526d209bc58495bb113e25f2210c2b3019222a4352800315aa140c15980c911521a9c352880911f61b244d085e902161c842108c0b0a9a258443487328a9b44a479343cb8e5a5b22159c54d0566032440483cb0e9a1d8c3b08711026713a4020804702650f2e15980c9101222a438687ff04be0f2c3a987870c4e01021e5c80901921f24454854d056617f435b83090c62011c1e5470d8e1a0aca2a6c2b30a9a1c36274875f00d5153615980c910121534af387c924823f043ff94fd09f2)) (q (ReplayFast.packedGroup 6 0x3b207ecb511a42312c09f8b53296202c459a863f0dc6505c1f7865f03662c6a068cc4b213d02c65a680a3027e2d4ca5880b107de2d44068922b15f103465a9813f29622d3459a80a3081202c65948b5115ca1ecc4c88d4109da2cd431f8b530dfa1bec3718a4113be02c42c887e5163608cc2ca859b10a6197c332852b11ea1bac0bb83fd1502005c92e8a6301022a72058cb2916a22b943d98993128e26446a08c9d1316312c2768b351bfa18442df8b531ece496c70b80b115f258845eb40b1824a0ebc52089df1402145403280fd106e221c0aa807501622a74225835f27aa0af425f8a8102ee03447c9413f96362cd40dd81f3027e2d4c5a88b4d1652290450081b715ca52dc27687d31bfa18fc3d981cf0cbe26444c9800b0dd639744a38669150218ec25b861104ce04946cd41f3806252da0f3d091041e161a0e7c7b3186a1df20ddcb1b166a1644a0d803125e904fe09f8409046504fe1f78b510812079a051cb5101462b9409f8b350376073c2078e1883cf395c57c41cf966a06de0db8b5283772b9459a8b5307de06de58d9419036618fc018865e827f2d340518ae5027e2d4c5678b5116521ecc4c58991132626546258c8b1cba33244a388430faa2adc58d81b70376369c92987e7283205dc54e833d06a60a540e78af92b6e14520e7c29507de29044ef8a0118860adc53182bd05a2054c6ed80650c2216fc25b80b309222f5c095803724da5a720ddcacf0f662654421898b199a2d4c5948a4113be08cc2ca859b0b3206ec54e91611e5d06ee2cc859b0b2a0fbc5728a4113be310c53182f702a61c0479741b79a222d4209fc0a316a62d34a588b530dea2cd431f86e315ca2d4409f8af904662c6c0d990430cbd06ce347800a827f2d4c37a8b3501db1b8c83c8cfb00162c6a051cb53159e2d445a680a3166a03b437194b10c7e04fc54e84fd0c7e2d4c37e86e70df62ca43d98993128e26446a08c9d1cba13b45678a4113be28040bb8195032e2a0417a826f04fa095c0e68721048e298c0d08b1b036608cc6fe86110dda04942618d9a836702049a3852b27860f841f78b6716161114343841b167d04fe5a887b31316334c5a9834f1c9a13f2076c0a3166a2d445a98acf163603b454e95a7069e1f4c6378b4702ee18fc091c03100a903b60518b3516a22d343d989911cba10ec32d8b5316361bac3ea8ab7052a03b432086bc81db028c59a8b5116522d343d989911cba10ec32d819516a62c6c3758d9504c6264c4a3898917162b3c52089df1402008c53181f702a607cc0d083230b36166425b926d025604b499540a396a22ca45a687b31326251c4c48d271322350472e898b19a6322c21d8b53159e192437a87d51636365431d865b156e4ba41f7801107e64f4407680a3283103b613686f5048613b452089df14020bac1a79253132e060c2c8859b00ca213c429852d104a212c88b805f14c600642a8844b1616130429a85c524d9028e0bb843b159e2ca454e82951446298c0a981f3064616442df9316812b169c788405b8e961b6c10493e8804f1a9463f4015802a016c352806b0c7e3d2c00a80ed00d5005602d8027153a02542fe856501462b3c09186ab16a60d3c59a8b3f1502062469796b911860fbc64e8bcd0a323dc400a841508e1048e0518acf00b617f42b28b35012a2cfc5408027153a2d3413781b281472d4c02d80270bfa15940978b4d012a1f54a134027804e0256035805b0d321b0c5d6402780b6048c5408b3f004e2b3c04a829503ce06b44678c9d179a19cc6ce84c101460dc42b883050951028e20a82db087614bc2ac8f370a8a107c09f88fd01462134055830500363d4c6eb8b4c812b009c5678b3f00b6048c54082db012a084477c8b52812b2c6c182808b08fe0204691915c804f025402d8b35004e1564764806b05fe1f2c59f8b1b082606dc4ad8ccd0fd906de33787210561025659f81ad1501009e0138b531ece50e4027402780b62a0459f8a63044a159458582ff0f9601ac58d80950b7e009c5eb8f05036e588204ac1ad012e0b847b0405b95022b9404a805b14c6073c54e81bb061701ac321932d28b1073e03581cf0c7e2a0402d8a6305da0a645728017012a0c2c371844d121222b40dd868d090e19840d0931c889b016c531812316522b9404a8b0b1502116c5a684ed1eea113480b445b95022b9402d8a63002e025426e8b0a8617073c5408ae500b6298c00b8123012a2c2c185890708b6137621192e721b9116e5948b4d09da2c6c7ba90170062113622d8b3e8617073c31f829915ca048c594898306162d3458d8d9700621c84b2e80548617073c31f8a8100b6298c14c809515ca1c2427b890b0db61d140dd41cf95ca2a0402d8a63012a048c59a830b03762a040c4805b14c60bb45728017012a1a4c25881a1039e228c5c585028847105420d8423167d0c2e5a9801716522d342768b1b0616241c226844b094b0fbc8cc430b8dea06244aa864e83771adc59f405b812a2a042fe856902622a7402d8b53037606241858acf069e34bc4618bcd2d720fbc291837d167e06b4a29430b8ad20c2c40a87c8837701ac2fe805b166a1a7c35f8acf02622a74540809516a62c2c57281bb0c7e1c2427b8b3f02ee242c0d6841b094a34ba02dc1230bfa04c454e8a8105aa15a404a8b2915ca2c2c5a6806b09da) (ReplayFast.packedGroup 6 0x1bd42d38b29268e085400a81c10b2228041d28a6300aa2cfc02c83af061201c4585808515ca02962b28f06814718243bb877d0b8a1cb426d93be810b13b4787841b0e5a1cac6f185c5088222d41388d9512fa249c6b74071800600541d28591000e002c02593470b4e015402c8309169a2cfc594806b0a9e3c2c572854303ba13b42df83e10c12250c4ae824a80b32cd45a68a6316522d4c2878015159e01644d58b0b03ba0aa41f08a0280b3054c16e86f5042a005450080970daa2adc72a8a9d24a60db48ba8e1b1346269403884e509d60e0c74488cd1cba195202ac00314c6002c5a68007166a012c5a986f50b4e2ca400a85910d360154567882102a636b43658a9d15ca13b48ba405580060054035804b0d362d4c9a383090506266c01181fd046a0152005c00b0097000c129400b800616bc00a800b0aca012c186830308020214294404b800600542b286ad0f95002e00185a7002a001c1618b0b16524d1c5a98851159e002c1868a630daa2adc61d941a8017000c00a8851159e0a145a986ad0bde298c01186d503fa2adc11a96212835001e001804b0016001c5a9400b8006002c06b8014800f000c003863f2299001e003804b00b2028c045806b01fe4d1a051c0030246023a02cc003002a023c0e2951280ab5884b2240078006012c003805916a2015454e894b2a2606da02ac0030096016402a8b5080b3000c00a80a501150156001805503162be202ac00300aa016459483af00962cfc00386490b22277c50083a50a1e1f543db9033156e262c4c889891326312c0688d27128e066437c8f6d1932010408f8a130b7e15fc98d86090c16044c36f8b0b282e46c405581ff02f233c47db8fb31e5205fc0ba40598006544c2d48819050e1c543d187ab194618acb22815d2d5a010202ac00305321db40258007074a2b3c1a7805515f2022c5a88197165216ac6c28bf280ab000c2d780a517e600540bb925d16a1012e0018007074a012c02c8b5100aa2ca4051876d0376065c1be8af8832f2a745a98acf14021edc4c58cd32d760ad202ac003009601645a88acf000e19242c889df14020e94a8985a7032e08545a98af9153a015454081c915ca0d941f7802e83930d3c3dc898b132e49746258cd300ee05ec71682a680ab544c0c980030c7a015202cc63d0006005402c8123aa26064c091806a80b3000c00a863d0d4e016419780a5a68e16bc05240598006005431e86a7104201ac992803103ad012e31e8003009606ec00a86a700b217f20ddc00316a2065c31e800716a6023c345894b036f4d1c3db898b1896066432f83ef282d066600181b6832f18f40019513032e01560db80548097072434581bb000607240f98a9d0096298c003859103322be403a81ce83e7214400a41cf993e2d420ccc1c90d1618f49a385af17e6064c0cc41c98006012c5318a9d0392073c9a3808f0c4e005435383090046162a0e7c003153a012c53181c90006094c04741c9800e164400185a703922d4433580148393000c6f68af88377000ca898819050e1c541bd87a28097000c02580150376023c001951316a60716b2287d3168e00c4b1041bb8006012c00a863d01fa0664a8985a70b5620640b282870e2a2fcca4c87ab097604f42828623004a137a0ccc003002a03f431e818b1cde066480a81b78062506a0c5c51b268d012e31e80030d22012c9a385af0b4e19e40c98bf3011d03fe0c981228097012c001869115f203fc009941a81ff000c5a88b530b22023c72b87d32a260fbc1928b468097000c2fe40078006001c54e804b29460b5c1698b5114c62b3c3538455060d035e353800a8097005454082ef16a1001e1688003000e012c0ca801515020b8c5a8404ba78e0afc0148054800f0b4400180ff16a2005435387c70c5e189428e8007009618f4057806b01ae208207fc11900061ec407f81970072544c25784ab011e03f4b4c40ff85a2000c07f82b70f5a07cc02a40ff8052190402a40fd8d16002a076c0f3177d02c634b800a811f028c1d78b51169a2ca452089df16a602c437a951113163334625808f15f208cc12c8da70faa15e410f8515178e173a047cb4d014602c4a8889911cba262c6458ccd16a61bd45a883af165229044ef80ed15ca13b40478a9d027e4f448cd8d910431023e5a98b4d01621bd40519511132239745a880ed15ca2ca46ca898b1326332466680fd169a2d4c37a93d10c9a36441f793bb14c659140bb8a4114020d7c14a8d19057a0b4417d80651502072466580b9011e053c50240fd96a62d3405886f5014654444c88e5d16a203b4572863b1652365412084ed1316322c4c98947199226245c58ccd075e280458593d10c9a0fbcafd85911bfa1f9c3088155096e171407f40ed96a62d3405880a32a22262c58d8993199226245c58ccd16a203b407e86f527a219341f78c4314c605560bb8b0b1ece0d7c14a8d19057a0b4417d80651502140c04b81c481fb2d4c37a864d07de058ca0c40ed814602c4a888993128e26444c58b2916a62d3437a8c8b153a04fc6668b511b4e062454080ed01fa2c2a09fc3570b361f9a07eca410dea369c0c581c11cba0ebc500864d01fa12448098497039e171426d8241277d03f621d850f1482277c79740ed969a3334a0d8b530dea2c6c32683ef02c502c65a98b35027e52c405880fd0c7e))) (q (q (ReplayFast.packedGroup 6 0x590432e820d072e0cca02ac48b2c3e59dc1cb939d0082161c3ac8054806b496c2d58388802b191c24592f52a5a544a008c01315f2417492d94191ece0ebc0058b511652023c119801500221ecc72b899107de2f34005808f24b600d41bc92f5167e16f4b2c809a806b120ca194011875e506492d905d00262be4594800b011e08cc00a8b511cae0fbc008863f01fa197a008c01304662be40058b5116521ecc4c58c4b0a2a019472b94191ece496c01a836300660ebc82e808f002a1db45008a41166a004402c8a9d052a4484b4d80ed03f210dc27d83c480b31ecc4c58ccd0e06193c3f0925c802b002c5a889df1402290437180310afa2cd407d8da71cae09641fb821f06b2060c02c4013a4b650647b3800b247a004c8a7808e8027002c5a887b31ece496c04a94190b4e56740208397041a08ec2ff80151502004c572800b16a248f40188b350dc6143c1d789df140229044c58991132633346458cd31cba3324327864d1b2205dc1f78053153a035c53180b5169a40e42be80f12841035e2d3844e816b0bc446e8d3120e62e6410c87e709c6110c14f8b6b016a048405c405385f6346200ac00b16a2496ca0c8f67247a00c459a86e323362a74a1c835f052a298c17c87bb1b4e262c4c4899302ee33345c58cc9057a19340aa808307de15f450e808e80273d9ca0c925b247a1b8c0058b5100262a0400a8b3523362a74a1c8a6305f21ed44c58ccd0c9a0fbc811907d0afa023a00ac63f006206cc67d4013a4b650640098b350d5218fc0188cfa8027496ca0c8f6700162d4400a808f0d5e0a240098b3f00a60e641cb8437008213ec3d987a50f52262c37183c92ba6333479f864e80a7002c1e394bf132210040b1848b12922f34212824b268e079a00ad25b00162d4400a80530f6a262c666864d07de408a029c00b130e2d4200ac6e30dea102c5a6400b865e00540298b5301ae2d340358161166a1bd400583c1159e05d416982990ad6496c87f944d00ca0fbc23282b482eb0054029800b0ad632e454e405380a60cba0a1c65f0cc210440c986c70071035e00585611a9a0052029cb1b00a62cd400585a703e1014e005944d0b4e158403583e32b3a577c84895bd00822c2c2c286e325e9002e00a805301ae002c34d91ef0cf61f12005c14300d600540058b350d4e09dc290400b9636035c5a68b530dea2cfc0ba8b0b0286014c594800b0a460fbc3268955120e396c2008ae482eb050c06b806b169a014c59480150cfe1a9c3588b53166a2b9437a8b1b0016148c30284610e42340206bc0d70287014c0e1801481af506c58d8053002a45f406b83f114c5035e00580530a4e005402980ab00160c448974053802a0cbc28785690aca26ac5318ae500a61a6c06b8a9d02862d4c1ae800b00d64c5c25884230b7e068446d4143865e15a40a180530a9e005403586431636002c3d78b5302f2126c295848b0909050e02984670286098c029801506121a6c5a9832f03e62d342b28ae50ad2008c531850f13562ca414c8175166a033c37a8d95034225f4466809705ae0b2a0bac05304aa0cba0a1c053065e07cc0358643002a0c2434d85650ad2008c531850f1356153c0fe81fb02ee068404b80d7153a0b5c16588cb19a60a9458d8065001614ac204849a81af0c2c029c32f0aca15a4011801500a60c2406b828908561a5412e84bc81af014c1d7832f0a1e26ac2b28ae5167e106c2b4802314c62ca400a81c113be29045a6806b09da2d4c06b8a9d1c562cd437a8b1b00164c5c2df96a51bc6249449485990b36333472e8219195d014e197856900a6035c54e405396520cbc2b48a63159e054c59f856515ca143c4d5801516a62c6c005805300d61b5410b8ab7128639549b285bf0645014e5a980150d5a0cbc2b2856900460c0c0298b290a1e26ac5318acf1636002c2a7806b0daa2adc9b283c70bf232da06bcb3f14c6143c2a78565039626ac57285c9127e238c45e887311fe035c0ba821b159d035e20d8a6305ae2ca414c80150382277c5008a4102ee035c5678153045635e46b5906b053e050c1df8381070600f45b588b9173209cc27383171ced035e20d8b290532005406b8b4d00d613b422283ef1636002c897852a82eb0894287856513562b942978b3f14c60b5c00a83090876106c2ba85c9117a23fc15282a1067a05fc40a82890d2a05d41eb417f80ca2ca45a684ed088a0fbc58d800b0a5505e6027856914c6143c4d58b290d4e192456786d5156e135c035417584be12f20aec81118a220440ae91c129f505763fe87fb073a13a2091d2392bce044e61686b881ff0a64398906e81af45f43568309051215a42b28fda8147000c4f84085850220640b283df07ba00a49cf4071806e00cc2dd40598f66262c625905b1cae427c8b740558006002c0478003167e544c2d38b5300062be40058b510b221ecc4c58991283236645e6804b87de092a005c00700060054005806b009601545a68b350cf22cfc5a986f500b23a2432683ef12ba092c9a340598006001c59a800b169a005402580550cf224cc54e856916a61bd42d38b29268e08540358591074a250c4be89a324a62b3c1418059161614ec5728d970e42587a02ccacf167e2ca45a6801503821644500805915ca13b405140598d62007c111804904790156001800b169a001c59a804b16a6) (ReplayFast.packedGroup 6 0x104a8287fe842b43a458c42138f8a204c75381a2841318f47f7420795c62c24b338c0b185242520c2c18506aa49720ffc0032836284c245864721224d1c105952d046e465a0fdc00328360e64079848b2122499c9a381f9841650820fbc72d091d07ce31688ca83e3199c19741ef962233c456a41e7819601f20ebc0bd00f90756a4e805481af035c7d941cf81ae0862051c0d701461bb20e5c0a301ae1bba0e4c0a301ae0f2a0e2c0a30471070e06b80a303dd06ee0518828836f035c05190668367035c0518d9a834f035cb53416b814605aa0cdc0d72725066606b831282d3028c06b8168832f028c06b931e82df035c051816e8327035c0518a288323035c85f418b81ae0f920bfc0d7197905e605180d724d905d6051953882e7035c05189f682c7028c06b90d082bf035c1ac415981ae028c32a413b8146035c381413781ae028c4b6411d8146035c502411181ae275207cc0a301ae308206fc0d720e5037605186f281b7028c06b8b6c81b3028c7cd40d5814620b2065c0a31049031e05180d716d5030e05180d710bd02f606b80a3088102ee05180d7106502b605180d710a900f605180d70079028606b88368137035c42b408781ae214a042c0d7173101f606b884e80e3028c06b8f2a80db10dc7c7405594fe2cf4b338e388087169c04340338276141a016c69d0c86010a015c02d0056156c01985d51e6d00ce17e802d00560154157835f0066204492d405582ca156c0429282806705942ad8541007e0bf403880d4805700ac06d802d084e0bf402a82bf006600b42ad8545017a0ffc236849d03a901560198037005a156c0b1803f0336026c20684270c820fb424087b513122e2c2a2932d011a031c16594f1035a02b2019c02b005a156c036807d01b2032c01981590bf63e74061854480670364016855b0a8a032c06c802d005601b403e855b007e0bf405085fb1f3a132c26c80bd08d60afc05d82fd057e00ac0168163007e00cc11692c9044e04dc1ea87a500aa0ce4a7140cb88be00b203ec2fd08be31c41ce807d02be00e413c83d7101e109c2ad8545018609aa03ecc71073a17c42ad803f05fa0f641ea880f04f2142c01c807d01be0afc29e846b0177100c0cd406d805a058c03680cb08be057c01c82fd18e209e41ce83d70fe61ed44c48b8b084e09e417e855b01761514113808d1e7a0982065c02b24b502ee15f80bb0a8901b60168427005600b42a0855b007e3cdc2da82fd0f62496c63885f3073a0f641ea806d0fe609e49b7803900fa04749cc86b50c8a03e2036c3d90f3a0f52015c2fd00da032c9b3802d0ab6036406e8111008205e401541118ab6179c79b40dd814217ac2a340d9884e00b2065c06d0f62000c01f82fd006e032c40d825106be5162065c037005a156c17e87b101b21404015835f02f2109c98d846b0956127a036c06d005a1ec406c802b084e032c98d80dc81970a541af82fd072e3d64103820d107e0ae428080cb042501b6016855b00da3cda06ec55b0a7d01b6016931b00061ec440d82fd00560d7c14a963080ab156c3d682951e6e109c3da8545131202340508b8b059617ec0d082c12c1a0444b24402d82c600b402a82fd01ba000c076800304f62ba464f80650bd20d7c03640ed86320aba06ec00305fa059440882af06be0cc2016c02d00ab159c02a402da4b603740b1803f05fa02ac0b9828f1e76028c06b843b075e1edc4c989471312349c5c58c411316312c666829902ea55dc65387d1174248c4a148a7f005a164c2cb8509072202740bf80790a2e03b422086f311e22444427860f07f6061c75684f081db0a5407684b31dc601040a2817882ff028c06b886b10de1104442905e82eb48c464f82951b4505ce0088b5281bb496ca2c816501ba15b40bf803f02c637840ba93670316010427c86330b220bf40b9819100ca327c79c4191852a0afc06f968b27c60ce20c5d36728b20a54076417f81ba0bf40b2856d02ea4d9c0bc945881bb175c2ed804102fe03745a987d9156a0d7c1cb820d1eb105fe3e8801082f30e5c7ac824d07a9058e171816282eb13fc2d4863280ab020402a407180e2094206ac16505fa18d406a85b70bba13fc020936729fd021628293dd010a43f20b1c03f14fe00fc53880030fa22a02056c5c31cd5028e05680a282c31534455415b8ffa1feca338c7082ab0d7c14a86772c6231c206ac5e102b5028e0518a00815b1f444ff406180c21a6c06a816080c3058c34d8757061a0c841f480d5251a190c0aa8679000602fc13d8681133202b443d817307ce0d6c371806107c2198a056c00304f62bec0018ae90c861d5c3408415000602b42df8a6f1dd102b62998bab124e02b44a18df315a9058e34d8757251a190c34084150d0606840aa800314a6058c16e8abe82c72bec18e8f5d0659058632187570d021ebc1f38f8a82ab1d5c31c40fd8b3a3eaa006c0d7000a00345cd40d7ad1e0e9205ac2d31c35026e21781a6812b0204511819126fd01663e8800a80ab100429440358c8610d4344853f094e1512009c45124e100467b3941924b6004400a925b283200c47b38011006a15f4009836117c20c9c68e401380162d4492d941900622cd47b38011006a15f4371822f00262be45008a4100aa0a5454e94bf2946262c6d28ccd1896334c32689f705461f8ca1f405580aa)) (q (ReplayFast.packedGroup 6 0x2c3c0268a5301523c9456a83f515f6144c48b891b1a4e268c8f492530faa2c5418f8117022301842df81ee81c72c544038058815302a458a80e1900e048a054cb1902662c340268a5300262c3c37a92d92df22b52039ceaf15f5013658c804d151a0c0c0098b0f01522b543588cb90ad615645868afb00b2489c02b8abf162a038458889670dea054c4e785c500e6250c4be89a30c2207dc8f4916506a60362039c5c10b8a1bd405589cf1d12246c493895d0c9e523428a806900e6062c19681812d460442070c05901a7018403540a9809a2a340548b1500ae496a054c0131f9a2c3a044cfcd1629013603a8013161e022456a8e1f01522afc58c891b1346004c587804d069e1ab48f48b148153004c587807501122b5470f891d1776214458a8e7b1631022658c86b100ea1454026c9211236231c4d1802710a243bc55f402780262c3c58a86f50fa2494c0058abf0612489a012c63f0d1a4cb483284090bda04648fe84208027009c009802183562afa009c0270f62496400580bf100e004c546802515aa1a94b5480890042013475d840f033d013601392590016201c0448013151a009456a96a900421a9405f80a90f8203841f7804d01a503864e7802724b2002c58c80bf161a201c58a8013151a009456a96a914a60224538827b15d2144c179826f02a62484625884312823fa40a68147112618441a880d881a73c6c32f847501a630ac38d40d38cbe11d4238870f215902a692c800b017e004c546802515aa2ba413d86a5009a01ac0548c4b048a144c157806507de0a5432f82b906ce457a054c02515aa1a946fc8afb24b2002c05f8b0d00262a34b548a53004e09ec0448a7105e6201c58a826f02a62c644e788e512823fa40a686112da20d4444980d88113004c546802515aa1a9492c800b004e201c1d78cb9032a056c2318663009b18fc035402580262a3421d8025044e008c0268e2b004e49640058807162a013458880bf161a004c5468025044e294c53882f3002e09bc0d6816103a1013692c800b017e2c340098a8d004a089c529843b0046009c4038b15075e1a341188a71002e112443c82cd04360c72012c43b00262a3401392590016201c58a80bf161a0ebc13d804d14e20094529829307522c42012c02724b2002c4038b15075e004c546843b009a29c41378b19017e09ec58687d3162618fc0128ae909da034c34687bd1622022407183e30cca05dc0d682db015206b416d80e081c70ebc01392590016201c0098a8d0876013458a8a71163202fc58687d31626034c3468089162218fc36c872125b9034e01392590016201c58a8013151a2c6405f827b161a1f4c589863f15d20dfc57d86c50cbe0fbc1f1851306b62474ac18b10809b1a9c18181950c5e056c01180d3278e0afcab98663046e101c362871a8027496400580bf161a2c64035863f01c62ba400986a700c20394026401394e204d492c800b163202fc58680e315d201ac31f82991806004c044804c826b0b9c01392590016201c58a826f16320ebc05f8b0d01c62ba414b827b069e1a943de87bf15aa13b409a814527c2019481e4135a1a61842071c02724b2002c03582990322134c09a87bd01c5064631f86a700c209dc20c413594a601ac31f8299004e49640058807162a02fc5868b1914e200844e383d111ce23a456a88a71d223974276825681c701ac013925900162c641a78299100e2c5405f8b0d075e34e4538826f05ce134c34686a50f7e2c4456a802525ba06b439088e106ee038c402813513e5038e9f080e300ca02347b292ee82b7065435383030462507a013c027024749640054027804e01aa08bc5e92c261c1c3fd41139c862bea07fcebb15d1009e08980e5162202fc58680ff157e2c6431f812302b6009c699875f0e8e2b546388117162a1ffc11285e906ee09ec1a184f50321044e31f868d02263a72091cafb017e2c3407f8abf16322c440918d2b0ff61ffc58a875d04320e8c2f483430daa06467dc8a531c2629c2091c0e516222bec05f8b0d01fe2afc58c863f0b7e048c3908747162a064456a841b09da37245be826f04da24fc47f8ff114f5064657d8b0d01fe2afc60c903f15d2259c52941238ffa15cc36c40ff9e3e29c492d80bf01fe2b540918b11032201ac31f808908a62bec20d81ad047a4db436c84d1041d08f62df87210861064692d95e700d5048e92d863d0d1a048c0354113822648e207fd25b1e3e306481f80270d4a294c57d84c9151a03fc57480bf163209ec48f8dcd069216fc33b85e88213337457d40cb86ea33c204cd25b055e185c55f876d008208f43d882df10461ed416f925b0c2e1d742598b1914e2262c4c48c4b17160b24163808d03424edc588819118f204245748ad51c5a026420a8548813326245c582c7162206c44ca884321d60b244c88bcd139e09fc121808500fa072404c80ca8487265442190cb0ee246ca0c8c2df139e064457d423d8eba18fc4e783b30ff62bec2df84d109aa1b649e280e516222c5c16f87b513122e2c69382c7033214ca11ccf410c2e496c11c8cb3066a0cdc54687ad041a0b6402085a30dee4e2211cc33d078508d60248045041d08ce6da8a52845f0f840ee422d835a2ecc8cf83771dce002a113c569074d089632c8bf4806f00dc1c3422386024f0210dc2ad01df153c0774219841e) (ReplayFast.packedGroup 6 0xdc546804f157e0b9c0098b0f03122c6492d88070e8e34ac3ea85e91d9e10b426593951a5e1a4c45e8b11171608b2027cb1924b6013c5898d0d0b8d013e01b8a8d004229c40278a5305da004c58781891632496c97b894d12ae2ff44638c010bd21bc42e58d9f1621013e0098b0f1c022b5492d8d5b15d20fd405f827b004229c401b8eb3151900de92d8807017e004c58783cf162200dc26486ab15aa013c5298d5b1c0e2ba413d8afb06de37741ca85bf2bcd013e92d803709921aac56a83cf16220084538810924b600dc40383da806f2afc02885e9009e1aac56a83cf16222c6492d8807017e2c340108a71006e1a8c529841b1c0e2bea028c04f0d562b541e78b1124b6201c0108a7106323b3c08b85bf18e2044a027c3cf16222c6492d8807017e2c340108a710f62254c3e28a53006e17a408b86290b7e2bec089896701fd00deae18df4804f143c01b40218042009c13d80bf006f013c58c4021806e048c0108a5310ba1ab458a8013161e19e4588830d0222009c2c88b190dea01446b38d9715f625f44a892a080a30084529885d0d5a2c540098b0f0ca62c6437a80270b3616644058abf061a04442768679162216440e089cf0e4201ac396872b00a2016457d841b00ae171405e8179108e365400c8a3280b31814950405789da106c30793230896052c00c884b018501460098b0f0dea273c4a189451d12249c72e864d1b2a0fbc0bc92a12cb62bea010c03700421f3456a80511622015c1818ed319062c5457d84ed00b2002c03080670e42383c58c87fb0b7e01cc55f8153019501ce1cd85c680cf359c58a406180260eec587405780262a3458780210f9a2b540288b11006e02ac01385910382273c02b8b1509da013457d85c900c225344bc88bd10e623fc9828e5b07de432416b9243054a053c32581ce80c3054c27682d701563d1c2e4894d127e238c4399161260a41ac30788931af202dc2e2800c80af014458882d700262c3c01087cd15aa00dc05580270d5a214458c8ffb157e16642cd8afb063a054c2e480b5129a24fc471887307020e0c380906b001a02da028c021006e1a6c64a8ffb157e019c57d40218156009c2c8802115f6013611792a08043004c5878021151a0c0c088804d162200dc01389cf163216642cd835d1016015c55f8b1502a6085c27686f5128625f48358d95112e05e2026c04d163100860308b1100a22bec01b802100cf3944069800a80c300dc0288afb004e004c58780e1162a0164005880b16322afc2cc859b069e0ba40a98afb0156273c18e80b507020e0c03088e712fa0efc136817901b21cac88040619d1221dc4939161016e35b40064059806e101408883091ca22afa028c0270b224a847638b1907de01940718013161e1bd43e8864d0016255c40588c7157e0ba4977404d8fa20184005403782662c32013c04d15d201cc54680270f9a194c56a8a53006e2c5402c869b1622014458680bf0ac2059c00587c915f61ca41848c0b053a2f3a028c04d15d2009c3e68ad500b21a6c588803700e6019c0288afa80cf194c2a7822f275101462ff805080b3013457480270f9a2b540098b0f006e2c543298a5300e62a340e089cf1ff61f143e38afb0ac20b441848b0d157e0c747288e770016250c7448877119a085c115898f22320b2c588806706ee48e40b58b130dca4cca01bc04d15d2009c3298a530d5a214458c8ffb0f8a2afc57d856106ba2c3436a81170b7e373a013c0e11632009c58680bf00b1009e0268ae900e62a3401b8b110d36009c4d38947162a17fc0448abf0612202c0888c851f4637ca044c5ff006e02a45884037962a004c58786f500e62a340268ae90f62273c3e8800b017e202c5868abf069e494c4d189a51352322c74488c112ba39744219161195e19340fb818307de00dc56a8ebb02221b4c1688a53222e3b040dd83830866031a01bcb1500262c3c3e8800b017e2c3437a89cf1dbe365c0758b130e422bec9508089006e45c42508ca482231ec456a8ebb1e0d03ae37a81931b22302c0a58151010a0722044c54f25423d142dc4073809a2ba40098b0f06062fec56a807301121a140b38c8516322c5458687d10016202c55f80eb1cee294c0e393bb0102508c0f484ab0b72046c15f40eb928625047448c8b195e47a47a08177067a5252044c07301c204cc57d8b1900e6022455f880b00b1022658a8089162201cc054c3af104201860308f7e811301345748bfb15aa2c3427680730606004c58789cf08361014005880b16322afc37a8de30fa63c3c2e28b130e42072404487cb0152294c0e3808103d2184c15f93c7052a0f4c11440a98dea054c2d2819304da33346458d9123d20d4c042408980262c3c039804d15d22fec56a840500162c6437a880b157e0c0c4e785690f7a294c01181530b4a064c1318ccd145e07f2039c04d15d22fec56a8303190603ac3e48ed315f62c442b080519632004c5878b0d162a1014005841b0dea378c6d98d66809b004c587804d14a604cc58680a91e4a2b540448a8d00a23b4c7038b1100e62c52044c089157e49640058013161e013452980a91e4a2b541fa8b19026a2bec28989171a4e1f543e985e91626044433b413581122afc92c800b08a601aa044c04d14a602a47928ad51632004c58781350aba3564044413596320d3c92c800b0026)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c01380590426153c1a04017804a2ccc0c4802714c20b840118693102a10747fd8ae31612005c04b806118e9008e0118035004e03ba011c0230ac2016401a80272812190c58c9131265a013a011c059161200d40138a61004a50a40218a7f0d36013418480a50046025c027838d1536033c16b8636809f0164a2c404d804e01641a0404380b250a4584805924b6009459981c1004e298402c8b53006a1f5c3ec8b45156a07fc6da838d124a550c66686510c9e0fbc371923b0e3900d602c925b00b22d4c01a963d0aca010c02687cd0d6219f2026c05916a6009401a963d0aca2ccc59e846f14fe013454d81eb1b39013653f805916a62cf4237802714c2013417081ad1b3a258c4698da91a3e2ad2026c0592835010e02c8b53006a1174b1e4035804a2ccc59e805908de009c530843b006a2e8c0b3944d2cce0fbc1038a7f1cfa51342b086e31e9a077c6249130806b016421d8b3d0bfe02242a78027169613b45a9804d0b22077420a8cf512c2251c30485bf0a85009e0138d1d00d5009e02c925b004e217435696f915c619e4012803500b22cf40448b270f5a2ccc2378b4b00d619d4021866d082a5494245956b0dc6365c4be80c11d121182021cb4b12b62574666897d08c2365c371838e806b009459980270cf22cf402c885d0d5a11bcb7c8ae301922c2458c8c0b289a5abc4ad402794fe15a40128b3300b22d4c01a8b3d035a009c7da8815169633bc4ad8b19126618b454d4027806a009c02c8b53008604c435595dc80872b3453f8b3d035a01645a9802516662a6c16286cd0d56173457140358d9e2a6c53f82d5004a2cccaa180270ad2010c367805916a600d40138693220a1a645718439075e2a6c53f82d5169615a405588cb120225044bd9081009e078c58c404f964e2c24a1490971be6183c2c880f50a4603741f785d0806b1b3c54d8a7f05aa009c3498b4b004a2cccaa1805916a615a405589dd159a01fca04826f073e0d2c1a68043114a232c472897b135e46241de81a1035203d401a8b09236a070c0b74043804a2ccc02c8ccd19a60a94032852907de403c37181df24b5009e2f78305153600942b482d100b20b3c03f8a7f1666009c59e81f31765009e2f783050ad201643e282cf05a2009c5a5905d156a2c641b5806b096215f491d81b8804f009402c807f0eda041c4109409058a496c321944d0b4e07fcace83e10c35009602780250d1a18f403b80270a1a34e46ab4027804a013c03b80270d1a01542b08e350c7a01645a9830f16321f5c02181da80ab009402780770c7a1a3402c8b5302862c643eb804380622d12012c05501ca00940278b1900864bd202acb4500b21f5c5a9404f804e009402c834100b2016c02a804f14fe2174197405580b2089c197404f804e070402d8059009e2cf41958821068e0822027c027159a0b6c0e0805916a60e14012804f0cd2022402a81d50e4218fc100965d09ed009e02c925b00e6009c02c808b167a016c167804f00462d4c05a8309037e1f6455a81fb08121c7205ac08b167a01cc013805b059e29845938025161201645a98a7f05c202d46aa954704b60f3205ac63d00b6355a045c073004e016c1678025009e016404488510bc502260878b4a80b7009402780590d3e1a340b84027867e1b42012c025011211a2012c08914fe009434f8c6500b22d4c59e80270aba32a45668f31168a2c6431f8709193206f41b5867500b60102013c059004a1a7c04588151ff6009a045c0250d3e02d2044c0250d3e391c42880890169009e57b808b004d02d6109854f0a490226012869f18ca214472382ab0426153c1a28600804b016419780590112009410186d0804b153c0448025190a0b3c17f828c804b1904012805928a9009602c806b08121a342a7802500620e3a044c54f00b22d4c04488210f8a23ec3eb8b45163218fc01881df071d02262a7804f00b20324044868d0d4e0134162941b0b66190409c40a98c2a4192044c54f0565013e02786a50ab2225403bc05906e501ce02c832e809f0164197804f0aca4eca027c05900e615c4b7c96a9125e0b143508b19037a0dac38c804e80e7016403980770aca149203bc6a500ee04bc0f84077902e48da039c05906820854197406f8cde4b14879406780de01dc0f34061834212c403540598006004a028c2fd0e69013e32093da806f026c45c403380263fca010c10b24b5004e58c925b009e004c5468033055d004e157806b24b6013c01b8b15004229c40098b0f0632172c3ab80f91621013e92d806b006e02fc58a8b0d004229c455f82af009e294c02889c700af347c5464051806e2c540108a7100262c3c37a88e71b422a3410882ae809f013c473802114e22afc01b8b1500262c3c37a925b017e013c4be8ea5161a09bc6ca8ad500a2181c3f1838a809f013c1578037162a004c58786f5004229c47448da10c9e2a340bb8295060a2d72027c037162a00845388abf04de004c587925b017e2c34574827b00ae013c56a40578dea36541fa8d9912f5013e92d80bf04f6014448d804e80a32afc01b8b1500262c3c37a925b017e2c340108a71139e268c9298a8d100605d4588404fa4b602fc13d82af006e2c540098b0f0dea00845388e891b42193c5468177052a0c1422c82ba80670bfc40580bf18f619dc0aa80330b9500de035802114e2) (ReplayFast.packedGroup 6 0x47a49298353033500260098b170dea2d7c4c58ccd0076193c4c88e5d179a10cc326912d13122e2c64582df139e124400491e922ca494c1a9819b010a2ecc1c180c680131bd40098b1716be262c666803b0c9a12443278991225a26544218bcd1cba0b7c3f1804f00aa223444d8057151a01bc02c87730a1e0efc00486070b41015e5af89911cba1bd45e6843313122e2c4c58ccd05be45844cb810502b100ee0098b1716be264472e898b191633344e782df0dea00ec9628779220209a4327864d00ae1244546834f132e494c0278173020a036406f40578eda004c58b86f50faa2a9c5888b5f1322397401d877900ae09a4962809513122e2c4c58ccd05be0ebc3278f7f24b61d5c05b405780262c5c5af89891716262c66682df075e4ccc034864f233e0ddc0c18b1b0fa62a3458982950c861d5c059403b80262c5c5af898b199a1f5455386f500c61c9c589803b0c9e060c02b403b80262c5c5af89911cba1bd403184b90efa09b44e787d50e5e2c6c3938b1300761c8404a8b1113122e2c4c58c8b199a2a9c16f83af0eda193c32680b7151a0d3c4cb925302e6041498280df004a17fc1bb8823247102de3218299052a0634448888b036a0b1c1bb80b3900a3bdc91c820d09d2208a04ac013162e2d7c4c88e5d0dea370475284b900c7004c58b87d30fa2018a034d333058d018e5af8995108626245c589911cba262c66682df0dea46a43a181b312ee03d41c188a1077a0b1c13793330369006e0bb80130faa2a9c14a83af067a006c574809526a100360098b171b4e05dc031834f151a0d0c553835106a62c340098b17067a273c3d9898b1322264c6668c4b1cba2f348968cc9128e10cc0068ae904f639ec1fb801b0a2a021452980691092031c17b811d1279003614a89cf056e0af416880650102294c0a980b90166024c06c800d260a1842031c7d11636004c58b833d157e018c54687b327a2262c4c48177043e312c5c580b7017e3d04029ca5300262c5c55f82e5052a014c63d82bd14e249fc8df87211c662f0c18e40bf939e2ba413d83f70faa1454081815e816f05dc19e801b00a22ba2031c013162e369c3e88b1b157e0d24553839b00262c5c5868bc723360d541ab89cf05360a7c3da898b1322264c4ca8e5d179a44b44a38433016e018c3be8d95092202ee49a808680c733348cd827102fe1dcc45a88b7260a02f40e2811f0472039c03181210256183205bc779219e05fa055c6a904e901360268f40814b004c093407980262c5c6178013162e167403c8a8d05d6494c3db849917f101e60098b1705be1f54553925b00262c5c3db898b18961fa414a80fd0b12300c7bf402b8b3a0bac01787b709324d3c4c5401b81560a6410f8013162e273c37a87b313162644625920f1cba327456a80fd0056029455f835300fa02144b78849003601e46e08ea51bae1f4c3e884b921c606b43a1407981fa087c05088710336000403c87e30a2902d60098b17016a2a3414f87e3193d02d655f821f00262c5c3da898b241e2b5462589cf053200ac52984cd01fa1f540af40a5999a004c58b82d905ca0b7c5468a53157e00ac765407580262c5c57d87b31316312c07e86f50a1e273c1718075000a167c55f8da500262c5c17187b3132633244c48d271716262c66689cf02fa061c0c48a8d1a26193456a8511005605a49268a5280eb0b8c3d9898b189603f44c48d271716322c37a85151b4e1f9c081817d030e01d40b4408980262c5c019898b1896322c05286f5199a03f44c48b8b1322397428782df011602d43e8916506a2458458d8089151a016422b40b585be01d40ac40a58b3e46b48f4408b9312349c4c88e5d20ae12dc770913a81131bd400187d31a262c4c56a802d07461794774407f80262c5c16f850f032a0aec15b8065067a327c28b805907de313c588407782ba3dfa03ac09f059204b473140738a2e55d403c40618d1e103c0398075137610a403081d9088d01d621480730d1e103c4dd863d19f60674223878312fd01ce34786c3258101869e4840f0d1e18f467d80c50d82131cb72405b939e2ba42ce808480b31f7c0098b170f6a262c3ea8aa7132239740fb8bcd199a2ba42cf859d139e41ec7bf804f00aa0214962826d0e561df405e891109de39ec7328b0e80ab19a40e480c70eee12d413f404f932a210c4c48b8b070603d41dc404da4b63dfc40687470041009e0098b1715d201d4625851505e2334c3f182a2800b010c17a826f0f6a265442180091322397400287df1b8100261a98100800b0bd43da89911cba00241378c9d000a0e0c01340098df6124a002c0050012074a013c24906ee0bd43da89951086264464e8e5d04de41ec02680ad017602f4443891500fa1bf41a88ea50fa61f441df84ef0366055c0d68026809b09ec261872b0e5e13043938b1116363f845898ee90bbe2bea021c2f50f6a2654421826f0fc60eda01ac157077d009e17c901c804b0b7c4c58cd30546265442189891716480c9238ec1010e017c8524023807a22e200bc07300b2009c011801700862b8c012854f04ca00d40d140438046009c2b2841d0d56084a01ac22f049d009600b8b3d004e2984584802519ba29fa012c023004e016442886ad042615841a04017804a005c53f402580462144012401780461a4c0128c13002e2a6a012c0230dd2)) (q (ReplayFast.packedGroup 6 0x46bc875801f151a315c0158027274e01a4860401f80262c5c0048093006601dc55f87b70faa2a9c4ca8843132232744c58c4b00360a5400f8a7104de010c7f587d30a2a0cf45898065057a05dc0e681ad175a2c4200fc013162e0024049803300ee2afc57d87b70faa2a9c14a89891716262c6258001161e006c03f83011772294a00dc09300ee2afc58c807500262c5c57d8077157e015c3db89891a4e007c1c0801a803f04a409685348037006c58c8093003e1db40098077103a1fa40048b17157e2bec02b87b7132a210c4c48d270a1e17fc4e787df0b3a022c06380bd032e22046da859f02f2016c1a880348037007c049876d002601dc40e8b1900122c5c55f80570f6e26445e68e5d1316322c1bb8005139e00bc3e98b131dd22c4401086e30fce01541a8801a80432c64049801f0eda004c03b881d162e2afc00480570f6e262c645802f07de1f4c589863f00422a3400283771dd22c444c88c9d0cca05dc0ca918714e100869298bc51b01007e0098b1700ee2afc16f8b1900262c5c03b8abf15f61edc4c48d2713222f3400285ff139e1f4c5898f4124b61f440108e9d0e4217dc5888c3d023e0e043378c17032e0662004cb19001200ec5468077157e004c58c8b1715d2015c3da898b19a6007c00092ef161e01945b140618002300c587401f95d2158c529854b15f62c6401d8a8d00ae004c58b801f15aa1ed43e98b131312349c5c59259163600144c78e4b06ee3ba4588404d882a07d201dc04d161e2c64004807700762afa026cae900ae004c58b8b19055e185c0268295162a1ed44c88c9d00c6457c2d983670106018415e406395d2018c2d8840902d9018e31f8ae90aaa018600f8ad515d201dc55f8177032a29c468d806280af01dc0378abe8077000458c401f95d2007c588809300ee157c01d8b1b00ae0abc0098b1700ee2afc16f87b513122e2c39087231626018457d872d0e56265442180050bfe20141bb8073013e025c05e88811632090c0ab8d1f274e2a3203ac001161d01ce4c48b8b00262c5c03b8e83157d01860098b1700ee2afc16f800518f21c14402808d027a362c02083a1154d015e0098b1700ee2afc16f87b513222f346ce8a7100ee2afc2af8b190c2e00040558b0e8077004c58b8abf05be1ed44c48b8b18820a743948d43187a0b240d2853115f5007e03b8abf15d201845878b19000200260268b14800b02040098b1700ee2afc58a80b915f616fc4e782df000a2b543dd899113122f3400f8009161e00ec58c400980262c5c2df80b900ee2afc16f87bb1312349c00480a0803f349c20d8b7d0a721cac0d3400980ee2afc2df80b301722c5492c8b1b09d200140048563016e02cc05487fc80132b5457d8013162e0b7c3dd89891a4e264464e898b189608ec4e78ae91b6a3f8473181ef082a105c04f809d0c7a1fac061868914e221bc06a81a104de375c0e6843f02f601ca002c077157e2c5458c8001161e496458d80b3016e00142af90690c2a1ff2000c013162e000400480571519001692c8b1900262c5c58a8077157e0b7c58d80b3014a1f5455389891a4e262c62580b915f616fc5748db51fc2398c5298415011a15b4085861d0c42007c538800500ea1f4c28a8b0f1626019431f932d0629007e2b68077157e022400f8b0f0d5211ca05cc5df24b502de05b925b07420aba05bc14100ee13a41d540b3816e02cc58d40b780ee1c842df829d0fe226c46618013162e01dc5af8abe816713a43af8616814b00cc05240a184662bea049cb150103013458c4077a4b601dc58c40698142221a019c013162e02e401980b300d22ba40378abf00262c5c1728a5301024dfc1b4822280d30abc0198013162e02fc0498b0f1e0601a2049c013162e024c01980b3017e004c58b82df016e2afc56a816506be31cc3d99211162902fe00980b9162d02ce0098b17016602e61718a708167004c0198b1701662c3c16f8abf1e063d0205bc013162e0b7c1728abf007e294a059c013162e0b7c586801301662ba458b87b31316312c13d803305322afc05b82591b4e366410f80be816f00cc16886f5162a0a247a0925b06be0e6c40783d68167004c0198b1705be0b9455f8a5328720aba04ac4ed0dea44046ca824104e1024e1728a5280df004c16f8b1680d30b7c55f403380262c5c16c8a8c8003004c58b82df139e1bd4034803b00121ed45dd8e5d179a06c44c589890c9a193c6f3867319162e2c0c082c707060724479801b23d2016498280010a1e10f41fc401b86a60ec404284910ef9000637a8013162e01a472e8ea514e21df400d8bbb0c9e06049998057151a00040bb8bcd08661f4458d89cf006626245c587d5154e0a5416f82cb058e023409483b1031601642cd8a23161a31e418e4069802634dc58b401b80262c5c02b8a8d00361644982859d0b322eec5748b0d132223b4031d5c114a5015e37a82eb0306369200dc013162e006c61791e880371bd400d877d12fa330c019401b8dea004c58b83b507621ed44c58989199a2e2c034400980262c5c37a8b5f1316333401d864f132239745e684330c9a44b44c48b8b19160b7c4e780091d4a1df41368057260a47a4929800d07622a340c6801b0592224452980930179015e37a8b5f131633343278991225a2f3472e8c8b05be018c3f1804f00aa015c0f640638dea) (ReplayFast.packedGroup 6 0x760098b170066000458687b71326251c92d8f410966138402086091786170457d401b800a2afc1a7803300262c5c0008b0d18de1edc4c58c8b24a608844ca88431326251c4c88bcd19a6496c7bf87210eae1d1c2fb8b11162a047c37a96cf04fe19bc90b9327017a22440d6818e8033001455f834f0066004c58b8001161a1edc4c58c8b24a61b8c66982a3132a210c4c48b8b24b63d044e7800d00320ddc1d193a7076e3eec0a5839324f6413c259921701b500660028abf00262c5c00080330f6e262c64592530dc6003492d8f7f00322bec63881e080333dfc0028abf00262c5c0008b0d00661edc4c58c8b24a610ec1a78c6f0442334c1518993128e2624693925b03c21ff42df88230c1214cc3b6849509e500367bf8f41041a1b741f586da8013004c58b8001161a001455f82eb0f6e262c66986e319862c4c1a780ed154e2c6c4e78b110eae0d6c91d84771a5e0094027822106ee0e0404d808503c21ff406389750b7e31c441184e115f61db420b873d0989001658c8f7f1632002458880050faa2a9c92d839b1dd1001658c8f7f00122c4400292591632004c58b8033001a2c6c2f987b71312349c57d80450b7e1d5c5c093c4800b00145468b1900260004052898b0faa2a9c4c989471312349c5c58c8b199a2c3c006811f0b7e00cc0048b11162e2c344e79259163617cc3788afb162a34c437a813f1b4a19340c1849702d1003692d8009162200342df801300022c640198b17000a2a341d78b0d139e31c43b180190c921fac8438a7115aa1ee44c8898913261f540c28d411716251c5538ff10de22c546fe84ed1a0616542cd80f5010e035c47a93a480332c643ea800916220034638839d16322a9c3788f7f0c86083491d890f174e03dc2519420801b004c0008b19006600245888b17000a2a341d78b0d139e17d411a8507041e1edc26a84d1131626446668c8b0faa397455386f1162a0064587800d1a621bd40e0813f0c2e190c0168c0515aa123401b80948033135400493c5162100360048b1114e22c640028a8d161e4bdc0dc805d1625002658c8f4124b6002458a8d0d0c2d0026009800100662c5c0028a8d075e2c343da898b1322264c6258e5d128e0024574827b01a2003427580210c121844395872d024a0ca406e400d80262c5c0008b0d000a2a340048ae9003200cc3da898b189609ec3e980d113222f3464e89890632273c006809b14e222c400d8515053e40dc102886100cd006e4e78013162e000458680330f6a262c0688c4b20b6334c0db82a080330d5437e8258801b004c58b8005151a00cc00087b513162c340048ae9178e09ec62585130a2a0ca40e080d11326251c4c88bcd1a8239741d789cf010e212c00c8067010e23d404281af07f605fc46b90b102c63652004c005151a004c58b803300021ed44c58c8b1326251c00481c11efe006c00f872d0e5633244c88bcd1cba0ebc586802706aa1f843f1800d161e0074275877d0c2218241388125004500760e0800100662c344e78087010a05fc42580551b2a007456a81490156159c529400d8066004c58b80010f6a262c666800c804f00145468013162e00cc00087b51316322c4c989470012070400d801f0a1e264472e8cd3199a0ebc58689cf18120a8403280270fce16442cc81cf09da2b5428f8b0f22c202ec32640278e56004c58b803300021ed44c98947161a273c37d86fd0fbe02140b1401f802600040198b17161a04fc2cd83570ede00aa00dc00903823dfc0098b17000a2a3401980010f6a264c4a389891716264472e898b19a6322c1d78b0d00360084013801f027e166c1ab87750057267c604402786aa15da010c4eb2175007e01989cf072605fa00dc001161a1de485886e30dea2b54587863f08f1002618c8a7100262c5c01987b513122e2c1d781ad058e0b2c0948071237d00160048b15000a0aba006c00d0c9900160028b111632004c58b80330f6e26245c5898b199a176458983af06be399458787d1195e006c58d817715d20144029401b8066004c58b8001161a1bd465780b504b1002692d85d91626343415740058bb22c4c2bd8bac8003496c00d80050012294c2ab8b190fa62c4c00088051b8a17da000c01f151a01dc55f8013162e0bac04987b5000a03b4553925b16320004587834f132a210c1bb83a107463fac04c4009803e2a340098b1700ee2afc00489711631007e1578021003e004c58b8077157e29c417a80930f6a26445e68b11291e2c4c14a80611631008658c8295012601dc55f800125822c3a00fc077157e024c58c807500262c5c0048b1900661ed44c88bcd003e2c4400d819500422b542a986a90faa2a9c0138b5b07de1034af594d2804f006c04980050c7e013429f4021832a004c58b809300122c6401086e30dce2c4c31f866507de48aa010c093003e2c4401087230c3e2c4a010c00900262c5c0498b1900661ed44c5801f1622264472e8bcd18961ddc0108077157e00240498b190066143c3f18058804311f413f401f8036004c58b8077157e024c0048005139e2dd456a87b31322397458c8079003e2c3c31e8691015e1b8c0f286390cae155c390811f14a61de43bb88ef09c605e200fc09300262c5c00492110f65006e58c801b00262c5c0048077157e024c28785ff139e00cc3db898b131226546258b8b1086))) (q (q (ReplayFast.packedGroup 5 0x43400b8b330b1e164453f85bf0bae2c9c3d9898b132633344a386090c8e0874b1389ad01f61b8c57b8da71a2615e40c38004802f2d4ca03864700162d4ca03925b169e516402480170912163c2eb8b2709aa011c2df8b0919322ccc086821d2c4e03a44d6811b0dc62bdc00d9691003232dc04680a71dfa398c49282d9199a2a6c689803f15c5006e0058b4f107a030200cc00b15ee496c5a99407021a087408a81190236589c05880490912163c2c8945919322d3cb488cb71f060a241f78769196a00bc1e482e51782298200bd31b0c8e4d32005c00b0001004e2fb91f6801b211408684890b5a4d1c2c7935504164e7419c87ad0d65002e001800b0fa2005a004c00b16a100060008b18800b0214975400180022a347bf8d1f1e81000692d8f7f1e8200cc0098b1700022c340028abf139e0d3c3db898b1312334c69382a300ca00242c8827b0b2a166c2cc800d09660064012837703c216fc00d808710de00745e18afb20da36d403d401d80820834148852a8033003400487df00262c5c0198001161a1edc4c88e5d24b63dfc390874721f22c52006c013162e00cc0028abf0f6e2654421834f001a006400e83bf274e08fc02780bc803b273c0008b0d001216642cd800d0036021c43780190b2a001455f834f0066004c58b87b71316334c1518995108626245c5814b02a602f403d921500be0b2a00dc001001209ec2c88005157e0d3c0198013162e1edc4c58cd3054601946988e03161d00660008b0d001216642cd859504f616440028abf069e00cc0098b170f6e262c66982a300ca265442189891a4e31bc4e7886b00fa35ac0a98a5300f643148368afa801b000458680090b32166c0098b170066001455f87b7132a210c4c48b8b069e31bc4e78603077e4e9c6b583930706075a004c013162e00cc0008b0d000a2afc3db8993128e26245c58991179a262c645834f18de496c3e98f7f0fa2273c92986e30442006c006801915aa007400f8fbb001216fc027802116223ba41ad8377099e49ec0d0805c80430244056803d127225d42e98c0b0e821bec05140098036001455f8013162e000458680330f6e262c64592530dc6003400c8ad5003a0d3c637822119a60a8c4c9894713122e2c3e987d1139e3fc486681cb1bfa04ec0488008803f006c0028abf00262c5c0008b0d00661edc4c58c8b24a61b8c006801915aa00741a78cd30546264c4a389891a4e312c92d87d31e821f445e18afb003e16fc7f890cd0c1214cc678847d0011007e92d8f4117862bec1d1811f13122e2c4c88bcd0fa63dfc3e88033000a2afc00080131dd22004588882301221db401e828b1815) (ReplayFast.packedGroup 4 0x262c4c88ccd179a012c326400580065164323848b000a03c4006c0f300da002c0019459000a003c2c0800d0916191c2c88b4f0f6626445e680132a26169c57b8e5707de0c6c12586c11679004e0058003169e1ecc4c48d2716962c2459394291bfa14cc5718415129210046ea400580160034584848b0c8e16440019459169e31b42df800503fe050457b8019066a0eb41f6841517110016636864700065164009961f135a544c002820e8027141ca89865d002a082c11b825f066d003624586470006516400b800d18da17ac98d820d2ad61b840148013066d005e24586470006516407880f3001e01b400b400f81e603c42458647001e406cab5803908f6010200bc00b1696000c245864728b22d4c5a78b330f66262c4c88ccd179a005c4a483ef0956193401c86e32a59005e20a843519ea2cf2006c00328b232ac00b9347001a16b40fc40179956164457b800328b2191c2458c6d000a211400b801b26360064584401b841a55ac2579420802f000ca2c8cab000a211463680170676083498d401980162d3c14a8a9b18da0b642df8fe1094a00ba00bc00b19562c240019459169e31b40028845066a0eb45c38016800b31b43238003000a175c90f803116d1005e2df91990a650016005925b16a6501c3b68b4f13ba12cc3a48c990912)) (q (ReplayFast.packedGroup 3 0x15f41f48011131626446668bcd0c9a0fbc1f68f83082a010467a820d121e2cf2008c00b0199001e59987d10b1100160019459000a31b42458016800b000c00287d10012122c2c68007166a516400c829529461ee44c58a9d13be1644a899347173e2be40088bc7026e2b3a00cc00b0032000c00287d10916163463685bf0c8e516419d8335228208341d680292a264c6c1f686d9011e2c2c20a87210e8a39cc59f4019800600143e88009091616342c88c6d0c8e51649ce81410dc226b41068af900821bdc72b4005891600142c64017ac3e1364323820b2a5a08dc19b919727350036001945901e2160c323800c8027) (q (ReplayFast.packedGroup 2 0x10dc1f4808f002a1bd4008864d08ae0fbc3ad871c802f191cb0f8daa8027002c001800d00125164002800f000e122c32380f10b024bd42be808f0cba083448786e1167e1c843d980118dc6122c323899100262f3401c866d095a42aa006c00328b2001400780070916191c07980f10fa2003498b92f50dc6) (ReplayFast.packedGroup 1 0xd60004005800328b2001407980f10916003c003800d00122d4c00985870f66262c66680170e42))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h97 h105 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3261 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1011,Z3977,Z1011,Z1011⟩,(R u97 Z1721 97),Z2437⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,⟨Z1198,Z4047,Z1198,Z1198⟩,(R u97 Z1884 97),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3653,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1415,Z4126,Z1415,Z1415⟩,Z2049,Z2771⟩,⟨⟨Z852,Z3830,Z852,Z852⟩,(R u27 Z1539 27),Z2306,Z2887⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z3314 u126 126),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u6 Z1076 6),(R Z3997 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1769 u33 33),Z2471⟩,⟨⟨Z507,Z3506,Z507,Z507⟩,⟨(R (R Z1291 u25 25) u58 58),Z4078,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1940 70),Z2685⟩,⟨⟨(R u7 Z691 7),Z3715,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1455,Z4142,Z1455,Z1455⟩,Z2161,Z2806⟩,⟨⟨Z898,Z3875,Z898,Z898⟩,Z1575,(R Z2351 u45 45),Z2906⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3337,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),Z4013,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z557,Z3566,Z557,Z557⟩,⟨(R u27 Z1330 27),Z4094,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u7 Z1977 7),(R u61 Z2702 61)⟩,⟨⟨(R u71 Z732 71),Z3759,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1483,Z4158,Z1483,Z1483⟩,(R Z2218 u105 105),Z2830⟩,⟨⟨Z951,Z3905,Z951,Z951⟩,Z1615,Z2387,Z3097⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3386,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,(R Z4030 u126 126),Z1158,Z1158⟩,Z1839,(R Z2589 u122 122)⟩,⟨⟨Z577,Z3613,Z577,Z577⟩,⟨(R u27 Z1383 27),Z4110,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2016,(R Z2752 u125 125)⟩,⟨⟨Z778,Z3791,Z778,Z778⟩,Z1509,Z2261,Z2849⟩,⟨⟨Z987,Z3940,Z987,Z987⟩,(R u97 (R u65 Z1670 65) 97),Z2415,(R u61 Z3167 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3296,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1034,Z3983,Z1034,Z1034⟩,(R u97 Z1727 97),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3477,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨Z1207,Z4052,Z1207,Z1207⟩,Z1892,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3660,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1419,(R Z4130 u126 126),Z1419,Z1419⟩,Z2060,Z2780⟩,⟨⟨Z860,Z3858,Z860,Z860⟩,Z1544,(R (R Z2325 u105 105) u125 125),Z2892⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3319,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1091 70),Z4001,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u97 Z1775 97),Z2475⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z3512,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,⟨(R Z1295 u58 58),Z4082,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2689⟩,⟨⟨(R u7 Z703 7),Z3721,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1465,Z4146,Z1465,Z1465⟩,(R (R Z2167 u105 105) u122 122),Z2811⟩,⟨⟨(R u27 Z903 27),Z3879,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1583 u91 91),Z2357,Z2910⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4018,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1823 u44 44) u52 52),Z2541⟩,⟨⟨Z563,Z3572,Z563,Z563⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4098,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u71 Z1991 71),Z2729⟩,⟨⟨Z746,Z3763,Z746,Z746⟩,⟨Z1488,Z4162,Z1488,Z1488⟩,(R (R Z2222 u105 105) u123 123),Z2835⟩,⟨⟨Z963,Z3915,Z963,Z963⟩,Z1620,Z2392,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z425,Z3410,Z425,Z425⟩,⟨Z1172,Z4035,Z1172,Z1172⟩,Z1845,Z2594⟩,⟨⟨Z586,Z3617,Z586,Z586⟩,⟨Z1387,(R Z4114 u45 45),Z1387,Z1387⟩,Z2023,Z2756⟩,⟨⟨Z787,Z3810,Z787,Z787⟩,Z1518,Z2265,Z2857⟩,⟨⟨Z993,Z3953,Z993,Z993⟩,(R u97 (R u65 Z1682 65) 97),Z2420,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3300,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3989,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1736,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z478,Z3488,Z478,Z478⟩,⟨Z1214,Z4056,Z1214,Z1214⟩,(R u6 Z1918 6),Z2677⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1423 u91 91),(R Z4134 u45 45),(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2135,Z2786⟩,⟨⟨Z882,Z3862,Z882,Z882⟩,(R u27 Z1552 27),Z2329,Z2896⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1099 70),Z4005,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u97 Z1783 97),Z2482⟩,⟨⟨Z538,Z3524,Z538,Z538⟩,⟨Z1303,Z4086,Z1303,Z1303⟩,Z1952,Z2693⟩,⟨⟨(R u71 Z717 71),Z3746,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1475,Z4150,Z1475,Z1475⟩,Z2188,Z2815⟩,⟨⟨(R u27 Z913 27),Z3883,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1589,Z2366,Z3052⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4022,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1830,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z567,Z3578,Z567,Z567⟩,⟨Z1375,Z4102,Z1375,Z1375⟩,(R u71 Z1999 71),Z2738⟩,⟨⟨Z755,Z3778,Z755,Z755⟩,⟨Z1496,Z4166,Z1496,Z1496⟩,Z2253,Z2839⟩,⟨⟨(R Z976 u52 52),Z3923,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1629,(R Z2406 u45 45),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨Z433,Z3417,Z433,Z433⟩,⟨Z1184,(R Z4039 u45 45),Z1184,Z1184⟩,Z1849,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z616,Z3632,Z616,Z616⟩,⟨Z1391,Z4118,Z1391,Z1391⟩,Z2034,Z2760⟩,⟨⟨(R u1 Z795 1),Z3820,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1531 u126 126),Z2269,Z2863⟩,⟨⟨Z997,(R Z3961 u45 45),Z997,Z997⟩,Z1704,Z2425,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z162,Z3310,Z162,Z162⟩,⟨(R u6 Z1069 6),Z3993,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,Z2467⟩,⟨⟨(R u27 Z486 27),Z3496,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1269,Z4060,Z1269,Z1269⟩,(R u6 Z1924 6),Z2681⟩,⟨⟨(R u70 Z677 70),Z3708,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1428,(R (R Z4138 u45 45) u126 126),Z1428,Z1428⟩,(R (R Z2143 u44 44) u58 58),(R Z2801 u126 126)⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3868,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1563,Z2343,Z2901⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3328,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨Z1105,Z4009,Z1105,Z1105⟩,(R Z1797 u67 67),Z2486⟩,⟨⟨(R Z553 u44 44),Z3550,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1318 u122 122),Z4090,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),Z2697⟩,⟨⟨(R u71 Z726 71),Z3754,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1479 u125 125),Z4154,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2195 u44 44) u59 59),Z2823⟩,⟨⟨(R (R (R Z945 u67 67) u81 81) u91 91),Z3895,(R (R (R Z945 u67 67) u81 81) u91 91),(R (R (R Z945 u67 67) u81 81) u91 91)⟩,(R Z1610 u64 64),(R Z2379 u126 126),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z4026,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1834,Z2579⟩,⟨⟨Z572,Z3602,Z572,Z572⟩,⟨(R u27 Z1379 27),Z4106,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z2004 71),(R Z2747 u125 125)⟩,⟨⟨Z771,Z3784,Z771,Z771⟩,Z1502,Z2257,Z2844⟩,⟨⟨Z980,Z3931,Z980,Z980⟩,Z1636,Z2411,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨Z442,Z3436,Z442,Z442⟩,⟨Z1191,Z4043,Z1191,Z1191⟩,(R (R (R Z1874 u5 5) u33 33) u45 45),Z2626⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3642,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1395,Z4122,Z1395,Z1395⟩,Z2042,Z2766⟩,⟨⟨Z846,Z3826,Z846,Z846⟩,(R u27 Z1535 27),Z2273,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z1001,Z3969,Z1001,Z1001⟩,(R Z1715 u33 33),Z2431,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3262 u123 123),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z1025 u5 5),Z3979,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u97 Z1722 97),Z2439⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,⟨Z1200,Z4049,Z1200,Z1200⟩,Z1886,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3654,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1416,Z4127,Z1416,Z1416⟩,Z2051,Z2776⟩,⟨⟨Z854,Z3831,Z854,Z854⟩,(R u27 Z1540 27),Z2311,Z2888⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z3316 u126 126),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u6 Z1077 6),(R Z3998 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1772 u33 33),Z2472⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z3508,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4079,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1941 70),Z2686⟩,⟨⟨(R u7 Z694 7),Z3716,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1457,Z4143,Z1457,Z1457⟩,(R (R Z2164 u105 105) u122 122),Z2807⟩,⟨⟨Z899,Z3876,Z899,Z899⟩,Z1576,(R Z2353 u45 45),Z2907⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1122 7),Z4014,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1812,(R u121 Z2525 121)⟩,⟨⟨Z558,Z3568,Z558,Z558⟩,⟨(R u27 Z1339 27),Z4095,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1978 7),(R u61 Z2709 61)⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,⟨Z1485,Z4159,Z1485,Z1485⟩,(R (R Z2219 u105 105) u123 123),Z2832⟩,⟨⟨Z952,Z3907,Z952,Z952⟩,Z1616,Z2388,Z3098⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3388,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1163,Z4031,Z1163,Z1163⟩,Z1840,(R Z2591 u122 122)⟩,⟨⟨Z578,Z3614,Z578,Z578⟩,⟨(R u27 Z1384 27),(R Z4111 u126 126),(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2017,Z2753⟩,⟨⟨Z781,Z3792,Z781,Z781⟩,Z1510,Z2262,Z2850⟩,⟨⟨Z989,Z3943,Z989,Z989⟩,(R u97 (R u65 Z1673 65) 97),Z2416,(R u61 Z3168 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3297,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1039,Z3984,Z1039,Z1039⟩,Z1730,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3479,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1210,Z4053,Z1210,Z1210⟩,(R u97 Z1895 97),Z2674⟩,⟨⟨(R u70 Z664 70),Z3663,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1420,Z4131,Z1420,Z1420⟩,Z2061,Z2782⟩,⟨⟨Z863,Z3859,Z863,Z863⟩,(R u27 Z1545 27),(R Z2326 u125 125),Z2893⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3320,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1093 70),Z4002,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,Z2476⟩,⟨⟨Z527,Z3514,Z527,Z527⟩,⟨Z1297,Z4083,Z1297,Z1297⟩,(R u70 Z1949 70),Z2690⟩,⟨⟨(R u7 Z704 7),Z3722,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1466,Z4147,Z1466,Z1466⟩,(R (R Z2168 u105 105) u122 122),Z2812⟩,⟨⟨Z905,Z3880,Z905,Z905⟩,(R Z1585 u91 91),Z2359,Z2911⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3353,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨Z1132,Z4019,Z1132,Z1132⟩,(R (R Z1824 u44 44) u52 52),Z2560⟩,⟨⟨Z564,Z3574,Z564,Z564⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4099,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u71 Z1993 71),Z2730⟩,⟨⟨Z749,Z3764,Z749,Z749⟩,⟨Z1492,(R Z4163 u126 126),Z1492,Z1492⟩,Z2250,Z2836⟩,⟨⟨Z972,Z3917,Z972,Z972⟩,Z1622,Z2399,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z427,Z3412,Z427,Z427⟩,⟨Z1176,Z4036,Z1176,Z1176⟩,Z1846,Z2613⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3618,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1388,Z4115,Z1388,Z1388⟩,Z2025,Z2757⟩,⟨⟨Z789,Z3816,Z789,Z789⟩,Z1519,Z2266,Z2858⟩,⟨⟨Z994,Z3955,Z994,Z994⟩,(R u97 (R u65 Z1685 65) 97),Z2421,(R u61 Z3225 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3307,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1055 u69 69) u81 81),Z3990,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R Z1745 u66 66),Z2462⟩,⟨⟨(R u27 Z480 27),Z3489,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1215,Z4057,Z1215,Z1215⟩,(R u6 Z1920 6),Z2678⟩,⟨⟨(R u70 Z673 70),Z3690,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1424 u91 91),(R Z4135 u45 45),(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2791⟩,⟨⟨Z884,Z3863,Z884,Z884⟩,(R u27 Z1553 27),Z2340,Z2897⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3324,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1100 70),Z4006,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u97 Z1784 97),Z2483⟩,⟨⟨(R Z550 u44 44),Z3539,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1307,Z4087,Z1307,Z1307⟩,Z1958,Z2694⟩,⟨⟨(R u71 Z720 71),Z3749,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1476 u125 125),(R Z4151 u126 126),(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2817⟩,⟨⟨(R u27 Z916 27),Z3884,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1595,Z2368,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),(R Z4023 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z568,Z3579,Z568,Z568⟩,⟨(R u27 Z1376 27),Z4103,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z2000 71),Z2739⟩,⟨⟨Z758,Z3780,Z758,Z758⟩,⟨Z1497,(R Z4167 u126 126),Z1497,Z1497⟩,Z2254,Z2840⟩,⟨⟨(R Z977 u52 52),Z3925,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1633,(R Z2408 u45 45),(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨Z434,Z3432,Z434,Z434⟩,⟨Z1186,Z4040,Z1186,Z1186⟩,Z1850,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z622,Z3633,Z622,Z622⟩,⟨Z1392,Z4119,Z1392,Z1392⟩,Z2035,Z2761⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1532 u126 126),Z2270,Z2869⟩,⟨⟨Z998,Z3963,Z998,Z998⟩,Z1705,Z2427,Z3245⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z3311 u126 126),Z163,Z163⟩,⟨(R u6 Z1071 6),Z3994,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1754,Z2468⟩,⟨⟨Z487,Z3498,Z487,Z487⟩,⟨Z1280,(R Z4061 u126 126),Z1280,Z1280⟩,(R u6 Z1925 6),Z2682⟩,⟨⟨(R u70 Z679 70),Z3710,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u61 Z1432 61),(R Z4139 u45 45),(R u61 Z1432 61),(R u61 Z1432 61)⟩,Z2154,(R Z2803 u126 126)⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3871,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1564,Z2345,Z2902⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3331,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,Z1799,Z2487⟩,⟨⟨Z554,Z3551,Z554,Z554⟩,⟨(R Z1319 u122 122),Z4091,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1971 7),Z2698⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1480 u125 125),Z4155,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2201,Z2824⟩,⟨⟨(R (R (R Z948 u67 67) u81 81) u91 91),Z3899,(R (R (R Z948 u67 67) u81 81) u91 91),(R (R (R Z948 u67 67) u81 81) u91 91)⟩,(R Z1611 u64 64),(R Z2380 u126 126),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),Z4027,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1835,Z2580⟩,⟨⟨Z574,Z3608,Z574,Z574⟩,⟨(R u27 Z1380 27),Z4107,(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2005,(R Z2748 u125 125)⟩,⟨⟨Z772,Z3786,Z772,Z772⟩,Z1505,Z2258,Z2845⟩,⟨⟨Z981,Z3933,Z981,Z981⟩,Z1637,Z2412,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨Z443,Z3437,Z443,Z443⟩,⟨Z1193,Z4044,Z1193,Z1193⟩,(R u97 Z1879 97),Z2627⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,⟨Z1412,(R Z4123 u45 45),Z1412,Z1412⟩,Z2043,Z2767⟩,⟨⟨Z847,Z3827,Z847,Z847⟩,Z1536,Z2274,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z1002,Z3971,Z1002,Z1002⟩,(R Z1716 u33 33),Z2432,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1028 u5 5),Z3980,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u97 Z1724 97),Z2444⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3471,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1202,Z4050,Z1202,Z1202⟩,(R u97 Z1889 97),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3656,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1417,Z4128,Z1417,Z1417⟩,Z2054,Z2777⟩,⟨⟨Z856,Z3832,Z856,Z856⟩,(R u27 Z1541 27),Z2317,Z2890⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3317,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u70 Z1086 70),Z3999,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u97 Z1773 97),Z2473⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z3509,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4080,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1944 70),Z2687⟩,⟨⟨(R u7 Z695 7),Z3718,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1459,Z4144,Z1459,Z1459⟩,(R Z2165 u105 105),Z2808⟩,⟨⟨(R u27 Z900 27),Z3877,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1581 u91 91),(R Z2354 u45 45),Z2908⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3341,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4015,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1820 u44 44) u52 52),(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨Z560,Z3569,Z560,Z560⟩,⟨(R u27 (R Z1343 u25 25) 27),Z4096,(R u27 (R Z1343 u25 25) 27),(R u27 (R Z1343 u25 25) 27)⟩,Z1979,(R u61 Z2715 61)⟩,⟨⟨Z739,Z3761,Z739,Z739⟩,⟨Z1486,(R Z4160 u126 126),Z1486,Z1486⟩,(R (R Z2220 u105 105) u123 123),Z2833⟩,⟨⟨Z954,Z3911,Z954,Z954⟩,Z1618,Z2389,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z421,Z3390,Z421,Z421⟩,⟨Z1168,Z4032,Z1168,Z1168⟩,Z1841,(R Z2592 u122 122)⟩,⟨⟨Z579,Z3615,Z579,Z579⟩,⟨(R u27 Z1385 27),Z4112,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2019,Z2754⟩,⟨⟨Z784,Z3803,Z784,Z784⟩,Z1512,Z2263,Z2855⟩,⟨⟨Z990,Z3947,Z990,Z990⟩,(R u97 (R u65 Z1676 65) 97),Z2418,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3298,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1045,Z3987,Z1045,Z1045⟩,Z1731,(R Z2459 u64 64)⟩,⟨⟨Z474,Z3483,Z474,Z474⟩,⟨Z1212,(R Z4054 u45 45),Z1212,Z1212⟩,Z1905,Z2675⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1421,(R Z4132 u45 45),Z1421,Z1421⟩,Z2062,Z2783⟩,⟨⟨Z866,Z3860,Z866,Z866⟩,(R u27 Z1546 27),(R (R Z2327 u105 105) u125 125),Z2894⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3321,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1095 70),Z4003,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,Z2477⟩,⟨⟨Z528,Z3515,Z528,Z528⟩,⟨Z1298,Z4084,Z1298,Z1298⟩,(R u70 Z1950 70),Z2691⟩,⟨⟨(R u7 Z706 7),Z3724,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1468,Z4148,Z1468,Z1468⟩,(R Z2169 u122 122),Z2813⟩,⟨⟨(R u27 Z907 27),Z3881,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1586 u91 91),Z2360,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z315,Z3359,Z315,Z315⟩,⟨(R u71 Z1139 71),Z4020,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z565,Z3575,Z565,Z565⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4100 u126 126),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z1994 71),Z2733⟩,⟨⟨Z751,Z3775,Z751,Z751⟩,⟨Z1493,Z4164,Z1493,Z1493⟩,Z2251,Z2837⟩,⟨⟨(R Z973 u52 52),Z3919,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1627,Z2401,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z428,Z3413,Z428,Z428⟩,⟨Z1178,Z4037,Z1178,Z1178⟩,Z1847,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,⟨Z1389,Z4116,Z1389,Z1389⟩,Z2028,Z2758⟩,⟨⟨Z790,Z3817,Z790,Z790⟩,(R Z1529 u126 126),Z2267,Z2859⟩,⟨⟨Z995,Z3957,Z995,Z995⟩,(R (R u97 Z1687 97) u105 105),Z2422,(R u61 Z3227 61)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3308,Z141,Z141⟩,⟨Z1057,Z3991,Z1057,Z1057⟩,Z1746,Z2464⟩,⟨⟨Z481,Z3491,Z481,Z481⟩,⟨(R u121 Z1249 121),Z4058,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1921 6),Z2679⟩,⟨⟨(R u70 Z674 70),Z3696,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1425 u91 91),(R Z4136 u45 45),(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2792⟩,⟨⟨Z886,Z3864,Z886,Z886⟩,Z1558,Z2341,Z2898⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3325,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1102 70),Z4007,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u97 Z1786 97),Z2484⟩,⟨⟨(R Z551 u44 44),Z3545,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1312,(R Z4088 u126 126),Z1312,Z1312⟩,(R u7 Z1965 7),Z2695⟩,⟨⟨(R u71 Z721 71),Z3750,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1477 u125 125),Z4152,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2818⟩,⟨⟨Z921,Z3885,Z921,Z921⟩,Z1598,(R Z2376 u126 126),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),Z4024,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1832,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z569,Z3591,Z569,Z569⟩,⟨(R u27 Z1377 27),(R Z4104 u45 45),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z2002 71),Z2742⟩,⟨⟨Z760,Z3782,Z760,Z760⟩,Z1499,Z2255,Z2841⟩,⟨⟨Z978,Z3927,Z978,Z978⟩,Z1634,Z2409,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨Z437,Z3433,Z437,Z437⟩,⟨Z1187,Z4041,Z1187,Z1187⟩,Z1851,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3635,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1393,Z4120,Z1393,Z1393⟩,Z2038,Z2764⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3824,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1533 u126 126),Z2271,Z2875⟩,⟨⟨Z999,Z3965,Z999,Z999⟩,Z1707,Z2429,Z3246⟩⟩⟩,⟨⟨⟨⟨Z164,(R Z3312 u126 126),Z164,Z164⟩,⟨(R u6 Z1073 6),Z3995,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2469⟩,⟨⟨(R u27 Z490 27),Z3500,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1283,Z4062,Z1283,Z1283⟩,(R u70 Z1935 70),Z2683⟩,⟨⟨Z682,Z3712,Z682,Z682⟩,⟨(R u61 Z1443 61),Z4140,(R u61 Z1443 61),(R u61 Z1443 61)⟩,Z2156,(R Z2804 u126 126)⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z3873,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1569,Z2346,Z2903⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3333,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),(R Z4011 u126 126),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,(R u121 Z2516 121)⟩,⟨⟨Z555,Z3563,Z555,Z555⟩,⟨(R Z1320 u122 122),Z4092,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1973 7),Z2699⟩,⟨⟨(R u71 Z729 71),Z3757,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1481,(R Z4156 u126 126),Z1481,Z1481⟩,Z2214,Z2828⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3900,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1612 u64 64),(R Z2381 u126 126),Z3095⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z4028,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1836,Z2583⟩,⟨⟨Z575,Z3610,Z575,Z575⟩,⟨(R u27 Z1381 27),Z4108,(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2011,(R Z2750 u125 125)⟩,⟨⟨Z775,Z3787,Z775,Z775⟩,Z1506,Z2259,Z2846⟩,⟨⟨Z983,(R Z3935 u126 126),Z983,Z983⟩,Z1638,Z2413,(R u61 (R Z3129 u45 45) 61)⟩⟩,⟨⟨⟨Z459,Z3439,Z459,Z459⟩,⟨Z1194,Z4045,Z1194,Z1194⟩,Z1880,Z2630⟩,⟨⟨(R u6 Z644 6),Z3651,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1413,Z4124,Z1413,Z1413⟩,Z2045,Z2768⟩,⟨⟨Z849,Z3828,Z849,Z849⟩,Z1537,Z2275,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z1003,Z3973,Z1003,Z1003⟩,(R Z1718 u33 33),Z2433,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3295,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1032,Z3982,Z1032,Z1032⟩,(R u97 Z1725 97),Z2450⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3472,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1204,Z4051,Z1204,Z1204⟩,(R u97 Z1890 97),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z653 6),Z3658,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1418,Z4129,Z1418,Z1418⟩,Z2059,Z2778⟩,⟨⟨Z858,Z3854,Z858,Z858⟩,Z1543,(R (R Z2323 u105 105) u125 125),Z2891⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3318,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1089 70),Z4000,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u97 Z1774 97),Z2474⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3510,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4081 u45 45),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1946 70),Z2688⟩,⟨⟨(R u7 Z697 7),Z3719,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1460,(R Z4145 u126 126),Z1460,Z1460⟩,(R (R Z2166 u105 105) u122 122),Z2809⟩,⟨⟨Z902,Z3878,Z902,Z902⟩,(R Z1582 u91 91),Z2356,Z2909⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3351,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4016,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1821 u44 44),(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨Z562,Z3570,Z562,Z562⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4097,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u71 Z1988 71),(R Z2723 u49 49)⟩,⟨⟨Z745,Z3762,Z745,Z745⟩,⟨Z1487,Z4161,Z1487,Z1487⟩,(R Z2221 u123 123),Z2834⟩,⟨⟨Z957,Z3913,Z957,Z957⟩,Z1619,Z2390,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z424,Z3401,Z424,Z424⟩,⟨Z1170,Z4034,Z1170,Z1170⟩,Z1842,(R Z2593 u122 122)⟩,⟨⟨Z580,Z3616,Z580,Z580⟩,⟨Z1386,Z4113,Z1386,Z1386⟩,Z2022,Z2755⟩,⟨⟨Z786,Z3805,Z786,Z786⟩,Z1513,Z2264,Z2856⟩,⟨⟨Z992,Z3951,Z992,Z992⟩,(R u97 (R u65 Z1679 65) 97),Z2419,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3299,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3988,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1733,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u27 Z477 27),Z3486,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1213,Z4055,Z1213,Z1213⟩,(R u6 Z1912 6),Z2676⟩,⟨⟨(R u70 Z668 70),Z3683,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1422 u91 91),(R Z4133 u45 45),(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2117,Z2785⟩,⟨⟨Z868,Z3861,Z868,Z868⟩,(R u27 Z1547 27),(R (R Z2328 u105 105) u125 125),Z2895⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3322,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1097 70),Z4004,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,Z2479⟩,⟨⟨Z532,Z3519,Z532,Z532⟩,⟨Z1301,Z4085,Z1301,Z1301⟩,(R u70 Z1951 70),Z2692⟩,⟨⟨(R u71 Z714 71),Z3743,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1471,Z4149,Z1471,Z1471⟩,Z2170,Z2814⟩,⟨⟨Z911,Z3882,Z911,Z911⟩,Z1587,Z2362,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4021,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z566,Z3577,Z566,Z566⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z4101,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,(R u71 Z1997 71),Z2736⟩,⟨⟨Z752,Z3776,Z752,Z752⟩,⟨Z1494,(R Z4165 u126 126),Z1494,Z1494⟩,Z2252,Z2838⟩,⟨⟨(R Z975 u52 52),(R Z3921 u45 45),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1628,(R Z2404 u45 45),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z431,Z3415,Z431,Z431⟩,⟨Z1181,Z4038,Z1181,Z1181⟩,Z1848,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,⟨Z1390,Z4117,Z1390,Z1390⟩,Z2033,Z2759⟩,⟨⟨Z791,Z3818,Z791,Z791⟩,(R Z1530 u126 126),Z2268,Z2862⟩,⟨⟨Z996,Z3959,Z996,Z996⟩,Z1693,Z2424,Z3231⟩⟩⟩,⟨⟨⟨⟨Z161,Z3309,Z161,Z161⟩,⟨(R u6 Z1060 6),Z3992,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1751,Z2466⟩,⟨⟨(R u27 Z484 27),Z3495,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R (R (R Z1263 u73 73) u81 81) u91 91),Z4059,(R (R (R Z1263 u73 73) u81 81) u91 91),(R (R (R Z1263 u73 73) u81 81) u91 91)⟩,(R u6 Z1923 6),Z2680⟩,⟨⟨(R u70 Z676 70),Z3707,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1426 u91 91),(R Z4137 u45 45),(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2800 u126 126)⟩,⟨⟨Z889,Z3866,Z889,Z889⟩,Z1562,Z2342,Z2899⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1103 70),Z4008,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,Z2485⟩,⟨⟨(R Z552 u44 44),Z3546,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1317 u122 122),Z4089,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),Z2696⟩,⟨⟨(R u71 Z723 71),Z3752,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1478 u125 125),Z4153,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2819⟩,⟨⟨Z931,Z3886,Z931,Z931⟩,(R Z1609 u64 64),(R Z2378 u126 126),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4025,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,Z2570⟩,⟨⟨Z570,Z3598,Z570,Z570⟩,⟨(R u27 Z1378 27),Z4105,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z2003 71),Z2745⟩,⟨⟨Z761,Z3783,Z761,Z761⟩,Z1500,Z2256,Z2843⟩,⟨⟨Z979,Z3929,Z979,Z979⟩,Z1635,Z2410,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨Z440,Z3434,Z440,Z440⟩,⟨Z1190,Z4042,Z1190,Z1190⟩,Z1852,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3641,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1394,(R Z4121 u126 126),Z1394,Z1394⟩,Z2040,Z2765⟩,⟨⟨Z845,Z3825,Z845,Z845⟩,Z1534,Z2272,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z1000,Z3967,Z1000,Z1000⟩,Z1710,Z2430,Z3247⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z3313 u126 126),Z187,Z187⟩,⟨(R u6 Z1074 6),Z3996,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1768 u33 33),Z2470⟩,⟨⟨(R u27 Z493 27),Z3501,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1286,Z4077,Z1286,Z1286⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨Z686,Z3713,Z686,Z686⟩,⟨(R Z1449 u25 25),Z4141,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2158,(R Z2805 u126 126)⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3874,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1570,Z2348,Z2904⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3335,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),(R Z4012 u126 126),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,(R u121 Z2519 121)⟩,⟨⟨Z556,Z3564,Z556,Z556⟩,⟨(R Z1321 u122 122),(R Z4093 u45 45),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2700⟩,⟨⟨(R u71 Z730 71),Z3758,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1482,Z4157,Z1482,Z1482⟩,(R (R Z2217 u105 105) u123 123),Z2829⟩,⟨⟨(R (R (R Z950 u67 67) u81 81) u91 91),Z3903,(R (R (R Z950 u67 67) u81 81) u91 91),(R (R (R Z950 u67 67) u81 81) u91 91)⟩,(R Z1613 u64 64),Z2382,Z3096⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1156 71),Z4029,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1837,(R Z2588 u122 122)⟩,⟨⟨Z576,Z3611,Z576,Z576⟩,⟨(R u27 Z1382 27),Z4109,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2013,(R Z2751 u125 125)⟩,⟨⟨Z777,Z3789,Z777,Z777⟩,Z1508,Z2260,Z2847⟩,⟨⟨Z986,Z3937,Z986,Z986⟩,Z1639,Z2414,(R u61 Z3166 61)⟩⟩,⟨⟨⟨Z460,Z3446,Z460,Z460⟩,⟨Z1196,(R Z4046 u126 126),Z1196,Z1196⟩,(R u97 Z1883 97),Z2639⟩,⟨⟨(R u6 Z647 6),Z3652,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1414,Z4125,Z1414,Z1414⟩,Z2048,Z2770⟩,⟨⟨Z850,Z3829,Z850,Z850⟩,Z1538,Z2304,Z2886⟩,⟨⟨Z1004,(R Z3975 u126 126),Z1004,Z1004⟩,(R u97 Z1720 97),Z2435,(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
