import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 59930565189709) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 3162479) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117051) (lf 1108007568553853078)) (node (node (lf 117108257235091) (lf 15906709713) (lf 117108257235091) (lf 117108257235091)) (node (lf 3984766962290204688420) (lf 2080894) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 55531042086981) (lf 105181121531399715324264476)) (node (node (lf 120407060603027) (lf 141304358953151) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 126459138850916) (lf 33538661834773) (lf 33538661834773)) (lf 128106595131529) (lf 1859683)) (node (node (lf 123708011454623) (lf 3195163) (lf 123708011454623) (lf 123708011454623)) (lf 103916399648923) (lf 14966972615) (lf 135805726941351))) (node (node (node (lf 13423149193) (lf 139104127639725) (lf 13423149193) (lf 13423149193)) (node (lf 128104447402149) (lf 123155503644696) (lf 128104447402149) (lf 128104447402149)) (lf 292768064398032928) (lf 136903762026649)) (node (node (lf 1252017190694215698) (lf 811059) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 3154468903) (lf 119859653066816) (lf 3154468903) (lf 3154468903)) (lf 1026937276696404162) (lf 69825364418639)) (node (node (lf 6241394717) (lf 17249067257) (lf 6241394717) (lf 6241394717)) (lf 103916265447573) (lf 129206509478091) (lf 15504007363)) (node (node (lf 3422871587) (lf 3244331) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 15101206729) (lf 66527500738633))) (node (node (node (lf 13825851550) (lf 69826438291503) (lf 13825851550) (lf 13825851550)) (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 52232909905947)) (node (node (lf 252215324504653832) (lf 136905775456473) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 8781505959783715651750) (lf 138551887888456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 4228112411) (lf 3162371) (lf 4228112411) (lf 4228112411)) (lf 66524816023593) (lf 7315497035) (lf 486444291670442020)) (node (node (lf 29140078338083) (lf 3350935) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187757) (lf 51132995510293) (lf 15638241449))) (node (node (node (lf 12013756563) (lf 140203773485263) (lf 12013756563) (lf 12013756563)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 3615931174303144902723) (lf 53332555816989)) (node (node (lf 6789122479188201341064) (lf 68726725247036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864788446912544936) (lf 136353804124246) (lf 864788446912544936) (lf 864788446912544936)) (lf 468418346611163204) (lf 436900847076114464)) (node (node (lf 1318945) (lf 3326221) (lf 1318945) (lf 1318945)) (lf 1116998273120764056) (lf 5436465223) (lf 1892455)) (node (node (lf 125905692598437) (lf 3342673) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 47834259308566) (lf 495455339820105770)))) (node (node (node (node (lf 1335443) (lf 68726792429645) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 3252619) (lf 126455515504802) (lf 126455515504802)) (lf 140200551866527) (lf 119311441764505)) (node (node (lf 99516339658901) (lf 15906513073) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 117660227125306) (lf 15906218155) (lf 15906218155)) (lf 112713432342723) (lf 69825498701915)) (node (node (lf 120409073901723) (lf 140204310388927) (lf 120409073901723) (lf 120409073901723)) (node (lf 270246767524986916) (lf 139653278580836) (lf 270246767524986916) (lf 270246767524986916)) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 123708011454617) (lf 3211553) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 1712209) (lf 9076870068535266394278))) (node (node (node (lf 147339658756124) (lf 16980484301) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521160357) (lf 136349643374616) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744829) (lf 136903761928345)) (node (node (lf 118208171548823) (lf 2023603) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 128655746220096) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 123710025195735)) (node (node (lf 10805813403) (lf 17249067201) (lf 10805813403) (lf 10805813403)) (lf 846777897163571348) (lf 120410416439491) (lf 8634112179769926238370)) (node (node (lf 11476967587) (lf 3211569) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 5704933443) (lf 15638257893))) (node (node (node (lf 3422724115) (lf 16040943847) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 423388948615217178)) (node (node (lf 119307280507029) (lf 141303956054201) (lf 119307280507029) (lf 119307280507029)) (node (lf 1369121227842879528) (lf 123159530176596) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 118211393151171) (lf 9371954918371161194702)) (node (node (lf 6375858207) (lf 3227907) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 6241755205) (lf 130307497681093)) (node (node (lf 55528894308389) (lf 3342661) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 50583239688212) (lf 16712016073))) (node (node (node (lf 46730922074131) (lf 9372022478413690945710) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 1523770) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 68725718605901)) (node (node (lf 7969822190145161576584) (lf 17181941948) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 125358956118106) (lf 3557187603) (lf 3557187603)) (lf 114912455614661) (lf 141302345490649)) (node (node (lf 53330676293663) (lf 3260687) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399019) (lf 6375989323) (lf 495453140528414758)) (node (node (lf 1026915284316102818) (lf 3195229) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808193998979228) (lf 135804653084887) (lf 131407546245323)))) (node (node (node (node (lf 1122313) (lf 15906726117) (lf 1122313) (lf 1122313)) (node (lf 2066251531580122365960) (lf 98966247473176) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1144019871287591070) (lf 136903762043081)) (node (node (lf 810733705035423890) (lf 17248690353) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12684992677) (lf 126456320278586) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 981886983952629915) (lf 1153061708850118846) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 270246767524872212) (lf 139653412798566) (lf 270246767524872212) (lf 270246767524872212)) (lf 1663051) (lf 7181459523)) (node (node (lf 1008911880453079192) (lf 3195173) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 855787295844221082) (lf 1513262256791076940) (lf 9076870067985174806694))) (node (node (node (lf 13691617436) (lf 9298226494919463764140) (lf 13691617436) (lf 13691617436)) (node (lf 128105521160329) (lf 1376296) (lf 128105521160329) (lf 128105521160329)) (lf 106115691323553) (lf 9150562459341049888920)) (node (node (lf 117658348617879) (lf 16712130791) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819243183) (lf 116561655005256) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 123710025162959)) (node (node (lf 12684894365) (lf 141304224751809) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 981897982156300482) (lf 59930162520133)) (node (node (lf 12013854883) (lf 3195187) (lf 12013854883) (lf 12013854883)) (lf 68723839311917) (lf 5839151123) (lf 16712016103))) (node (node (node (lf 5570224147) (lf 17114718439) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 105565196386356) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 14899962058)) (node (node (lf 119309428007063) (lf 1153058410315055288) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879702701) (lf 136353669906516) (lf 11879702701) (lf 11879702701)) (lf 963883583378350274) (lf 9371954918370892693662)) (node (node (lf 14966595743) (lf 3178761) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 13758980293) (lf 130307766132901)) (node (node (lf 10773348927599370608674) (lf 3342663) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 106115557138605) (lf 14497259668) (lf 9150634525732254580904))) (node (node (node (lf 46731190542357) (lf 16040960177) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009387) (lf 1753174) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 53332555767837)) (node (node (lf 50031738740763) (lf 2089087) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550840499) (lf 138553095848026) (lf 12550840499) (lf 12550840499)) (lf 119311039013063) (lf 141302345490593)) (node (node (lf 53330676293657) (lf 3195157) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205636650) (lf 7449862223) (lf 128108608643239)) (node (node (lf 1368103) (lf 3318163) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 135804653068487) (lf 129207851638955)))) (node (node (node (node (lf 145140367032329) (lf 139104127639781) (lf 145140367032329) (lf 145140367032329)) (node (lf 3837174995301750308872) (lf 109961363914776) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738356162593) (lf 136904298930389)) (node (node (lf 954862087519273109) (lf 1153052362329948336) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (lf 125908377215173) (lf 69825364451415)) (node (node (lf 4093878299) (lf 141304359002361) (lf 4093878299) (lf 4093878299)) (node (lf 103915996995749) (lf 138555109113976) (lf 103915996995749) (lf 103915996995749)) (lf 12175256455500821782594) (lf 15772459235)) (node (node (lf 2885984291) (lf 3227943) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 15101206735) (lf 57731273498665))) (node (node (node (lf 148439304618014) (lf 61030076833839) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118005452542083208) (lf 116559507521576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 52233044189259)) (node (node (lf 13745439023113) (lf 16577781975) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452267) (lf 125357748158536) (lf 16040452267) (lf 16040452267)) (lf 12027736546106405347394) (lf 140202833862815)) (node (node (lf 2214846487) (lf 17249018049) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 1679437) (lf 59930162274341)) (node (node (lf 8338730055520019054755) (lf 3277117) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95507501207548606221221916) (lf 1744981) (lf 136904835915945))) (node (node (node (lf 10403094675) (lf 17114718383) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 122060489179290)) (node (node (lf 101715094446217) (lf 68726792364093) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751766697) (lf 123159664394326) (lf 106114751766697) (lf 106114751766697)) (lf 1035945575865442498) (lf 53332690051105)) (node (node (lf 12819095703) (lf 3195149) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 15906480325) (lf 1062977070778040484)) (node (node (lf 99517413499043) (lf 3293515) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 1761367) (lf 61030211084331))) (node (node (node (lf 10182981046451145187346) (lf 17248936145) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315267629) (lf 1884262) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 68725718556701)) (node (node (lf 87421711769747) (lf 8523595838) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824083) (lf 128657893703776) (lf 12550824083) (lf 12550824083)) (lf 128107132035269) (lf 1153045214564909216)) (node (node (lf 106113677910173) (lf 3227927) (lf 106113677910173) (lf 106113677910173)) (lf 279255615845777434) (lf 16040730831) (lf 135805324288167)) (node (node (lf 1324114368627269666) (lf 3195245) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11732417495893935505438) (lf 999917878962077846) (lf 1062978719843958954))))) (node (node (node (node (node (lf 548883) (lf 59930565189677) (lf 548883) (lf 548883)) (node (lf 95668787273890) (lf 3285391) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117039) (lf 123709622509781)) (node (node (lf 99516339626131) (lf 15906709681) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (lf 11953868503918762827842) (lf 1826911)) (node (node (lf 120409073885339) (lf 141304358887647) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140480991253) (lf 128658162139236) (lf 29140480991253) (lf 29140480991253)) (lf 128107668971721) (lf 6913040483)) (node (node (lf 106113677893785) (lf 3244315) (lf 106113677893785) (lf 106113677893785)) (lf 103916399583387) (lf 16040714439) (lf 131407143297191))) (node (node (node (lf 368669) (lf 16980484325) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 125354526933016) (lf 101716705222823) (lf 101716705222823)) (lf 292766964886405152) (lf 136904298930377)) (node (node (lf 1252047977422446610) (lf 679987) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4228243499) (lf 123158187999296) (lf 4228243499) (lf 4228243499)) (lf 1026937276964839618) (lf 69825364418591)) (node (node (lf 4093878293) (lf 141304358969569) (lf 4093878293) (lf 4093878293)) (lf 101716973625493) (lf 120410282221763) (lf 15504007331)) (node (node (lf 6644129827) (lf 3309867) (lf 6644129827) (lf 6644129827)) (lf 33539064504349) (lf 1008921229322191048) (lf 66527500738601))) (node (node (node (lf 1204243) (lf 13503516619794991923246) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 126455112319016) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 52232909840411)) (node (node (lf 252219172996694024) (lf 136905775456441) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 1450033) (lf 139651399532616) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 66524816023577) (lf 5436448837) (lf 486445941139210276)) (node (node (lf 55528894275619) (lf 3178821) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 50583239802948) (lf 136904835899593))) (node (node (node (lf 801725406134829203) (lf 140203773485231) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1053937981860438178) (lf 136351522422836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 51133398294605)) (node (node (lf 7969714099905612644488) (lf 68726725247036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (lf 468414498119122952) (lf 53332622835744)) (node (node (lf 35736342749213) (lf 3162383) (lf 35736342749213) (lf 35736342749213)) (lf 1116994424494424216) (lf 6376005711) (lf 61029942616135)) (node (node (lf 125906229469349) (lf 3162451) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 51682885550102) (lf 495455339819909162)))) (node (node (node (node (lf 1597587) (lf 68726792429613) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (lf 864796144299262110) (lf 123709622509769)) (node (node (lf 117108525703317) (lf 17248886993) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 119859250413626) (lf 11879686309) (lf 11879686309)) (lf 117111478853827) (lf 53332690034719)) (node (node (lf 120409073868947) (lf 140204310257855) (lf 120409073868947) (lf 120409073868947)) (node (lf 270246767524986900) (lf 128658296356966) (lf 270246767524986900) (lf 270246767524986900)) (lf 8560262138234951729288) (lf 7181492323)) (node (node (lf 864779649745649816) (lf 3277089) (lf 864779649745649816) (lf 864779649745649816)) (lf 102816351084699) (lf 53331750412361) (lf 8781695141208057757862))) (node (node (node (lf 1417373) (lf 16980484269) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 138548666662936) (lf 128104447385737) (lf 128104447385737)) (lf 106115691389105) (lf 9150593986187843240136)) (node (node (lf 118208171532435) (lf 1859763) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 123710025195727)) (node (node (lf 10537361557) (lf 141304358772929) (lf 10537361557) (lf 10537361557)) (lf 828761849185206420) (lf 129206509461699) (lf 1876069)) (node (node (lf 12013838499) (lf 3244337) (lf 12013838499) (lf 12013838499)) (lf 35738221977645) (lf 5704933395) (lf 136904835916005))) (node (node (node (lf 5570207763) (lf 17114718443) (lf 5570207763) (lf 5570207763)) (node (lf 10994736881380318609451) (lf 139649252048936) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933327044768) (lf 414381199000682522)) (node (node (lf 119307817394327) (lf 136904835801273) (lf 119307817394327) (lf 119307817394327)) (node (lf 1369129474381430828) (lf 125358553464916) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 127007486173379) (lf 8265145767599913156766)) (node (node (lf 10805829787) (lf 3260675) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 7315497029) (lf 130307497681061)) (node (node (lf 55528894341157) (lf 3162439) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 119311307415701) (lf 16712016041))) (node (node (node (lf 46731190509587) (lf 16040960233) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417261) (lf 1572928) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 68725718605853)) (node (node (lf 7969822190145161560200) (lf 140754468831420) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 126458467762266) (lf 3959840803) (lf 3959840803)) (lf 119310502125765) (lf 123710025179297)) (node (node (lf 35736342732825) (lf 3293455) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399003) (lf 7449731147) (lf 468430992672604198)) (node (node (lf 1026919682362613922) (lf 3277149) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1564735) (lf 122610110881943) (lf 130307900137643)))) (node (node (node (node (lf 40134926082057) (lf 16980484331) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325284) (lf 1245208) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1144019321196232862) (lf 119311441666201)) (node (node (lf 954848893111279762) (lf 1153052362330144976) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 1286173) (lf 1153061708849987774) (lf 1286173) (lf 1286173)) (node (lf 103916265447603) (lf 136355146301546) (lf 103916265447603) (lf 103916265447603)) (lf 58829979623499) (lf 7181459491)) (node (node (lf 1008911880453062808) (lf 3227941) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 855787295844155546) (lf 114912858317001) (lf 1908841))) (node (node (node (lf 385055) (lf 1957999) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 9150593986187843141784)) (node (node (lf 117658348609682) (lf 16712130775) (lf 117658348609682) (lf 117658348609682)) (node (lf 16040468655) (lf 117661166649416) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 140202833862871)) (node (node (lf 12684861589) (lf 17249050849) (lf 12684861589) (lf 12684861589)) (lf 35737953542185) (lf 1053955576194228418) (lf 59930162520101)) (node (node (lf 15235080355) (lf 3227961) (lf 15235080355) (lf 15235080355)) (lf 68723839311901) (lf 6107586627) (lf 15638257865))) (node (node (node (lf 3422773267) (lf 16040911055) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 14899962010)) (node (node (lf 88520954912905) (lf 1121531562716496056) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783081) (lf 138552693194836) (lf 106114751783081) (lf 106114751783081)) (lf 1035941177416278210) (lf 9371950412022486253726)) (node (node (lf 10671579287) (lf 3211529) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 15906480331) (lf 128108474179749)) (node (node (lf 95119098552483) (lf 3162443) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 118761551593620) (lf 1925227))) (node (node (node (lf 46732801155093) (lf 17248936169) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 1785946) (lf 7315234859) (lf 7315234859)) (lf 46734143692867) (lf 68725987057741)) (node (node (lf 50031738707987) (lf 69826438225983) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170915) (lf 139652607492186) (lf 12148170915) (lf 12148170915)) (lf 114912455614601) (lf 123709622460577)) (node (node (lf 10625612834976808796184) (lf 3227925) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 279256166205636634) (lf 14027448523) (lf 135805726957799)) (node (node (lf 56627600613411) (lf 3342687) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 122609976533143) (lf 1071986469458690250)))) (node (node (node (node (lf 110512261243017) (lf 130307900350669) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 116558433779736) (lf 97318121824421) (lf 97318121824421)) (lf 35738221944865) (lf 123709622493337)) (node (node (lf 1237015) (lf 1153052362061512880) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 109964048269376) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 52232909938719)) (node (node (lf 6241361947) (lf 17249067261) (lf 6241361947) (lf 6241361947)) (node (lf 103915996995733) (lf 139654620758136) (lf 103915996995733) (lf 103915996995733)) (lf 12175328513094859710530) (lf 15369789635)) (node (node (lf 3422855203) (lf 3309863) (lf 3422855203) (lf 3422855203)) (lf 35738222026805) (lf 123709085556937) (lf 66527500755017))) (node (node (node (lf 1433759) (lf 69826438324303) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 117659019165736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 52233044189211)) (node (node (lf 18143619768329) (lf 1144050661371723990) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (lf 12027736550504854511682) (lf 122610245099727)) (node (node (lf 4228128799) (lf 141303956119745) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 5436448843) (lf 486445941139456068)) (node (node (lf 1351717) (lf 3162431) (lf 1351717) (lf 1351717)) (lf 95509714830349899919622172) (lf 51132995625029) (lf 128108608430249))) (node (node (node (lf 12013707411) (lf 140203773485287) (lf 12013707411) (lf 12013707411)) (node (lf 129204361715875) (lf 123157382692916) (lf 129204361715875) (lf 129204361715875)) (lf 5570617411) (lf 53332555817045)) (node (node (lf 119307280490633) (lf 8389492828) (lf 119307280490633) (lf 119307280490633)) (node (lf 11879686313) (lf 125358687682646) (lf 11879686313) (lf 11879686313)) (lf 1646665) (lf 53332555735073)) (node (node (lf 14966579351) (lf 3244301) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 1062963875027697860) (lf 1044961022799544484)) (node (node (lf 125905692565667) (lf 3342667) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 52232641470535) (lf 59930565173323))) (node (node (node (lf 10182981059645553156114) (lf 17248936113) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4094009381) (lf 1917034) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 105180088500219139439820828)) (node (node (lf 102815008792731) (lf 69826371108926) (lf 102815008792731) (lf 102815008792731)) (node (lf 837768498751226002) (lf 136354475212896) (lf 837768498751226002) (lf 837768498751226002)) (lf 114912455598217) (lf 1153045214564843680)) (node (node (lf 123705863954589) (lf 3277079) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559979) (lf 13893198023) (lf 128108608413863)) (node (node (lf 96218610196643) (lf 3244397) (lf 96218610196643) (lf 96218610196643)) (lf 11732696719070832476190) (lf 1108007568621101206) (lf 1071985919098699946))))) (node (node (node (node (node (lf 548899) (lf 68726792478797) (lf 548899) (lf 548899)) (node (lf 126455112851618) (lf 3309935) (lf 126455112851618) (lf 126455112851618)) (lf 140200686117023) (lf 119311441764553)) (node (node (lf 117108525670547) (lf 17248919761) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 109963645616186) (lf 11611234469) (lf 11611234469)) (lf 11953940561512800755778) (lf 53332690034775)) (node (node (lf 102815008776339) (lf 141304358756543) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286629) (lf 136354743648356) (lf 33538930286629) (lf 33538930286629)) (lf 8560262142083443769540) (lf 7181475939)) (node (node (lf 123705863938201) (lf 3277083) (lf 123705863938201) (lf 123705863938201)) (lf 105015911276715) (lf 16040845519) (lf 135805189808295))) (node (node (node (lf 630813) (lf 15906676941) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 126454038577176) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421881) (lf 123709622395033)) (node (node (lf 87421443301523) (lf 6577340466) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 125357211287616) (lf 7449468971) (lf 7449468971)) (lf 1026937276964864197) (lf 105784551419033653416149022)) (node (node (lf 6241361941) (lf 141304358969537) (lf 6241361941) (lf 6241361941)) (lf 103915996881045) (lf 129206375243971) (lf 15772442819)) (node (node (lf 3615787041520735256611) (lf 3326251) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860085) (lf 5839167571) (lf 57731139051561))) (node (node (node (lf 1543675923) (lf 13503584176538449985582) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 423388948615282762)) (node (node (lf 252219172996677640) (lf 136905775325369) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 35737416622121) (lf 117661971955796) (lf 35737416622121) (lf 35737416622121)) (lf 127007486189767) (lf 140202699579599)) (node (node (lf 4228112407) (lf 3195139) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 6241787981) (lf 128108474425541)) (node (node (lf 29140078370853) (lf 3195205) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472891) (lf 50583239802900) (lf 136904835899561))) (node (node (node (lf 1220629) (lf 140203773452495) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 138550545711156) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 68725718605909)) (node (node (lf 7969822190145161576596) (lf 17181941996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (lf 468418346611163144) (lf 53332488618016)) (node (node (lf 35736342749209) (lf 3211535) (lf 35736342749209) (lf 35736342749209)) (lf 1116998273120665752) (lf 7449747535) (lf 61029808365639)) (node (node (lf 125906229502117) (lf 3277139) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 423386199232135190) (lf 486447590205374506)))) (node (node (node (node (lf 1597603) (lf 13429720636300764741676) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 3219847) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287689390) (lf 136904298930391)) (node (node (lf 117110136316053) (lf 17248886961) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 123157785346106) (lf 12685025453) (lf 12685025453)) (lf 125907571876035) (lf 53332690001999)) (node (node (lf 837756402579759250) (lf 140203773386943) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 252230719546621972) (lf 136354877866086) (lf 252230719546621972) (lf 252230719546621972)) (lf 8560262142083443769480) (lf 6913024067)) (node (node (lf 1008894837821505688) (lf 3293473) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 7010609527555859234970) (lf 53331750395977) (lf 9076843046387410583718))) (node (node (node (lf 1679517) (lf 139104127590605) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 139648178307096) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 8265118743802991411352)) (node (node (lf 86871620378770) (lf 16510632114) (lf 86871620378770) (lf 86871620378770)) (node (lf 11879702699) (lf 138551351017536) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 140202833862875)) (node (node (lf 12684861595) (lf 17249050873) (lf 12684861595) (lf 12684861595)) (lf 846776247694688404) (lf 129207314800843) (lf 59930430972003)) (node (node (lf 15235063971) (lf 3309873) (lf 15235063971) (lf 15235063971)) (lf 35738221977629) (lf 6107619411) (lf 128108608659657))) (node (node (node (lf 1812127763) (lf 16040943823) (lf 1812127763) (lf 1812127763)) (node (lf 96218878664867) (lf 1474612) (lf 96218878664867) (lf 96218878664867)) (lf 9445602263833815416992) (lf 423388398255423514)) (node (node (lf 101715094462601) (lf 1153058410315186392) (lf 101715094462601) (lf 101715094462601)) (node (lf 97318524526761) (lf 126458065109076) (lf 97318524526761) (lf 97318524526761)) (lf 127008023044291) (lf 9371954918371161194654)) (node (node (lf 10805829783) (lf 3326211) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 7315628109) (lf 125909316706469)) (node (node (lf 10773132750418941878306) (lf 3211591) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021037) (lf 14497259716) (lf 15638012073))) (node (node (node (lf 46732801122323) (lf 17248936173) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 1638472) (lf 3288703019) (lf 3288703019)) (lf 15235375299) (lf 53332555767885)) (node (node (lf 1269787) (lf 16980476092) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 128657491050586) (lf 3959840787) (lf 3959840787)) (lf 128106595147973) (lf 141302345490641)) (node (node (lf 53328528777241) (lf 3326223) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487963) (lf 6375989319) (lf 495453140528185382)) (node (node (lf 1026919682631049378) (lf 3342685) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244511) (lf 119311441649815) (lf 131407411962059)))) (node (node (node (node (lf 145138219417609) (lf 15906726093) (lf 145138219417609) (lf 145138219417609)) (node (lf 3837174991453258285064) (lf 102264782405656) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1581121) (lf 136903762043033)) (node (node (lf 954862087250813074) (lf 1153052362330144944) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15906349229) (lf 136351925076026) (lf 15906349229) (lf 15906349229)) (lf 117111747322053) (lf 69825498701855)) (node (node (lf 2214830107) (lf 1153061708313116862) (lf 2214830107) (lf 2214830107)) (node (lf 101716973740197) (lf 138554169589866) (lf 101716973740197) (lf 101716973740197)) (lf 58829979639883) (lf 106993846205060452603936802)) (node (node (lf 1335331) (lf 3309861) (lf 1335331) (lf 1335331)) (lf 846779546229620890) (lf 14027448525) (lf 66527500755045))) (node (node (node (lf 647199) (lf 69826438324327) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 105564391079976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 9150593986187708924056)) (node (node (lf 1253401) (lf 17114783975) (lf 1253401) (lf 1253401)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 846764701413228692) (lf 17249050817) (lf 846764701413228692) (lf 846764701413228692)) (lf 35737953542169) (lf 1053962173398221003) (lf 55531981545509)) (node (node (lf 12013887651) (lf 3277113) (lf 12013887651) (lf 12013887651)) (lf 68723570810925) (lf 6107586579) (lf 15638257833))) (node (node (node (lf 5570256915) (lf 16040911023) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 5570601027) (lf 122060489179290)) (node (node (lf 101715631349909) (lf 1153058409375531192) (lf 101715631349909) (lf 101715631349909)) (node (lf 11879702697) (lf 139652204838996) (lf 11879702697) (lf 11879702697)) (lf 1035945575462789314) (lf 1843297)) (node (node (lf 12819095707) (lf 3227913) (lf 12819095707) (lf 12819095707)) (lf 106115288604825) (lf 14027432133) (lf 130307497435301)) (node (node (lf 99517145063587) (lf 3195211) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 14295793812) (lf 61030211084387))) (node (node (node (lf 46732801187861) (lf 16040927441) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 1835104) (lf 3288703013) (lf 3288703013)) (lf 55530236715075) (lf 68725987057693)) (node (node (lf 10404224882845128286226) (lf 8523726942) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170899) (lf 125359358771296) (lf 12148170899) (lf 12148170899)) (lf 128107668906183) (lf 1153045214564909264)) (node (node (lf 10625756950164884652056) (lf 3277077) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 279256166205571098) (lf 14027448519) (lf 131407277777063)) (node (node (lf 56628003282983) (lf 3309923) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 135804653068439) (lf 1071986469458690218)))) (node (node (node (node (lf 11275534473) (lf 130307900350637) (lf 11275534473) (lf 11275534473)) (node (lf 101716168335525) (lf 117657945423896) (lf 101716168335525) (lf 101716168335525)) (lf 292768064666533936) (lf 136903762026697)) (node (node (lf 47830433718291) (lf 1153051262549885104) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 116561118134336) (lf 4228259887) (lf 4228259887)) (lf 954875284611965122) (lf 69825364451407)) (node (node (lf 2214830101) (lf 141304359002337) (lf 2214830101) (lf 2214830101)) (node (lf 99517816152213) (lf 139654889193596) (lf 99517816152213) (lf 99517816152213)) (lf 12175328519692063703115) (lf 15369789603)) (node (node (lf 6644080675) (lf 3162411) (lf 6644080675) (lf 6644080675)) (lf 35738222026797) (lf 14027432137) (lf 66527500754985))) (node (node (node (lf 1695903) (lf 69826438324271) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 51133398278219)) (node (node (lf 18143619751945) (lf 2039929) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 128656283091016) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 140202699612375)) (node (node (lf 6375612447) (lf 17248821441) (lf 6375612447) (lf 6375612447)) (lf 66524279119897) (lf 5167996997) (lf 486445941139456036)) (node (node (lf 29139809902627) (lf 3277119) (lf 29139809902627) (lf 29139809902627)) (lf 95509714816837451367415836) (lf 51132995624981) (lf 16712016101))) (node (node (node (lf 10403111059) (lf 131407411994831) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 125356405981236) (lf 129205167055019) (lf 129205167055019)) (lf 6644359235) (lf 53332555817037)) (node (node (lf 119309428007061) (lf 8389492796) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953460909) (lf 126458199326806) (lf 12953460909) (lf 12953460909)) (lf 44535120453701) (lf 53332622934096)) (node (node (lf 14966841503) (lf 3260685) (lf 14966841503) (lf 14966841503)) (lf 864792845361676440) (lf 1695823) (lf 1062975421309026468)) (node (node (lf 125906229436579) (lf 3178833) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 51682885648454) (lf 59930565173291))) (node (node (node (lf 86321931657363) (lf 16040730801) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 2031736) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 105181121531399715726917660)) (node (node (lf 120407194837147) (lf 69826371108926) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (lf 128107668906181) (lf 9445746397715736690848)) (node (node (lf 106113677910169) (lf 3326231) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559963) (lf 14966972619) (lf 131407143526567)) (node (node (lf 127004935774371) (lf 3309933) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 1108004270018969750) (lf 1941613))))) (node (node (node (node (node (lf 141841429446674) (lf 68726792478765) (lf 141841429446674) (lf 141841429446674)) (node (lf 126455515512999) (lf 3342703) (lf 126455515512999) (lf 126455515512999)) (lf 140200551866543) (lf 136903762043093)) (node (node (lf 117110136283283) (lf 17248919729) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (lf 11953940565911115702338) (lf 53332690034767)) (node (node (lf 120407194820755) (lf 140204310388959) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 123708011454621) (lf 3178785) (lf 123708011454621) (lf 123708011454621)) (lf 105015911276699) (lf 8781650092566125297862) (lf 9076870068535266394310))) (node (node (node (lf 630829) (lf 15906676909) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 128653061865496) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421857) (lf 136904298930329)) (node (node (lf 118207768879251) (lf 2023651) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243495) (lf 126456722931776) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 105785658228184424664121374)) (node (node (lf 6241624093) (lf 17249067233) (lf 6241624093) (lf 6241624093)) (lf 846777897163571364) (lf 129207314784459) (lf 15772442787)) (node (node (lf 11208532131) (lf 3178801) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 6107603027) (lf 66527500509225))) (node (node (node (lf 1812111379) (lf 13503584176538181550126) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 423388948615282714)) (node (node (lf 88520954929301) (lf 141303956185305) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 119860995244116) (lf 35737416605737) (lf 35737416605737)) (lf 127008023060679) (lf 140202699579551)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 11511308769138242289688) (lf 7315529805) (lf 128108474425509)) (node (node (lf 55528357437477) (lf 3227973) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 46734747664404) (lf 128108474212521))) (node (node (node (lf 29138736029715) (lf 140203773452463) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 139650057355316) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235326147) (lf 51133398294557)) (node (node (lf 7969822186296669536392) (lf 140754468831420) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 123159932829786) (lf 3557187619) (lf 3557187619)) (lf 468418346611146760) (lf 123710025179345)) (node (node (lf 53328528793625) (lf 3244303) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 5302214727) (lf 495453140528414790)) (node (node (lf 810742502202319010) (lf 3178845) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298010295745849426076) (lf 122610110881991) (lf 495454789460115498)))) (node (node (node (node (lf 13020446866) (lf 13429788191944845393964) (lf 13020446866) (lf 13020446866)) (node (lf 57727649128487) (lf 92369177608216) (lf 57727649128487) (lf 57727649128487)) (lf 1144019871287689374) (lf 123709622509721)) (node (node (lf 117110136348821) (lf 15638077617) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 125356808634426) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 69825498701911)) (node (node (lf 981871590655615122) (lf 1153061708850118878) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 270245118056103956) (lf 138553901154406) (lf 270245118056103956) (lf 270245118056103956)) (lf 8560262142083443753096) (lf 6913024035)) (node (node (lf 1008911880453079196) (lf 3178789) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 855787295844221098) (lf 1513254010252525640) (lf 9076870068535266164902))) (node (node (node (lf 1679533) (lf 139104127590573) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 98967321215016) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 9150593986187843240088)) (node (node (lf 117657945956498) (lf 17114800375) (lf 117657945956498) (lf 117657945956498)) (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 123710025195679)) (node (node (lf 10805813397) (lf 141304224751841) (lf 10805813397) (lf 10805813397)) (lf 846777897163456660) (lf 129207314768067) (lf 57731139264549)) (node (node (lf 11476983971) (lf 3162419) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 5839151171) (lf 128108608659625))) (node (node (node (lf 3422740499) (lf 16040943791) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 102266661453876) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 122610245001371)) (node (node (lf 119307280507017) (lf 1153058410315186360) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783085) (lf 128657088397396) (lf 106114751783085) (lf 106114751783085)) (lf 127008023109831) (lf 9371954918371161129118)) (node (node (lf 12819112095) (lf 3350935) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 14027432139) (lf 130307766132933)) (node (node (lf 10773348923201055662114) (lf 3227975) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021021) (lf 118761551593620) (lf 136904835670185))) (node (node (node (lf 29139004497941) (lf 16040960209) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 1736788) (lf 3020251173) (lf 3020251173)) (lf 1017924579749298371) (lf 68725987057749)) (node (node (lf 50031738724379) (lf 140754468831420) (lf 50031738724379) (lf 50031738724379)) (node (lf 11289668610479358230546) (lf 136354072559706) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 110514274869385) (lf 123710025113761)) (node (node (lf 53330676293661) (lf 3178773) (lf 53330676293661) (lf 53330676293661)) (lf 34638576115755) (lf 7449731143) (lf 495452590436827174)) (node (node (lf 1026919682631073957) (lf 3293535) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956091) (lf 135804250415255) (lf 131407411765419)))) (node (node (node (node (lf 145140366901257) (lf 15906726061) (lf 145140366901257) (lf 145140366901257)) (node (lf 3837174995301750325256) (lf 105563317338136) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356260897) (lf 123709622493385)) (node (node (lf 954862087519248530) (lf 1071986469257216176) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840344261) (lf 52232909938767)) (node (node (lf 1946378261) (lf 1148553160883421374) (lf 1946378261) (lf 1946378261)) (node (lf 101716973740181) (lf 139653681234026) (lf 101716973740181) (lf 101716973740181)) (lf 58829979607107) (lf 15504023779)) (node (node (lf 2617548835) (lf 3211559) (lf 2617548835) (lf 2617548835)) (lf 855786745484361882) (lf 14027448521) (lf 57731273498697))) (node (node (node (lf 647215) (lf 61030076833871) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 109962437656616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 1794139)) (node (node (lf 18143619768341) (lf 17114783959) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (lf 12027664488512367419458) (lf 140202833862863)) (node (node (lf 1302559) (lf 17249018081) (lf 1302559) (lf 1302559)) (lf 66524816023605) (lf 1053962173398212802) (lf 59930430971973)) (node (node (lf 15235113123) (lf 3178813) (lf 15235113123) (lf 15235113123)) (lf 68723570810909) (lf 102157552558725185994768402) (lf 136904835915977))) (node (node (node (lf 10134659219) (lf 17114718415) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 6644342851) (lf 14698496154)) (node (node (lf 119307817394325) (lf 2072701) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953460911) (lf 119861129461846) (lf 12953460911) (lf 12953460911)) (lf 1035945575865450695) (lf 53332690051153)) (node (node (lf 14966579355) (lf 3178765) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 15906513101) (lf 1062977070778040516)) (node (node (lf 125905424130211) (lf 3260747) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 118761551593620) (lf 61030211084363))) (node (node (node (lf 10182836931263069331474) (lf 16040927409) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094042157) (lf 1867876) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 68725718556749)) (node (node (lf 10404368998033204142098) (lf 8523726910) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (lf 119311039013061) (lf 1013431976446263456)) (node (node (lf 10625756967207516225564) (lf 3211543) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 270248416591036442) (lf 14966989007) (lf 135805324288199)) (node (node (lf 1324083581899038754) (lf 3178861) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 69823216705567) (lf 1108007568621101254) (lf 1071986469458493610)))) (node (node (node (node (lf 13423018121) (lf 139104127639757) (lf 13423018121) (lf 13423018121)) (node (lf 92919941079177) (lf 119856968712216) (lf 92919941079177) (lf 92919941079177)) (lf 292768064666533920) (lf 119311307448473)) (node (node (lf 47830836387863) (lf 811091) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 117660629778496) (lf 7449485359) (lf 7449485359)) (lf 1026932878649893058) (lf 69825364451359)) (node (node (lf 4093911069) (lf 141304359002305) (lf 4093911069) (lf 4093911069)) (lf 103916265447589) (lf 120410416455883) (lf 15772475619)) (node (node (lf 2886000675) (lf 3195179) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 15101206733) (lf 57731273269289))) (node (node (node (lf 1695919) (lf 69826438291535) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 51133398278171)) (node (node (lf 252219172996694036) (lf 141303956299993) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 2080595991) (lf 9482770506747171569856) (lf 2080595991) (lf 2080595991)) (lf 35737953443865) (lf 6241755211) (lf 468429893160960036)) (node (node (lf 55528088969251) (lf 3309887) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187765) (lf 46734814781461) (lf 15638241481))) (node (node (node (lf 12013723795) (lf 131407411994799) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 68725987057755)) (node (node (lf 101715631349897) (lf 8389361724) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953460905) (lf 128657222615126) (lf 12953460905) (lf 12953460905)) (lf 44535120453641) (lf 53332622934048)) (node (node (lf 8191210140627843104918) (lf 3293453) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120764072) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 99517413531813) (lf 3211601) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 51682885648406) (lf 495455339820105802))) (node (node (node (lf 99516071190675) (lf 17248919785) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 2064508) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 105181121517887267174711324)) (node (node (lf 102814874558611) (lf 141304358953183) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834789) (lf 139653010145376) (lf 33538661834789) (lf 33538661834789)) (lf 119310502109321) (lf 1153045214162190496)) (node (node (lf 123705863954585) (lf 3162395) (lf 123705863954585) (lf 123705863954585)) (lf 103916399648939) (lf 16040714443) (lf 135805726941383)) (node (node (lf 127005338443943) (lf 3342701) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 9076798002144061472918) (lf 68726792478821))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c1964d51882e1b7a6a7c35f011a0d926a6c4710ba5352e69c88ac9a9307245df4d4783921cfa6a2c615190d350e3fe873a979f2f3c01c4d418c22234a69fc073061934f60e483089a771c7c3f94d398012002c3944d378b4a337a69ac1710dbd34ce1cc88de9a6307241884d2f9066225a696c5a50b8534ae0d688ac9a5320cc3b34d278f422f02692c39911d9348e1a888ce9a4316942e24d1f82ce1b8a68ec0570c012f9645b8be49a371ca44564d19906a1d9a68bc68f11e93456258876a9a2720d43b44d1188fa1cea687c4750952138a686c5af1281342e34186509a1324cc4724d07926623ba682c7ff11b9340e3388d018b5216ac5a44cff8e0a2004240873a99fb1ec449688ce99f724b44724cf982d601bc05f4cf7800e265c4a2ca0d12892d560b789a596aa00e24a7c9a50a32253c4ed4cf58fce1f842a0851899e701bc1854cf180e6306a677c33705ca0e6c1844ced8f761e1a4abc957005133ae34186fa99d31694673c0730b8933963d08cd899c70a94123494385d225064a1894099c30fac1cc844899bf12c42ee4cdd875e237a66dc0730615336623f873a99af00e4421896b13e2281266ac241048a191c32280ef01e6334e28b85131691274e50589d287c711942a884a287c30f8c01583e0997724d465d4cd1861a0c3c19883990899314e2cf8c52999f017c0564be987b22fa2666c5570aaa1d5a665c855199308043c44cc7830e1be2662cb910a61322e2678c8a998722e400684cd19831e1c65fc78d10aa080a65cc855113520be472882d105e32e265ec7170eb532ee472882b105232e601883d911d132de19c8cb580260312659ccb115761e945214cb18f2e1e6451b4caf8bf613c43004cad829a05642244cab8afe15cc44d4ca990ae165c44d4ca786aa06240744ca58c4a1bf2651c3d5065132862628786993f0b5c2094c9d8c1217f264dc6b10de92e9e42a8ba699331ecc3c44c9785be111264ac48d0eb5324e44e82b31125324616c823c991f0754646c1fb0471322e429878699131ff43ab4c8786a62342642c353119d320e4258b9a99030ebc5f14c7f80720fe463ec969140626f263dc81118f3229c63bc1e30f821d62636c3dd07b631b263ac4b10ecd31ce38c88ac98e3078c3e0871910221d6261fc563187d31be1a48c2497ef0d245fb4c6d905200c2635c2f1077e0c9a634c34905be110a633c9f312db00e44a7896c98cb0e941b94c6391561fd2630c8a30b8d317e23184d298bb20fc47a4c5b879623b262cc10b072d315e412803098ab12643ab4c53904a227261dc829187531463818766989f1c0c3b54c4d8d1e23e2625c6c5189321944874c47898e1e1a5f6c91117da244a622c2bb0081310e3d888cc98831a4c3718c3f8aca23d261ec34d11a130ee4158030987322cc5d94c378f9223323b7c8350edd30d624a85cc92ff282c4bf4c338f9e2f9a618c15d082130be47c857111ed30b6359891298570bc41c84c29807203dc4b28981941a2602613c5dd0ade23d2612c2df0895308e1e5839098430c943ae4c1f90ae166444c4c1d893600c260dc5a50b8d30661cf88de982f1aec60ac52d0cb1304e24785cc982320bc0184bfb916e2fea607c7b9181b0d5c4674c0b90a22442604c8b30c1a24ec4664c078c0e234a602c60711a1300e1a688ce980318444664bff88022cf25fec68911f12fee30186b30bf52fe635f860097ef0b7c2264bf587360dc25f9c2df04752fc63068bc497df0f3c4764bed8d8e2fae42c804097d30f5c0184be786a2234a5f2c6bd0c012f8e32f88de97c312bc3b34bdf8e061cfa5eec61911992666504899897b7131c5e34bd98f5623325ebc81911cd2f5625a85dd0ae21d9a5e9c34d1272233a5e8c4c70f192f3e4b389cf9412273a5e6c70b11492f2e25884e2979316b434b84b50bb92f1e30285fc978b24dc4664bc385ca0e941844bc188fe1cfa5dfc7030e792ef624d85cb17770cb45dcc3d3176f0f440184bb58b4e22925d9c6070bf52ec63ad87590ab2209c0184baf8eb61d642ac849c975b160c5ce4bab90ce160c0204ba984be1fea5d3c85300812e9642487fa974722c44564ba18e0a1ffc3ef4b9f8ffe2cea5cec2bf00812e6e4578921121d2e6638287e6972f154c1448030972b2e3448b4b9390b22dca5c8c55311c92e3e1c08652971b10245c5c40700812e2648d8912970f246c5c2c857121d2cce5998006970701942e24b81861206ec3ae4b7f916e1024363891696fb246c4884b7b8216194a5bcc47f0b852dde1c88b75915224425b9c6c316e31b040204b47800e072c5a34b6f879e20825b6c3cf16d70f340184b6985ee2d9e17c800e96cb1fd43fd829516c7154c0184b619236239a5afc81311d92d7642587f496b7246c4724b598a4e00c25abc86100812d564b28b538052251e4a3895896a307fc16049419282001a5a7c7250a5e1fe25a6c7250e4e003a5a5c0751693001c5a3c0291282282c4ab4b45941625025a1c96314162772410c821103e00c25a0c52d167f1b043284b3d85e20efc1c84b3b875e237259cc4c70bed2cde23f8ab6966b14a42374b338072251450689649663259401c4b2f88ce11943f94b2d811a174a595c1e30eb52c8e5918b2096530cdc5354b239646078c593ca6b164b0d045184b2386620c9c590ca6b066e293258fc12b0061) (ReplayFast.packedGroup 6 0x3ace00f823b1d6308f4757c1a704113ab637d86f5031218c2755c18308993aa62c2857711353a9e44a857911393a9629685869d47131c30585049d43087c2844e9f803603aa645c8b91915303e4588c0e988f22e46234e9d8fd6195a74dc8b911593a6609484469cfb22d44884965915e24424acce81107600e44b28a0d12b239f4403880500513a5e24b875e9d2b206c3f985510ead3a4e0ab83909d2316b45624e8f80ce02fa746c815102e00c2745c257071d3a2609288de92c7258c01c4e878a421fca742c28904c530b645b8c2c9ab312c46ac4e8390661a0c48a448789ca139c22884869d0319d473fc3b711bd39f646e88db076e0ed433980289cf71a5447c4e7980de0edc1854e77824a0c2a73ac1a9071d257e01489f112bd39ce34c8e718b5a1772737c89f0e7539b632f8ac69cd71bcc44e4557912a155c44d4e69915e233a733c151089539960c384489cc71c0c5654c7d98fa00e24a2c945000d251e01489471351318e631838e9cc300a4241895b138f28244e34e5f84ba0e3a4e2ca0d138939761e288e69cb71f3c31488d49cb3016409580969caf06a40f64e5580360382729c1b1035e0e3a728c8ab0e321c74131838e9c9f006c31480e89c9b197c46d4e4b8c52234a724c83511e9391e2c78b43968600e2722c68911e9390e12f838e9c8312fc2fe4e3f85e20e3a71ec7cf11a535064598d409c7722cc4694e39891a1d5a71bc1e318d538d625f85f69c671af448b4e31829604a40c64e2f830204240af4e2d8f96233a715c52b08dd38a62d68ac69c4f24f42d0889a9c4b125c3ab4e23872e0e3c0968b6498af209c62b49cb9416272a710c73d0e861c1c2414e1f91ee38761f78a6a9c3723a470cc6530ca20a545d9c12d172200c2207c15902ba2eca206c40f0076103270bc4b10bc5368633a8da111bd385635188f89c2713442ba8583112d384615c82629c1f196c706c6891a69382e016802f07bd38263ca876a9bdf0cac19381330125378e549839f155137662ab85a29b771c0c66c4d8d8f96348a5f6c8b31bde24845f689211baa22cc6f78dbb1b1a21641588d710d66378c6ec8899149a381e61d8e0587ba23a2701c4dd0db936364598def1b1a0102700c7bd14ed37fe0eb87589bfb233c6fdc351149937de23f8a6c9b1b248445986c7121e05645d98c831bde2e346fb8dd51b1a23943fe882310d6233c1a88a771b9232cc5378cd914d937e60aa86529bef22cc6f7892110a2364462187b112221b1c2f38c450f1d36ee4598def124236ec6facdd31be721646f8c407122137be3628b869bdb0b5442c889a9bd70aec1014de98d8e1b140204dbb924237546dd88e89bbb169c5bc4dd59166184461b4dbd8f7a1d7a6ddc8b31242377442b88591b7a2d6c14a8823105221ac46788cd066218543068dbb0d7a194c6e8c12d006136f61728dd49b7722f446b8dbb109621446de8dd116022ba45818de78e162ed26e8c85108fe37445758af70b4e196c2e14de5851a0f7a6eec921116635c448886b30d8a1b1c6eb8ddd119a184420582b11bc7225444d88290b45377649088b3122235c436286c71bae1af43d887bd0f9637641cc840b056222644098dc11bb637746f0c2e514d1377653b8ddd1a7a377e1998a6a9bbb372451e8bb51471376e30385d09bb322044724dd7880601026eaca691ba701045c686c71225374648d8b5b10d6233c19887fd10a2212c6e48dbd0f2e33626e7c073142536f61cc8cdb143136ee428885710b236ec6de8a6f16b637046e7886b1b7e23343038a709b9f36fc57080410ba2175430286c718be244c6e1c1590c0136fe45788b715c136366c686009b17002c0068d8a9b7b21444258dbf1b9221646e18b5b18760f3c0968a8705ca36f45638dcd8b5a22926e1c8511096370c6e4c7030e0a2c2a6e3c12d0cad370e5ad8dc10baa20cc428884b10ae2d6c6e18dc1105221ac6dd8c3b079e37246e38dcd0ba1258e50589629b9b373430e8dcb152937365428dcb85ca22926e4c2fd161a22bc466861d093e002c00684671b15370e6e088290b5a175461d8dc50ba204b432b8dc315d6371e25887970ecd371623285329b872bbc30e8ab49b8304cc61d4dbf9b7621644258851160a2c045818acb115e1c2c5ad886b187623341e7812d0c0e2a3c56d82e5114a16b45748dbd96e6194a6ddc91b12422c62500ca0b140136e601c80a112d2280c4bd4db785ca0c226dac919115e243a6d9c8af124223326d8c7ff11b536be1c588ac9b5b216c4874dab924a23426d4c9391885369e49c8c3c9b4b1fc432c4da38e061e646a34d938c0a364a6d0c11f0dbd367e04383289b3b1fc41cb4d9b80c204326ccc8330fe9365e1aa84429b2b05c43724d9391722ce26c8c91b1b1f21446b24d8d89a6002c006846b1b170bec4564c439162310a6c4c1fd0f11361e41988f69b0b0bc46394d838e8e22b26c0c5ad19bd35fe25385dc9afb22dc2fb4d7b85ea22b26bcc7bf18a935de38b81e30f5e1d6a6bac4710b8535ce1f788f69ae322dc4874d6f8f7e22726b6c7050e7935ae3d7875692cf259c01c4d69896217826b3c7a90ead359645a890e9ac714bc5a7838b0cb135863fe87589abf0e9446f4d5d920e1fca5a2c007168a261a602c8b31809356e04680ea9ab31c2c3b34d5787d62442694c4a71a5135560328d4c9aa7)) (q (ReplayFast.packedGroup 6 0x3e7e302833b05ca23e41f78f970e0a07246aa4f8f9f1e1e8c3d38ab89f1f23e41f78f9706760b9438281c90e7a0c243fe8f8e9f2f32ec5524d558e7e35541864f4f873a3e5c7cf86831f762bfc57e8a3f15ce2bec52d8f8d0d3a1a7c57c8f4f1b263f2457b4f4f95f62adc3d38fc315ee1c5c41187a91e9e1d647d88aa29f773e7c7dd8fcb8d1229ca7ddcf9f0d063e5c1ce8b1b14962c745798a671f1a1a1c3458b171f76364c5888fc98f3a3f0a7ddca4b15861e9c7e18fbb16213f1e3888fc58b6622927e1c2e50e1622942da85b31f821da441c8967129209140de81a49f8307d40f98b329f3f3e7c7c08b1c9f7f059c4b189c29f771ea47dd4fbd8c1217327ddc71710463d3c3ac8aaf1f6306ec6774f9f873a29fc7d88f9e9f7312647dbc6050b993ed632e8fb38b1a1b727d8c8f911ea0fbc41a8cbb1f1a2aa27d7c16108913e7e7d08f9e9f5b364c5ed8c470b0a056c3674f4f8e2e208c3ab849b1e9d3e7e7cf88f510663dec45c8717188e1e1c2678fab9f463e927d4c75b0eae3e9e14981e69f4b208c4494fa3999a168a7cfcf9f1f430fbc47c4f679ece2aaa7cfc7a91ef53e761d08f9b838a0c227acc9710cc21b6c5a980c3038a3d627ccc219042e065c0fc4f97873a181c4598f958f7a23327c9ca1306b229aa7c8c9d312ad3e3e1cc88ee99ab33541b84f8d903223927c5c203001a069c5d74f898cb617121cec39d1f0229fa7c3c7bd0eb13e161ac88d49f07160c2684f81904623927bfcaa71e862c2a7bec7170f5622c43c34f7b99762a9a7bcc8230eb13dde65d8aaa9eeb124c2374f738b5a29ca7b8c7170ead3dbe2ba85a2873b0e7453b4f6d8e7a2cc44008b529ed70fdc7b4c3f513493d9e7a18b129ecb1c14452439d873a29c27b1c0b70dbd0e761ce8a729eab1ec44674f5391623d521cecf5314e90a060e3839d058e09041404f539ea629327b0c0f316913d4e2d682e51ea6292c52488a50e0a29147a18a351eaf0fbc6264f539eae0b942d68f5311493d7e47c8a809ea73d4c6268b1c9ea71c146268f529ebb18847a34f5785ca16b47ab88a49eb725cc4ad4f5985ca198432e895707420c3c6db8045067201e27abca7f0e0a3c8c7ab8b171e862aba7abce1d1e8629ea7aac7b711993d4e58b8f51902623927a7cbe911cd3d3657a8adb0d0a2ba27a5c68514e53d2651e8aef03920cec79e4f4786b223427a2c8af12253cb679680f48503200c14040078e061c240034f4391ca23a41ec88209e830e644744f3f82e625344c540078ace12e400389d09e7b0b94452830d1b6e1c1c384807500da0e844a089571e7719b479cc4810b853cde38188a49e6b1a145444a5994b21a1452b4f3395922b1c3428ac49e63288450f8f2f8b4e196c36e86df187e25744c58173022a191a796c98116613cae2d685de9e531b7c620866d13493c9e7938341066e28ba793ca3506762942792ca3106762932791c39b14113c7e78f8f2115ce1a6456c4f218d121a3c56b4f1f95fe2b943428af29e3b09443fb4f1b95f6197c5774f198aee16042864f17801e11ac2fe4f15873e1072789c25f1c453c4627b84fd112d3c3e04783d306513c36518834514253c2e53d87ff14ed3c261a2801304313c1e57f865f15e53c160a8818c9e07315c018849b0eb93c0615c82bd03713bfe10087909dfb097c74687f49df73a343f94ef9807e15f477bc7fb13e2098277ac7b30f0d3bce0ad80b09de3160426c4d138e16344a777ca691ddb387447c4ee79dce3bae58b87ff16113ba60ab810c9dcf2c5c7718b089dcb37243ff873a9dc71c1439d4ee180761b4276fc7270d9b0bcc45646c98d9a00f43644edd90e621fc3f94edb8e4a22b276cc4950a0d3b5e24585069dab056c0594ed38e421e1a768c2f3115a06b41934ecf86520cbc17981e89d9b28c419f8a129d972bd432f8ae893cb279446d88dd074a296c32f8a589d930a0c3fa4ec180120bd47604ec7805a0432762c75d13d306a44f44ec383922f0a760c0871a7b0cac194829103d1330e2978527093e17324f2c9e511b5283630e8a0b8f6e234a504c2e5066634f2501c719092627e6297846e93eb1f0c46949f18fe60a243fd49ef82e20cfc21149e9850a079a4f2ca8d0cbe2a2a4f1c1c7177d27063908cc28053270401440079382001a4bec9c112f900e64f8803893b327c44ec498d93e226324ebc9f113dd2576501895c929b280c4a6494b9406252a4eaca0313ad25265048948936728244d949939412264a4bcca0912f125ce504897292ab28244aa42ef941a0bba4ddca0d13f126c650689e8935f28344ea499f941a267a4c8ca0d132125c6506897092d3282c4b44961941625824ceca0b137525ae505899c8e2b27d438a45b793ca16da4b4c9e30b6d0bbe4d882ee92c326bc177403992d600e24aec969007100a64b0802892b7256c014494d92ba00a2003c94d000d252e4a58006929325240034ba98e4e2ea275fc705176936ee3cb8dba9a9701846a54e098e06382274ac7191d2933e619a8cf88edf1c2c3b74e5b86b6396a605c8b5181530363e28c0c9c9f0d6c7274c2385e2308a6a4c7991a91332e3918cca974b1c7c5d24d418f86350272bc2851cad103e459840e9d7b0d346354e37869238da5edc8b917b537162a88dc49d7705c419a841e9d7300bc1f44eb7803603a275ac52d0ca1) (ReplayFast.packedGroup 6 0x16c402685dea08b124c2e6504385ca3d3c185894d008e41064c280f68b6f000400285b6a07f04ec36f503d85ca0e941528370a07728fc17283a515f60cec7b48af511ba0dc447b87fd0fb208fc41990190fea2be281cc39d206f40ac53a4c278d42309a81ac56f0bb940ce3508c5ca0633f34538502f86760b941d28d5f11ba3e346db8fd7061615340de806d0b7a255c4ad8949114a25fc4b5871101ee09241bb502d867629f2815c66f1abd3fe63498ff888ef258c23b8b30a05322c43c850278e0a2982812c071018901ae4b18b311f3a40542e285c3090211e44ab806b1289408e3d98c46a043258c5988f9d204240542e2502180e201a423bc95708ee251280fc9af1661407638487071289406e3478fdca0331c5c38c8af7202f20d457c439d873a29fa80ac5a90b562512809c04d0145404638c8758a01f1c5c7be84cd175d40360d78260a003400c6774c299e9e3f5c0de900320020fdc1fa88f31e510e761ce8c291501402e1cd8eba9fd318a47f450098b4a2b927fdc47f0b8d3ca67fd81731e510846172830d00e601b47a78fd711ee23e434a869320123ffc4b18b3112a2261c4d3895713023e740b980f70dca0de42c6819f002e0b2c1085009853e0a94154821106f2084c07b87a71306255400b500788fe1e942e1889f1781401614f82a904251c5615289a488af22942e384570e29400e47c86930d2a23dc7eb81bd05ca400c0e281bd03920b943368f9d1f26257c59888a5107a2104152871508ae0dc418385c6a0073ff480185a90b86115c4525003929625244c2896701ee3fce152837891d73fcc47550019fae23d447b86950d260fd47ffc96312ce2cc44ab8f9d08ee25247fec5ab00da171223bc5a908ee170a7fdc9871312258c7ce8ff9987e1b727fbccbb14d53fd626e86e29fe70e647f8c3731fdf03b43294fed88fe1d0a614ccbb18523bb27f5c70515bd3fa63e188cc980322cc6004fcd86b222cc7e64fe78c523d4a7f2c6110a1d3f8e3de88ce9fc31c9c7efc2550fe93f762d285de9fb70e6c7ecc169083d3f5e17283a31fab01d41854fd382a211222a0c7e10a821f9a7d3c75b0eae069c7d34fb18e2e20447d84fd18e3220743ae4fcf8026139a7e1c7171f631ea43ac4fa58e0a20043f04f9583921c0c6a488411f613db6382883d1ed9045617283ef073604527b4c1c91b6d3d260e4874298531a0c70c42c5854a30a208ac30b06e6107475d841f008e0454162807912e6259a70cc8e91c32239270dcfa11539371e47488e5052a386c6e38819105a00c409681330cae175479ec57d1b89371e47488e5052a386c6e3813300622e4432b80591dd1371e14a85d10baa18742ac849f006211946e3439d873a2932797c69f0d3a3f1c38989451e5e2cc2798c5a70b86191c32288f911ea03c429e856b1ed13cbe1fa8c05907a23da5ebc33b0b4e0b940e488a51f1a0c34383870900ea01b44a089570cc63ce21d0c8490f0d0e7653a82e5180a0e741d08a4b163a2b5457985a70cb63cbc58d833b114a339c2e285c31f1a1c0403a806d08ae3cc43458f3d16123d246778db707322f5c58b8713129625044c5895702e6150c3724f4988e206ec411875c9e7b072479e4f3188ae191436e853d0abe255c4e989410e26146a797cad50cb6169c5258f2f16123e546738a2c9e5f22cc6738a2d0c2a23441ac8f23155d0e861728c05073a28c47988f2f0d121a543498ac715e23d245748fc31662259c4b18987134e0e844528f8d1f3a339c2e185c508ae01d40368b531292150c0ce86e519de05ca7cec6710cda2d4a7c6c33b1e9f0b947ce43a192aa2b1c19d82e5113e16a42d58949037a33bc1868db700ea01cc2de83a102e62d4c37285890b1a14ec55a801705961efc1088f8d1f4a067c57688330fcd3cbe5188a6f11ea3cbc7a48ae915e220cc7c68aed106a3d3c5754f49867622f417281c90f463d242dfc30d113e16fc39f4f2f91f20fbc1fa83f71f923cba7e6c61511a13cc67e58f309f2b22cc30a8f949f870fd447b883d1f853e4e0de81c51a013cc65398a7d11f20fbc1fa83f7116629bc7e48f930c2a3cc27e4c65b0b4e339a7e1cf8d15d93eee2d485ab12813eae3368fb29f273e4c4684f7f86b2284a7acc5a70cb62de27a7c7170f52311c6458faa9e8301cc5074c0594ea30145264d558b6a2522602ca811e9e0e746028a311aaa3d045838ae916061a247a18fa115493d067918f410d122bc45768f4315413d060e4833b05ca1e8c79188f907d60fdc1fa8f4115e22ab47ac8f7e9f631cfc598854b16a53d6619d82e506120e642dc86090c0a28ac56080131e120b0c224816118821b8c36f8b3112c616347ac4f7f861a3dde03285d09e83072419d8f4106113d9e407802913fd355653b8f231aaa1e4c7d88f8f1eed35566aa8f6716323eec5874f679e463d9c7918f7f1f77181c6214d5594fe3c8c7b3870303920b9430388b31aaa2342602ca3115023d3c1ce8c0514fd3ec67c78b189aab0cc46aa4f8f8c0e22cc4664c059f1e29dc79181c918093e7e30385cc980b3014172830d00ca376c7bb4c05866230147bb4f8f85ca16e42ec833b1f1e1a24574870503921e8c452873d0e7e0c24186804b1002200c22a83a312d2255a7c7cf8f0c0a3e7c3c987a30f3a2c046c98bdb1f5a056c39087230d9e003c78c80a70039))) (q (q (ReplayFast.packedGroup 6 0x3ecc4ab50bd88ea251210bc29f0552085a85dc27d11b942e61d388dca16f085c10a82750595281e1fa83f712da3dac50383a7108642d640388dca16705c421050b18e1e07cc3b450af8b9a42b623290ab8aa2127a7efc8a71fbd426684c8a4ca1532f5c2ea50a789621382852c95512b5428e0b88078a14311c484fc5a70b8542760768376a1371c444a45099822a2a02829c35f01d5413e2549094a09b05bc09286dea03301942ea4ddf8c1217421cec29d042d04561ce81151bbe28fc4968afd127240645514ff39fe605d280cc3ef11ee0ccc1d288dd0ffa3c8c5e18af503761ef480c41a38346414a81ec62913e9377e518904d209e38746ef903ca12b16bc2ee5093916229e2848c0e701d204bc0c7508f8c2a38ea834c5a50bb912ee00984ba941718a4505445d88ba12e225dcfcf09ca11cc25d50618c222ce2827c11512720e72506c8b11419413653f8115125a0e72821cee90cad40ee6ed8bd70ca5400e2bd85329d1f400c3284115822a29f238ac8110ead045608a8715147e0cec82186371d1e2b2481d83f707ea40ba821d06120d13a3e2dc833b0c6e413a38acf25022a410c38a906714791c5631b8e8f11f230bc34a8e81074a357c46e86730e29410e08a908f0d124134821508f91f2419c826508b93d21fe27bcc7a90e2e3de2844c3ef2015045608a8a74a0fb1c9c4564115822a29fa810c01309c5400e0ab8656a00305cc7f9c95d13153cbe37185450dbd3ca63d3801320f90e8e04e89450b5e229422e85dc822b04541d188f897af04ac02c8090822b045453e43a387460e7231dcc3b11d90e8e1f782c4842320844764115822a08421b5c2e5074504561ce8a7f14620cec34986950b720454162c93514d508461ce821115fa2bec1628f2911f10b165648a3f05ca0e741628ae70d3a1a7c5eb8af5210e3e341b586630c762d4c8408b311fe623da22bc7ad188d0dae2d38a3f06760b947fe88a50b861c04797847115f220643ae81bb13d236dc3fc87f50a2220cc325836b11ed0b1651f833b159218dc8438f2911ee30bc162839b08ad0b16172830b06e60dc4036814305893ca61f78457926a2a8a108c39d1e52084447c83ef212623e41f7908f21223f2484a8aef0ce219b422b42118d1228f45788ac715de400c10883ef126a2a82794c39d2002422447c83ef212623e41f78f2920424242842c81911d9408647c83ef0ce219b4842845780e60ce447c83f507ee23d41728f8d061a07240de902112be317441d8f9308ad3ca647c83ef1e5242421d1c3a31ced3ca647c83ef0ce2421447c83ef07ea0fdc7c68f28a11328c434986952112422a846c54d16a5422e3498695211618dc53e86931f1a3e748408210a0030e748008a7d146229bc84c908ca00328c434986952002422619c90890c6e29f4801c6930d2a40841fa9002a0031a4c34a908b0c6e29f484d821186764004108509b9c3a24d453f5093a126292284cc8f907de424484ac8f907de0fd41fb90952109425e0de830ca12b3fe48105089a1122b4a679c2e5074633ca801c07306720b94801830ca04301cc19c82e51f1a0c340de9020a12724d451a508f91f20fbc847909198522b4a847c8f907de4214846c8f907de0fd41fb8f8d210e3ca2845cad315a20cec844c115185324d454e4211867630a4108508786763f5a842cb19126a2aaa841c3a711ba09cc1b8508187ee0fd4598507f8b1612b4272507d987e15bc272507b9016278a83cc3ef20dd0e761ce8a4ca0ef021409a507591f20fd41fb88df11b61b747fc83a70a8e2692839c37106ea0bb407b50718a9e168a837c39f20db05c420f4e6d8cde39b21cec39d14e941a657383a505ca357c1b9863b11f141861d28db7037a0b941858f4f1ed22b9c1b389e51abe1534335895f134627f483090491f8e203280cd0190eb140b63328d5e873b40b4834839ca0d7197c539506994e6419e32f8d5e827f04fc02680f6a05b40b45405065828a04ec06150638e061e6439f5061808e012c1bb88a50546414a816d02d14e9417e17283a51abe23742a68f4f1cf2415e33d894d13d5413e1d282e51abe237473b90398a9a19ec4f68f4f005140b681c839d205a413c518471585ca36dc1b888f704fa1c52827ca6f207a0cc419d833911f21a3c53e905711a222cc538503d9d0223e434986951abe19cc7a78b53166240f447b4f5b9eb601e2821c2e5074a357c740837311f219cc34a9042a05b40b45184fb38ce63eca818c5e30bba01440504e8f87de0fd41fb82e5074a40c46af8e8111ba36dc185867304fa019c747894d12ae257c47a898512d627f44ac80f7101a0ddc0e18248a0630e946af8e8111ba36dc339827d20a940b681c839d209e40b48188a6ea0bb1f24536503186720cc470e8a130c423d7481888d5114e1a3c19c8a130c420fd41fb83a511ba1ff42e688f51066256453d87f3165e1ef43e48527093d416e02285b10bbd41565a99055166140b61ce902d209d41662c586e2a0af181c3108a1ca0ab1a4c7fc8c3f0ce63cfc37150538fba0922809c5270b453a3e1fa83f705ca1a4c34786d912ba2cc44c2897b16a609cc1bb80f720263a3a828c4990ebd413e31b904d9abe19cc74083f507ee0b941d28db71e9e410c0de8b5312be0ddc59889a30d2609244ac88f4a09712642e650499b6e3d3c0de8b48a08f) (ReplayFast.packedGroup 6 0xfcc4d251ed8d3223e28f5c5ad0d0a177a8f4c66f1a59479e32885850fe5479643086c1122d04ee09d813d11f1478e48b88731225478617488a4a3bf052463f429b854e0a6a8eec1a1032e0c2214dc29b0839476e2b08590a3b31b942b1858ea3af11cc5a4515788fe455c67251d58cca237a8e9c8b7115947462d386650b89473e49b8c429f370eac7cd51cd880e0e3a8e5c3ab061209d613a841ca39318242e951c78cde33728e2c7b50f11470e8528014a383264c0e751bf8ada1d9a8dec25d0ff546ee15f8410a37309742038396a36f0ebc20e4fd5875a3f52256c6a1095a17728dac9a7059146ce2588cdf09c21a0c2c486f4a36323e46178c66a35f169c2e251ad875e336a8d5c7cb06b946a6039915aa34f24e43e488d4a34b405459851a384061e228d0c83b12c5467e49a88e6a33b20247a4919b8a92236a8ccc04701e9465e34488f90c8e0fac076839087770eec8cac94d1371325e49a8c96884b0cac212832ca32715ac8c8c4530a31463e348903ea31b25344dc83b8a3171b0c328518980e644028c3c3bf071d461630480ac9fb70fb47ed518387ee39ea8c0c91d121d45fe2a185451a5945f68bd841f02420474690517b824e048c6905179838640528bbc1ff05a60b028bac6ad122545ce1d288dca2e3072c1d58308a2df09743fa5169a2d2236a8b6c5c1061935b63d18d6ca2d721248115169914a1cc42e15167861a1ce42e44d6d839235b28b2c1890895458e3d181c90e7945860ae81570725457e16f823c987b24ec61e498f9f76263c0e6515d8e0e1c244a0515b83920c328acc35b11a1455e44f85c6a2ab03ac073814d031d454e01f840aa2a31dac04f8fc0a29f120423c8b48a29b15f432b514b82aa102a8a4c151031d451e3478eee91c7202c1d888e2a28b180c2e85143839635b240dc81d103600c28a0c08d065144fe016802b106144f60dd8399065944ee3e4850ea27312cc25a8b32a26f0f6c1ee8030a26b0f341e780310ab22392899c1030cad44c62d0850ca25f118c26c512d8b421bfa895c2c9084544a64198894a24f22a41c88397050e0fa2892c391050e0e5a150c2a1033e091a891cc2b072a0adc742512183c61d6288fc701223b440c39d511b91420c22661c5d117ae330c32b511982a2062a88bc1e3103a206c193832b222b04cc0184b4783862d1a1d0c71f0741443e1da880b11b9443638482e71149442e5a98f68a2030e9418550ef869631aa872c9251f9943364958c2ca10f054c05650398e4240be391800e9ed315b40a48b309e63019c174830a976f3c3c5db4ef78ea21d4c2ad4cf391563bda503c4951f6d0e8e8809099074640bc7b48a7d0daa3e348438f3119e6281a7b4c36711ae0f8449e8a7d07ea0fdc8668f69140f0cec6af836b05ca0e9418588dd1f1a1b5487090e50c1e186c5628ab12072421c50350e5a1c2357c1d288dd0a9a0cec1b582e506163e3436a8a1b1432180c8729039140e2872870c6250c2e286a866c3a511ba1ff41728f8d06761b5466d90cd0b421efc4498833210e23d2817ca7d220240bc8808a6f074a0cec887505f8d3a31721d1c3a314fa4404817c3f507ee3da6816902e874744041d2909921de0e8c6798f690c362b4419d910a9ed328a45118f4f86763da2679c3a505ca1b5419c910b0c2e180c7618f4f06162c1455c8adb210e281c82f43a387de1b541d18aab153a186c30b90cd142d0e8e1d283eb05ca1b5449e83a314de443453e861b0c2e180c7c68a19143a421c6af88dd06160dac503903887470e9417286d5067244545688f8d210e43843058d5f11ba33cc5e188f5158a40e40de83a2a22b1b5430b90cd14f9444e4248788a22316bc4a250cd86720e941fa83f71f1a357c46e8cf317861ff42a681bb1f86444400987a7222623d486683a51abe23742a68f8d1ed5444e79489a4a2232aec7b590e518b943be70e9099127a44041d283eb21de444453b910d1ed1444688083a50672442c887c2e51eed442e7b48acaa1df426449e910107d643bc537910b221b0cc419d8447031228a2885c2e5074a3dde7bb830aa213166464d51078bfa160462f510585ae0102877d099016a007419c9101074a0b9436a8bc31e9e0c2c0dd806521de1744870c33915a22ac484388f51abe417c79490e0a1df24f41f585a10f7e14348778fc3113a224c3ac82d70b061c644345101a20229fa881c4710b99440665d8e1ca1ff126c6b350fd8d3a23d287dc59f0dfd43e64118d08a1df24f462b818721dd43de16e8448a1eb169c32350f380ae0242878c2dd11310e8e2d685df0bba0e8c2b79080a1df112444486fea1db0b2c10950eb926623a2874c37104df06641378248a1cf06740e74d6183763582872d0570d3a3daa871c3710fb223da843cd5f074a23742a6833b06d60fdc1fa8f6b0d3a40bc81c4f3187ea0fdc7c69087205e199479850e18cd219ac7b5413f92fe04fa503c5ad1abe177447a81250cd212c42568a06a1bf062437c50dd866a336a86dc5a5147143660398ffa98cf319c3524bd991622f6286bc4690af6134286ac4b11561434e35a86b1008130464168c10a1a311ec27042158432085414d82caa19f00a44f044578e2e115a866cc3f0ada139259cc60b1671432e25890c98ece227c2ee50c783b600c2862c8b10f62234a861c67521830ea446f50bf9b42)) (q (ReplayFast.packedGroup 6 0x209487f445f8f32278a003c45f000d3be62c28ef89e131e9c7844d198e16346283dc79920f5312e45b8c4aa50321549404a0b9162282a77fc7231dfd4a9e39392a6a3e322bc8f8524390b6490a982c8af1501068e13981a29eeb1c6c7ba500d856a403295fc57b26091d263a492bea48f06a4923508780ba421a650cca100814dae33788dea6d3079c3ae5367a0320c329b2c0650b914d8e4dd8b30a6c30bdc4564b5582d22d529afc8df0dbe09fc09d9278a6bb1a2432f86dca6b70c2418882e900f14d666e28650a6af201c9aac80513493216642862ca6a7069c3c65351801202429a7c00b02194d363de8bd2a697124c2ea53498d2631729a3c08d268b0d3c195534386920c9a9a0c8b5115906c60d88202a67f06c4456533d834e080a99dc7ab1162234a99cc9391f094cde45789251eb946560d481e8877b46541de53358c3e1742999c5c900ca0cba998c25f0fe94cbe046832ca65b002404b532b869e187c0468e9ea653107c211829d05914c9e4258929264b10044885323801206c40d38dee9cdf39bc2e14cf799ee07da64cc8b510a23262990c2f7071d4c7e42088f7054e4c4298ec00b01214c6e31090c4a6331a3c834531784f209fc21153158a9a151c372531384ee0b2282cc69320b14c463818768a3e70cd48f9530f8ffe1c14682930d8e7a0e640dd8326a617197c6d85309834e07a2983c23d0476069c0f6530588d2134a981c121083d4c062d692ff8d32337a97ec00902194bee47c92f9828a177a97bc83325eb0fac47b52f387664bc633c88dea5df19dc976c47b0b854bae3d588ce93e745a424246a792da27cc35352e980e60c42973c09f0d46177a81ac57120694b960ee832ca5c70e7c46e52e181260cb296fc3b108394b760dd8bbea5b714bc3284c61867a336c0398c6088d711ac26952d984f2107296bc91d11d14b564098d08a5a7042c1ca52d18ffe1cf204cc0dd01313a261db8e8906214b3e1048232a59b19bc46d47d78c8a1f5c47a52cb810218ca867d0cf0b1d4b261cc8310a58f119c25152c58216195a961c209046d4b06233849ea57f119c92952bd8cca339a95dcef300c5425e1739096991311c464488da8f1f229c3c752b981d203ac02b80b2a56f02342e852b58a1a44bc28752b388d21fca958c039133607da957c2f114d64ab61cf8a68a5570b7c44a4e3f879638fa910c8b5244142ae59790aaa553002c04952a784be1fe294fc32b064e04cc94f52a585e20c9c951c3c7079200c2950c2f30e3a0cac19387590eb604cc2ac929f852a00c294ec68f11ea17742b784b8a537229c3fa5295a52a1944329852d0212010494cc25d071e0afc3fa5295a52a097494c864f0a5a0e440ae8040a5331fcc32b8585252f04240205295872a193c3fc5151a19217742f1883f113e16bc2d89150a5270d441a9801ca5230f0c0818134a51f18b400e85089eff0d347bf8ce914994a3638e875c9aab16cc6aa502f85e24502751c8b9098e2f6c8118ed3014e40ba2ffc5a10f6622e4263860b1d464a3c946929109460f8c2ac9293252a010435a86f7029a17fa94ac8530d62161a949c8550f1e0abc44b52918f66131c305928d11722f6c6c9815b0d620104665800f00ae1742947c7b3098e182c2d0928d0a1a22e438b845719161e3442a80410d6a17fc05480ab003a07f4007528d91723b4c2fb885521a54a2e3448e450b86120423f90f511f23fe436e81410556391a796c64d0c8a050408d8f2ca51323a447283cf187538167028820a50f17543aa832ca50b168430b86f4a507129c2588a710c0617da940c7b524ff07fc3c44d119012344293ec93924fa111c0bc8030a4fb24e416e8444a4f70e941da83f9133a255a93ccfb30dba1b7c2c5811f134949de2028912a4eb100c4885273924a303a938c71b24df1c74007526d926a0b7c44e526b8db2107a934c2f305ea003a933c8f7185e04ec14f8b3099e70bd438f88a905e6003c1788cf308d21e1c3c892658f6a080a931c5a1127a1bfa930c54b24bf00a44ff880ca4bb1ccc88d514da29a194a4eac51b13aa261292dc16f24b319c436f52578266024284ac4512129495645288db1d021154339866f1cc1494e2ac849ea4a31a6447a524f8c3e0242926c5510a61492e1a1906ca49304b40865247850a0982922c12f08912dd65ba832ca4871c7c45a8790a4830ca4196835103d148fe45c8790a47b24744724b47890211e45a3523b83161bea91cc71f10921e2a91ac703246248bc9199234a46f16843d98508a45f2efc4f1922ea46b3f04598821304f22d4a919c1f5200a1da2918c1c7245f06fc5a4522d8b4a171c0e4922b08f20c3418888a105d245ec39e894904fe256a915c1c305ce0c3290cc7c9243148a63118f52a44f01cc90152258f962352911c71f10be45ba910c85b1221487e34c8fa0a43b004c7e791db09c5486e43786faa4071e9490152198c46233290bc3ab03960c4290ac4b1242716b434285dca4231afc2fd4c7d98fa0fea907c09f0d363f72906c799096211fc81051f5802647d2905c69f11f101be1db806f062148260c0844aa40f19942e15205888e223422152038392456c4508bc0a40320d447b51ff8b120b0c44b51fd88ea1c1c39f51fb8b1214228fcc599112547de0b880bea3eb12ac27151f38cde46b44518ce6a3e3186449188d0a3df) (q (ReplayFast.packedGroup 6 0x4f02a82c7952621540e17c8396aa03078c1a4832ea9ff1c5c2fe85fb0b0211aaa7ec1670dbe051c06154fb83ea53e641c8768a1db07cc87650fb927a43eaa7bc2df0f6a08eaa7ac47f19fe4e165e08ffd0b924e142e154f3a29a371432b54f1a4d20cb2a77c5d500ca0c2aa76c89911260ab414187c105c153ae69685c30b4e2b5aa74c4890a12153c237547580622ee4a3a53a383aa4e8a652c5a11949539e3e09414a9cb185c82554e385da2292a70c5f714e1537e42d8916a9bb49a445654db91560caaa57c71703fa52baa6cc7170f0e1e443d78202a9af1c5c3d781d7175d535617a82f32969534e30492b6a9a3077c19754cf815201028e1c16f02e2470aa66c08d2391532e0538600a9931c5c3d787889ec303bc7b054c78ffa1fd47854ea38f663a8aa62c91b28b5530e3598d90a88f1c5ca2354c192fe03d25bec85916f94f1e30293c6a97f26b499454bd83862502a5dc6e90b99460635b9180a9730b4c119548380821324a4151c590a24712a5bc52f0fe552d6266800ea9670ebc20f54b182e22bfaa57c7af0f1952b63918ba70f2152ae2668790a9530ac444c4b9d8b0a05745ce54a7928211cc03d502582d64092a52c89b11260a3c17054a39326256aa50c85112522452a4fc52f27e552762678040a93704c40c55499808a028aa4bc65f0dbd476e27191db09cd525600e850ca92700c424d85cca9232ae45608d051579523e6f78093005607a2a46c34500260302a45c57509a1522630d85d0a90f07741955485804218ac07354839bd21802a40c4c30bf14f8635793e0a8ff213ca3ec2d5112d51ee179800ea3431fdc3f981b704c145fe41e91a0a1a345fc8685479880a2442a3bc5a50bc151d604483289aa31a3c33788df1aa23132a39c6650c9551c601891b7911a21fc14b4f898b4e3e225acc6530ca2040c5ac508d875e46dc20f8b3b19ba09e49338121211951be4f8900ca8db24e46ea546b9166181c2fb5469879a3a2aa33ca1328cb0d0c53551198dfe446437a54638c3a1f246d9538d8cb64e328f8c34d23e151861bc837505d60bb41d483a71691517e0eb875aa8bb0754193545b91d231b44724f838f123e0c3c6545990ae0102a2bc25b008151560ae86b71bad514e3c887890f5a1342a28c8671221513e41e89a4a89b222c37c544b87860f040185449931605d2a23c7ad194151165b688eca887246c9445441864e353c196543f92664a22a1ec8f7185e335a96cc27f25b109d613d8274a877094c1c75439909a50de4278040969b2d343f987f905722134020543581024cd2a19d43314821e7458054338f2a1e8c5215431960e1e8c524542f84fe4632a16c5a5114950ae3ca81cb177e09fc18454298f66214c262878aa84f1c0c3ca873aa84b204c3fb542383aa003a968c70525a1508614881eca83f0cd4798541d8d8601026dfc6830d0a36fc489541b928a2d4c1738f9aa8331ffc6dd54178ab21752a0ac1e322421d6c2ac929ea82717cc7795411926e3752a07c08906963b3a08ec5a50b8a1b7c82d811d016e05cc03b940d92e22622a05c68f0b4a19bc68b8e810dbe339c7fc88f902760aac800504d8dba413486754098cde36c2a03c71b001d501641087f4a8070f3c1e6837d0062149c32a521b90da486aa00c57f0ca14ffe2fd93fd80ae02b29fdc407071e0ae448b4e9382ba3a4a7dfc4871f7e1b8a9fcc4af0b1613929fbc8a911561e3476982bd04054fd62e885d50c2e127a9f9c7f90fe60ae413053ed8fe64fb43fb53f1914e24243f953ef90963bec3fb891127db1c9c9f5c2b704c1381670288e4a7d324c47a153e7852600c26d5c8af1b5548961ab893924494f962bd84690a614f8e006852b04c54f86293803101fa194a5e8c7bb17a14f7e17b800ea7bb219c48b528b8cb6169c945538782a64e1a9edc6f9110a1bda9ecc70319c94f5e06393d5825e062a9e9c27f24bd4f463d48788a79f199446d53cd8f4211fc27053cb8e0a34143ff8db1107a1cf4688812704f625345a989eb16621a5434f867aa793040c1ca53c7898617da9e2c83514c14dc63e69370a78724f495553c183121bf28ccc64b0c8a050c8cc53bf810a018a9dec7cd11394eee2028dd6815702ac00753b98ffa162444953b79136162436e53b5845a00729d9c35b1d3d4ec62b99070a75f029400753ad830201029d5c1810df14ea684c8a4ea74f0a0c17053a58dde061c746889880a7014c07a53a383fa08e29d0c60d0bed4e7e2c08c44a73b0a441c7539b92ae25ac12345e58d4623e40a285e4a73320d4628539791f223d432282ab0ad6335a9cac52f09a14e4e2d086230de94e46258938f8f2e31429c6c6850db94e2e54781c914654e261998a30a70f0174086537592264dd448751f3959a297c57b8aa723e62892736ce6d1592199457353858b52070c5a5538384b20e3a9c0c3e30ca147de039833523ed4dfe09983e8a6fb1b14430890ea6f7218c488537989b24dde285850d0aaa128a9bac15917594dce00d823ca6e3006c11d536f857a01029b6ca6b21fe284a93dc3af24f50e8e17e83a2a3530ce48d45143867a336a08ac2fd0229403e3d5900e9dcb1f4c7724f179006450a3c7c8a71e2d1e2e3c7878aa4f70edc93d43a384160e8a8d6c2e5220104564788114a3130b948c4500f88ae403a87fc33523593e6e1998f9a93c7) (ReplayFast.packedGroup 6 0x1e4cac5889928e2231c21483292b761ed4aa888f911ee553c0dd82330022007c304953b106a2af45e58adeab7742645498a8f152e2a545198a4f2b731ffc6b655b7962a20d458755b5ab162264463893eab1353cc0aa95890d82243448286ad2b1652a402055af869e0ca2ac5c4f90aaa168aac4c43529e6055476386510aa21194ac55521911a1f3449481eb07c20a5a21ac43507c65624a9088e5120a56bcabe8935082156ce5848b170e0a351aac4d5af2b660fac23887932b124e02ad7c43507c60fac20386570ca20df447695ae96532ca453e55af88e256463419590886b10d4ad755b387c655f485955af87c655f420983e321672cfc0204435886a42cc472842911d9569e49a8898a1670f8c328843521661032abdd24911d942ce48288e4886b0f8c32b84350ca13b1e02c9564886b00ec763850109fa0ac415f803f2b5255ec1f58899120a1ecc3e687c91b92554cad8958328e210d421486d12b5e17f445495a72a8642648598a4eab5f0174ad79086ab63241420655afaaca03aaad6c5fd0da156ae5848ad515862c745888eeb1b753b1e25084a500163b1aad4c4f90aaa1292ad3cdc908e21e4c3e884f928e20c9c0dd95a58e7e29daac9c02d005e0f92abdc4ed08c61282695cd2b2b320104ac9957aab472a941d78a5cab43076414b557baaf634ac6e286512b320104203955eab3723e477355918f26561aabdcd2b2af6566402082b7057e564438e849909361fd46e2865100820facacd959f8d063d7aacec5e709a1566e15882bf120a1ab42d18898ab3305746fc557faa9e55faacbc1870061565630c86d0ab235644ac9c7272b09564601d957b001a0024a79810d2aca00b4ac5d579093d55ee695800d2af6562c38e87532b220104084815d0caa37142939574ab230bdc15d958f84b206e2ac6c4090081562eabd8d2b08e20f8c328815d0082101cac588ed06fa195aac5c79307d64a9cac4c6832b0f23e4aa8557f9612548c58b557baafe1efcabd5585857e0adc3fa557b801a128c1f1802d2af5560e49e8898aaa7554c58d558185620afc4828898aaff003424e802d0aa255eeabd957d82ba055432a557b8012043432b50b3822a2a5c5198a8f21662a4aab2c12b021934ae01e8d2b007e5594209556da1322a5a68acae5162234545615565aaca34ac01f803d00121b045a08651229a147c2bf810d005604ac132956d2af313f42e8557785ca3192ab6c00d093e1d4cab6533f916a4cfc3c8556d8e3a1f043d495351152243c494840aaacb0034ab2956d0a3e55d63df849caae71c2c3b455718b4a29c2ab7cacf0e162b32ab6cd2b007e00f459f8412aad72fa4476556995121694543556789fa13b42fb55659a5600fc01e800d0012128c1f1802d021a558c2095527aa4e2b2aab1c6c10ca934ae01f82f7229a0e24695871d0ea61f043d495349a57003469587c9093e154459f95618ca2557e341955d87d63d7aaadc03f007a1042aaccdc92a3d555e5818adb16022ae4a9bc4b11a31547e39f8ee514c207245224d2baa3e45341be88ed1a5615f4953879308e254dcaa886832aab0fac47c5471885e10ac44c53c786964502695d51f229a0df4476953702060e2400683eb08e21e4c328851f0af614b42bf8573093e00c427e87b30f9a34ac37a9471037607646e4954f2a8542ce3ff91629a5700c4006849f11da0bdc23893c711da0bdc1f585d121660b7445d8d2b052d42ce49f889905860a2caa890b32aa63c9caaa8b1524022c3aaaac8f72a9a3b94554908d14c142ce04692a5066242caaa9cb1324022c32859d0b3240254ec47c50b395522be48598a26aaa33b9c58e53c79b9200fc01e800907d64f1c2fc85d1114e02b4103808d0372550c0dd954f9b9223dc39f954d960620d45805537a29a040c01e800d0d822cfc28f857b0ae6127c27e85010f9a35f4a9b9541924e1bd2a9bc0310802063c2e88d4f25722f5c0ec92a4aa3f0034a8f87c90f7a1282a8fd5410e3a1ea4a8f95370d760bdca945531963a2b54a988afeaa6f550400687bf093a15443d487c10ea61c7417b803f2a6e1952a97cb1b163a2abc5338f272965547e3df86c110ae54bca8f5541801a128c1f184a1005a1ecc3e69540aa972c4c6898b0c9a8f351c5335549807e54d2a05d40b161d550eaa18b1caa834a9c32b865106fa1a0c35d86c12a81351e5258d471611550617b800907d623b4aa488bb1a565502aa4cdc914fe23e4aa1554785c2551649f8898a8172bdc5668a5f15ba3544a0555439636292c5848eeb22c6299aaa0c03f007a0cb404990ef082154fe1a88326aa7b2c74571868f15f954aea958adaaa772bdc3478adcaa731c8c5d15537871254d610381b89b933724581870b160154ce5728aff23d22b52a98c66f0b8554be3a9871d05ee00fc00688ad0ca2194c45c851f071212740dc87c7040d54b6570868f15f51de63bc81b8aa571a3c57a5529917622b2a93c66f15e95496193832d069e024aa91c7050e7d548632a837d11d9547e3a9871d05ee003424e85510aaa19542c3838909aa1dec0dc551d9676236c54e951b8cde2a8a624c8b5189154661e78030aa2f155424e5515917217f2a89c7fd11b5544635f8040aa1f00c42938efaaa1b0bc43fa88151d1a4f2695193c8aa170aec208550982a601740595507961e199457553c1927a))))) (q (q (q (ReplayFast.packedGroup 6 0x59a43e684fd14fe1e4c45687010e4e59d4b3c95ff092a17440188ec72a421fc432b55ff88e20f8c3fb8657047e03b4b3596432cde57fab3cd6792cfb1744b3dc087001d59e625183e3005e564c32b81e92cef3b1c1965675805a128c2e89671810a003ab34c2fb0ee259a442590ad093e1284b2787d10fe61fdc32b918b005a00bc35686bd114e22ac11f80ed1d8e4fbc2e889290c66564cad79670ace72b8c5878cdf158159c6b358a692cdf0ddcafb8a7eacdb250485f566b9bc22932b34c7b30e3e48848568edcaccf2b7c57c9641189959960e48a30acc753cc2e8964982ae3b1a3b8d65b2c921a0c3b88cbb2cc33bbc540565f906a3b94587565d96522932b2dc4712cb31e4cb2bca7f2cab29dc53d8f0b1dc5594e5478a932afe548ab28ca8f07de2a92b27d0ad0ca1593654b83ef1559592e41a8d72ac832a4c1f78aa8ac730724532477196b658e427e84f92a8213b4b0b82fb0ee224a4b248b7310b2570616b8898aa831ab4aa047718ee21e4cb2486c32b8229fc2389640ac934e04b23c651258e00f46e256458e5206dc02081b310b2244444682c0ac872a3c52e82e52bee0ddab20d63d1dca58fe5658adb2a4e34b2b1ecde32c772b3c9b58af8ac730bec3b890ad093e1f4401685550cae2cfc8c58651021a010442c82d5113223fc6a55637960e2b045878b1915c612c470447718f6622d442890ad093e244448b802d005e195c44686c30d8204346cd80090082099c1608771115958d6af888df1b62378ab19c34d065158c63e484a4ac5f1aac2c3561985e25862af0c7bd2bc158b615b82b1052d577e23384650ff2561459783890cb20574aef562b917217da5b8c40716e158a65528cdd14b9589e2c38040ac4b1f043e6849eac472b7c3478af8ac4322e4b0fcb6911593fae7f58adaac3b29fc47b88f9185e236c46f93c5076e29ec900944f0d2a2bdaa27c805289d586e84385f8ac330bdc0f54ea58d82218475256178d7a35f2855c2f1215558560ac8040ac27240445656118f8257eab07cd171511583645d95f89263306454e482f926220bab04cacf2c122b52b05cad31a5a2b8ab04d2011599243601e890cac0f2ee4a805605857e243ab01cab7214e2bdab00ca872ad2170aaffd57f0e7d57f6afc95fba13229a2afccd7b1dbe003aafbc3a5073e2942afac063001d57ce7938ecd155557c65478c19154957be5dc8328a9530afca5455eb927243c2af0c7c9093d351e38087911b9134ae46f8afd155a492c515490d807e104a17dcd2b05f624346a387450ea65614af084932b3257acaf6d5d1001d57ae5ac865304ae0df43fa95e390ee0a5aaf0c2fb1a8e1d14ac2890d1a56578c0ae95d12bc2579e246800eabc3578c48682fb12125782af1d5751a8d42ae951832c9a8f578cacc890d2bce351cae882fb1a5642ac245800ea15742b4af04d47abce1a0c48682fb1a560fac23882bf080e0adcac290ab2bba1c04455810b0a4e42b41ca92a30f261f3447c8d46abd32dec00755e79a560bec4868b7b2bcb4b6c00755e3921a0bec1f186512bc32e74aee55df8b0a0102aeec7f70712195a855c2bf165e003a486d0ab2b320bec3a295850826566417d90ab0e8a561469595dd1df2241448686ad0fea562c130828311315776ac295db9d6a0102aecc9092bb21272855d0ab2b32104c17d9599215656065a08040a58f194432990ad1d8e55e2855cd2b05f64b1cacc803f057e5614aea8b2f2156229c00784fd09da13e42e88ec700ae194c5e395810da20ac415f958308194b1e1f1957d2baa01043288ef90b0a4b1c01793ecabb300bc9f955d5857e3c749f650b3a9e610d6085800e85f734ac21a875305f65754ae490b32bae57445e5800f0922195c1c4837d020600c416e8296abaf2dec5e58650a16742ccae48410abab00fc15b82b11b8a4b1432b800f06fa040c24895ceaba301042be92c4a167101c5b984072b922dec5e590b2ab972ee46a9c2f51aa5558655e8a4516162b7cae58a26a1c7480454882e5074a438c8b951538c0217dc30a908685f70becae48413007e3714ab049098aa2119424e42fba2a610d469595d1093653cc17d8909121624043288dc50ae62f2c08095d3a1e200c217dd5c91d8e454c21a87530e8a34acac488ad0d82243435680612b160bec5dc9471065d574620187452ba2242cabac6510aa21194aba55d1ab922dc4ac45153a2a61032ae7c297006157368058a2aab9712c48105153a2a62434ae486c10d5a562c48294a90815572601e8dc52af9571eae188f72b224f14ae2908d152d5716172839b06e5570e56a8a99162e2b945888a6705ca1c2ca1655bba1322a62ad8c39b228556465549201154d454e329865102aa454c6e25589915a194c3288061179510d621a8d2b29e6042c5e5865106fa23b4acc83eb08e2564420390b2979711940074435886a56645e588ed29e6239476384290ba213f485695b10ca155fe9c58a4ea78b4f1452f4bcb886a5664ac48413057e56ec5e582b12b8548fe2588c5097975714ac484352b320fac2388793082600fc15f82bb056256ecac586d128e2226449c95c709fa172c2f386091796007c455923f0fa208cc0dd957eab8f5664ae055c5ab121032ae1d5bf2b8353cc76385d0ab7f1b9c3748898ab7b3b1ca7955bb807e4d62aa7c46309a12f2e27e83eb08e2) (ReplayFast.packedGroup 6 0x9943a996972b165b5264ec5010e8a57648f3849b04ca1ea43e087bf0ea60becb66958b2dae32743f686530d7e22ecafe4c9dad9a00ec1038e8f23ce134c3c9883310ee21cc3f796d9020e054c0a596c9001e112c5dc81b906c642644548c9d151a583c54c56d78f821ea401d82072d9a3a3c3df8793127e5b3c41988770fde5b5cb6cc6530d061afcb5e56d7820e5b2400783e105e606e2b6ad437127e5b3ab68d6d121e20a1c16e96d38dde1122b68c2612d0a0b5cadf85d0ad2f479ca1b9696ad0f5ab4b438f02ad2f479cafc87f50082003cb4b82ad04a21744adf8f030202194ab67d4ed0fe95a0eb418d732c1e2a32b66c6af0ca61fb40a588732d9721d437d55d98a021efc3a289092bb21fcc3fc884d1d1e515ab64c7ed01fa1fbcae756c780625b160459488a3cf14b48f342cf84a20b3c14b56c3a8ae06e2b60ca8d0d1e2a22b5fca67066e2abab5ec8f516222b948658ac2ad7752241b256b98a5a1aac328426596b60992b5bc6530cae1b046e24265a3160992124c37706e60a8c124518b8d8600f48c586530aa2371442587ec84cb0bec13286ad20934124328557580820404b468030aacf0ebc54150498d5a249cb1e8e9990962452132d56704ca2d04ac585010ea61d1442595f90fea3a64824865311fe2264a7682dd05ae0982824c84b2bf25ab4b578f029d33099428087451096559c5a095f909321f043a982fb115a478c71989110d0624a4007804305ea0104b468a7f1e06044c53e8f2714e229b45188a6914ea29348278fb32bee412236bc12d1d310996280956709321f0401094f31d8e17443a9874505f6099435e86c10c66562c36b88a911fe241ca8488992d6e55d416b8b72ad6f3c0c1688040aaeb04b4094832d28f70d7c07046d78f82008476388ad1b36018409681292a12038436b8929089221dc48846d7a8f60d7a132c4990f821ea4a7980ed0ea61d1423887930ca25a246e2963d115222dc01f855d1252081c1328f03021a00240218269236e0e6453f88df0dae227c4518a710b5e29b45188a6914f229ac1b984b10ed60fb47e046d794e255d453a86d72d6b29b466f8a78aaeb29b48538a78aacf559c35695750a015ace3378a74ad532b345628cdf1561559e280956716825aa2922c13324895ac60418bbaad5f5a3402056ad8202003ab55cad90cde2b126aecd5d0ca15aa63a287bf109657e4aec42659b8a00fc015810104ca06e45e556a7888a11241aa8e30ac7b3714acb86c11229559eab385010ea61d143df87a90f82242424e862b0042194432b967f005a155436080411b364e1c42c88ad11fe226416b9593031e0cb40718a7f2c7a5a96b3591f3179a55c6ab88a6eaacf1af445b86512ace2422b51d4a303995a862e381250b855a7e0208eff001d5a761b28d3cad3719bc57b569986920caab4bd6950a4e57e43fa82512d095a563f982b90ff15a4e19e8a12ad1f074c0dc568d90c609443fa568b820e003aa6fc8b529bd5a2648b95970ca15a060ef8326acf31aa42fb5663a2e6296a114c32904520cb2b23c6a9117556b6b319646ab2f15fc6e24771850e0cb2280c50116b61dc43e6964f19765a423b8c7712cd213b427e850116b63d4447688731266565c24a95a5a26e57eaacbc4a307c600b401786510cae3a3c3f991a11dd20174453803f2b59548647a8a710d1e29d2280c5012a421dc423895971d1e149c1f190ad2c4a13f43d995a510ee1fbcb3a968d2b421742b3ac18124c556860478087177200c4ad0800eab4b1dc4acb8e8f215a1ecc27e85272c4a0f8ca909678ab2f1404a90877108e21e4cacb96250f9a0b7c016802f0aa21284b2786572cfe03b477485d1001250e4adf93f30fee1c0411f900d04c200fc3688609003e56940dd8233069259ac53f8a6906ee0e9452655b5874a0ddaacbc77128721dc4b3484f909da13f428095212b6a125496385d12cfe14b4afc960d0fea229cb3a86d1127a498c8789596aceb17f4b21c057001d58362e8967f0a5a5a24afcc72728ae1fd2adac4a307c600b401786510cae1fcc3fb8ee900ba229c39382610bfa00fc16b95830da11406a9087710a0258943e6802d005e1544250964f0cae59fc7478ee9001250e43fb82610ba200fc16a95bf2b69353e747852700761fb4329815b0d5e018cb2195468fdb03f408396808a0354843b896690f6613b428084fd2cea5a2c4198e8f07c61fb42e88d4f2bf21a0c35786bf2c1a5a3aafcc653025601649c3814b0bf203a445d95f901215a2eb3a87712cd21ecc27c84fd2a425a2c24a9679acf21742b45c03b09460f8c01786510d5e551ab3ac77128721dc4b3487b32a4213f417d9693092a1744b3f852d2d161c9c3f896750082081401882d105815a4e1f186512d231a0cb30568fa13223d454c5683955e2a7c68b8aa2acf311c4b3c86af2d065a3684c8a8f146655fc8318a90ad171fd4a2b9689ad0a5a1e1288040ad0b59c40185683811e021cb40d643006159fe32896490cad59a685687d1109234eaa90c77110960bec5a0966909f25484494891511321b0c8825521acd21f3427c84fd0ee2212ca9088a70fe61fd429383e30ba259e447f8899055a4e9ab3cc653163e0164b21cfe1001d5486b3484fd05f61dc442589112a4222ac76e87f507c606d42e895ff80b6003aa90c2fb0ee2478c361884b1222)) (q (ReplayFast.packedGroup 6 0x58e2b86c5810b0a1e42b84c2f70e46563c1008040adff094c0dc56d784420b02b1cd63914914d1649e8eac9a1729ec5388d5914d9230eb5a8a708ee7097c1cb422f9a160994178822f0ee6230c27e85cb1196230424f832b115a00bc0d687cb03d1230e11787b11a16174404392b704ca08bc3b987c9215a593c32b93451186003a9a2c8b30d76134c84385fc918708bc23882651a16316c3b992b70f9242b495387cb0f2629dcab08ee514fd1dce17887450ea6126c45688c3254908be1328c5b1a1611c4b6b84fd0b965c54856849f2c9e4b1401785552e1208bc0078e8f18b60bc439195a5115a4d0431987730da200fca11954703aa4d12a11c2f1077e4f1a117c2f10fa25bfca1187d10d061e4c1959699268a08bc31986bd2a8a5b6caa857099a165b5c27e82650b965c54b27849f0aaa00bc8568e8f18b60bc423887932dce5c243da96692e1a07a469e832d077e0d92b86c7232e1a06ecb2a8b072a462c52b84c2fb1a160994b6b84fd0b965c541788603215a4b14b2786ab0d063a3c62d84710f261f44b8488bb115a003c9538041036606dcaa882d52e335b6c16057158ea65c4e24d90aaadaf099462d8d0b05f611c42e8808f010e5b5c3d497190f6a59a4b2c56d79a161744043800f04ca342c17d8c5b256e174404780872dae5c4cb8a85510ca2195c7188495003e1f44747855505e20754b8e92a7167e1aec2c2971f18d20c9c1179544ae3f1e4cb87971b87325c5e78588dcae2b0bc4b8a571385e21d143a9849b1e064a8cb8956d79a161744043808f256e099417d97172e361ecc856849f2c9e3a3c2aa800f0d565b5c020888d05ae4462b8dc5d12e2e021c95b971b215a1f4400f964f1d1e1aac007971d85e20754020825903f60b541c7832104655c6e2e88087011e5c6617884952e295c5e043808f05e2126cb8ad2a300625c4e1c78253001d5696ad28650ae230cb406e8326ae1f2c745878ae3162a54dc560570d8d561ba4b81570b807e081ab84c6ad0ca15c163378aceadaf0bc439180410402096416087731159342e685826505f65b5c3c99704ae0f553447a5705a58a003c62d92a708e2595ab81c0412b1e3c041578898ae031cfcb1f56fd91fe22b2b1fd63f160d5be698f89a49a171ef43a98fc31a15563eac78040ade35a540204d0b8ea61d1413282fb2dae4b1462d82f108e21efc3e0849d005a00bc2aa92e12df25bf4b808d0b0ca21aecb7888691e02003ab78c93f29da551c44c96f1001d342ea988d0b2dc55c0696296ffa54e003ab7ec26505e20becb6b92c50ea61efc24e802d25c25be43a295c72a514b8617883bf21de4b82b7cd18b0f7e12742aa87530e8a099496288ad0ca2241c36088ff001e2264a7680412de30abc0dc56df9096543ab6bc2f10aa20f8c9518753071e30ac855810b163e094c5e5426584ca1ec4b7c82652dbe5b5cb7887c92bc242b4016802f2df6181c46086510cae3a3c77486d10012352c01f884d2df93b8601f8ee0accf5a0cb338eef106a54eab7ec2610fed5beeb3f85d0adf30994b6f86190ba25b5c3e490ad2cfd5bdeb3f94f31b8a5bd601e8ec6ade30becb788264ade72c045218aa71e46297ab78c8af1242478c5c9cb9312215b7e13296d70f921282b6bc7bd04c95b26b4d8accad7b5aac571569bad362c3ab43c32d064e0d4c0495175915e248c8ba55c391be29faaded18f24f1562654e8d2d153d559e55b8ad915ee356457c545982fa0d8a684c85928b1327646f95f7149e33745414501abee559c52742658a021ea413295890a0232744768d092b7a126c89b9610ab7b1efc48496d7150156962f488ac9a13342464e55898a02099464e87c111ca23b43a289331dba1544ad252839f821daa64ec2650a021d4c3a28793193a5a1c3df87a90f82570c94195bd2bf629e49418a8114f620d424d94d311ea1a0cac48a691a32387c5de8bbb094e4ff42fc528395024a0cb4bca792d2e29ea941ca81117629e453d8d19106a5af453686832505570e28087c10f521efc64e82650ea6570cb6489092daf342cb0756d59c9229eab64c4711212571cadd92692da9571e3548650ab87140413287a9193a11c454095c32d925b82ae1cc9d0a021ea43e082650f7e12742aa89092d0e5b5cae3893d1d5a1a0c35595c2ab8f2a0453e8a691e4a5b4470e865501da571ab6bc2650a021efc540849d0aaa5a1cb6b893d1d5a1a0c35596deadaf127448487530e8a564cb6b564b95ee2a34b258aa2addf051459856d5963a2b5457f866f0b925b5446f56ed911e112ab75c83518e95ba654283ef15355b9e30d92b6adcb048421156e391ea5b8441a8b0f15ba2b348f48af6adc32c5456f8af923d22b3ab1dd63b106a2c3c566936b15ed58eeb1d8b14ab87570cb6fc04105ae5b76ac196db906623d2b6cc8f92c8220d4a9655bdab7a4512b6bceef0d061954b3b958991520bccac44fcf8a8a3f3ab6ac39900ca0cb2b68c6831ddd017602e800ead0f3274b4356c994f25a5e41a9520ad0f00f46e28e8eac1f23d4b06ca792bfb20d453d55d9952e2a343378a86aa634024a98552d95220fbc5535437aa5a2c6a804d00915a9327613285010ea61d1417d87c12bb2126c8f38c9d2bfa50dc3fa95f92d0e194cb0791e70da250dc3fa960d0bd222b493495faac1f24f4b6855fd993a14043a295d923ce) (q (ReplayFast.packedGroup 6 0x5866248855d96d623b2166c22f08ca195c081846704ca157435e86ad1d1e1b04020958b2c32118c17d84710f26216416687b5116a1e4415a963b26820bc4b8e96e0ac771ed460584650cae040c233848f00622d341c09340969b2d348db42cdac321a0c23384710f2637241669701037658ec24496dd2dc72b8c56985a52ce55b76b1f96479dca5782b1dc8590062093c16888992c760a5a166d61910b2119c245848f0fa200c416688992a9258ee47f8381115958662488031049e1d4c42c82d111320a5c47f83810e8950ee951838e969b58641c7455d845e119423382651d1e195c2ae8b4d0f52596a5a6c10305f650ec1c1963b0f2611c43418b4cac772234439800d08e2124c3e095312c4b0104af6c2050581578e5808ab92b4b2b6c69b8acaa87750ec23887932b49578655e8acf161634dc56f55959a4e29b2ac3c8d90b91552612796d7052d50ee238875309261244a9880310082093c8db455d845e119423382650cae3a3c23887930aba595a9c1c5770b0a22625a6d60f2b811576081868308e21d4c24987a9092200c4a988041049e0b4414b83810e8a591cac5889909f320cc47a8a8084cb3a3c8f396f0845f13e45a684f919f609942ae8f3d1d1e13e4117918b8d8236bc02047458e8a22b26d7c8af124237ca117c55d04ca08bc27c8daf07325c8c79e865707060e040818e8f258a1a0c23887930f7a1f243e587b12bc21284ae0802f0aaa0fa40f78939231600fc35d9535114e3d7453f88dd11ea55343ff9560a31724e4b8188a71eba02442e88ddb2b2936be2ae84f904ca0bec6d795d72e4e0bdca1d4daf9e7a4b147478d4f0d82003c17b93830081353e34187b119ef29e4b6a8a808abb13e42ae8b4d8ca21544af0455d85f60994aa4855c8ef336bc3fc455d89f21ef413287c9215a59a227cc2fb04ca157467b95492b0e2d3417d82650aba33dcaa4918b0ef21f4427c8d4eaa934a9c32787729a9f353cb348d9d9156193c6ce4d4fa26a15445b69549226a193c5b3839704ae09743f78031078604cc0078d4f2ba12d362ae826505f6390c5a65587ac4a1544b344e4385ee390a5a6ccf70aba099417d8b4caa9342cc0074b4d969a193c5b38390a31733dc2ae826505f6462c5a6864f2a872da41c84b4da58a3a3c5a6518b8e8a33dc2ae826505f644d42a8864f0ee644d43278b67072e462c12b815b001e00c40998062a31744d4327839704ba57b289ac65707061fe23b9c2f70ee542ce36182f9021646e4ae84cf78ca21544b128cf70aba09945ac82570ca60424328852d05f642cc1c78c632c32578a859cb7b171e0a4400787271e263c040204cf784ca15745ac82570e8a1fd43a995e30aba0994328852d0ca604245ac82570e8a1fd49b7875316f62e3cb7f800e8abb1de48c590b3032a55246e48265045e0bec23887932c761a0c79e86571d1e550c46b958704161f34b12853911da32ec89a8399070650fc439888d1a2a01042ae86bb19ee5b745898aab161a554c1f883f32562344ab6ecdc911f2555c39f873b04fa23d49b1d3c505565afc41a8aa9101e0fcc9b156bf95ee2a9c19b83f312c626944d395b382de4ca267bcb1b155e5afc67b4d1583f60b0267bcac316221a0c5728d151c2e413c66f829b00a233daac3d63b0ef2462caa4822f0f261a0c23895872b6556f65898e491619561e6e488f52e0e4f1439f81c92aa3290c41a8a44aa870994b1d8f3d1d1e1a0c3bc918b21660bdc0ca954905f611c43c995430f9a5b741c7825900821aec35595512b0e5c3cb718dc92aae23d439d8ee50556202c46c8adf157a56f457c56ddaa8658942aa802f2a921f348c5822f04ca58ec79e865702063a3c34187792166065417d84710f260e641c183e905be5704b6e86bb008207ecb8c56ddab825b74b8796e391ba555c3ff880b16162b7c55e8af91c2e413c66f90bf00a22502ae0cb09162e3b9458e5543a3165524117963b0ef21e4c6e495430d0611c4ae0563b8ef2099485982f72a920bec23887932e4e094c1c783cd2b4957066e497072a3e58e439f55a594ee29fc7728a7aa31742ccaa4826505f65adc084918b0f9a42b459f804110b209640fd82d50581462e13290b32a921de411782fb0fa213e48c58b5b2d6e040c17b8b7310b209641c7954b07d20b44160889903665bf2aa5c859125257028c5c26505ee0becb449727114e094c9ce918aaa931de4132822f08e21e4c3a287532166002417b87c10f7e00848c59549197650fc4768399079a0f3c78197272292242404b86571d1e0e0c0dc81f12e160bdc368835f2b4a03ac540954b14f2344c5308acf18c2289aaa4c7790e8a1d4c85987c12316099417b88ad05f6552479e86571d1e58ec129838f078222ec17b95c70d76562c49f9702ac77040c79e84711e060bdca98958f2c76394aa98c6830d761aacb719530ac770e6434188bb2b8e2a04b1d88f4a317099417b88ad2316552436086ad11fe562cb81554985ee1944b938dc504a65522b93c6510ca61544b92c103006142ce8598264ae473cf4b34d2c5001d1de63bc87a92cd15c860848396acd31ecc3da9668ae3f0be4456477984ca08bc3d487b30f6a42b424f94f3258a00bc0f7800f05ee1c8cb8f88ed115a0e0c3bc571f8f521e4c11787b508e25c7453d5111966216c4888571d94ee5c56a918ee30ffe) (ReplayFast.packedGroup 6 0x275e352822f13ad3f3e4b189a70595275e3298fbd21511a86352822f0ca62dec32885cd0baa186c5eb8419a4e21d740f281dd2e862c7a0b5c013068a2c2c553816b13ae10648bf89e70cf615247e7441991ee23d41f884190d42259c4cc8f9893af237c46d827f082e23dc617944e8d4b1efc3e0879313ae5d0435292e11502502cba28adf15f21a3caf05745906a346468995672e8e23d42b696bd14762b145598a570d2a3ff42558fc08d4b5d0435292e196f6194432981032e8a4b82b82c4a72e9d1a963528a80971f06f417381f303491a96ba089d70f7e2dec3288653257e2e3c93886a4971f22a41c38b8f0bee180431a80cb01a24812352c79313ae1f0411797410ca60424081865116f61a94456561d8a52003a352ca7f0a2217641b386372c3a1d744f497530062079c28f81a700820ff416b838f05820e6441988dd11ee23d40a496c914ea1a94b82575393d20a440ed838f07fa003cba8c52900815d3e68c8a7aac3b229c454875d13d229fc46f88db073209fc1c783eb2c395d2e70894ecae8f345cab3571dad7a5c72ba0c7bf0f8208bc3c98b7b0ca2194c28881032e825d14938875cae830d9c5408a7d2e1629e4b0788f3029229ec3858a6d1a32344c3f387df095e0a9c0cf8273048e00e44d146a5a3161a92b85cf272e95360e6158395056e098a685c46f001d275e5bd87bf0f82342c4eb93450b3e194c08180312e16079497049d79a162dec3df87c1045e1e4cae38653020654bc4eb82f12e8e360c97049d7ab8e4afc32989d7210e18024ebc8a711521d744eb8a80aa5f183c0c4944c93af194c08481032b8e24f453f89d707d60ff447b88330082166428f95d293af27a432981092b8e14442ec86d506ce18dc1c783990522512c46e81e70a9e147c0d386fb008210ec160883311ee23d40a48a7914f61a963858d131a321f9c403856d05421a944eb89a29a172dec3df87c1045e1e4cba0952f1a160bc4ba4574da40229ea685ca811a162c345688b1916262aac531955315c20fcc1f8903325e64d5c59d4d0b8f26342ab04cc271349342e793974b2c1e29e44798d0aaa5f2dec45388a90eba194432981032e8a06ec4f4973f071e0facaa98f272c125d2c5888b1714962b0c58e8ae514ce4024557952f0e162f54744923319be2cec25890d1027a201c4d2574bab2223dc9e2974b24024234587574ba11a2c52ba0cb7b045e571c32981032e820bc4ba39749a4e222b2ba3c8a70eba5d160f281dd00625d0e291800eae83194c08481030f7e571c95f8b7b0f8208bcba086010bee183c0565741914e22a43ae89e92e7e0e3c1f58a8114fe5d04b2e88f72b224f1496c8b3aae832a04b2e88f72c12564461793c525e652cc53d8b3b0276513ab9fc29107d15c2e49e970b07d60ff41ff8a8111ee20cc878973d8b320102b9dc29107255ce65dc8296ae6f01040848658ae6b2b346968adc9b472c345238b051b46298ab99c85912295cc655583af14c55cbe4598600ae5b3874540547b804251ea87bd0f700615caeb059601ac023064ac45719ae322b7ab94d2a305e25a1a9d0c8b327415c8e5308cdd15515c7652b8cdd153d5c666968aceac5f1664b17570b927a0b74a258449088a06241b15703a1560bc4142943aadfb212c59756a58e161daab3bc39f153158c63de9630859b512c1c9422f845e11941668650abdb57b453256678c424adab2fc6192899544635d9510acb71aacb2cc6af008157ce17888acabdb2b4c5248b07235228aaae0ca75231719bc5375043ae0a2be26a7cd4f1dc629826a7cee31e9229125c9c38f055a111217dcabd148a29845679227144d0b361668cfb05f5230616b844885f708bc232846704ca462c16687c90f621ef4341800b05f6410c46084a5005a3ba4b5b855d2b55230617d822f00161194166846704ca353c8c590430f621ef423887932bda181c46388c11726599cae055ed859a08bc232846704ca462c3de95aca0871f243de89392bda12940169042abdb5bec46586570dae3ba28c5c2cd19f6462aac5cdb114f5462e117846508ce0b34747918b04ca11c454087b10f7a1a0c3c98a7711ea597c53d4d4f845e1abc3558041059a119417d84672d2a353aabdc8a9071d353e8ba8d4e859b08bc23282cd0ca154c69249676a89b513437b43c5852e46dc44786fa859b08bc232800b059a0f1432b8e8f2af5514645a9450878b0f1435686c12b1608bc2328e8f00821af4006846704ca0b3400586571dd200ac1338129249259fc17d954b2cb6216400684710f261d4c24684930f521f04a988911111a57b2a98c0210c5622a4196950914fe0d7c07496a52ac10f1623882fb045e0b34232846704ca5964249800d0016119432b8ee90056099c0948e8f249211c43d4953100820f14af956d995aa2bfc55796198cde3062af9c68315021576b6c88f4878b1f043d482d7089221ccaf642cd859a510c117855d0912119432b8103059a58645b58c5b08ce099474784710f265bf43da88ed070250fc1e2803f1d361b421e2c103078a45241cc80210016025c02086bb0c56542453d80e32be65c0c5828abf15a2291c531922714515c0e53b95232e0229340e48c61141d5c0652a81c914712dae476848f16d55bf6117846508ce0994b78c68319ed5b7647a963b906a29e22aec22f08ca195c081855d0599)))) (q (q (ReplayFast.packedGroup 6 0xe529efd44b0cae1fac297839525a64f7aaa9c7eb072945362f485cc937b0f04144838e8ea305ac3a8879310221f043df882518ae21fc44181032f02512cbbd914d05e242ac59e8e93011e0fac1fe80410d762a044de9552a29b512c081978502ba0ff48a68040af0f236c53f5785888a11240c18362af035decbc090ab254a5e0e0448364af031a0c3fe960f163a5dfe5578b3b14cd5dee0818652ae3b229c8f187bf2e3a1c7438d88ab2ef55df670b8fdd15995dee35686bd0d06003c085839107325d04ae19779ad7a5ddebba976d2d915dd6ab18ac0aedb337cbb4c5a514dd5c7638e871b2e3a2e3436095e8ae3b229c8f186c10d865c74ba5c9292ee55c7638d88ab24e2042c892839107d200b4b12c5332589584e08183e8a3e747cc53796132b8641a4b5e5613aede5c7446f84b12ac72ac43378ab6920705ac117875d12060774ab184070812584cae8d5d116f5584e59f8040aac708bc3ae890303ba079417887bf02d6558c95183bf2c4a222c2ad9613115a23fc3295613a546147c0ee810b02120e0cb09562582d658941cb974b0a9e195ab12c10b02120e0c59f96138f8208140208859001e0b04291888f1ded558e1788d830216040c59f8031001e22b4291846f116e135a481c22f0eba1f040b589e91206079c17b96252ac624a4b9f81032c260e5aab1c1e713d25da4203840106fa2e34170956310ae15cc44c5769834e0bdc1cb810302125cfcbb180410d825da2bb1c85905ae0b02b12c2f72eda5d8a481c7c113d205ac145829103b64b4c1028b3f171a502cb12977502ae240cb0ec2c100812cfeb0e8b3eaeeb27a4a05838f2c4a055c45493832ee737cc02057718d822e12bb7cac109622b8abb6d613071d5dae42b8898aed3215c48a576782125d966848914aec70bdc1ca838f0206101c2008b8d00620b8442b8595113158961c788a923c505ae117816b2c4a1c643ae8c5b11ca1c643e0887313d21fd2b12ca812c4a5b74bb0cb7b24e1589654087c1045e05ac3ae8c5b13d258940ed81a711ca23b44458873111a0f3c018855b0a3e5d741f5837d0ca65d7e34188f8ac4723e4a9d92012c455d7617b839705824a5ab12c7c102d608bc3ae8c5b13d2079c14892d32c4a5b76341960ea5a70be49695625845e05ac3ae943f0f821e4c0f3829111d2222c439800f2dba58941f5975bac1a23dab12c1e7051627a4a0581092c495b762948587094e1324ba78b0b2a765b72bacd2a307215d5e25f846eaeab5cec3ef57538ca61944081852300615cee2888650aa531bec28186f8a3e747cc587540b93d25cec0f3416ba81605ac38c87c1045e5d5417897530d7e54a2a3ac34b28e95d5638c916f23ce3b145a787f90c9e01040ae877316ce0e5aba9c71922de5d1e8f38040ae8b16946b4540b82d61c648b791e727394f064198fe0a73b01049afc1090ca545be427916ea40b183c9e04cb787fe0102352d39d03cd106695f860082d72a0420c87bf0f8208bc3c986a5196e05ac9024fbf87fa23020b5c683137a502c5878a4315762b74ba0868311ea20cc47c85b90c6e1b5435586af2dce17342ea8041144a56fc032834500260b5c832816b018926f617882fd0d060d9c7df86ab0d5e502c5878a4315762c2c5668add0082169414c8c2725de23d447c8fdd07d605148bf896f137a02d49af8679134a201c46e839907622a9c49e834b17254d7e69088df0246011403b49bd95ba3f740a2895d137a259c4cc8a25068a004c1fc8f99204a0b1c4d24cb78d4a10643df87c10f2632dc902cb0d157e2c4ca9b8ae0996f08bc3c9868326be5c3ca058a4315762c2c52f8add11ea23e415583eb196e2bdc4ac813707e617342ea86d1154e18cc06e85770afa035c2ad944b240932de34188f5106623e419d85b90c6e1b5435586af0b9a1754020861b2b7e019451282d7002632dc832816aa81723d447c8c5d106a2af456f8a45209e12c470b940b19bd4d7e9af88f511f257845878abb159a297c56e82ab107616947ee92ef028a5d1433c89a5216b0ed485a57459a42237c03a83b513494d7e47a88352bc11a9620c86830f7e1f0411787930d521aec35f86a505e24d7c2e685d50bd2021cba4535f8f2608bc3e087bf08321a0c35486bb0d7e1a9417e83671f7f23d447c86a1055620ec41a8b0f15762b3457b8da12d364b347d588df0dbe201c4d28169285d1a9653e86a51f7e2c3c5218abb1616297c57b8041053223d44ac88f9028a17342ea860900ca52345124fbf8d4a1cac2dc88f511f2317415593c5106a2c5455e8a4515f236847d985cd0baa18240328a27291a004c65b81451f7e2cc436d8b53207f0ed446f49d7900e2d22352c8f511f20aac9e286a1106a2c3c5668af712b25a6c81f46a191f223d41558b15157a2b3c57c866f26be4b3220cca810d421a943df87c1045e10644eb97418b9a1754046863293af275c5868b1315c22beca27c8351a2d275e3c9970f13ae290c5858a5f2a762b7457b833b11f223d41f5883d12b205141f985df154e228c2e685d529de18cc06e839901ae48124ebc6510a22275c55e8adf148a2be4626868f096240cc70b8cdf209e502e0a2889f0b624a0a4ebc70b106a1f7c40388351a32344c90088052ace5d1c47a82a714ae3a0488544198d4a08bc4eb8b7b08314b860f290aa8833194c32884190ba9) (ReplayFast.packedGroup 6 0x425e2a6873a841b1684bdb8a6f23361e4c98f907b0daa1a0c31b97d511ee30bc41990972fa604ecbee820d068229aa106c6832fba0834bd78a9eafbb168449e97dd102e43c2beec031030e54a2bedc25700615ebebd78a6a841b41ec3c9870309b64bcc210841f16a6255c1cf89cd1f4a3eec45289610092000c25b876b041a1cf446c85c4afb3095c7f08b4f001d5ede40a97cca6070ecc98188dea33720248cd9426af531e4c38187d32fb22994569963906765ea4bd8916324661cfc41f8aad0a9611e4bd797b70d462b8abecc79314de18dc36a907b2faa30bc3818f6d263e136c84b91e114ae5ebc79397d8a3c31c0c7b6907b03924bc439f8b5312ae256c23c89cd1f4a3eec8f08948afb35ebcbebca6b211a2932beac7031eda4c7c47981490ece15b4be9d09718cd5f464098b5904ae0f345a792d3001e1c9c17b8e4323ce45bc1ca97cf82aa0102be6c5270ab54b7e16392dea5e30edc97857cb939e3e92be4c02916a62784598858f02761b8abe3c6170b99350e3c984711a8608babe2cb530b1e19d40b786e0877b2d4c1de8fd916615f0e1429194af833f74a1685a5028a013c2ee8039227226fc17583f8af7f4b343378da120ea50bc46f57bda5e647ba177c2ef14f55eee96c845ea5930d0434a869311e60fc4858806b12ce117c0e3827904fe255410c89ef002d425e3518b31212e2d4a035c69500d5425e33c917b11bd3e9600281f3096e1daa7b6c48110121cea177c2ef14f126e64a689b912ae23d447c883b22fe3dac1f983b8928715a48c842ef928605ac3e88793194a0bbc5184e5da5a23b946d88d051a324c7c900827b0a92049c88542ef9c920bf46e484db0c6e344c68c9201029215b40f981f5106a3da44b38e5d133e273c6b985db05de229272ec1490ada07d401c8967137e273c1fc85db1cba2292177c2ef004e091c7d245db8ada176c22d84b69cbb0bb41b78fc108b22e62177c9af133e0bba652c16b14ed253e49e81891949250e0b58dc90f26253c46b8f6d16062c2c5308a4522c6072419d87fd045e1cfc964854b159e11e4bd88aa9126a250c7c68e5d1525250e19d880f13ee27f44af8075212e250c18657b183920cec39f847922c6152c91997a9107e5edc1f997b0af6f0cec4b189f7101e008ca1582e924695ec696c880f13ee27f44b1895f02760eb420f57a983920cec39f8479246642c43b3876911ea23dc2b681491ed23f0480a91e09edb05ac4a78dc90fa21e4cbd48a4314be2c048b181c906761ff44018801045e4b245668cbb14be290c19d8b0103925bcc7b68a90a5931754476806525913db655397b710765ec447c83f31eda01d41d68310af6320ec41e863711e65eec7b6917d2f615eee09d8695083e2bdc1cc8d06af6f2a9c47a88f702920fc4bdb943f2a755ee60a5812903155ede34186370bb25ec43498af712665ed62d0860b0de95ec663389a500d60b9c7ea57a9929e32ecbd44fd79a3215b46898f1719fe48040a482a7221600e47eb89bf07f15ea641a894f02d61f443c988f50d065ea470c865310fe08bc2e685d50c3e2f5abd4cd1324020a9c41a88f51a3215b47938dc90c6e29dcbd48a2f14a229547b490b107de33fc4cf89af202a2294177c2ef000614643ef87e710060a82bd4c2a7029215b478b97a91472258c01c8cff12ae266c03a922b03ed5ea678b82a70ada0e8c8b181c92f515eae15087e6929f05ac3c9894f082a5eac5878b07162a2924adb8a6511ea54140fa97b11a315eae0b587932f5629eabd9c8f50ece23dc7b48451138a120a92ac7ff1e2e547c9688db11a0a152409382ff24aa415abd8d2010ada05241d18c7eaf5f24f42d0860b0d521bd27cac83f1f295eaebd58a4314be2c04bd6c1c925a15eae41a88f50d065cec53b57a99ed21cfc400899f135e1144150851917315ceeb9d8ba0929f05ac3c98637129d5c2e52f8aa7173e2c024a7d70b1b9229dcb078e1d14f629e453f951f263e4b4447987ff1a2634646d88d0508a2152413d819717421f842b6894f048d5e9e30185ccaf4b026c06157a3897e003abd0c59f00615e7e1a08343141d5e76548883515255e6e04385d482d705ac540579986625e3478656119c3e29a22fac6af0ca505ae2fa874f104605acb0897990e321d740f281dd27e642142939136af3317d4411816b197629a453c8e1d2e9958462fa90f9104605acb084b2d8c3e2cb288bc1e30e32445c3ae578d81120cba871c70d0ecd1d4630084f50bf517d6540874f2f1a438c40887190eba07943a881dd27e614bc2fa88bb2f2f35ec00745f5a7e6149c29785f4af2b023c2ea5793ad5a194a2fac031001e0bd40808083115a018c2fa8652af1725b44f0978a9b330dc447b823f1b315e363a890e310221f043a7978caf230e941728370af1f0cec1a28a10873b07d41ce578d94d21c64bc688f714620e8c526578d90663b143fa578b89c613942a18590a1c72a0487187510f7e1f043a787932f1515061d383a906d215047b5578b94fa29a45188a7914f620d468c8d13240229b46ac84af09560fdc5388fc105da2f342d5804b00a229bca4694cd14251d3e3a7822ea1c71d443e0863721c62c4458d8a992b762c7458b8a4b14ce0b941d286d506760c2c5e68d5f22e63e342de836b2f13153482b50e394fe29a45268a7b21c60e8c51857819d3a)) (q (ReplayFast.packedGroup 6 0x1ff43c98703300e4f7c6a197c4b00f293c8b18a32a7bf040c9ef5579af2a023cabc57e38c2e1bfcbe9c12f0ba15f2653c879302d61f44177806b2f66358c11797e32f8a5f4c5248a3f2f92426451988f511f220cc1f59806af93136c6d0919b263e3174be4826b30135e5401857d382d61f440358d632fc65f4ac03d7b328965fc472188ab05f21fccc02c52f001d5f4e26d87932fbe29fc53a907b233631746d097c8af8b136cbe28a49147e28d4c028a0f165a3c9c47a8a2f107e2104846919b07e65f9c74089a4af8b136cbe98f2711ea20fc42097c5154629445568e81233a443cbe457c591f20fcc598896313ba29fc8cd907b16a65f141d98a5b11be07240928310afa7136c5968c5d11f20facbe997f3233641ecc038aa32ffa2a0ac03cfa1151a2854c02cd3511ea19d4339883f10825f9cbe457e3845e05acbe387d09ac705ac3e882ef00d65ecc6b18a78af672054293859d2adb12542ad4d6385de01ac3418d63102e194c58f87031a8617526b1c22f02d61f44177806b0d0660146b18a3f0d1e3edc51d4f95a3365f9c98f97e09ac708bc381816b0fa20bbc0358683300a136c3c986372fbe5ecc20a8d631f2a23cc858876714fe41ec8cd856d029200e44b389bf139e0fe42ed97fd114a319c17691389f2b23dcbf190992ada293c546907b1d021a547ca57e391ee20ccc044d638d06512cc03883311ee0facbf88d6316d15ece3c997df02d61f44177806b0d06601426d97b3155a2a8c83d919b2fc55ece117816b0fa20bbc0358683300a5eccc0583ef14d1602e1a088f71066602484c956d211a293ac04c6832acb194c96d979b0baa1fb4ab257d9a5460bc41f597f0af671e4cbef870302d61f44177806b0d0660142dc84db2fb20fac47981490ece15b44b389cf0bb6229417197f1254629fc83d919b2f665f8483181c914b55f66177868311ee20ccbec58078d065f665bd97d916b1601630b8653250a5134b5c92db10fe21cc49e8129029608bc0c595f917df173c36cc081001d01ae53c806b02d60bbc3e886d917de29dac00cb6d16bd546684c8a8e97df204c117980109b61e4c96a9519147228fc38188f518ba2104bd8866d0ce24384be4909904d628cc5f78030aa334b54409822f0f265462c01c70322c60d041848f9b20c60eb42a58f66afdf15843b3551994de600426d951911ea2104bf7580190265f02bf7cc5d0e06204cbf797b10cda19c487097c908be071c13f90630b8255ac793831114a15ec636f86dd0276258c4ee858f0902151c39d55198e06204c46b87d32f625f048708a4ca8d35fc4a349518a1c344dc47646d982d629dc51890e100d605ac3e884db0f261b645698ac92336368483d97df18ba5f22bffcc5d1ed623e2bfed0c31ed55fee1d48f6a8db305ac3e887031a860bbc36c88152f83149c2ce855aaa8f003c8f0c05906591b663c9816b0fa2136c03590e10db2551c38188f5108220fc47c97c105de29fc47c83eb233641ec8f097bf14b65fb4bfaca8d2f773dac860c6792181551e38188f5108220fc47c97c1155a2a8c8cd91e12f7d1b66870806b02d60bbc3e884db0f265f7c36c8ad315925f9c8cd8c5d11f20fcc598896313ba5f1236cc415127e23d436c8833005e2054293859d2a8e2264964c2ad0fed4386381806b02d60bbc3e885a12fd64b241988341068a4384bfa86a90d5e1aacbdd50e1953a286c870818924c55eeebdd893d0b4223d447c883307d65fe40c3910508955eee54f80410b4a309c14c8fdd114a23e40a297baafeb1684bf588f510665f7453557bb92ce013c4bc80a0a5930bbc0b587d10b425fac03584db0f265eec35486af0d564b24bfa8a6eaff33a34ae957ed97720bc4bf68b3cafef213c16b83fd274a1122bfad7df0e0623d462e88f910660facbe08a9f008224f416b93a508922b8c8f08bb914ad4b2653786d9882a1c0c3e988f9259241ec36c57bb82d60bbc3e885a12fd601acbdd97f5153a5b6cbee57f58f265f7c38185a12fd623d462e88f910665f7455697f52f822a7abfac8f907d631743c985a12fd6136c2ec91e11dde2944bf9d2a305e25fc61c897ed871e040cbed57bb94de10543c987030b425fac3e997ed20f61b64bdd57ed8f261684bf592c9882a5f7c38187d318ba23e410686d9afa65ec4532420da3365ef2035c16b05de1f44652820d14f228c403583411fed01ae0358a6e817f05c498a86e50a86509a035c7932fbe1c0c96a881309b601ac011802708be071c13c9063043211e496497ef0d261a5491a89630b56254400b80690b8a1b64452804f017d4b2622f870311ae1f4cbd892d925925fb452d406ba5aa01aabf7ccbb15455fb61f78c5b151908361068a78a00b401447b829d054e084abf5c815045e5eda106c20d14615fa698f919b25e65f9cbea895f16a630bc4d68b31059204f421057e790165f2e1d888dc841b0834652816b2f961f42bf2c58f0dc95f2e53f907b23361e4cbef84db2f962b24bf1c6930d2a2cc44b18b5313ba19d42c788df023e1b92be5d07b00d71e4c26d806b14e927e639289f880d75f7c381868f0d261a5403597cb12cd5f86349869516622d4cbd4c6750766237a106c16b0fa2329438182ef1a865ea417e820d14fd5f7e0fa884126215f4e1f5964d05e24a8c1c78e430722095c0f48b1f06595ebe56984812c16) (q (ReplayFast.packedGroup 6 0x45cc46e830515262a1c7eb8a90b0bb1b54135863703be616e17e8dc904164cccbea9859959a397456757d5afaa339455d8e5d15795f5633c8f6d0ffe23645858abd1526255c4ad97d5263e2f044b5899304de07341758370a66736c46999635157a2b3c1a4847f26655fa61358dc90d065fa4a929853161e2c545608ad31a2634649008cff178211fcc2bc2a7032e442c7b49855a02a5a82c29d81d0cea6122a92cb7b00560bc41e381df2a495fa631b97e9161e2c54b8785d91a26346490082a70ada052463357e984d6372410586372fd26074c27985111ba1cf439d812705fe152445285bb20ad61463ff880911b22af4567847f0cf231845a9895313be00548ed584f94be298452a984dafaa4802c0ecdb111be2af45678a61178211fc18385c8afd300ac34182f1078e077c5bd95249cdf0bf46d888db11be2c2c55e8acf101211fc2e4806502460cbca1783312fd1263e341806b0f9a05ac73787fd10fe2204746898f309a2c1c5659837259a2bd24c7ce6f102a3a3440b888110fe1ff4c0e868302d601ac3e6820b0f26263cc26c6530ca204ac9ecd0ad0ba9263e0898683094a60dc4c7982b11b645ccaec498f931e60f446e88db074e5dd4c248af727b22b22c24c6930d2a19bc33996f9159960de37d81290ca539bec0e8e6f293e1a0c32986510a4e00c407e81012083610c007498f95a62b0458787031a4e60ac13e847f152e1f4c31b983715fa1a4c34a898f1e765a847b3498f914616ac4c7819703324c44479884106f20dc44ae8119208160de5698ac1161e1c0c693827d0fa618dc36a97b7306e00c42a681131ecd61168878956b0871c9c8f393c0b0835a844af583d950a2a1caec8a911b7660f446f549f801a1c94a4f583f9f76170ac1ec809150a2a1c5468a9108fe3e542e496cd824650baac4cc192b1260c423f8a9caa8b003c9e0c041109e57e2967c93d17ed39be117981d0fa61a0c0b5806b0f9a09ac16d8e6f160e2a3c9e08af52a561a4c8619545259e29746af91730ce6497a967ca8f005e09aca66801f259e19ccab297fd1b0d4b3e0ef8d332be2610c1678349259d55160b58a8f160e549caa28d5f14b94f06547826b0fa65b3456593c114ba357c8b992f10cee497a9e0ca8f25b661049e08aa4ab431c94297846f1a523bea737c16b0d06607473796cd045e01ac3e687930ca65684c1e80590ba960f632992db05b600ac017822f021a003c3f681550296610c43983e108960d5492b85d4ab43194496d82db005e55940ef974110661fbc2ea94cd052e0c8400f95a1307a08cac12ca8d1abe296ab9cca4f304a2a42b66c02f0ca64b6cb668ec727e939bec0e86831cde29fc03587cd25b600acaa29739001e194c3289387020e4afca1c95db04a21fd438088a72cd622943009570ae730b6cc2183992d73570446f5545a5b601ac16d802f0f9a077cb5c86530ca2041c29694392bb6168c12897392a895ae6b5c95d9001e3f84c21883307a2387ab5ccd33308d39bec0e868300d639bc13587d30f9a082c3c98b0f15822b4c54b87031a4e60acb5c89fb14ca153417281c33033203c4528fbb13ed5ae654b92db30822ab49e0d8191ae64f040074e6fb03a01acc1f86d505b600ac13586830f9a1e4c31b98453092194c32896b901da4e1c0838041257e50e412887f50e02229c3008e6f2cd62294ab4984d07320dcc53c97d514dd613616781bb0e7e16ec5374e6f87c20a5c1108e6eb0931a0c96d82db309224f400787271fc2479c43a884f30974eb437d584987c2611ec21800eb08b4b6c16d802b193a237c1cc9843001e194c32896b9270e041c95f80412872094416787f52cd606ec38088a7114a1804ab48d5f14a6349c52a584383a6095414b583f8d0660fcc20c1df005e2ee4c1982cf2bb560fe34192db0f266064007872704aa0bcc7f0968f106660f60f888f7262254b2c0cc1df05b6194cb5c8059020e0104a1c82510fea536c1128e6f881a0b024fdcb0f15822b4c532870308fe349c2e181c30b5616a44a48fbb1cde27ec4a885c9101e01ccc0c583b86aa062422658398e4a14bc4f85837961e2b045698a970e0611fc6938d2d0b86228c4c7819703324c44479857110820de40a18c66b06b2a4460c8aa6b06724f40c08bf6926324c45435831950a306454d51e185ea4782c0ec683303a60be40b8b58b05b2c1cc15cb0f15824f64569582982621beac13c527254d6076341982116f6194c328800f021214b4c0e58259d025be2c11c3eb072d6086392852f23ce45bcb9b581f820619629e4c2f1279200c2c0ec727303745bc0205819802a151c27357b78b3e5edac0bc3c705b6095cc0ac1df052d5e0617892a32f01604e36e8b530ac260464ef86e0b01f1704826580d84ae3f845a78ca4a96f3c4c0078725296d602e08582f916f6305c1cb86bf2fc709740204f138e4e0bdc78957c9a11a5ef61f897bc9a3f00a45a989e11a3d5f1641f84b50ecd347e598858f1a3d5d5e84a8482a7bf163c36e406b80d629f26b1c3fd196d1b86598858f02d21b82652d2d3001d01ae0358ca485df1c94297975680d705ac3e882ef00d65ecc6b188131ea208bc47690e10baa24cc0998031079a57ea6b1c16b0fa20bbc03597b31ac65f243fe887f11023a34bf1957921325f145878a5f15222cec9ef8aa6af8b05ac3e895792132) (ReplayFast.packedGroup 6 0x222cb535385801e14bc89995a0a29b27ec03587cd02d60bc49c293cd102a149cbea9741254e4b148a695cb9db6003a028d78113f615040b5806b2df24f343e697d52df21e4cbec8b0f14ca1b5447a88f918ba20cc42083eb0b9a180c30d95cb15c628ac55684b11c2e0cf41f985dd2f1601444b3904f017248ac4a457d98f9a5f54b7c86d50b72082c31b88f511f220cc1f582ab0b9a180c30d95cb2fb2297c56e8a25154e443c19e8cdd1676153482b94bf1cf2228c61357d991ea23e41558c5d2336293488786d50b72082c31b9693297e29aabeac22f215a44cc74653cd9fae4f32bc0c06b0f9a29b2b66d44b2fe1572e16f893d2896112437981872ff152fe1d794bea79b5fcc9e4803107125e54bc0822e93f727ec53e4e1b88fe1c0c5e08f6d221e4bc40e1895712b6274c7dd851d114a0ba44a484ab08c127ee3e9854102d601ac3e6820b0f26386c9e695cb14ee1f4c9e687032d9a2b04569982b152e2994693827d05ca070c4fd854d30315b363e997d518ba5b345438a552f770b941d2919b1abe39bc47c90811ed6267c092811b061e070c12456cd8e06317423f8d272336339447c880b2d9a5eec52757d5950a2ac4529919b1cde4bc4bff53cd95762c045668b0f14be443c97888f511f20aacbdf89571402210c2b7856527995efe688889f25dd572e3e695cb15722b2c47a88f910660fac7898d3715b65edec05800f0e4a14bc4f887fb04ba5ec6a888b58ab971f4c3e6820b0f261c0cae58ac115a660ac532847f1a4e072c0e189fb0a9a203c4fb89fd1f766102ae5c7030f9a1e4cbd8931f18ba572c53788f918ba466c381847f1a4e339413e820d2d9a5efc52d55cbab962ac2bd8c7cd0f265be498f8c5d11ea23e453688332f6229baa5fccdd07e6415c01c8121297d5ec61f5919b0e0611fc6938ce504fa1ff410696cd14a20b7ca25893d2b06318c224859904ba4eb2b66d2f10386255c7dd88a524b30c0c2e34e1b8fa615040b5806b0f9a496470d8b0f160e2b04569982b152e1c0c62e8d2704fa23e41f5964d21024d0c4dd8afd1f56203a70dd2590a8205ac03587cd2d9a386c55d8acd152239bc47a88f907d60aaca9683f726865a6c57b927911bd5b3617e87cd15722b2c54788f91f420facb28934315ea3eacbdf5343adf25cd270dd25905fa15043c996cd18ba386c8cd931f11f24d0c5648a872f5739bcbfe534391f2466c3818ce510160834bdf97f49c375b3492c854100d65be49a180310226317447a88f910820facb9a97ab1c362a1abd5c703233633944058f6b2f554d0e1358c5d11ea23e442083eb26865eac7d08a9d23365eeabd5ca87041a2a0a9a1c2db26855b36381925905fa150403587cd0f262a14b6696f91f4223e454d83eb2e6b0b7c1a4893d17721112b7cc59f2fd55b365589775156e30647b697bea6870d241e8893d088949660b5806b0f9a4d0c5608ad3160e60ac58787031a4e09f43e9854118ba23d4b7c884115fa3eac40789f713fa258c4af813b24b14d0e0358fd70a8205ac3e696cd26862aec566847f11ea23e441983eb1e265fcc01688152a1e08bc39297b7001e5a6cc059734ad9b0bf456588f511f220cc1f58f132fe600b429c88152a1e08bc39297b7001e2bd4c0597bf1aa22b6a9a1c54100d65b349a18a6eadf3350c47c97b72fb14d0e3c9870318ba0bc417e8d270376466c6a18ce5263e23e440583eb041a5fccbdf97b715460efc9a156cd80d615043e68ab10e061e4c6a1931f18ba23e41f597f32f6e572ebba97b1156d561eae5800ea79719cc40488daa70b3f5c5ac45418a8229f2999c47f270934062e485c300ea34027ebc817302d263e12b92d3308d15060b5806b0f9a082c3c98637131e37242a08b012a9a2ae472e8b028a83263c0b58dc900d61f3410587930c6e15045878b15158256dc72ecd131a324804153856d1ed212ac0a48967135e266467a819f03ed15062a0898f1cba01aa7cac3c703be0bc41934e6f901642e272ec7930f9a29ec2dc86832e7620d441d93cb157515064c7816b1b9201ac3e687930c6e3974580954d15722c0c5838acb1a2634646ac9201054e15b425581491ed2319c4cf89af0cde4b3446f8807100a150428c97aa9cbb05ac4c78dc900d61f343c986371fae39bc72e8b0f162a2b045698a973056344c68c92011a4e11fc67f8803266539766e4820b30b23e546e498591eda0bf4ac3983d1cba1a4c34a90c328124b34585880b2df1561e17e98591b92082c36a958725a234146d8827b2fa9561e36a98591b922af46938ce5037609f4c2d4e6f931e05ac6e4806b0f9a082c3c98e6f161e2c545608ad33056344c68c92011a4e11fc67f880330ad39bec2c8e6f1f2b6074c26866f157a2984672910f30a139bec2c8f6d06ce0bf47378e5d281219bc9668b0b157a237c7ca847f2d9a561a72ecaf71cba2be2737c6d505fa0d9c31b8e6f0cf26124c26c7ff19ca397455d58499eda1a0c5bd8abd1a4e339413e895b132607340ca97e9aea6003a737cdb111be2af41cc8d27037639ba7ebcdc904d65fa47eb8b0f162a2b045698a971a4e11fc67f8d131a324804999c2a7032e15b4885985521013f5e1358dc90c6e3f5c999985315ee2be4c268ac8a66709ac17e81df307a616c99990c330913f5e1358dc9041618dc36a985d309e6074c288b3b0e7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55ae4728881305230ea7e9c15d1fa5500e6b18390a6c70adc1c851798a3e45e42ad534385ae213c9d251ef85264a7a8bcc86b0b0d42f6127838ea1030b7cb7c9343259e60cc6228187041a00c27cbc8e91ea2239461d8dc1025a53cc2ea4f7b83920cec2df4e5d8b4254a437a814b0c4a062a407d44b07fa11222dfc5bf114915060048092841b0d240ef823282d734e4b8f405180a229f2035c96b054101460b5820d00a201ac40786832e0e1a0c2a08cbb0ab9150634188d70f9a082c3c9854119764a24a1f887f045e316c47685d507322db403285391cba3dec5858a5f154e3c5c47c88f507e220ecb5f4f7b9c922aa4530833729de48ac90b82e911f223d462e83f307e24d8c59890bd284d15066e48a790d06397446b8e49159e57846938ce50d521ff413e8af918b63eac2a08a609cbb44cc55d480f901e29e2681c2e503864ccc68188a4901f08343c9816b00d63724105880f1ef618dc41a8e5d1c913dee1068a7a901f01ac3e6820d157a203c0288cbb2dd24802407c05100d62dec32986511c32042443f8873111a23b41e68b6d07060df4ba9851f001e34540204541901e4ccc4fe867112bd083653e820d00a201ac0b585411ef63e5c409822f300200b401785272f9a4b149538875001e1c94a874f7ba10247bc7bd5081902608bc8408cbb11da23942ea888b02665f3401883cd1ddd42063e691ef0f26204c11792d52806204c8408a871f4255ac54e50819026438447a88330fa65ce477090810a5a46843fb828711d9420647a88411066317447c870311ae42042d18137166225c44dd91792b7a5ba416f95a6ae731aec35f9080a8d31c9400751ef902608bc47a88f910660fac8f794692807149c2ad888b11c947be45587f506fe23b22a0c20d00a201ac0b585412fa23e5e5478fa11f2d15062a094031ef72a447d08f7a8a831e4c3e6854125aa47baa01c81311ca23b443994032e7147be47a883311f20facb9c92db10261f4c32986510a4e14b487087ed14de42062d188f911ea21044198c5d0e06235c8f7908112e226ec8bc95bd14d945e655b8a5b185211fc8bc51ef950a01046728d2705aa09f4ad391eeae734b6c5bd970f9e26003a8f7ca8d150e2a0c7d5925b23dd08361068a7ca2f322948bc873e841b05ac028806b041a29daae3c0ed2b8952fe1cd833708390836341820d0a83204c11786530ca223b496d88e50baa149c4398b1f0fda0f34763420d8f261f34409822f041a150496a953a8a834b543c987cd0a814c4654482e514ad30a654682e514b526e6559868f156d1506381868310261f4c46b86510a8229b429388f70ece4c4491f90e114de0a9c52b8ad91a4e3da40e58971137652fa4c7c14b008108363418813041a194c32885cd0baa149c30490e117ad08361068a7891d71fb4020420d8d061c0c2ec8637041a29b42a088f70ece4c440a482a714de15b4633847f1a4e33940cb827d166240547ce85c28a831a0c32885270a5a168c40990e10ca603b496d8a6d0e0615043e988d7106623cc2b888410fda26e434a88eb1a4e339413e895d12da2cc47ce897513fe263a475c65301da2a1c52a82e52b8a30a447555bd8e06349c672827d297f3e744c749b9951a296c02095c505aa569c551498f8e0611fc6938ce50b86172440785ab202a00942c693150386139c05e80768a83204cc108b59079a0b6c4c7420d92663862028c54100a256f4028854102d65c1c2a080511c361e4c0b5806b0f9a150402894bf041a3724ae38abb16162a443ff8d1120fe34148b983a91371571e2a080512da952feb8795571b9252fc55d8b0b15ba1ffc39e8d1120fe36c4682904f024e26e44ab81c305fe2504ad0c5b1114952fe899914d296f12c4ba753cd82424ca28a6ce4915bd44ce7248abc841b01442a0806b0f9a05ac3c9820d2e0e1e4c0b5914d1c360d9c6e486372daa2aec5858af70ffe1cf46d08d111dca41fc68288f5137211d485f883d1076070c4b589d3048e14643f2507f90161cf413d88dc841b5c1c70d8dc9041a2aec5858acd0ffe336270dd5b711e908366e4863711ea23e462e8833106a21041f58abd159e386c3508ce514c2571c3fe880b041a2aa416f97350a9e560a4fdcf13296e003c746852f2265014653e816b14ee0144bc089fb0fa6150403587cd0f2623d447c82ab279a52fcad08b0f15222b7457b8fa12306430c7378fb3134a41542b7907f188202ec2f155a18f261c0c6a1974114fe317447c919b2b425eac5278a89221e385c0a29738a97f4f34028854113f601ac53c8eef11f20fac47a88330fa61c0c6a194bf14fe317447c919b2b425eac53455a1951a5eec52d54bfa9a61754047967f1d1a149cab28bb91e0a31a29e6c0510a8227ec0358a7914fe5be447a88330fa61c0c62e8d43270a2934bdd8a68a77f293c7d08a50a70b17342ea808f1d1a00c4ab282db2b7d4536ae390ad2f4d014653f8051229a5e044fd854102d601ac3e6820b0f2623d447c883307d65f54ad093cd14f223d441988f907d63c4c15585b90c6e1c0c62e919b270a443c9df53cd8f9a0b7c9e685cd0c660d54a25844301ae17529dfd3bf217e258c1f981451c2e2a7a9dfcaa3066e52fa9c2c3eb270a295c08582f9258a385c892852701364efc01855a191ea20cc47c83eb1e265eda9e6c8150a4e195c2ad87f70706) (ReplayFast.packedGroup 6 0x4914485865284570144c3682311096047443f9783102a205c746888111061ff428387cd0c562dd486a982d11ba0e64115800d05e6075439384d51d4a51a4488890f0d863114b61546983aa0bcc196929f2cfe04ac11287eb2c3908aebc3978321025fb4488890f27d61a0c361977d013608ac0c881350c9e0404a3487fa84570d3c11580e6afdb22a4114978781066014b3f50d595825dd4c184d2b91520224ad7422b84560cba5bac2f102065fcc8dc986b12162d62283c79300a261b4118884b023a21fcbc18815102e3a3444087fd0fa234ac5ba800d094629fc46e839921aa00743178506a1ab0bcc044832d03764352b0ec6530d86242cb0e50d594fe5e1caec952725c62efc5534b75af0607a45ba801d0c5e4354297967f0cae04b4c3150d58946141e2838b4109b12dd604490d50e4a14bc3fd865727d604b45ba57838d7a35c286ac089001e0bd408080630ca6026c0538683210229fc2ef8fdd2ad24b8c54e4d2b902a205c74682f107924f248ca929f2f060cb208ec23100a2212c08e89292d62610c86a87cd05be2264695802d1682168a695c84b12525ac469596b907a261c40c68bf6ad735b7cc308030ad6310148f0c6c3122943560288231023a08bc3e897c1177243548f0801d1a5600aca4f884b03d25ae43fa93eb30be003c45496b0ad7324a445397712d714786015834b0112060cc3750d5823a08bc3e897c117720144494884b2ff2223c2cb90d52d7200c45dc884b114e22a43fa968d050a47840498bbaad7324a4b0bd4792bbb375c48850d586961134222817d1bad34ae20093272fda229c2938d5c823b08c4028986d1096577408e802d0056527c69587cd2d7243528bed527160d435600780832d5a003c17a865300c61a0c35e809b21023f742f190d515994206b0b8ae29a57014442590810fea577408e802b293e4654695917d00120bcc1b28deea2fb003c17a917c9a570474015805110965774a4f802d046261b469596b9b0861b0cb1bc7ed0ca534ae04496ad001e194c17a86830d7a018c04d8a7f1a56585eb5e93ef953e30645445081abba0474015949f0462014442588a711561c9c5a090810f9a003c04181010ca6195c03186c30d7a1fc402082d520e22414160822130ee02c2840d081001e45f6041969ca10300ac0f487d100a20224840832d001e04b432980630d06026c5388d2b9fba29ba08ed5dd045e014408e96df0062229c29397cd11164fba08ec05130da08c408e884b30ea229c8be8b410f9a077c16d846b0c6a585c69591e30d86010412882c1052e07c41cc96b92c6d34ae1f59879008258b41cc8d2b15922a749258a1a9a5734acb598a7eb0eb212c7f09874a2fb1f4426d801d00a2212c7f0826b0f2661b411895dd045e1c0445388ab0e4a617c1f5800f00863c341b28d3d00b2194c35e8a7122fa29bac2fc05123c624447198ef11116617ac3cc6c31bf10476aee805130da0474c3896df00620f9445585272cfe56bac38c84b1fc2077cc3b91e70fea1fccb46828730e161de1a7872530ae536a08eca6f00a2212c11787d12f8200c47f0826b2bba0474c3ad1e70fea1fccb468287050a61c6297800f23c34784c29c0412e571b0c329518f9216614a08ec79300a208c4c3687d109b60bf438088a711561c94840800f008601fc69e833114e216948be8a7f07d65acc8f18d21306a57c4c2e918f0d062f547b68fdd209a04728beca7f2d665cacc1a95f130e229ac7b684790e7230648be922f146561c62d298352be261745358bd51eda30648be974f246628caaeec05110960bc4c38802d0056040cbf993c923721024aee825f2ba26012c38c05130e63f5cc385873845e212cb6f8031114e149cbe695dd11162442c38c22f00a2212c3e897c100626036951980cb0df24a45fb832f088e07a42029842b0db246c702586baee25632c34d8311581619ebb88040b0cb029c007586386ca0cbac30c8a70a4e4fbac2fc62f0a0d6176551985b98322a32c2bc07f001d5f7683d8bd52099420635e800f014e1d42118c05110961ab449396f9122a243c45388a930b2479cac287f530ae10045dc97dd248e1f4419382312101616644098371d19615e493884b0d5a615648788a7122a4fc4ac287f50a5e614e32987ed0712102ac27c08b26696136b3f85d49fab228c7ea58498e0661225b7cb6f11d161265df8b470e75611e5eb94f2b0830ad40d78208b07b187c2e6582b91461712c14c08b0ba136661f7839b05ca366274ec1031d3a4f22c13c51f0a461362c0ec625069e02240c28e9eb033077c018581793e22d62bffc8dd25e622941d8895b033607364c981cca97307eca5c467d805227b433e57fd84be06e2bfac12f02620ca271ac8a91c6a49a2bf7ca15142e30645154d039782072c68157eb9b822392becc04b00f141c644c90710fed5f562d580769cc33a2473045659a6a05c433986750dc62d4c4ef858f0aca5fbabe8c93511de11340c18c3aaf77187c95b57b792ae538e7dd94e312815e9e41c939aaf032054c135739ae7223a2ba7c95716a6258c4ef81692fc95ce643f88ecae3f0ba44a44fa598b621fc94446e18e06255c5a99235139625044ef86e10d223e92b7fc2f72dfd01460288a80ae0f0004175819906e20ddc1f680f6add320e40cc939aad7f3a34c2155bd85ee0e52ad3c2ad1131)) (q (ReplayFast.packedGroup 6 0x2982b5cca4f24aa2a4aa5ed635182a23642a69491297a2c045528a8f15ea2b6c52e8b03066e3f6c74090cb100e2d4c41b8839166152f63ff880b161629845548a9315f22b7c66f8cef217e413ca5e56b3961e2b4c2d28bd5160e33fc560982d2ce612c463a847f10061a443b582a92d422692aeec11d00a2246c49395dd2d5f29fcb1bd6352bb2549c82187ff25c62a74a048aa2abbb5774028891b10fe08bc493811d0f265e54329979b0ca217542e69387021a02340f581550c66478c3e688a92c3b0d9453f8a7b261e29daaeec051123621fc1178927023a37243c982252bba2c1c5568a9714ca2bf458a8ad31e4633fc6818a490f9a2b02aeed6352bb2549c6ae87ff14c22be48158ace844b0894283caad152e299420cc39b066e0b94a7742259e1630520f5c8b70ea2106208ec051109604740f5887f1106204c74682250a0d4e160c386fa844b0144b5887fd270a1b040208403044a576e1cc958991ba29fa112c44508925e1409482250cae1fac160549f80a25e0c92285d50ba213f431987d1030651a61aa844aa70b5ac448a84032b014b1e8dc88a91be5141e0f58e8d0a0e040c028884b102e2d645a086570d8642cc29780411693101cb87450783d621fc02885070d5a6162283c50703d6204c08e94688a0f07ac746811300a2212c43f978310261ff408e87930a0e1a0c5a487cd1d3b36946ae8a7e9b4b2a3c5488703300d2d2660a8b0f160e2ab454b8ac114ca59cc57187030e7a509c19b82e5285616bc2d881c308fa2d2260acc151abb57dc46e4c15949e2cec54145078ca603f4281d2c7183d07ae0f58c1500a2212c0f589292d62141c117918f1682307c3568d5d0082552c28185cc9abb0144494884b0fa2404c16f8898983f307c32941eb8a0e3a747cb8da500a204742838e9d270a1b0c35686c1231e212c11795890f9a0104c2181eb07c209940078d5d293e5ae26aec3e110963574b168910ab131f442d1889927e30b54020538580a23a748c7884b30a93a76283822f023a0144425891b111636941f093850fa23a7436086c3120a610c13297cd0082003c9f88031010a17529f8c88d27e20944b6b54bd838616c44a04e9d9b4a222c283822f00a2212c96d86532f9a3a729c2c051123604746d283e1124e141c11787cd270a1b04361984303d6099402097b3001e4fc4018949f820202142e781350c3e06429f8c251236d4e1628397b31b4a08bc028884b25b6194c74ec7ed183f3b1c2ea450780a2212c28387cd1b4a3a7449482df1132463c60f9013a0261b042d1518f805a00bcb5c50139096243c48a88a727e2479c8094c1f909624a43568c1f20834eec48a4e9d80a2212c74e8da50a0e1f348c790410d821b0c02082d5113241c42d18251005a5ae2820c84b121e245445393f10fea56142939040a31f01444258e9d0d5a5be4c2a50418a5e463a74ecda50a0e1f3408e80511236249c86a8e9d20821a0c36186bd308642048278265001e010c8ca8c9d2bb2549cafb88dd10165acc52a8a9d15920cdc5e194bd217d46565878d3715a50996392852f04c9410642591e3114e479c3f985270a5e194c3f6957520813a76028888b045e212c48297cd25b63a74b1b98429d3b01444828793023a141c3e68da51236249c446890125b6222c11797cd21aa0f849c2800f007e561415b84d30ca61c04b2e8101270e00c45f2829703763a74aec9195160e2f0456951959786293274eca7714fe56245344da580a2212c6d28e9d1222245445386c10d86606a74ec407081261ac45397469b4b212c74e8da530e6040caa2825d16e62d626d2c40708122414c2198212ba2003a475c10b1b4a4b4a283c11d00a21f444758c151976212c49496b1232a141c49496b9293e212cb5898432f06229c45487f527d60984b5689152a960b5c00786830d5a162492280630136576c5698fdd15c5576eae095658dba60928cac84b12525ac487885972bba229cb574c1580a2212c2009327232a229c45487f32dbe149c1e197f091d701445ad811d11d630543e8822f00a25f04ab28030aaf3570464e5565a8d21ab449385a1306d51a653f95c1193a29fa60ac11d11d601444259873020651a460a86c123c2014460a86c30d82212c48297e32a8b1fd44558396a8d3229c8f3916f30a547865c68910982b01448f18c15171923ae0288b5b00a246544258fe103d60f844758d5d2ee2243c48886c32c5a01026aec84b005e229c6ae91e70fea5a34297918f23c20102475c051232a0f844258fe103d600bc8db825111d62dcc9c2d1e31bf2576a475c84b114e23fc8f392db11d6194a8cac0511d3b212c12b87f50fee14b45c6822b914e36748f1411d80a2212c08e822b10fe3a3440b88152f06023cbca95791d3a17443a490ad093e1f443fd86570ca200349f5812d0d5a2444695863284570474117822b2f2a1f341178051232a00bc29398733099465642580311fae4e14ba086bd2ac90c5e18b8eda845704743e897b3045608c6abc80308457014408e87d1045e5ecc425980d2f66212c2ea8b412f365594b3f86c30a5e551208ec0511096047443f88831d1a205c40a822b2d620f4c118834917ee1114097840330ce3a9645483288463212cb588231261207a40d691950ff614b40208b7588065d8a118d6b10462141e48897711bad08c64548bbb0256) (ReplayFast.packedGroup 6 0x33e1408367023a372402887930c6e246c49380cf0d061af44828da505fa0bc41188b4d09b61f34a7a9525161e2c1c5568ad315fa2b8cbd78a4924b616947ee834129f62f54aa48b532dde0ef2aa4c80308bd54968c98b0114822b2c5528af52c7e2b6ca9394fb0b4a4bcc36e88df11b62f542a1827f2e9d464e6d88ee51a0a1ffc96885490732049c13d838f12ae08fc4e987e123261f92a7acdc916062c2c58a8aa915f22b3c5228adf230a3db42d297dd1a412d363c98dc92bc253d4af1423185e2014447f89050d7a1b0c360887f045e222c49388ad2c8a11b402097410ab61f3411892a3049e2d326d2c051019e1af4341891b124e04746e487931b4a465426d87cd1e4e547c7bd8b0f160e2ab45698afd14ca2b8cbd78a492e2a16949168f1717aa603a7bdcf7b1a07549c681551f962a2984554918519b94656af094bd2eea5af4ad291952c8e1ffc23f951d14a9369602880cf120a1af436186c10d06246c43f888d10e6222c4938281023a1e4c31b85b91b4a136c3e68a77185b39846168a7f24ab3724a8f8d050a92049c68292d104f6547c92a895b14ae271cbab4e619e4e37245818b0b162a29845548a4515be547c83d8b3b039242544048e609b4b372453d8a770f2629fc11783671b4a14442ad86572e4a1f4468283992a9201028bec00b0a65033e0288281023a033c8be952514f629dc028891b14fe0144493939bab8236c2152cdb11a0a1e4c968827b024e1ffc1b3973b0ca214443f28199054a4e6aa92c2f10f9a21fc117891b0f262cb4b0e517d80a20474140891b019e1f343c981ea9ef71ffc968951d2e02502452d41eb94f60d9c53b8c2d14fe19442888dc92a3e5c2c68287ff25a25cec2a481270fca09ecb7440cf80a20a04439891b10fe08bc4468927023a37243c987d103d6033ca928f7b22fa29dca7ad4832d7a57049fdd6b315f945f68c293fa9ef72dfc45b8e330ca6194420383890082147c9e440cf80a2033cba041eb8fa201441408873123622344938367023a37243c98f7b297a461406786510a2236948be40cf96f62dfc45b8e330ca619442038387257e07ac02088ad0bee02b459f80d1019e06b40d98232a30b410c58a4f7b80a2246c3c9828116f6249c1b3811d1b92194c32881090a224afc8c28f7b14ee36966d291c314be294c5328a5114b6295c6888d050ffe19d425883b10fca255c035876aa387369453f8f172e163b9468287ff17424b442a483b70fca20e40e1939a9ef71f44105892712363724478879316062c2c58a8a6115522be455e83af066e34448878f7b15be19d491f84b112ae2d4c3b58a0113520aa4994884523864fe28c2c8b703d646142fb54839b622b4c560847f2c154fee17882fd16062c545548acf157a238c7b692f308fe237c4ab895b2dc2170c2e483991f7625cc5bf88b70b56065403b93fb16f6360c00780b5210e520aa5ecdc91a0652f4b918b14a97b36c45698ac1305a299440194f49ef7246c6364da59b6229fa681d629160d31b653d8c2d94fe36c4b14428180a20a046168c6d0d5a3862636c051050230b408e8d0309b61f34a5e86830d7a1e4c7cb8dc918da3dec7938dc9151e2a445498a83151a2a2454395691b4a28cc527965324b633fc5ea880329f648b42e0974e9ef729341728f7b159650b456d4f7b85ca3deca1696b89ef70b945628f7b14755ae651c8f231539340e0288281185a3e5c3c9811d1b925b5ca5e86832d7231b4b6195a51a0659acb87d42d14dd5696ad28b00ad872ac45598a531f5716946e54c6d96b631b4b9c4d03958a2b6452b8fab1a055ae65488a89150a55a466f54bd85023864616513d807a00fc42b840b12293e36ba88532985b0a040288f8d185a397635695290ca604a472e4c2d94fe01447c686ad0ca6014408e8dc905023e3435696b9185a1e4ca5e96c3227a245443a885910ae550437d863102fe010289ec1551d8e29ec53b88a925a244f468256c38d5a5dc448791e310b25f3aa5ed66b114a55a47858d5c985b30b445b94bd2f055ae60288f8d0d5a0a0432992850ca242b42ea8ec702aa052cb6589149f1b04747c696aea97b5dc4b614f8d9f1a29fa888c2e5066e0e6c7ed88a523ba44427c6d7470f9a136cb87868300a20a04b6b85b9023a37243c986372c6a3e34bdd96b90f26350ca5e85d50a2259faba3d70f0d06014414096d70b7204746e486371f1a5d041178d430ffa2a949718a8eae1f0144140811d1b9229dc32885110ca6350c2ea8ec702aa24544198ba114f55b5e35e88b72f065dc48f196c390b20104aeec6bd02b205540f58658850304746e480510f26246c49395dd0d061af4b61963721022c3c5838aad152e2bf458a8ad30b4a5ebc92d96b3114a17743e682eb05da12cc52489490502256ab61c051123629fc2dc80512bba1af4341811d123621fc11789271b921e4c31b96351f1a5d042ea84db0f9a2cb4b3f8511297a5ae65808aa5151e2bd45818a2325c6201c2b254bdad7252f43ff8ee525a234145d092e30fca152413d83a9154e2a8c50b8243106e347aa5ecb0b15522be452294bd144d5ae65488a83151a28cc50a94bda0f615927c6d6351b921e4ca5e84db0f9a3c9cb5c8a41154a2a3c57a8adb14ba3e341cd8cef1d0219cc172830b037a255c452905b1a195ae6a8f96b91aba57dc3ff87391b6e))) (q (q (ReplayFast.packedGroup 6 0x22dc4939741019e1d3c453887f0eba06ec3e0966b1e4a1754032830d14991096067874f00a2051c8f188a710fe1d7443987f50fe60a140d4852f2f265b7a0a3ca7f00a2033c3a787471a3a350cb6b87bf084a051c20284031d5a19442cf85991f19051e36a874f1a3a5b5c3df88f10f2618dc5368a710ca60554205829914f229ec5378d592eda5d1441b81470d4d36966e78b23983229a2212cd4300a21d1cb6b80cf0f7e18ac6d28b23080a100cc3388a90ca619447639751084a07940ee800f02020104719c51f0061373e17e8a7114f2236c46f827f14f620143858a6f1a5a45ec690942d12b6255c8c682eb05da25cca538a6c96471d3c68e87932dae1efc1f590d52102570446d88df2c026174c1a839904fe378c2a58d59106620e441b890f11522c8c535976d26061a444d24da5adae1efc3e0874f07d63694ae08a712cd6100c2028d1d0042236c3fe804110ae19442b9889928e210c495c8a7b14de16946908bcd1b9d36966d28c9c9b9f373c52f4d1d909620445a6474794fe0144067874f10fe249c49488731a861efc5a6890107d638cc68e803f053257043c990d530ba60d446f88db04fe378c402870b0e8d34766a18051019e1d3c43f8927125221cc3df8b4d21aa397484095c10f2660d446f88db04fe378c4028e831ab11d1e3a3908118ea5db441b86911cc229ba3a3c3990e8e4abc456474791561c6c38e874708d6003c68e832c9d0720e441b840b14de04dc730d17b1349397602895dd081538ce02889271a063696aec8da514aa19bc52d4da59fde55da6a1c0cf0e9e30b2681c05112523272616c6530baa05547634b4d8e3256143fa92470eb908ae115887f1d1a040c963422b84ba2164203916f04561fda4fdcb7310b2101c85989fa8dc314b4c0b456590262d6a216ce8d23cd08c60aa8c1e823b22dc71940cf94fa29dc02880cf023a15943568cbb046210045a68a7a8463014406789290aca08c4b6b811d1b9229ec37087cd12521ab4b6b8b4d14fe1ab43c992d11a0a06ec1cc95290ca210b42888ba114e220cc48788a9064e59aca1697008dc31ab4494934510ea167c2cc96b1122a19442018f8c8acb033c65d80cf00a2159420082310f2624a4b6b811d1b9218dc53d86e114fe464c9688ee51b620b8c17897010b7622925a6c929185a29fa370c3c5080224a43c987cd14de520cb4d97751a6e3a0c6ac4565819e32ec118879300a2033c49496d7023a37242b28acf15be2c5457c91852dc22a4c7b685a511b611e4861916910160bacbdb4231846229da152c3eb122908c61188051019e24a437086ad0ca64a1432890ad054a19f62009766854b01444948f972dae1e4c33e8b0f15822b8c1528d588dc3033c0288b4d046224a47cb811d1b92350c53f8051080224a468283990dc230b6b9d883312292d3602880cf12523e5c53f8051019e24a408e8dc91a8608c4682867d07321b8636086c300820144494885908060b5ca4f844508923c1406a85d48cfb5cec152c83305035ac460f41eb86763b0a067ca7700a21b8406781eb1cba1f420f5c23100a21b8436a8281019e07ac7d282a505fa5b5c1b3811d1b921e4c31b820b0f9a520c5a68ad30cfa2b025a6cd050ffe4b44772854904f6049c8c690570b765ffa370c231054a0144140944314ee15969cd8a7e878b2b1456c940915c50a960f580cf0502014415286ad0ca64a14b7386510212040c3e8818b0df6220443a854f122a4a8c018838903be0f12152c23100a2033c7cb828103d60bc4b6b811d1b920a943e68a770f26350c5968365261e29fa152ca771a865d02118c11d14f507ae02880cf2dae0a0408e8dc90f2607ac11886830d5a0a9426d87cd0dc2510c2b246e19e4e37245818b0b14c22aa457c8acf148a2b7ca8f81c924b6169446b980320c648cc5ea8f3b05d211e4916941b0b826042152c79300a2033c0f582310d5a1a0cb6b8281023a510c8ca423180a2033c1188e5d0502033c11887cd0dc2136c0f580512dae04746e48793054a15967bd8565160d1b86a2180508acb3c9c7bd9715161e2ab45698afd14ca2b8c52497af08f2169478b94fb245a2f5403685c100ea1b82152d4432a3d08c60f58051019e5b5c140811d1b921e4c31b87d1041608c436a82a5288629dc2b28ac115362e7c5294565a9061594569867db05a2b8cbd7847f0b4a200cb50867c8acb34447728d0525a211fc09383bd84f6415a152cdc916062c2c5308acf157a2b7c693847f0b4a12c40e597192d42339486898510cf908c6028828128861e4c0f58051019e5b5c08e8dc914f652f4b5e93fb03d60a0408e8dc90462340a0f5c05103d61ab402881eb0d061e4c15287cd09b6033cb6b8f970b72047431b83bd185a2c1a1dec793023a01440678f97054a1f34b6b85b909b607ac3418e611b9218dcb8583bd154a2bd452e8b3b0ffa201c1178565307a288a1ded2551b6107ae3c982a50f9a033c7cb8281023a07aa152c051019e3e5c1408367023a37243c983bd0d5a19442888a7b054a2c1c8e18a64877b014406796d71f2e0a0408e8dc90f260ef453d8a7f0d065c2c5a68ab9154a2bd456d8a5d209e12c466f83af066e2cec3b585b1100e4774b364b4d8d861b0431b8041080e37cc4549192877b033c7cb811d14f629fc152c281023a372453b82318f2636c477285490549) (ReplayFast.packedGroup 6 0x3b1c0aa8446acbf0d6c469565385c6228c5c18328a8b30b9487f5399a7325162b23d647193a2a5ab23d09906b6591aae6cb1d155a5934ae656479502387464e8a2b2c8b2ab48058a64ac7f2a048a38a70ac5318a4a7aca8114da53d4538561da13246a68d48a8eac1723543149601a1d64264ab48a4f19ce2852875d099150d371e26c8508918f1e7c5204503819e140c8758dc7118e174432985cd025608bc41096f6a1d7140c06790eb12323862875c0cf0f7a033c3e480cf22a643aaab5d099152143ae06787cb019e1f24b00850321d632eca92d6f3152146a684c93a9150e28cc5428a1508fe46a445185c2a1d7140c067892d2a4a55ac8755525ac0256ec84c9524ac03033c28195fd925a516aafbc339142557be15d8208abbb2bf45158aad14ca593480555a5a57e5cba366c71d0d9936ae1a68daaaab318642e65333afea111a963c47f158544ce145828d065926e629386508e8f36ec536450394f2033c4dc8c83150229fc06787c9258e1d1c8998503176f29a45388a6b1eae29d2281ca69019e24e44dc92c70e8e320c3e587bd21320d34b338ec125b6194c2818651001e38c40aa852705e62edc22352c7819e380406787c913724ccc96387cb2bba5564ad28a8914662a1cab48a851506293c23f907b0666170c81986772f9156963e595f7141259acad24a0994762a7c5048a56aab3033c3e589b926661f2496395dd0f2629b45388703126e29bc63a88332ab24836518920d142555661a986272ab2321c45383e5030a1be2aeec0cf0f924b1cb7c87932ace59ac53895a58e065c3aabac9370f921f2c01083590312189c07486fd25720564b765567869a2ee4536955914e155960c4862701d24ae40ac8446aab35da43818a6f2ab20b8c4525559864e06ec5e05549834e003aa2cca9b2ac630629ccd399073e0fbc626936b15894e6654e94f5153d4cce06787c927324ccca2c952595122a1c54294f5151951663e48a6d0f961c0c53a90c31cde1e4c6889458a1b7436c51d5459a30628c438197df28b212bc4d25333819e1f248a9522da0f61c0c7b69332a2a748b445991530ca551663b3883f13494e6670080cea22f05c406249b994f229fc88b89b9150144ce916946a93731e4c06787c90f7a1f2c88b94592a4a29dc9cc89b92a922a4c57c90992cce2b7c34784b1148a454451349b9937244caaa4c0cf0f7a29dc41a973aa73351ac253939914f554a62388f9eaa4b29fc06787bd14ee033c3e48a6d0f2629bc53d951f88fe3b92a7ac68f1a6d52f65648ac515aa45ec68b54a795aa45ec6b953fba7f629c2a4fc47f2ab1520e00580aca8b3445c06787bd0f921e4c9638a7127f629e23a3c6530c32597c3a385d0a7f7372454095fd273731d453652c79166183492ac5f7245b4afc32851f395ca20d456f51c3a78a299a8cacabd106a2b0a8c7d54d161145ee567883515a9445e0678921115e243cb6b87bd10661f243c98a7114f229dc91f8a6ca1a330b448a50b38b3e2ee284bc1e50eb9414e2bf8532984330844765013805a14ca7f7d42d153d37461488dd09f4b29bc5268f8d99ce284a7a1c91f1e853dee2a490969d5b29743818a5e9cbb24ac93b4dd7a7c219426e7d5f92aea003a681c349222d27c629689f087cb2d9414383e496ef053c0ac80e892070d24af7486b85b2110a3a7c9170d4f00fc01e840a8457246c7cb414790b2100c48a40cf94fa033c3e087bf004201440a384251a061a0c36086c30d7a1ab4353862b0456373c6eb8903104a315c43581030082101c5bb83992546512c098813320a647ca115c22b00811a9e02886ad0d7a1b0c36084250f7e1f043a786a71b9e375c4818c570b9a175404586329baf014445397729b9f0144212874f10fe2414b8e89029a07033c0a380511a06373c6eb9761120621ac5c689149b9f014406781471a06375cbb888a71b9e240a6ebc87f2ec2240a6e7d77b18ad340e38c884b10221fd412b8b5890ef1c648f34147819e01442128051028e1ab406787bf0d7a1b0c36086830f821d3c68188772dc6373c72e8dd7008229c4bbb82d711be236c1cc87fd08921114aa5834b0b4600b40c64e5daef23972741c719109620448c790130fea57e4b6790f12a96098243bca7f0d5a1af436186c110ee5d046eb85d50b9a18cc06e80d701163986225844705ba0f9a72ec8db2aca01043fe85892a951a9e35686bd0e32212c40886a70fe9340e02881470d5a033c3df86bd0d0624a453f8d031b9f4354840976d1b4b2b34b4d98349a07033c028874f0f821efc0a3892910ef1ab435e97411e4e327460a966b11b253bc52646a7ae823b120a3c0cf00a2051c212c82316b5051e06787bf0f821d3c0288793028e478c45388b7084a2454419886b10ea21dc425875d0d4e29fc48a88571096216441988b71a06350e329898f0df5340e0dd8d031a86369418f844b131e194a6d2c449088a0d2c71886529a8759ac79295671a86237c184866f14a9350e1cc8da49a0729c45368d032a3e559c64e8d590cde2b32353cd430d4e1d726d2c041089251642224d438ca6175437d874782963b1a353ca6d14e206ecba0966b1e4a1754032830d14c2356452f442580a2051c8f188b7019e1efc49384250d4e29fc3a38d03ab8236923a3c0510d4e29fc49395c11a051a9e028814723c60144067874f0f7e)) (q (ReplayFast.packedGroup 6 0x1e7c8fa512385e2448a9a1c6f126855e163cc97deaf075e647925703805e5c0aac7c2f72b1d535e00694d6a9f71c2ca7d53f7801a4fda5a4c8631691397635c8e5c841b0b641064b8f8e1e2e3aadac2e52b6959e6301967896e305745b851c5916a471259cc8b9167153fe45394fea7bb22d49ee4bd191722f4277ec7271df9051e4948146928714f44a1559d8b025672a43c2f3290d4f8e01f93e2a32314f48c849e38e2e278a926c46524994dce1aa93729fb30fb47ec501190324042bbec6912b6705a436f48fb87e2210447d4f4f8b6233bc1cd82e5066e3d3ca1581c31a1a25bc4d395b300f121de4088876aef3011c124571d8e3220643ab971d0eb15d1e6e488a4a3f7129c8fd56ed88da1ca2b67c57b0a1959b64968f50abbb24b47c054a7913a3a9c2d149b9937224b470c4e1d94d229ac5268a752016284a4dcc5031c3a22cc5f889b921d63874a538357069a57eaa53c8b30a06249471dce3b11995166b768a68a1d729fc734d6ef14d138ee4598d711e8a5dc442c90ea937338744598503119e24e44dc4d41a542078c11e823905a608224dcca7f14ea29a428189b91c3a350471d8e692e9e5ba45438acd294e2a7271dce1d1166140c46789391c3a140c71d86152cda39a4a2c96cf2bba2a5ab67d6c3151a5b3c5105459955e299c58e8a9928b228b2b36ce1d1372140c6a08a87159a2a747348ad52b4a0fbc9008ace9cd3387428188b31242233a70ec9b90a063874734834d2cda24ec7c28c0311aa229c45486232e8e2ee432889090aa61d5aba3c3292d42194a686c5b11a194a860ee92a0acdb140c70e8e69069a48fcb365601ad92357a734ce1d137239a428194952c0229c2a4acf850e322044ad288770eae188c2d0912f2e8e5252b00ca7914de59ac2d28bcd14f54ece31493b29cd338744dc85031cd25d8cb008a78aec71c6440887572b4a57ecba3c939244a0b7c27b889cac0359acb009569179a2a4ab00c5031372387473489392c020d6499c8629119e229cba382df21315d1e3288653121232ac3ab8fa318ae226c36b82bf10d1580684c8939181a0b7c1ab88a70ca2194c6558e311b8a11343ab812d18ad39a649c88af1cd23d1270ece1d14fd5696ba3908aa253189cbb14e1d9372580470e95a50a0624dc906976d14d229ac00f977922522a02bbcc1e306a25dde9509773847a08e416a8208a2533b341f7839f083a4b8c47b82c30ffa44a2bb6c62706a6235270ed6011c3a26e2845c71910221d5c3ac89092115387628195a5241a3872bb1c35b11a93876bb188a70ca63964a848e1d126e189c46a835b0042038c0c2976998ae1d5c4848650aecf209c3ab5763926e23343138e1d94d629a45408a4d1c3a284ababc28b11395696ad29174ac03580453f574f8e3220443ab8759121207940ee93f2ae8f1c6440887570eb224240f081d727e55d164848756ae5f22bc6d9892119095c960ee8baeae3b2424b8ad695248e1fe2b79c35b119d5806b0096ef228f2a3454c914715115bbe53796ed94ea5ba63378c1914d55aceaec8c9cac8f591cb5996c32d9f2a8c52d8e1d15fd5b0e3378c9cad672884b0c8a16ac8f2b2454e8ad514aa422450d503d86a640f2b1fc135029e0642b0ec8ad03561d62b05c35b207958064908f452b4b2e6c42c93939bf2102a913c93b272526e64dc8a7ea41b188c9fd4f859276189c7c24c6594be290c5128dd1157526e663289370a0626e4459860d119926e653c8a7718ca26e49138a710e0629bc2d2920d06a6559eb3588a4a41b48349fdc9370b421bd2913cc65137229bc53886230c4e4836ad2966b06a2483453649b9937229a26e8c339244d26e64dc8dd0a7730b7c11d823d034e50840f6844d052639aa4dcca7914ee140c632893711aa189c311801f2bda18349dc8cb127f629bc53895a52cd626e4ab355ed85be08ec11e81a704120af415d889b0de6112aad2c70328594ee649b88af22ea39a6bb893ba9c3b0fbc9dc4dd198ca140c49b88d50c4e387446788a91ba2194a70ec93711aa189c7348a4d1502284c5358e1d277139a649b8e68a47f24947344c6598ca22bc4908f452ee24eec53f8c65190658da875c611008205540ac95a50cb1319653a8a7f2bda48fc875960118ca19bcb234c6598ca2b52b00c8b306a6454c3298611210e17eaaf6d0eb297b58fc53a53b9866a423291fd23f14e931965438a9d14aa0b941f7865301da31926d2cda5161d48fe9dc923e9ba35a84194832b2b2637429dcc5031166234c3089152a47f58fc875c503127259b491f835706b229d4b3593b91166233487586112bda19bcb0e53b9a1d629fc3379600a47f52f453a50a78e0611fc3cb923f214e1cec41993b8a97b582cb3694bd15222c3c5668b012d92297c56e82e50b4a45a2b05c503127222cc46754bd8a0624e446a966d0ca61944b0596bd297a18a471896c314fd52f6a5e8a7eac1724e446a96b32c1618a416f8e3119561134225812d02aa0f9c622829104695acea7a96b314a95b0e3378ad521d60b7c22596b987d63132a5ec66f21d652f416f85270a5a168c44e87e911355ace5698d5f150d59b649c850317a60d3445988d50ca61944b5c966d1772149c2a9854f2d655ae631696a11d4a2ee429385530b3a5ace28f8893113a0acc43456a180b204ac0495629916658a2b36cea501ae) (q (ReplayFast.packedGroup 6 0x78c9478ef12bd161b617892a3254a0ca40f296a11b05591e412986ca07b29bc54088bd173a601cc3588250f7a0d4c950986d114e40f453a868f2c8e29e2c36c7570aa261b2c39c59d0a1161c6952986f904a125c6de55df917a2e74c0382f10e321ef4c1b881122de1d640ee986f2fe64a8caef84111d2657a2c37c52730db1244b34586b86a66182c31c7c506a25052c30c2f125464a9419481e5011200c2c2fc15d0ca561663ae822f0eb161568e38a4cb0a744941315851aff229b2c24c68f1501438e25990e2b06f1ef438a58319a2e2a02c16c041303f1b0cc0dc409122505b60b686deb02f05a4371580d80822d265a482f9021646e2b2fc6290f9e597ab9bc52f2e6d2d26431825d16921c9429787fab00f22f45ce97f1ae5e5f364969288aeef0be4749912526fe018ab97ca4d14fe29bcb36d66d14e95bbe47c88f507d620cc789566da38e29aa725c7c91c9550764578daf12425dc4a0e966cadd314b4c0f842cacdb24846d7958d1e89598631187c311a9453653c8a6f13721aac356834d12761abc341966115ca01048a682d7109e4d0c2268bb92df2155ab30c9b90d5658dc3419646aca72ee422656479a6e29b2b20ce8d2b055696ad28a68ac6f1f24b14c9370c46168446a9293256956964dc86ad27331a0cb968f5e991319bc64491e8a667078cbbb4e079c0e2d6a5cecb9d14f91c5638c8714973b4e645ce8a79266656929b5c4f70ead4cceafe8a7f14de58dc99987c929ea29d2999ca6f2c8226e4b1b8ee108261b442c285770b0224e41a68bd31cce2354754889311520b74999962914e94cce947936b0ab20e649998030ac8329bc49c95fd069a26e40ae8151088e0e6453f936ba6d629d2b1bd807137156964dc8a4f300e42643e58e66a09b1584826549594ea5ba453f4b9da7322e7452f8aa715222b3457b95fd2c322c3a5ceca6927322e745375419914a34ccb294b9d93721a0c5ce94192bfa4efe9df8a66a8335bbc53f4b9d973a57f45264b9d93721b0c360949528322e74700972e973b26e43e48a7f0d821b0c49088af173a600c0204b9d973a102c158951b0ffa2252a0cc921115e569453f94191096244420582b1056e41c43fe8746a83329eca0c8a6cab4b248445787c92b4a212c488840b056222543fe8a7f2a374b8ca8d88daab4b29fc3959636a92b296cb618a64a73329f4417d7cd0d060bf441786af0d561ab4b23939915220104381870b151e2a4cad287bd292956965478a9305fa59b4b2053998d561abc341966114f21c0c3858a6f27325692bb1c18906b25d8aad2c2fd2fe21ef4ad28a7aafe32b6c69b8ab8afdb0d5c3e788d4aec7189c95c5661aec624bcb3057638d5a1a0cbb18b112a5a23e2bb1c6830d5a0bf4381870b2ec65906bf697f10f7a5694b2088f8afe3594447c57ed96122c5c3de95a4aec71aac357870b30365acc3fe8811162a4b8c55456b399260102b36c8111925591ebf68a8715120bf4b00d66b2859578e98288ccaaf30d7446a53b98c4644b29cccfe90f9243fe31185a1244a007495a4fe99f0a06241ac862730221f2c01092b89f570d5c9dc9224992724dc3e485a11925393e16a97f0905f5f343418fab1c9e2a447f4882f154e605c7d08b109fd3393c5489601161d3d5e66e8aa69c9f0bf4381870b1fd2393c7ab8a8f15261ef4bb14f578e063fa472782fd21fe1f247ab50ff8d060bf4af187bd1eaf4264733c93906ae0b7c75486d102ba399a727c70305fa393c54795dd2d662a5a727cfe90e161c0c72795dd2cda3722727c2fd1eae42643e590ff1c9e4e64ad28b1520562be29cccb0716124e6457a50ff85fa591cabc4f57950e2a745628ac91eae2b527f4d8071fd120be41793e91b913fa6c0686c30d82605c49088af0e161c0c450870121fe010442c98030562606c3de8fe93043226c6eccdd91129606e3818a76b02f2484b30d5dd1ea2372287fc04114fe29ecb308aa521fe288ac06c6c30d821c0c380956f15960104b30c8af2cc2600a7d5d80d1f554dee201937ab01b6034534581186b218a48d3580d99766034537580f99d228b2c06ca75205629fac03c6c10d86601602088af0806600e49088591221393e314801b0f9e3c64368815b02a2393abffc33514253eae7d58a68ae1f1c64b30c8112b093eaebe686831f565982ae6ca6d214e29daabcd5cd15f93eaeabc8fab2bba29fa7d5d7cd2af222bc53782e505fa3eacbff96f32e1e2a7c56d8a0987362822b87c2e52e1d5ffea168ae29f57248436186c1115e5ffc53588af07363eac56c8041143a2df41f58ebaafff2bf45568a2b00820e6c75d88591aad5bce49687cb2de55fe63e486291b655fd67fe9848afe31f2c44a557985fa55e2bf6ca6f1f5629c2bf1c8d72c6d5f7e16c81e126e55f7640889271096245444987f3169a168448457cf87da5712be6c9b914f95f0603a86710b895ede03a85c4a45f1e649174959907a2562b41c2f72d055ebe36a8114a81f0f4ca0754738b4e51ca9bec8b726f95e66499945aa053216c4578923121e1ab438f86b712220574622902900820adc3fd95850aa64f9291ac79924695a0ea9c9534ab5b56b42e653b9927a4ee2741c8771d0555d64789682874723c41d153a5aaea3e125c9c3fd1725360e1788d82a67f1c8c99f46f18de24e92a07c02b281d5e1e3ca931ea3eb) (ReplayFast.packedGroup 6 0x3a6cec03b007a5cda350cd9d11661a8435e89212dae38ea782c4011225386eb50832c8d433674049946d0d42024c65d8e1b14fe29bcc468a789c37367404988b31c5a386c9a695fa8d433674049946d01264fa46ce8e1b13721afc35d88b30d4224e47168fcd21160d3476f8bd31b4e179c0208f0511560bd4007852f13f25a542ac96309e0b3b6c69e884f05ae003c0418e8d1e0a41c415b844aa1174264aec91a88d43386c0498d9d116638b435087bd2115504e039830e9c37367470d946d0125454e8bd8acc9c3736740499413292a386c8a9868312723f3435f88b32afa05ac05686bb2e9e0814a8883fd05ae56ac160982107fa22cca86837f0716111432b88cb257e17f2a86c8b302d622b4a86878f11962e4aba7c2f7008222b41fe82d704b206cc16095ab906623d4ad5557d9b3a024ca09915312723f3435f86bb11665bb43de934d119e23342f58099001e544438d83fd05ae3ea47d1889b09220ae44078e310599026617c810b0082018c9b181330131386e0498d9d28da024c6ce91531c3655f445996dda0fa003aabec6bf0d76602c1fe8040a92b32ec04954139b3a024c4598e2d86ae24e47164e3d841208ea4fac8b30c2238f2394d49514d11a8645987bd0e322044ba788ad0eb2184418a89f48127024cb4889b885df1f2cc3c40938d421f246ce861111665f34469809305e24a4c1a988ad05de601c26184bf11d662140b58a7f0e521afc02081ad1fca0e64c4a4fe585e25a1c081936291d70bc4456907d001e042c47586bf28260104031832126c50bbe1a982f10c2222cc366871b310a003c35d86bf021601049b192a3063e61ba049c6a11b3a184445987c911a6024c1ae82ef2afa2a04b6e861111661f2446993810bf617dc06684c3097e3f942ce85330ca155f6be687c90c2222cc91686bb0d7e55f4b76800f0e3612347d456ed8e3a4d82abec2f90216029c020806300fa315c9b1973f258a37146de5363a6c60e52916c5fb0bee029c25f91bda4e24d8400742ef9b3a1a8430888b30f92234c049835d310641f417786831c36003cb768a809c371c942979511109e46f2177d3810bf60bbcc3246a195021a8470d4dbb913a224c15982e08ef31b7c0b88a128d43367435088b305e21de483e8edb31261aec35f8a6f14da29e453b800f008236eca1c825d0ffa4b4cabe87f68d432a043508e1badba454a6f7d2710ead32c65698a2b14ca2c1c5248dd115811a863508d9d0ef2024c53f8a7514de19bc6f78aa7153628d45528a51196248b26f7c66f31011a864968b6e81272a046f786a11b3a22cc3e580930c222f9cc3c8dd5125a621453a86831c3629bc3379855154a36c455457f18ffe29826f7cd9d11661f2c049861130f241f46f786830d7e3904b76d5553015390600780ad1c8137beb7695e881271f2cbe686a11b3a22ccbf882f106a261e4c48816b1bde077c0ea986d005a024c194839914fe625646f88dd230a1ffca935891803e0bc44568edf1db66242c49c2f11db63b7c45688eb001d6246007980b021623ac60b86bf188a0104c47c2d50475623653b8a6d1e1636eac45c66f311361fc535507d85ee41f2c43c1ed2ee51a865408d9d0f9661e445986a10c22620cb6e9884890b00a44e48484b10b61dc2fd5883916660dc639848d16d11a8653c8d9d0d421de64598719306e2044484916f0ef2544432c46a1abba1a843419152b10329fcc3fccdd14991a8672486a0b0fb0d4c847587b951a2b245518a2114b60e6c86e587986b6423a8a9d1531b3961de8438652af4b5e9430058078a16119c9bb57f3949a29ac53a91f714255bb62fb85fb08d2421c32c41ef852207bab5cc29507d1543e2ac84a496df2dbc47254f589221d5a6cecd9d14e1176e2ed876e9eff19bc6904d9d917a2e74a0e8a791b3a5bb453a4d9d94f229bc53a8d9d197622f45ce8a7f309224e4a7a87c92a1e233c3378f7eaa1f22a4453866f1502345c41993b705ba543c01696b92d995e061ac862caddb29ec81ed44f150136765388a6f207a601cafe8d9d2c8f29fcaefca752ba329dc96687ff14f554fe45789211b1954361c186572dda22b26cec8bd173a601c89a941d1b3944d6178872704be61d4a86884d008204241ca978125453676c0388bd173a0bc489a88a72b9623ac77088bd173a601c1789135114e572cae888eb02ba367496248eb821623acabe8658a26b601c81e88bd173a0bc4c3a91352fe6042cae895df30ee54fcb239599185554fe9528527258944d645e8b9d300e61d417883511fae5fccae898792a7e4a9440a8527226961e608582f130ee61e41928e9316b161e608580631de62deac3bc07f014a018abf9c8bd173a601cc3a97f3001d61d6427825d2a195fce2979807117a2e747478041082210b401697f2ac8f042c17892a30642149c0318ef30cb1577ebe181e905224b4aabec527254540f645e8b9d283a40f2712c8251c494a3e38c82f103ba5ff281ec8bd173a601c17895df0f7a40f4947957d0e3a49c40859647224a209c0f283c72b3258b4ae8564785e22dec0858ef31b060c84031557db0e2591c00681dd176200b41e48103279230ac12c8411007a14ccabe5647b0e2591cc365871805607945d8586da54600c40818d82a51f40f4c0395df0f7a22f45ce92a130da591c453871b11a618b4c3884970b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x483435586af256a36743e4822d0082226c44e82b9227e5ae41c74e4f926e483435586af2d66315c08193b902620e42440c6a1012a1f2449b85a1110248343578cb3a37655f420848818d42025431187c9126e23542d08881241a1aac95a8cb31b3b55e406f93b899671f241168041109e226a62cc70b0fc122063578d9c894b0be462c40958d4222f404a882f2b4a453452640958d42129404a82f11d7a0efc1a683291966393c00f96a1072a5f0c3e588809c9f3e149f487cb004132ce49b834d19660ffc1df8ebd292a07740f296a11b06195c484983699670efc59e844703125a8204ac4a50d4250fc49b809507fe0ff4729888f14fe0104b2d8a6f19662134c178e4f18c9394e35089370f7a0104355940118cb1664355889b118f10c437d40958d4250fc25288c700763fa404a888f196229bc632884f1967342c6594c65894a231c04a86a1111e00fc01d8fe9287e29bc65884d718ca1e4c7298cb29c5f1ff467bc39911b932ce536949f14ed32969c88b0298cb0b5c49b85571136512c40786f30dde2334b6b957a812b0b5c35089370f7a025462982b92896203c1c781871152315c73588cc918f1a84463965b2a16500402042fb85f62c0a5cbce6518ad231e350943f094a24dc04a888f0042231c3c98cb319ee596c5bd80af1c5e01047278883227e2e5c652944b071e111417b8331001e5d44b1784a714de2a046e48a6d18ca2b6c580918f18e9319663282fb106a4e3a652c02f1949393e2cc89372bd608bcba986fb09aa061c8bc803099ef4e94357976299675be4b6688ab2cb65ba46ce8040918f1a8404a943f126e3e14b2d8b7b118e02bc71780410b32226c44982dd10623296ba9851f2ed1231eb2d8d9d00821664c178892911f24dc3e58fab2252007a04ac6a1126e1ef47c2801f110202542cf944b118e225444782dd13d24c840f348c78b3e512c62b8889030e040c9228134911f1ef46de95110eb10256449882518ae512c0c38103026a1bec37f84470bea02549fe86ab0131220649b83572bda4892252c6a1287e24dc7f28e4f2b56223c17884a5109e0ae415f838f2546167c742868311021e4c67b4881926e5db44638e58894b1a8449b8fe51c9e223cad5943f094a0ac415b8cb30f26329489a859f11024a8c9e4962d0376372453b8a6d178229ba89ac6a1287e56ac4478fe51c9e24dc25282b7056232cc65294a92de20bc489a93630dea1bec31397b8a26b4a8c1be85530ca9396658e95b72b993296c3a91352df21c949518ca49967155c44a92a327924b4c0159728894b00fc26b86a119664a8c2cf923b0d0612943c98e5319ef5b8cb078ad515862c24a8f8b16894b1a8465992a30b3e24dcbb684a499670bc4615838f0206042cbe19686894b2a0401f84d70d4224dc44d8893055a1294a8688c794da29bc67b8cb3118e2c0267bca7708fe3b94ab0488f9fca223c4198cf714d9342e6598a7699ef29dc538939114f1223e447955f111e1a0cad5803f09ae393c01086a11fca24dc68586ef0b3e1b9c67b803f2af2233445495031cb2002cb124e599daa038c72c809702664d8aa81c8a9114e09747114d0b911e1a0cad5803f09ae1a84a1f8fe5126e342c67bccf71ca70974b7c84a52c625514085977a9a17226c44982ad05a2129489f88312d72154c2ac838f25a622ac17b8d0a894b205474684a50206540cbbd488f9c9e1a84a1f888f07d65cdc540488fafae56ac01f84d71c9e1a84a1f8fe516f648ec44795a92ef629fcb6b82c1040a5c6c72957d7ab56393c350943f15025f5c1f5973794d629349c49736afaf1a8491d859f287e24dcb6b8653020600c4168889505825ae47298204aef73c4c4fc800eae530a4cb9455abab561a84b9e86a12cb648ee49b8e85a476189c37a4b979d0a2e5c00680412ed31354b17574f851a0e52ae6cae3161e2c1c9c88ac0aa1700f46ce88689c9f1a8449b87cb2252007cae686ab0d5e010416a8e4f06a2235411d86e7057a226a727c6a1287e24dc3e591292b9a1aac357804105aa007c7f2950b05aa1abc35587cb287e24dc72788cd0dce226c44e936f2ef608dc17b9127852607b2727c2d50f9622a4bbd8e4f0aae5f5c4549127072e097489f55cd8d4224dc3e59129003e5da416a95cd06a208ec11e81fb03be2decbf4550b87d6542cba7823aab9b5da435089370f963f94a1f86530206602c74695cd30a9602e35089370f96393c427980b30ab2a745678ad315962e7c52a580b926e573653895cd14f15f5e08180312d7242f2bbdc03b007e0ae49b78397071e08dc081973eaed31a8449b87cb225256ac020859924755d3e1988a812e6f5f5c53f55ab9c761a82abec2b1113555960068fa89fcb1a847f286af0d560104b7888110e3245ba7f2c6a1126e3f942cc95ab24771becbdc86529fcb1a849af95652b5655f4020893716f648ec7f281dd03ca5fa2b6bcb7b04b2093cbf4523ba5460f242cf923aaafb56ac3de893706ba55f446755ab8f7a24dc31388cd2afb229c32981032ed1559635087bd126e44a400f804105aa314cbbd82d50f7a315c0188e4f03c24dbc11b551188ce1272a86cae3161e2b0458a8a4909621e7c68c54959f0a0d640c4862725721f1401053e992760d64ab251a9803e08f25b1d76716c61d5a845c13b083d38ee08485f49b3b36740848b7b0ee6) (ReplayFast.packedGroup 6 0x2dcca21805b1be6003c494887f05f2042c962822f26c614ccba08eb88717510c3568cb30f6a1ea442888b500b62dc45b98c0b1252223443f822f2e821c8445685d505c601941c5864f08d21e4415a8d6d07265bc41cc8f2514f653bc5328d0514b90e2e390846f0cae1dec1c582c0acd34b2c2e64cb3916a32cc5b390ad2c9e1b04361949f2a9e2144769966896cf1c5c24996ed16ce22b2659c8b5196617ac428891708120104b90c65116f637c2b8dcb13160a36c458c4df1916a26e43918b3e9b2f05f46cb4cb3916a016c36086c30d5a32cc5d588511be20104494891b2dc55be62d18896adc75d042ea85cd00ca18cc040800f0e4222b494082e31ada5bc45908a772dc62aa43ff8aacade32c4c58287ff163135b6b788aab154a2aa45288d6d14695bc653e8b212dc629dab74c7a10f4628dab71d6e314ca58e418656e3949a0ebc1854bab8d5a1b0c36088b500b61c5cbb3875b1cb25d040f38b7317565b360ff94c8ad6f2bec52d9163147d016ea31805aad0f130428256258ca214cc329802d270d547e36086c3291d016e02d951f115e5a1c49087b110a258946d956b383fe1e2ab12cc49121e2444361840b057658945d6568780b622bc490977110a2607c6f8565b82de107a6f8cdf10081596617890ab078e0a141ca56379bf2245a3a7c8650e9d58c639084d0ac5f22bc4908f54ac4b1e2c390959cac2721445cd55ebabd64ae2af6c6c110c214b437086590e4a10d2af5d7d3031d57364ab95b78386343202dc92100b556ae85686569867187461955a58c420d728acd0ad22b21fdaa0ec9f901235e6c007405ba83a016c64186ad28c622bc42589112ee23e5ca8f8091056e0ac483887fd14d629fc9acd2e314d1456685687490ff5016e457977100b534e6310915880b7016c457982d00b601043618f452b9230b2048c8af17362444361840a80b74d6445794631be62164c0182b130421ef402d86212b59016ea8f93591f2e518c4578df310b2600c15898210f7a29fc01d8d39115a56943fe913f1b3655ec02d8091255e2372ad2d821113208bc2d185d50a9e59fa809c7fd295134e67cb87bd1a72569480985cd0baa59fc465846d001e14ccac98ed0a02734e480955a99a9228c2809c5d52cfe02442369012ab4b1d241175359aab21ab49ac557da4ae0e4aabdd6b70ba931263608c48aac3100ca285545a48a0242a8fd51f124a22bcbb89804aa3f249436184051e89543617a8ba2a4ff217c93f548f89a23962830c8b120c150464dc84691cb1468ea478d3c9d0b217c3fd40998d4222c404c8e851242607a77fc1092e553a1604c86a1116224846d798669ccf003402084d110ce3bfa505c353141532ce39182f700822e344338e848c5b219c00784c11da517ae20393dc81331a848a68e670e421c8c38f809902120574a8840998d421ec47338723229a22c465991a3127238b45e988cf119a0d6481c862d0d7617ac04c462d8da23b8431682032851468e65997cd0d421ec4733871f0e461c84455914d116240e40859361007e2154770936327ee50443c58c45234550462f985e700c60c8446953f79d725892066c7171162131c30898070bfa234c066801c99671a843d8914d126e32cca08965a99671a84458914d0f624e3c49b86ab19664fdc02084a5055a32e29fbc6a12072399a9b0c41127d1468e15a84a49ccf45349fb86af0d421ec427c86bf1cce0574084803b11624d84424877323454d8635084f927ee00ec8a686af0d7e04240ae87b11cce543445893612a2300ec00782f927d1543649c87b111620034101878d0982310ca85d781119d4fde35088b1229a1ec4a4a93f7293f332c02053f789f21a843d8893911624534a4a8e592a161b442668bad27ee527c007550ba92a5964a08c85505ae32e42ab86ef101d4fee101970c89f3453434186a111621ec4a4a93fb05ee332c020815d09f23a129fdc6a121fe5f348a6941102124fec007950b08d23a3aa85c6a1229a22c43d8868309f21e1aa08c8b10f6252545d69411001e0104a4fd3210949504645887b1292a002c020941110aa4f2449b938f113552562c085850f0d504636894b51cb14fee0ad815d2eed4fde368949d1cb14fa6c298396a7930acc1578788a71f1b9c37688cca6430ad415c8788a5a711fc91dc1c9146d489e56a980f15c948365ac919584ae205c3fa4fe9a5a23fa28bcc783112d3ae60168eb8a2eb570453f4bad9cb231145d68788a29b2dec35087b1116240e48a688530f0e132c00782f71745453635087b111624534665939ca29b2dec35087b11162194432981091cb244d6234800e966b132c59a50ff85e22e8a7f6cacf15f24c6456f4fe99fda2af27f2c03f007a5d443284fab89824fda742c789040206bcb90804085f72aa476682fa9cd72b2c56d8b092a5641a272cc78d26de1e1a4dcc57f0af61e1a417c7890b061e32350c6a1105e1ab44dc88af22ea248cbb88b8c9ca7196408583872e91393e8ca8aba9b3b24dc3e59128905f1a8404a88b30d521834a089254845b0bdcbae838f072e0a34b0940958d4222f404a822d105e26e452686ab2c6d08b63508095045a60443e490ff0d56489a116c6a1012a188c49b87c90b42367411696290d564fea6ceccb30d5e22060a786fc845b220435080950c461f2449b88cd11522354a1f85a11c9e)) (q (ReplayFast.packedGroup 6 0xe1e5858db1160108c656f8ca5157906ce5878ae315822c54b7c8d5881033b941be86510ca64afc92a837d00b6033cb0e8ee50ca619440d980811252542411896f71b8a58f465585d108560b7c218863300420382118cee50ca6016cba08231044b24a41158653122a215c4c78c1f0baa173407e8bd701ba3982040c1b306fa016c067961d1dca194c32880812dee42b4acb8dc50aa200f42b985d10c6608941c388a7115261c4ad6803105c2040444b87552a61089602d81b301023b9432890ad1b8a08ac1be80cf0ca603b411283878d4e5a22112c8a72cd629fc53c822514a6293c52b8a610f3659bc6ae87d91ab108965908a691aba35845e1408180b608acba0837d019e06cc040822483670df402d80cf1dca194c328810302120e1c0d9892908025d921c3d0ad2bae5c9c62b81ef8e3a076c3ac41b39dca1944b0e865302125d440818b7b06fa016c06781b324de2d8a0d9c05b04565d0477286512c3a194c084810316f60d9c1be80cf0a2234240f783870082147c2b98b3f00620654135953505b6074c44d890103655be63ca879b157106ce2ea85cd115a2f5c0d980db046d54d66e48d0b14ee29fc6368f7b2e1629ec68287ff17421f9409397a683df016c77286510ca604240818b7b06fa033c48b88a7115217542e68bd701ba036c020851f0ae62cfc01882532c6e0e3c0f79534ade3304401888ed05221d62b0ecee5028e0df47728651257e194cb0e9255916e49543008609210d58761be805b019e08ac7728651007e371401d86532e82307c42c803f080e040cb6b891711520e3cb5c83e91d720b44b7c53f1811a0cba772c05b14fa0df402d80cf0d5a1b0c3608ee5237b4fc40204ee586fa016c06791bd04561af43568ee501025bdca79849309361b0c36080410d5a1b042d186bd0d0658743fe8c570eaa040400796f1025a0bcc19656f185323054b74561d90b2224c44b88ff05a200c408092712c3a003ab74cb0f15fa2b8c5608b15152e299455684b10f361c2cb71d0c922221daa040c5d50b9a59fc319808b0102595e9388b629dcb46f4115805b0d7a1ab436186c10d060df4772940785320102772d40708e253cc0768a7f1dca2c0456d8ab916062a9454784b10f360e7c86492e319be1f6445183769dcb3b94585957b8f2a5952772c7ff284e2aec3d08ee4a80f5d04a0397411b9216e4b358c15114a32742a688d92af60194092804b0b9e18cc05a807912ea25344058807160555ee5908a7706165fc2a03cdc9161e2bf45718ac1162a2c1c54b8a65155a1e6c2588e092192444641b9110a37b016c8de8a7c9bdf17542e686330116020462b8deea7e3216449482d7304146f61be805b019e1ab436186c1237a23fc4839821280e44149f85407920e23fc45488a70d5a1b047d1889318ae040cb74957aa7e31b04356837d00b6033c8de88ff120e608411586c32dc611c49f89656a37b1b0c360974b280e3cf4a7992c52de2124c8de56f188e20df402d80cf04565bc417888ad16e64b043a488590aaa225c16a96579a16595ab78c10308e20df402d80cf04561ab436186c117d629fcb7885a300622dcc16888970ffa5c2ca138aa516762972b85d70b16155bc62478eb92c62003aa03c37d00b6033c35686bd2dc65bb42ea85cd0c66022c0408c57280e1d5ab74c10302664d8c5b956e38d5a1af402d97410456598e53f964594d629ec53b8b9f149958de16d823d0526225ab18c2f7008209645c6838eab5b0d3ca0a551f94be0e945874d6dafde327457e9645152d0df61be86bd116a35b438b88510f520474645958d175935b66b6837d10a2047435e8651215a30b26b6c37d10a21af445a85eb16fe010426786010bee1824c3b438b960e29948b18a4886fb0e2c1be86ad1ad9478e622924286fb0e2c1be8d6da9be4b6c5a084d1248637e4622437d8716216c38f837d116a016c36086c316e61dec940874f1ada547a3a7c85b0e3e1d3c29784d12486311415a922110fe1fd23a7c71f1d0a3b7415b9220871721448f1838b06fa22d448789292b1a22d448b874f2b5a1c845d655ad916a245c205874f057613443c5558d916a58daac5c851122d52b653687a114ed4b2e16c8443043a0a5a8f1c38b06fa22d442891e3121e21fc1178c2c9757247470c438b87161ea45d551b7add229da1c5c6c30d8221441c580410ef6016c356822b196622d4733837d1ada13443c582af2dc6127c9298555112d35b6010800b0e425044769967f0cae118c2e7810d2a125d041af8633025203823bdc9292ac10e2e5b9877b0716494c117438b916a1b043618e670ef6003c02d86ad06fa0e2cad6477b84561b0c1be800b0ef6223611794f3227e04323bdc05b0d5a1c8400587b510a222d436086c31cce0df4ba0877b2ac2244476a82bb0f2211a4b3f86570b9e0434319812928f51dee390822b10a21b0c45a8929111a24143bd8791056a29fca638c148ef7002c234877b0cae0b04086802b04cd32ce45a886703fe1e24b18878a975722d436086c31cce1c5c5d584932a3d1b86b318a8c87174b2c2ea437d86fa1c7c42d8b4916e61b84ac694de86fb22d46598851071617ac8f1890f08120df25b8d58b2b452cd63908b3500810df6328865316f6040c1be83892ea20104007857b0a3e52b40189549236d0e2e45a86c30d82399c3568cb30716) (q (ReplayFast.packedGroup 6 0x14ccc26498f8d8206343618041045a08ac446422d801608ac040810b258a0be420383910a6616742a9954b1d7106365b9818d045a1b043618081092a122c0078e832dee0bcc79e84990456016ca7997bb1dd24924b7d9531227e0ca427b81d52a960d920c6c6c30d820634020437d90a21ecc3c5418d845a5e54040818d24e2315c6bc418d845a5e543618081165a06342ea837d12520b5c201844b064211221bec22d00b608ac31b837d111b29dc53d8a7f14d21ffc9718a6a86fb101c1788b95157e29f453b8a7b14fe464c12cc79514f108b65b9885906fa3cf40408495093208ac02d822d0ef624a416b8403019e226c488889509ee22a441889bd2df508b61be80810916003c42c849908e2016c11586c3045a09644468cc90a0f29f453f970b2af629da12cd4f317ae216404086c30d8208acb1881032d720fa41688f110ba108b61be94f30102122c0078f3d0c3e5bec040861f10b21b0c36086bd0456016c203963102060964b5c83e9229208b411782d103f6225c1af84fb25710df65b986c10102263c3df9271209631543ad8e252ece187c3fe85d517ae495c32b8533001a079c16a837d1252100caa2437d8baa016c115837d237a3054283437d85aa2f5c032805b04560204203839306c20ad41be91bc96b308d472b82c0931f1b04040805b0b9a263c5ac85d50c3e495c09586570a6611a46f7841912520b5c2019244a6831e5453b4def8cae144404088590456101c9b18def115208fc15a8d4714ee29fc53d87ff0fc94b2614a82931aa513b636186c1116a216cb4f8b73001e13b4664528d837642aa937c3610469493e33e8080a39b1f1ca2f5101ad262932590d66b16422934534910114fd106653e8a69149a106453551bd96325cc446e5117916a1944b4495971b8a5724205890f1be22ee421782f50651437e0f08234a1a31eb438b97669d6f0d5475b467db07a19f27ecc1dd25193f46b6b91cc9dcb229c489437d96421f1c11d801106f937be2528dee9d074a8cb184def8b9a175430f8bd72af9332645a90391991373e46d8d430715368e38295b71b9535ee2348ef08a8715242a186dc9a872c543828b06975713042374b958e024d046e44b59805a12544c74abfa0724d022e7c61f0b9d263e2e6924f0ba921de3dd823486fb29d4509911714d502e620188631229020605c808106fa016c42580cf0fda263c38c881110ee1c5474a96fd1b9e194a3b8d2470ee11fb696d86510ca6149c07e8e8d0fd9263e4c780b92c9e307a501c56514fd263e04080b910962d644c79195114e2e524fcc1e51fa1263e430852d175257b233ed0a90ca5151668688a4817302e402d86ad06fa1b0c36080cf237908963fe87f68173016c04086c10d5a212c1be80cf01722dcc586898f13f608ac58c86bd0d860894ba084710a8a0994c21800f04621c6474188ff1af508c6856849f0fee15541184225819e2c344c78abf15c212c454a84d714c619f4112498f957e1e7c3cb8a47160a0b5438c88111f46225a33ec471161a2afc067854509c2162444b947f055a368c38c87f48a8b1ff44088b050e061cea112c2e5157e2b844fc8def160a1c0c3cb88a5044a34443fe8e8d02261cf40e595cc81731b043618041131e29b43cd8a6b00b61af404086c306fa08ac33e84710172263c53f85451096033c4fd93590ffa610c00782f5010e29c434184b11c2e138404d858900c6225c32792c8931f0df453c454586fa020435e86c10cfa11c426b826514061ff453c942714ed02e633e847101021b04356837d00b6033c11586bd09ae1b0c34185b913f62eac4c780b900821f4c31b82990a8a2a6c5598ab714a62a1419b839b05ca30547ec8da130d233bc185867304fa416c4af894d1346261413780f72b691516425863714d61e6c60a82990a8a3ecc6a18a8914ae430c677833704fa3f6c5a98b310b1612bc2704d438ffa1e6c25884e10b12327444b947f11b21b6c1618f270845151656c8a8d14b66094b018cef066e15141b5827d20ad02e657e8ac1155a2b8c0208a9714ca1e6c2588e1705320cdc1cd82e506163f6402284e109c6162c05c8db8931f18dc5538abb15ba2bdc52f8b0f1522547c4c787fd1b42610c0078cef209e3ecc021827d12ae25fcb8389409757099450187fd131e3054a138b06931f3054587467d81021b04356837d00b608ac35e86c32e82603426b89f90a0e30543fe8225b08608940074231855a225a112d6690ba906ce0ef823681033b941be80810ca24afc0d988b72cf106ce04081b312563b94328865306fa016c0678147046219f442b9597131e350c60f859f10fa03f4202803108920f44112467d92561944868891518ca3712236c61b21bd08c6495867c8367016c53e8ee5010219442888bab06fa54d42819541124e49bc2cf85991b8a14ccbca90d108da00c441998711b9206ccb0e8ba104622c2ab0ecb0115722b6c3cd8c74aa8354d477280810ca2194c493926f0b3237148688859131e1be430d90a8aa6b3b94040865302121944493926f0b3e16642999751273b101cb99526f924e194caa086fb0c365ee292ac91510ae4e72888c40b2d1102060408d6180b629f26aec4a709be5e92697c2db03be08f2684d6f914f132ae2c48d2e994b32745878afd15c62b0458a8aad14ca2a5c385879b096235643b588392221) (ReplayFast.packedGroup 6 0x1af436183c50f5222d438b8e592a9e332c9408fa8878b22d402d83e1298a0f144de8ccb0c5a1064b574467a0d2420220cc859080e042c2528c2b055a4a8c2ce88970aa64b121e2c3e1298a016cb578a7700b61af420388b516fa29bc1e28abd230a11fcb8c43c5916a101c5be86bd00b60f1402d86bd07c21b0420388b516fa29bc3618e6710b2119c20c954f01aa3962233c05b0d7a0f843608407116a2df45378df30d86399c42c887f045e10662d282f10d063f74834809b094e10640858063185601941cc85c708fe524220cd039001e1e4423782b50c9e0e5a1f0c8b50d821af402d83e1137a332c31682f90832119cb358a6914ee13b455484fb153d13b627684fb14c23c8c52244fb8e0a50b2276ca571e4628ea20cc8b519960b540ff8419157e0d8443b441990b2395c0f682c10526241444a42f98016101c08582f916fa4fdc9b143e180b61af436186c108320f8417dc05b08ce13b435e966b06be13ec17d84fd160a297455295b1144513f63828fef285a282452b44fb80421af402d862b0d861b0495c818f025204bc01694850cae45f476a44ed952a2a4c5478a852afe1c146934467953a2a1c5658a551e4628e21f0c8b5080e2df4c2a835f07c20bec6588a770e0a1ffcb5b866f1b9e5c6a1f0c0210c564ae40c78129025e04c4a4283e1072110663da8cb287c3017c76a418d8e2e1eb472c84c129b904363dd96b281ab119c250408195ee2b2455b8d3715b1016e040805b0d5a249c9424061916a1c7c650405b80c22d0402d80d510961fb4020405b9ac20204086805b01aa194c03092db109626f41158b49093211c401d8ec72f6617440c68101001e29dcc2187fd284e29e2115c03b007e22d4a6f871f175904360308b490076307c06ac05b010226f403080d5021a2dca0e6c2dd1129043649480812f66212c16b84030832226c92285d509ee174206acb7300c2035402d8081137a5ecc425822b2f76043420c802b011e5e542e8849909ee224c6f687fd06ca576c767410d81aa0204bdd805b0d7a01844de97b3109623fc76f810d0916003c17a80870ba2063408092ba831b3a3401882d11e21043676f8b490d7a02042ea979b283a59fc3168d7a81ab2dcc040805b137a0184bd9884b039a1064c27806110960204bd9805b137a073420c822b01aa0f84086848b09321b0c0c88361031a13b400798430ffa29dc53c870309fa37b416a81fb09f608ea27ec98f09f91066746803105a22252140c887055a1fd20e6cd610d860204030810d091610640c8822b01aa0f8414089050932016c4de884b09fe0634276800f0e4e073227fc08100c2043411580d507c2126423897b31d1a00c4128968d052e1c0438f81bb14ee29e43ca873e883350d4c2796bf001d0a06bd9888705a2610c018800f309e06440c641cd86c20f845908065026a193c3fd9695056a1ff45ac8e9c831b040483b410d81aa016c20c40d593f60182042c44901aa1112030c22b0102016c4de8061021a021424c849516190216030810d125202040428b2d031a5e5402d89bd0ca2194c71881cd050230b442884ff177243da27fc59d0aa6609c44e850905be00720e6c081165a24a40a38401077e042463494a1122a1124ba8801d10ae21f46e3410d810a018402d8081137a194432997bb0a0e371401e803f039a5bdc2e884ff111a4444b7b8dc5007a020424a849900b622a408683651d4a3b04924410d9b8a00fc01e810d02022f2c0ea9530821b00c408681df05b60024961488dadee02043288dc5007e125488b41cd80b6021404080610ca2141c6e2859704561264acb84950a220bf44de836705e2575cb9392a32e422e540ca81d904d6510410582db039a225a283c08501020184329865100b626f4115979b2f2a141c42c8857252e595c4464507810a0204bca80610ca2016c4de822b0a0e30b448b88a716c62232283c08501025e54bcd80610ca2016c4de965700c20214178836701025e54bcd97bb0ca2144417e805b137a08ac5ca85070b2e3f9428f97210af6003c2848031254606540ec8253003a09ac16d8297041607363fe8a7d14fe29ec53b8a792e761f943ca8839048e4b440e689a08a0f194c0848b8b0ca6042417880811f6e5e6cbdd8651122e22d40208fd10a0e4a8c00e859d304e1422283c2f12dae3f4416a8d152e864a8a042c06100b602044de822b010a126424a8507161b194449495971b8a165c654889305ba20c2283c05b0102018404286511b8a2c3424c847104561a9cb4488b50a0d2c360308081010a1264238805b045626f43288b7b1b8a37c4283428192520a020c6c081116e1814c424085a49e018604086c10d8606340208859010a3cf4030849529e64b14b7d810100620b449648f10957f07fc116c01b046d01860428f3d0102125436086c3031a010442c805b137a53cc116810100620b440308929113613dcb7d49bd8f66033a27eca63160a2c346a48a4680c31b04361818d00820204042849529e6040401882d100c208b402d822b09323cf442c96fb172a13dc27e8f1111361ff4144890511fe0b046a581ff14fa263e60a838a810b0634bcd818d131e1b04361804101021efc42c800b001208b42ea80852cfe315c299875f005e1674a3e81e6931f0634bcd86c10d86063402088590016016c116898f0ef624a416b80cf0aae)))) (q (q (ReplayFast.packedGroup 6 0xbec23390eb11ff24a474c488d835e080a360c84b122d119e23382fa8d23159417d4467810208ac9af958085f729c444688ff08ce1b0431b82fb14fe1a4453d498f9d5e4dca348c5a5082a29d48f4866f1a42236c46f8805100e048c5a9802913be276c53c870b179a12d43488de123222cc4a17824310721f9a47fc6c1080208ac040892924a9223604086c110ef22d44288929121d1fb645a958a8ef71c8c69e46c180b6119c36090ea8e9f078c3af46c194e21b0423380cf01020becb238a7f14ea5d846444729820638ca360c22b010222d43608851122e563420546c188ce29ec02d82fb0d825cbc38b88b52be51b0653a8a7f281229da348c6910d8234dc2c746c3850a098a346c1e3069e0c9a233ca7b14e2119c17d944314f21c2ca629600896b12d434646c18d223f7409c86e28d1b1a3483444fd8e4607f4417438795922cdc57a422b8102016c11586a110ce2e6a115c22b09fa016c04083868d7b0e7c7f8462d8e2e4f42115c22b080e216408e8a70845708ac53e4387870e29ba115c081045613f417d8387828e1ca2115c22b09fa02045a4840705f621640678917114e0e1c01f86530ca2040c283cdc516c50e1e1c38419a68229e21c3cb491b9202040a385a50bb20a6402d838717aa106457c96e1230a2c545818aa908fe1204bbe88e312da26944f0816f2fc91066040814708322a8c5569409154910662d28b491b920e1c5ea84070102216448b88a9028e0a6402d863714fe141c97984190cde1a4446f88db07624d5220cd19315e90e1e1c38b0e85f32ec40f080308457016c27e85d9007e020445a93dd0bd6219c20182bb08320be4b5793dd057600ec01f871f045632643a744fd810213ee48d8e1889db06b40f644678102364220cc7210f2211a432842f98e2e514a0c6c7ab0e2e3962040cb730102063445782f930050f9e38f87b924fd0be602d86a10e3e22bc43186c30d821af415d82b7175a490c3fd87b7272906360c6808107ce0be47a188630d0629d449482d7019e226c2c486dd0cde29fa05bc66f1b4234848348fdd0dba1b7c2b080b6831b016c04082f91e862b4c1f38ac90806218c341892905ae033c44a889b0ffa16240c643e78ef60be602d82f901022d2487542f98aca020209fd2e3150d020602d8081027e1a844929560827f04fc04084030d0632ec42c892905ae033c44a889b0ffa162417c43e1888a112ca258bb9052a04c41f342f994fe29d40c6c8dd0dc60e647d7413f8ef60206360805b10b2020435088af300624843d882bb0562310c3c5982109e232e2040c6bd14e2063435e805b05f21a0c0408a6f08ce36947ee813f15f22aa45499619162904fe25984b50b4a0a6438588a5009e04fc53f866f23d21b7c46f854307c2368469080b7827202dc80043e18cde496cbbe84fe827f2a8c5468afd30ba546c17592f30cee275a040ca7b00b61a0c35e818d05f22e7448d94c5027e169404084db08321c2c1f084fb1f0213b227dca831b962942276d069096a169414c8a4d24b61c2c6e584ed151d106652f8a9105ca3e04ba3413f95922b3cab78a9d159a2a1c52a82e5114a04fc7c08aca827f0b9419b839b061633bc3ca8f231e2e368c7a789a7027d0be6040818d019e016ca2182f916262bec5558ad11632471c531841928122c1217cc05b2886101c040818d019e1af431b82f915ba2b7c54f96bd15c61c2c66e8a5705e2106427d8ada85f3016ca21808109b6063406786830c6e0be420c840705e213f46e4829920d229fc1c384b50a0e2be45548b03230a496c3ca8f6d11c6604a283c4fb154a2bd4a9392f323d2237cbbe854309ff0ec44d24387ad360e1a27ecacf2ade2b3456984fb1595106620c86c30d8249c471298711d0661b227dc79523250be602d8683031a510c17c808109b60a648348fdd14ea13ec33791e90dba1b7c2a185610b1e04e45a144fba88629fa276c79519fe3c5c0148b5313c22cc42c7981685f32b24567956f153a2b3452a8ad3075e0cdc46e8807100a36844a6895f12ae25d44d682f9114a177417482e7094b12cc4a042f9914616c46868309061606f403c813f82e24ca2040c05b0d7a0be4a628081210218dc02d86830d7a063417c94c501022e7409f85a521aa337c6d2413f95922b145678a9d159a2a1c5588ad3073e1e6c70b84b12192368446e96a90fb2201c4518377027e42fa040c05b05f2531435e82990d06020456c8a9f15665af457188df0dbe0ec40b4927881030bec17c836700b6531417e86bd031a1a0c2d295e1010241a4b39866f23d2368446f88db0dba34842a18e03100e4134a1743c58f422c0217dc05b14dd0be635e818d00b60a6434182f9173a0f1417d96e9194a12948c2969b0cde169438583e19852229217dc2f9031a033c42c86c11236608416a8f8105f50f165648ac5159e55bc54e8acd150e2ac452a879b09625b8a17cc05b28861af425286c1078a0be402d94430d061af40c68a6f019e0f8404042f9914e0be493844a594ae2a7cb5e8cdd15c50f8635e86830b4a3224b3943c580b6510c0c686830d7a29bc63697752d7a34dcb4d418d80b61af436186c10d0622d41e287a90e2e332c5d68e5916fa129c1f0818d0c5a0be425243e18d7a0f143d488b50e2e016c36086c3175a2df472c84a70d060f8445682f1094b119c53743e18d82) (ReplayFast.packedGroup 6 0x5f400d835501ce01fc65386cb0f1e5e8c00d8355014a3adc0be878f194e039c03f84d900a21b423c7c1d529720102368c01b06aa0294c2b80e680a31b2c006878f2a2a17f445b88b30d9e0144bb994e930311b2e365805b0da12e5618e88ac8f03077c16c87cd26e515e63628d7c89b30d5404481831d3d08361068030814b1f3405240b38b4e169456b40a5814a1e041aa801b016600f4054817d1a824cac26c800d26f113663c08355016605f474f80a500360564bb9832518d102ce052878106aa006c2bc8b9509b2010426180b3001208245f944d98f022e54052835500360b4c9b9823b03aa136405397a28af302943c083550036023403f8089018e2f94b2185790a1612fc0594be5801a07549508c8d008202cc26193768af3590c2448bb900620b645f240a58f020d5400d87bb274631b40528041098a2e54286850b011a01fcb218579091a601c62380b2814b1eec1aa801b27461e04052815902fa003c74f84c101121434285855510d72ee443580308f030d5400d87810f764e8c60f803d18922ee46168c64983f006c1aa87810f7631b406486130c3e010464787bb18da01042628c1f0166002c25185970a11323e3c087bb003630b42c94c6d83fe0b4c11d4c65814a003c2609872989303243c087bb0bde0d5400d93a301960cbc5ce8041014a056400790390886130410d878c8b2713142c98508985b03243c087bb06aa006c9d184890ab2003c5ac82df174e3c4260fd607092e35da60bc509182b156444b4b3f95a62b8c57e8af10cb61a1459f4bf98f8e35023c0c0cb06aa006c16f87cd26e24dcc0d38be517720d5400d87cd0b3a1e040ea85090ab20b7c44b823b057a08225f2ce3d173b00fc01d82d3047631142214b9586aa006c74f850d0a16060c2aa8b8b97725344018478186aa006c3c080a7098612fc054800f191e01023c0c35500360b7c11d9373034e1366104803f007613622f7c35500362fcc1aa88a90656075448188a70036086c5c58e9f0bde07fc3c0878529d2003c5ac80410b2614242ac8f108bdf0d54454832b03aa17bc01d820897170d54454832b043607547528903003606240be8427087e396c5c580e70c262e54104803f057a22ec02d86cb12292e561aa88a912060cac10d8ea5087e1e042ab4b8b8036032c5c581ff0f0a01042c9850c971708245bdc2bd0aad136626c8b73801602ca2f7c35500364ecc0708e9f0bde189445d820900b600fc365814696e305642094b59814a05f472a4b49867a0ba4033830c96874b440e18f170e0a36c46828f7b05fe0edc452895b1aaa415a5a0c7170f5a1d5a59fcd2d24261b7423891fa966f15e42c286fc965b0d347874b218c3a412a589c2e1055a0ac41c74b0da99e17ea4ebc8b119f91ab61788329254a023c9f34691968e171a281c8e910da23b217dca6922e62932147c7171d35040612387e481032b549638b0880b7016c08086a101021ab4b09410194fa0a3c04086ad1d6a0a3c04086ad0d220a3c17d80810d5a13ec4eb850300b6212c4878915114e22a4bee8a631bae5b7c622840b0ca60adc15895850202226c3fe95e50b4229e40dc96f903762efc53b4a63902e3b2444a49d781021ab4425890f114e4832360c1e50eb113ee45a8dac88cf1ebc890428f851e020435682fb08ce312428184fb10ae319448a44fb851e020435682fb227a119e53d828f0d82119c17d8a6309f602043568503161a01044538a6b080a5ac44198a790e160204356973b1626275a586ca6b1cba0102531c4fb051e0bec23386c101021ab42818a6310662c3448988a714d20204356973b25c62c4e53b87fd20921d5a586c41522960204356865294c70204356841527262452360c2fb0d8127ee402880712b5275e04086ad2ea9219e51a8345142d1ca63079086851f119c17d86c101021ab40678eff0082166442b889b11260a3c32887290ca51b0604086ad1b1d119e04086ad05f613ec23386c10a06051c42c891505622254430c7fd0d9b4d6453544fb89f629fa360c8b510ce243a27dc0810d5a13ea233c2fb01021ab49ce43898e2e537217dc927010108ae0be946881a31efc2d140818102034402d96130d4105ae23484d0823b1c143ef40d181a229f2083c827112d034604082fb020e0344a008d7112521b02068c2fb01a2041c08e88b70102394cb7685290d99042e38b87a90f0d034608382fb116e0344430852d182e47945d4810302160e240078e8d169d034608382fb01a2100408ec8570239034617d8081116e275c2fb8be5020e00f4115816b015a0324068846700b62cfc17b88ad035a0cacc2a8a7514fe19bc5b895c293af041c04087ed8af61942115c05b05f602049c08107007a08ac2678865166a4cfc366c0812bd11b06a0086a70239119e17d8081116e2e1c083c2fb010208ac45b8041020e37e4360415383fa4712083c2fb010208ac45b8041020e2fe40a98652820f016c04082fb045622dc0208df908ce244c08e87ed1252275c537886d0a0620cc25389fb14c612fcb1286530bf6041c309800f0d9a59ac53f8c9d0cde61ea531c4a713f628262358c5f0ead27ee53c8dc926821d9a3f6c081045601046fc87ec93af08ac77f804088cf020417d88b717110bee2338b4105f5268607b819906ed1a469dd88fe88cf016c348846721d64eec02d86910102)) (q (ReplayFast.packedGroup 6 0x18e45887b1126e348c031800d0e4233042348a8b10921e2410193210ff532a6804805b01652a2e1c68a8b071a24dc3d888b11a462334311861914de29dc5188a6d1b9e3322545ca770e0a29ea18aca6b255a29fa031c7b1116224dc46686231a462fc45e98ca900c60c543919352862b22c43d8838d126e348c5e98bf1119a188c654806319fa21444678323062a0c7cbe183a10c3207a401791330526414c44e9799271e19440598df11b4a29bc6fc8a8f150a2a5c23f85c30cca2a2a6f8c395071e05548dd4d6187d60e3c6eb4cfd8f0e1e2c391820326120abc149889499531344a45803f1951018e3d888b1126e233430c86231a462fc4bb6838d17a60e846478cc111565e646f880990166380c70c885310aa35849f4936102b2003c031806514de368c6d68cfc9ac35a84bdc8d612436055c3694e198f16080c15782bb056a155ca1d4e038f6221446d782030f1537c6bcc88b10f6224dc6918c8f19821c041d088cd0c32188c1c68bd31b4a37c46fcca6b073e29fa6f8ca8f150a2a1c5198a9715261ffc6644da5871a22c43d883a11bdd02ce6d280b3158937be53b8a7b1a0a29fa6ebd72d14d1373e7858a7e9b8f3bac58e4dad95d22bc43ff8aec9b4747442e38d8f958211fc5834cfd95d22b1c51e8aed19fa2ad26b0c32d21560f1c2cf8dba99fb1c14664c47f0f4a1cea647c2f32a710e363d888b10e2e323c00681dd1f860e34085886d119a33243118619175d3326458838d021621443d88c8f25421c5c00681dd1f8621b46b088cd102220cc41285ef06a61d6c5e98a7519fa2a0466496a111ea1a0c32a8f209ac33e3c6ea8bae99fb172c5408cc9a15658421c6c4a7199224dc1c64cc98e2e1ec464781dd0eb60bccc3188b1199600345e988cd09d62ebc7c7948b09a232a642994a4871b323c0ee8fc310461ec4950835306621c5c5d882f31162332c0068bd312422324436862d035e0e34807808f1bb50e361c68ca1811e17421c6c71711622ebca238a8114ea328427c80fb1e3e55541c64ca1999229ac53f90791425323e6548ca1099a32a465084631aee22c46c787170f621d5c436862d040624b449084a71b4624dc5e98ee119fa45346478d6114fd323e6478d8e9ac329bc3378ca499fb2a046b08a7099431c5c3d888b10216328467e4da5816638a26d1cca90e2e1ec4c3889e3092660226c7cca90e2e1ec44588d23119e33f42318cbd062a2e8a6bdca1d15b234d454f4d619ce629ca6a5ca6f0cca29fa6a0caad0cca2a7268ad3c9197133f638b8cbf021533265449319150d32ce01f82e099531c5c653d50d001d32965358b2314fd0e361e4838c994336344369120991f24dc53a4c8d8f962f9a632d67b0651317e35986f4989344949bf8390831f04c40a5818e98733bbc341903b186f3f2c53a4c1f8c0e174430388b311a60d5c5358b770c0e22cc469833100ca2a04526820b183e0c4453b81cb14da284c53a81711d764ca41f983f1134e41644b14c1f875e29fa60bcb6d2a85305653a8a4d14262fce535908914d12f9630385cd17ca2fca5fcd68100612fce30388b3220e30e25f2c60716f600f40ad8c5f28d52dee9fe85d096ef1f2c4968f8e96b312ac2578b32968324e461b416d8cc205b259fce6d15e22bf432d8ad2931f1ac4a40478fa2ba1c444064781a21a0b9c406871311491b4645887b9119d18a6275849d09a2172c8a245ef937214ca278c15b0d95122656a90090b8d07b6260848d0a11029600d835518da0b7ca7b9373008205f40528293050a0a44965844d16ee101449e861307d656645408f1f11f1029600d805105be0d54a7b937303fa02940be803103da1224aa484c1091a1424278822b089a056409980e089e322145a0448986aa01f45ac40a5805a00bc2ce81ed092e315c8bc850880a30d5400d80a5131e01443dd8c6d27461e0401882df29ee4dcc26c804102fa038403f84890982552226cc59d0b26214c60a405180a20f541aa82df2fa101461aa84d900ca014417a87cd05be4dc4314832880a31f341aa84d900ca006c27881d517e6003c0288625014a0d5426c80651caa05f42f784f104361b444c78b8b0036187c309850b057a3b84244859d112e11a43fe8651167e39b446d46d180a2184c312850b007e0af415d86cb122d18a626c806509e2086c05283551caa263c5c5843f16f6142a278c0a506aa3954197843b26e5136602886130c3e189431483550036136425384f509e22fe416f937103e21b444948ded0a151b463688ae115ba382456d46d18da22b4458c8f7f15f51b463688acb1c122b32368c5a50da2171473587952d911b462e28e6b189e5b2226cc98f0f1e136401f86d0931f02941aa8089030639523c7c03b0da31f3416f850b86aa006c4c7823a89b30d5400d84d900fe01045c582d30f9a08ec9b7859d182d13663e6801b06aa1e3c244c355003634bc018801b0b3a1424244800e80a302941aa801b01ce136475b807f02fa0144368878f17ca307c28586d1014a3adc0be801b06aa1eec616cc6d0081142e3e692b50a1615546978030983f1f340528eb700360d54073807f09b20144368817d0f1e2f9400784c1256a5dcc0ef859d00612f96bd185f88da3029400d835501ce01fc3e6835500360b7c2cb823b26e614340d384bd001d014600d80510f9a3c62028c0a51d6e) (q (ReplayFast.packedGroup 6 0x167c4495279a8960ffc2244eb38f96188475952718c4e473a937cad10cca2bba92bc6fb0df2168431852558a5a1aec328524f8e3e214c49488b509f64c9c2be970d28de2e92924c4c51de9444e38f9112a473287451d8ab3158a374456d51fb8e3e3bea8f4c92b2ac1479636286c7098e46f60868040845b08b493751bb811e00c28d1caa70f3a28d28cfc9270d6624527f2c62500363f927adc1c3000248ac18481231eb5464e557805b154145f61a7801b0f8e078cad692a1266632f417a95e68fb71f6c3225179915223428a6c8f5055623e2612c3551849452e3e2923ea2931f1c62a5065a0ca49ea89aca8124a229c2899c34d12762352574d0dd14d528f65508a3d1e462ba2898c6a71222161448951178ab21732888c5fb0c2211aa883c47f143143fe45985faa1ef17342e88559163d4356459892526f64df402084050d8e3d12862c6891f41422633b9081900a236a1ddc30d0612048c13f83baa0ef150c2e1506b80265e2a829c617226141363d787170f1941266aa88a4a07716b434c8f2d0bba116428d500f866e4232804c283046d3fc641987f69fdf3fe480086de9fcb16843e6850c9fbb0b7c3e68e269fa31ed491c48918f92597c45888909f9711cc4a489fa9f5f00bc6dd4f958c3a2d027bfc6230f9244c276cc08b030a038a758c59b1db1396e3e588d29123188400d8e5b06b657ac01e803b256a224475893709e9f155437d4f218c364112783cc3b011e451277fcad50cde2c72505d82114165292775c0a9014e527c0074ee991721e1ca6590389bb334549e488551bb13b5645c85f302b63962764c39923a935164598d449d830d4403f4cbf91621c5c65f8f7c9d7722a404792869d6b0f54411919e9d5f22cc9d24e9f91525d6274ed2b51e321bd274cc8b31162188c3e185a1126e58a4b30803f069a4a4ca5285830a193a0e28a88370fbd399e49d86232fd927ce3d192d08f1f0d247ca40778b4e475446d85c304fe048c2a58957129a00a44ba89c913fe3a0c4f980770602399c3c788a493e7000c02489f29d07169c2e1854b08fe11cc4068e6700ee012402388a50fb651ca733c5c30a963ff43c089409cab000c023947321ea394e2b4851a9c671a3c3428a811c53016c5394dad82b603a2653c6190ba1282e2d1802f05c10c4e76d979681230e3404883131c52275e78588da862702441c687b111622f4c46d96350ffa0e8438f88492566329a03fc9d714fe282c03f83130f6222c45e98091071a58d2189c7b111620c4a03fca7100c658bc03f984914e90e1e2d38386941701fc71989d72c5e0244031838d013238a45058e5515f9282e50588db163a1a245784a0b9b8e1a246d6407f9c661ec4458809100c62f4c03f8a0b15922a74562987d1a6a286a505c07f13ae1ec4458809100c62f4c7298a0b1546616c72ac063071a2bd40488e291b622be2505c7b111622f4c048962f00fe282c5578ae530fa34d45164a0b8f6222c45e9838d00c602444eb8e3300fe394c72a8adb27de0264a75847f1566282c6bd4e558f6222c45e9838d01224314719987d0c223954733847f154a39ae69a8a229ccf2a6c69a8a189cab170c2d38eef013229ca729cafd155a2b8cc3e8e3d9a6a28aa03fc38d13ae38cc0488e3d141601fc5698d8f1a5901fe3d888b117a60e340488e3300fe58d41d084a71c0630648348a9c9c071764ab485dc80ff1ec44588091071a38cc46f83991c7a0bc41948065011201fc81c8e531a42380a729c3a110923bf489a8efa9c7b018c53a87b111622f4c53580910ef138ce0318a75218a181cb178e33309229c2719c7b111622f4c048931b1c0d386604395ca9c0f1de45354da591ee2a026a9cf071639323e56c8ae30cbe2b5a02bcd3d00ae468a189c3a1099a329a048c09111620d444eb8063071a1ec45e98a7514d629fcae0865f186629cc6478a6925c61ff41898dce991f0bc45d190392f3642b4962431384ca329a048c0632bfa024453f8a7500b641aa048cda501221ec445885d10b9a323c043800f0e423862048c7b111622f4c0318da50626024453a8a8114d6354c3038a7120721a3c7d090ff14d102466d286070c3a1ec4458838d012200343908cc108c62e565ca85d49bf359dc55740919bf21c8c0f4802f093e02426fccf832612069c14582931c263302189cda50c3a181c1c687b111620c4c4648df9064a0c641488d3d0ef64c240068f829bf336941c6831311923b0481c87b11162369418988c9071a3b046fc831b115937e619594db05e617546608463001d0c4e6d2861d00c60e343d888b117a6233c19083131c0e37e49298749001a38662318cc09bf337e40179133294d381e2ea8da49bf336ec2aa94a725824f241704da580c6348c02d89211c0e2cfa691d5fd0f62348c031838d11622f4c6d28df9167e29fc70c8aaf1832236c54c8dc71c531c7c87f4e198f6222c45e98a6b0f6261f45098063167e05c461b86de9bf31ec44588bd3013237e46524ca791621c7c76f8ca69bf336948c58a7e870f2b241c385c29a47018c53a8a71071a348cbe68df914de29dc53f8a13141629b423f91e89c072b2c6d88ace9bf3348c04c97cd00c62cfc3d888b117a63c7c6d28d3514d5348eafe87b111622f4c0318d231b4b018c53a4d239bae42046268a8099fb0204a994063af32018a545c69920d1) (ReplayFast.packedGroup 6 0x5b0c5514cfb82ba44c43654093abfa5f3467d80930f9628c45348a4d1e463fda7d2d0d9141d23162dc88c49f2f2de45294f7390261fd270ecbe514e1342e7b98a7099f7577453b4ae99e4629a2496c8e92fd61742462ca77149a28c45378a131ba229b21ecd23914ad025601e803b10d1024e574892d012a233446788c519f630ec47483d928b64a2440995dd01260d7431386151952342c5338b0915322abc7918a4a9a1759acaee892d22624ffca0088512e8d024e4968095119e23344628cfb187623a41ec945b012618541ae4093925a0254474945b118a33ec40995dd15d223c44668c3b025a0f6494488291a16189ca8c966b1c3a229404980b29c3b409c38281151525342e4968095119e23a4a2d88c519f630ec1ec835c97db1c84a084ae9918a24b4a2d8095119e33ec61d88e907b25694466492f947e313451d48fd948a28dca9b8a3a812b231467d8c3b125a23a40988dc107b2516c94488130ffa57744578dd7012a3e5c2e88619283902564588dc9115e375c459809514e2549454088fd2772342c5368a770e7a429cb8048c599f6204c496928917da22bca2d95dd105623a46e088c5116222cc04a8c3b07b2375c574892f28392ba667d892d25122fb4a2d95dd105623a46e088c518760f641cc8ae8918b22c42e8861d0baa2314310801f24a60034c4340938126195c329857d0a661c846c54bed99f630ec49688e907b24a2446696f328b60e645f6861915d359ac5748a6e97db33ec61d892d11d20f649448bed1bae5bcca2d8e1c982b30545404bed925a5bcca2d928919f630ec47481311b820f6441495dd1f4a2fb4a3185d524a64b046c54fa59f4a486c5cd4fa580f64e3c6f64b8996fa01ec5c44bed91e22fb4654805b1f4a29ba574ca1315d229327d2d66b30f63e9432d8a72a83b23f45405027a04e2972a00c91102ba243a9ffc0410d9621645cd53fb95320b9453348fd915e22cc78f88fd14f620d48494aeb95ba1a6457542af857a0abc44a50618c221edc26390610b0a4c22992c8af124a4c924ecc569048e268c4ec80390d3e250a9fbc189127a1132712c7bf1c494f9e16b840308953ad675a940f18754f86249875c8e1f1c3c45281a10ed5441e8838a1a97970bcc5e55129869e5e3252cca5714b21a3c02d8a66925f24bc8944389899a0e229eec00d0e3a5c929e8c49100614ece38e81e69acf1c5c6b353a585c2225a9ced2d707ba304491e40838106003a9cacccd1b754e4e274951680f71adc03d53858b0a1b2a9c0c463197d4dfe457892311992f2e17882f517964fca7c3c71910223e1a03dc6b90081011606180c5008a01ea7c1c82f0f1a3e0caa79564a6f321d443986ff02a21bd23bac00d001255243ba8758a4ab4f847474f558f56542c5ec4f1d91623d5275ec2f107292e8e42592f7150123ae6a48a4c91930bc447588c90e3e2e8a475c8b305e200fc12e9363071e0afc8438ebd065a0ca483e88ad11d607a496487250c0e00bc78e80990a6144463fa87fb0aa614c2475c03f05e241f445685fd03d24b2439288eb005e14c478e4ebd85e24d8c45980591db65b72464c2f111920c9c19497c3071e0e540aa92550081232675e88b305e24de4be1825f065a22b4392800f2c8601641c888c9008205748888c6c919322cc01e88c908214de6459838f072a27540aa908700822326362937d119217ea92ac8b300b204acb50810f0c0e1aec9ff4ebd85e23af41df834d2f860ca41c78791072a0ff402080590256495408752e9875e4ba27a5cf4b0bb94dde5eb839086430c842e853739166133ca4a946aa6b3047c80049d5872a0e3c0aa84108abf5df436e80f50abe27529aac619292617448229670a5df512c1c851d78b4e47442e192ef00e201a48eb535384be56f21fac84107ea23da7e2c93d27091c363868fc4a39b12648e6500983a64024b4745058982122c282485f80820804a2b885f05814cfe39084cd265758ac3589309aa2a3b54b154c1d8eb21d5c0f28c1ca5974fec02052c9852607a2963d4951cb10b663d782d8a58b1c7c2a993e5258d4b0e46d8b1ca573056c95c4dc391520c9a3c8c3ff071d08863c382210f2132de9f582b7196d324630085fb098e18d2636c15d1b850b6638b9414810f0b643c185592f360d240438bf983fa07543bbc7b505be08d2043c08705b21e0c2ac85530692003c3908bab258a0234192801f0f6a457a043c2d90f0615642a9834906520c9c04381d5001e1c842378bf90eee22b25fcc2d90f0615641a491410aa61c845d585cd0652021c19381d508de52d400f8c6d099601041a4807f306618ca3c1c3491e1e2ee45fc42d986920bcc17a87b5001e0b6465d87830926156489f8b8b011a0c7464847838f6a0bd417988ab001e0d2416f87830aa62eac2ea808d063a46a23c1ccbb0f6a0b646bb82df227e22a417a82f31156003c1a48bb9171600c40468d2f003e13045d58787282221b4226814f07c10b66961831d05e622a4047808d010e1c7c1a4800f19221e0c01882d9047a007c2608bab258f1fa43c34c918ab2122c018801f19211e0e454871f24fe154c679846f17561e0c00f8238a5871c7c3da92c5115249fca0b92c2a58b505c48152c39206212467952bb805a44dc69552b390921c7c40a88970a9e1fca956c0fd0cad4a5e33294eaa527199456a5287902a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b3459d907900fe293283cca7b292229ac59d8a4d22f229c4459860711a2248449b8a8114ea41e453482f1261d45e653d870528d229d449b861922f24c3aa34ca6d14f229ec90a8a732dd651a2a48c7c928c618745068a8111a6235453c88b32e5d27d653b949113ea28c43d2879914da283453c49f5a9221e4c53d964528c6187450689f51502235453c972f94e224dc41a972d9a2e29d2b22ca7714da1e5ca5a8a78a923224453b8fcd266f0d44b22531b94d6423e7858b3a9f9b0d745188799012229e2448cf0b14ee29ec7e6981114d6524499b98110f924c6c8478a7911221e645185491b02229ac99b8e4b11522cec9878a4ca66f0d4c99b4fcd9e163f341ac835329213f3653d8a770e0a29b498d8a790f2e3f345358f0b2cce4cde59d8a4c9f9b24e499b8fcd15025bac53853b58f921684311889d11aa4ed474e572b8b5a1a6c04f85de9cf70fcc73d57298b0621a2154c76b05521d9a845c3f32115374e4908daf2512374ab93c02d299f167c88c4c1f845e5562177c7cb299e0bbc60f57259166181c6d34e679cce223aa9ad787269254d434a95ed12c619d44ee97e4aa6b3684a60d0cf0dc50db6342865f11be09fc2d685df2a6a1b7c45286470272013c4ab836d29814ef649e82df27795c864038e492402442c68c53bd8b424ef273fc66b1cfd5c6eaa588590b421f4444a56e38b325b8ab37d2892cdd5c663108c42ae1b249cb85cdf300f6243ab57c8b92d5d5c1e0c0893d10fa167c93c56fb8b2e0102b79c1091679407e80f851aa40f169c23f92068fdb16043f656e9974e31143c543c5adf20f12b71c9292ed55b8644a8ea710d15b7e0498a7ea3f324f45d391f9174e010416b8894adbb199403b40a7917254542fb80a9014e4b1a775c4cd099e22e477556d7974e225ab64c62524c54bee35192faad7f24f45dc8447088a061cb5cc2dd00615ade03d8914ad671ecc2cb88929cfb24a442884011cf90abe31682af26795ac62e684e92a9d5abe30184cf0bed5aa636e86df0a8e2d52851c04b214546fe62e883f237d5a7e23f87a1113e1cfc67281c90396070c7dd895112ae15342a385c909ce01cc00a568f827605dab46c7af019d5a2641f8be0ad0f444c531900cad031ed416f92ab112e24f49d8567f8d3e0fcc47c5679831224f46125677875e4752b37d3bb1bd2244a8b6c73522d959a676f967aa39f18648e74f538c3a3d4a830c7b720c159863138c86a45324ec9144bc58f7a2f12b2fc71b2cf536b630c922530223d740108dacacaf5f9c34790bf1c2a258a646c68f1d0240cc70a914d134930e630388b305de323471687cb17e230e2b23c62111a558f60e185bf221958c63e68decac5324747a84e559ef63ce22b8c571053e258a01ac5a70c8e191472a80f5006a146ab12c7a11dc5587633c960780e21712b01c0652be9580633b8d2d0a96236a844d2f32112255cbde95fda2fe23daafbc8412bd557b68cd9787134938561f98e14abd70fc447b4173827605caaf4c69502761b7aaf3c1230b9101de03b91d0abcb0ba4036830c8b7f227c45185beabc301ec48955dd8e421c8cb2155db90363072ae1d5c3006157360c086faab97021c89055c383de1b62adec0f92be956de30d85d1208a1b6226ec4dd0b85246648c8964aa8b235caa248919b3a2242118c84f046155a645e83a2a5d330a4c3d4e83866a4ba2159c70b1d05018642d806085030acc1405511812e54428fdc2f32ad1041642491fa81ff216c69d400f81fe003a07cc0f9001d025e082800e80fb01f4007405f80be003a02cc059001d010e021800e8017002c04b410f8016043a057c00b015d0026004810e815b002405655b39436287c8ea8a2aab63350455055ad8cb656ca976c5a70cc64bb2a8bc3492a2d2b5e9e78ad695e32bc457e868515c556965b48c72ab1b04c40949352ab1701948e855819542169c54e4dd3915e374aabfd81b008155f67668a6aaaf704c4097832caad307740dc4863924622bc7a2891110c601eaab2c69914e1541ea838accaa8b5514aec554987d6111aaa2d2e32a362a72aa1ceff15fd55069508083065154e629787eb16d255541cb55378b4a309aa6cc48d2d0d263e305898e8b77227c46d85bb0e7552bea5794d8816f453405b5535823e049c36f4eaf810e119a6d6c8b306b20624bb18dad1d5d54c633988daaa3f069c1025519807627529b9c033006a210a975c401088d40e645892ea814f029c81c44f989f24dccb109309899a4c22a8bc3d3088554360ae8baca02f2bdc80b8afeaa171f2c1ab922512720b7c30e8eb3007e6082a68c16f0dc5533e4598607191952d676094b49b3f22ac6cf9038a96b22c471694b4a9972e9c3c554b99426293419a8a6aa96b024cb315491949a521659d8a6aa90329d4a3fce3314e151ce2cb850ca8df329cc239558a42318540549210a0c34184623546b8f12088c44d546980b62a0217ac8ab05e60bd2a2fc4cd1da5516e0998291064a0f7a368c35b0da1514e1ca936304c50aee15d8206a88f1ef46d9543b8d6635c2736ce6d19b950d6afb8a30a20f339c2e191071445507649b91aaa823134c2ba86f4a35723348d588d0a5131b1442b8d70a47303ec1cb4e41801a002c4598611097e17dc2fe815b1c8136fe1f58dbea1b31a2472450a783fa2f4217ac2f5296a33027fbcaad153a) (ReplayFast.packedGroup 6 0x2cec2a687fd05ca420c46b90671786257c0dd89fd101a1f4c7858fc313da16e435092012a0d27b659d82e507de420c66e854d2aee046c833895f13fa20345e197910fba26540cc81cf041600a44f6938999ba0fbcabb811b167615341728115114a1b5431f867aa0cf4e2466e8b3b0ffa5bdc19a82e5074a0d9c3e58a131b3a29bc53b8a750c42419c53996450ba15bde19a88d70b724e245098d9d22e946a691287cb06ae0b7c310861d23515bae38196638c7e2292b2fc7b525555916032830f037661643af87192ded439e39990e6ac2b152c2a488e0abc319ac46f55d7a2b22fbaadec46f2be94d962389364ab5b203c020558f8f3a292aa78d4f10ead55feaeb8f3d0cad55e6180982a819f1ed40674c9191723242ab0d8652be93eae38c8fab30b154a674786cb0ca153c638d9856a9d71a2cad64567896e159c2b68644a9671c24a48c2eb11492e0645582e31701523e4a6895b130a252422991989aa7354c46f8b1ca55b04cc956852f2be94cee08f8123018944ee4029720a22b0a4488a4fab83ae0784bc980309eff23d4ab28a728b37166c24b850e9803491c01f924c8f871f0c6004f19815656f274ecfab24d10c8619088c8904317442e6808b10422daa74ccd230d41030e0b8833f0185324e99d838d1b520d7246ac18124f1188e3fa87f90afe14c206fce93008103663e489370b423a7406c802f0ab236ea06cce9d01b23a6431187c9126e23542d093b90dea037c0bf81851e323dfc02084631926315c2514e9d926e168431187c911aa3a6489d80df0dfd036674c86230f9224dc46a85a11d3a174c06c913a9d3b24dc3e48f8f239e3a6431188d50b423a747bf80d9291144be01f803b0da53a76897803f0b06529274cc5a1126e1f24311801d1efe143c23197271d32128c8e78f8f1d393a6649b87c90c462f1474c9578a90724ec6065469813e02745994db5807e553a2f5c03f00761b2c2f54919916236d4a868918a8a716046da539d91561c8c390967b0ef548fe1a6923ea7371c84391967a82cb0fcc0b294b2987b186461e53919542197c556537f8c1a22cc9d085fd0d6a520a7b8c7ab1ee14da60d588aca69721243fa533788f21cfa94bc0832be907ee01f81fb2b1d42ee1da90bb223547c645a892b2ac2578287ed67f12c645fc87e51d797ae31228d3c49324d1464e610832aa2f31a143479192a04b01e400097789f97146c3224c21a69649a2608cc211822023c1ee85d50eaa124ca784c21a04a3f2c61090298e3a597a812c5d51f97126c8704f638d0a3d8c8f54f8b805e20b49b44f838e4622b27a9c28f0f5227045b44ecd916e35c448884071bd1374603d957e92471d6c3af871d0e36315c41383c3001e514a440c2890725218e335895a8f4b218c3d288af1789218e43187a512464dfc6e88f45057e215c43a888100813746431885900f536be5398b858cca29ba465c2bf2c29218e49188af1196218a4fad48309a5218e4318a77012629fc4fa8a6f00fe248c02d8a7110c629b44578d0b205229e448784b10d0617724faca7114da016c539847f0cca34b2465c6b3121d218e3d287c926fd1e9646580630c4e284c465962f06621ec404987a510c629a430c86230c4e248c4578a6f14da29346d78dd114ed1e9646588630f4a183430c86230c4e248c81c89f50d4e0d7438b87ab10a247147be821d2a9e32f24fac7170f5622bc2018c0f13e9232e5c2860d10c629a43d288f10c3232a4311862714de29b45098a79119629ec40887192b0a01ec64148cb80b629cc5e688cb2cd64e7453f4b8594ee183430c862300b6024c5368a6f14e629fc23f929690c71e9420484070082248c457807b17091e963d288629c03297c6fecacd23122892601ca2f14724624507418d9f0627d401f803b0402523c0c684631f5127d67c58f8291d711fca7548cb8cca2f3417591d7074e201c470486390c629ec46588eb14f1232e4fa860d0c32188c31389231195233e50f8073158d232e385809314d223c465488af1806233c19888cb1b5f29fc5098a6f146246246fe48cf8ec222bcb5a8683122a20cc46787930f9631d451b4c03812622bc02d8c03012629fc5368a7314de1994a75847f1c02233a601c70b14d223c4654805b0662300c1a69566980729fc535839f14da284c5398a6f002619948128bcd29d6238417682eb1f9527d63068a708f4b248c6d787a491d7248ca2887a580f63d1203fc8911e1629dc53d807f0f4a473c30c8a79244a0074518879911d62a0441a89f514da3dfc2538c5091d718649128a31239e29e48f888ea93eb1e9430c92251462473c53c8799180629c4b9289f49807473c53c883527211e9649c8ecd11621ec46078f53180628c45368a4d0f4a5eb2766c93914f23b343cb879914da28c430e97ec9d9b29e449c87051d9a28c43e592252a163e3c30e8833273629c2766ca791d9a4cdc5364ecd8c3a469c1a689f5af5a293203fca7714f61c144488f0b13ea01fc766835d146245e40488a79266e29b430e911ca66f29d438293370e76344446d8a71290211d433a922f0b62337a8bcc61922f14cdea94873aa2f31c1488e4ecda66e01fe4fa8a7714f61c144488f0b1d9a1f2c03f8a7920f229d48bc86070c3a51a4538517991a636cc4598a81289e29c283cc9370c32235203fc8d700fe598a766ca6b1426)) (q (ReplayFast.packedGroup 6 0x12c0d18ac780f20cf453e41a3874a237c8b9854d033a0b944b7897512fe2534887827321062c241bb83f70c7e03da033c2e5074a0c3c46f812522e615346db8339114a068c19e8067160a4574c2241a385ca45cc78587d3074a0c3c0d18a769543475403c41a3874a237c09291730a9a0b94887910d129a257c4c28975134640941248665034528f636a905693db1c64c2c41a3a5e20e9446f917305ca16f403688a501ee0504bc8957713da068a4ffc3a511be19ac8b9854d05ca355c4ff426f84de5e424ffcaf311491af6495937b0d791e0649588b510b6380235ec92b1c0239745ab42a5874a45cc46f866b14790676604805b074a0b948b988df0ffa15340ce86bd0fa6201c78588cf18be2f0c185836b13f600a44ff8aa10f020b941528ac70b7a01b484d88a48f03201c2a68781054a16f45634aa1981245cc3fe819d0d7a1f4c78588cf1542317e49382fd06623c9416f87c12dc6225442c8041080a4822550d1730b72201c1d288df0a9a1b545e1836b20ae28f64fd82a58a9a0e941728a3d1aae22920cec8cf054a317c1d288df22e61534172833719de2294185836b217649740ce895b24be1c443ee8377008e2522152cc5f074a237c8b9854d0ffa3024493805b05ca2a8445287011f8e28f455487f5047e336c152837099b70b941d28c09124e45cc3fe8c5f06723f1c46f854d00b62a844528a3d1552336c46b95b10d6e49346a94a3d8e26201c51e4fc7909621445548bcd154d317e1d288df1812249c02d88d705ca3f1cad88aa10b5a18fc54f83730d66180c5fd83eb18be1be48cf8599029a2faa7e3c3a511be45cc2a68c090daa016c19c82e51f8e49bc19b8cef06160dac13e85bd1fed3f1e60489270b723f1c359860317f61be40a693d722893f1e60486d500b60ce47e383a511be45cc2a6833719de0dac13e8ff7a0ae355c4ad4fc795de16b45704f9f828e215c9d6921a9f0b5ad4772ca790e062b6a733c6e72d61231e4938915118e4eea700c91128aa243a467c33914f91af635e8a7b1812249c02d88f106720e9417282fd1096336c2888ee523e2433447f96b71cce1a0c35b954b05ae0cc492686e72e360c2c2e683551952233c70088a50c8a1c0c7b0c66515953b961f584032f2201ec11f929b121d399e425892711fe5adc9a193e68d7b302449382fd0d7a399c53d4b5d8e322d7235ecc09124e1af42028403008201ec463d6e30b32231a576c4630b0d1af660489270d7a051c48a885700822bb4772875895db249c0c096ca8d7b3f0c604892711e20e9417286b30d6e01ec42c954b05ae168437386ef08962254198879306160194576875d0bae1c0435e4aed9812016c1d282e508e2493466d8aed15be2c2c55e85ad23653d0624c85d49ccf1c6442587f513d2376e3e092aa9b7b15f4926875c9b5b1f0416f875f1d4e227424d84990b4528f67e387dd1479355e31f8d55033256d2604cc091c51354e59494ee99b71fdc3f9823f114e355c1b84a3d9ec20dda19cccdb067245cc78582310ffa28f2579c27d2946439a51ec8af0f4a2484a318c83109624441f5815d2f2208fc3fb91590afa3e7c9ff42319aa608c41d28a3d15e6475456a4a3d9aa6235c3d28a3c86730ce46a9c05b19b708c45404c0f8936529a19cc33914e51616a4a950c86730e9411883390b0a1e94604cd5f132b197c53a46bd995222922c2c8d715e6354c30c860d0c4e2b543329226867308c41d288d705ca0ce43de95e311a60cc48b988df17860c2c3fe81bb00ca1d6438b85d10d4224dc59f4339a60a08c635e8a6b04620ce449b8619074a0b949128dad286a0c2c0328ca6846329d419c86bd074a235c1728e8122e6237c3fe854d04621cac2c281bb04fa36f47c3895f132a045410591a9039e4e440cc909d29e5161611883a522e61ff419c82e51b6e0c3c0328b2105fa17542e8849b0c4252e43de8939294e0b7c08a423194ee0e945f18a7322e63c2c1d287fd06720b941b3826518120c3c03285d51bb61744117861d093e42b4118964f005a00bca9486571d1e161497e826122b1302619c86bd037607245eeca6b235228c24f6c03301ed0ce619c90370672336c4f686a111620e9446b836722e61ff45ee872b312a1c7c42489390f625a1c3fa4bdd874a45cc3fe86a115961eac38b8759037636dc198893920710ce666d89ed0d4222c417e893b17ba0ce45659229181e1eac38b8c0903190ce65ee8cdb13da1a8417e872b0f623e147338a1b1e820ce451c4bdd99b627b43508bdd074a0b94198835706b22f0c1858f41037601cc51187ab0e2e32f4914902c99b727b435e88d705fa0d9c7fb8a9d0d420e9417289371e3a49c41988cdb142d40b65d7800d27013d061d282e506162f0c17e8ec31e825c025eec93b1e3927b64f68a72947b2cfc6af49eda05a29ba35ec2e516760fbc66e87fd2f2255dc11f89ed0e563c2c833934b0d7a2b3435087032cc62b1a35ec3ef147a0b9435e86831f4128f61728cdd16761ff41f79791047e27b43958f0b269655dc20a83a5147a2f7445387f50ff2213492685cd0baa188403297ff061528f639582e505fa0d9c51e96eb2a492f761b387cb1872437449b8bdca1bb23c478f8fa0a0cf10541d282e50b7240ac86e91d520ce1a849a5c71f2695419e1d288d7147a2b9c6ce95b293db33741f795770236) (ReplayFast.packedGroup 6 0x49a430f85bc923f3ad453f8051206e0bc4534891f150240e43d98e9ca073460c934844f05c6136c53c83f5269225b44e890670e0640e43df8a76a0cf22942d285ab096e4a0a81cc2f111561c0c3858a770ba629ea81bc7930f3a3a7453c4eb580a228c2242c66f0b8645a486188db11be152c13f8484923f0f5448f8eb511cd40b693485bd811a16f2812c1892d913fde0a380409f8f49a4aa04f9face23dfe07c81349e731eec798c4c70c26029a793c9111ae256146f44e61916e212c6e8d37d2c2d2e4e45b83bf05e23c145c98de89b6f1d6c3af88ab0e3a1c6c62b8083065936b60f1834905be1f04950823d046a355ca8089a12bde007c0698c689aaf0d243e081e305be08f49508bb907a620945d8875f0e36536c24b9857003d354e5b2825f07c9338649b8719102260dc4498599249a1fca66dc71d0e362fba64ac7b319720ac46054c61ad5a57d262fcb0f2a0e60d252cca5914b52f0e12f8257012e03ec2928030975f1f349554b29847608f40fe942096373dfc04c9610923324641ad962e943f1d6c2318bae92331ee438f885b123229fc02d8a73143e1e9493988b107ce2c6ca408a6b14ea197c69a4a1f8f4a1ee442d871f11621e1c25383e71636016c50e8a212426287a48cc8b10f0e514c48c4b1b9bd2584a579c6771e710066852801895cf22d44f64ac7927a112444d81812e7928f646e8ce111ed27fe2cc8ea90de927f63e685a11bda01ec7ee8857309527b6493970d1be6215c6e849b5a05217524c9c2df132526863e381e3064e22ac64a926893270d549b84907920e3e7a4c1c00f0061233e30d94890116524a431c59f127a4f9c03d86fa8fbb1f046294733894e51da360c48b0b9917d6408934a8ba7404440c87572e2a154487045bd8916174a21cd68b0be90e8e38c86c086d749a43c14347a16207cc627856f096d0a9638f916a84e7476436f426f86964fda124c34918d5073e0e7866b0cd2257a0e7c8df11b60ecc404895e81ef185c61a40cf986a00c2033c75903ae07849aa4055ad8a315a025c61724c500060ce8a81000201541d2804b11be0bf4bd78f27022a09cc5634001874a0ce402588df04160004594836a800345cc1d288df0a9a019c13e82e5129a2bcc4c2800080ab0ce40259173074a237c2a6806704fa0b9455583ef2f2255dc0cc811b12be25344ab89fd13d6033c452863f1f7601541059388819f09f439987dd1019012e067804b00ce0e948b988df04fa153407b81cf2f220664124820b0392497c3ee806722e60e9446f854d04fa255c0ce82e505fa0a9445290991f7628f2124d173074a237c2a6806704fa256c1728af313fe015445241cf80ce45cc1d288df0a9a09f402580cf01ee25344da8975067202d420a82e507462bcc1a3830b114a16f4bec40f786720e9446b82e505fa0d9c089867502360dac57d8373066224f40c483eb1cc1033e20a83a505ca237c067867502360dac1b983eb16ad033e8b983a511be1534033827d05ca25344c280cf022a082c5798001914a218c02a800103320dc41bb83f701ed0156033917304fa0e9446f854d12be268c4ad8993129a261417281cf1a0a092402a80f70066050413740cf80ce45cc1d288df0a9a09f44ab804b05ca0bf436a893d031209cc5798983114a3c9461283eb2f2255dc0cc863f1f76415a025cb1b119e0454105804b10c60e9446b88df167e16e408a820b22e61534033827d05ca287c573833d1cf23cc44a6895b178626144c98d051341012e58d8339119e045416f83a511be45cc3fe8067037618dc067804b0e561d7c2388c6118be27b46d690510926126c3ac8fc3003e1c7411b823d29e610e410496ad056a573a62fc115041645cc1d288df0a9a019c13e82e51592286c62f8e81067a3cc44fd894d132626144d0c1cf23062682025c637119e0e9458d88df22e6019c78587d30096549c39c8c5f18c319bc6308a2098bf0e9450d833d1e622f0a025cb1b22e63c2c3e98637119e045410583a511be1534033827d05ca16e4b49830b06d625344af8af312ea268c452902500962f0e8b983a511be1534033827d05ca0cf473c894d12be415c92f89851346070c124918301ed27b640889ec96370ce453e86d5074a237c1399693158f0dac4c1c2e500ce0e9446f91730a9a2bcc452827d0daa0c2c2de886320ad09ce033917304fa0e9446f854d05ca07acab4833b2aee0c2c1b5925f130616f4139486380ce45cc13e83a511be15344ff88629543017430049b381c203943128020861f06240d142738c7e415a0d1c5991d4e226c754921a80cf0b941d2830f1b6e45cc46f854d024a019c39581a304e6253492f898512ea233c19e88a50fba0dc41bb8141008e2a8407b4983a2e60ce417288a507461f74bc8427385ca0e9418788df024a45cc6db819d067209cc84183770282011c5e18665282603dc4c189b318be2c6c1f78ac698bf0b941d288df21062f0c33783eb1b6e33bc5abc2fd16ae3c925e1c2e5074a0c3c8b9827306ee011c841814107d6237c0928db705fa233c677833d1e4a01e44b7897f01ee2f8c5abca7514d659e4b494ac787460d1a0d1c2e5074a0c3c46f812522e636dc19c85bd0096068c139908306ee050431f80f7130625cc56341a3809616f4092854d129a25d4563406785ca0e9418788df024a36dc19c80670b7a))) (q (q (ReplayFast.packedGroup 6 0x2206bb3968d110127c6006803b04c63a3c2ea91610a462db4099944b07d11f16084803b00ce5bb43e286531d1e057445985d5117e148c297803104c604cc8b048bfadda5694a8848b389265694a7947c580ce04243e2849316d25694ae491248f8b019cb7681091162449445582f12ece1f14440d40b0eba0a5444048b18212617a457c0ab2be91fa6403880512ad1e5e57d8ae1286e1a1402d8aee8c9f3c9453e4439b0ca17ea216c1dd21dd094e4548c7903c6315cabd86fa83b7095401841d7875a596a06fce631599036694c89d481672a8c8bc8a9e80cf5b7c459806714ea52040ed8a731a16197c06f806714ea22cc06c80b300fe22bc5408a71114e075c77d88331a2d075e0eb80b301b201fc1298a69085a0974020825f04ae019c53a81db14e6197c45480fb11be0e641c88cb714d60ebc526808f248110b645488a70ff21fec7468ba3247250e2129c06714ea076c539865f01b202cc03f88b3290222c460c8a6b04a6542c912835705be213c30e8eb284a722bc54088a9114e426459696db1df5076e0ed88b314e220cc0338a75115e60c20edc1db01b202cc03f88a70fea1fcc293852f04a600c47f08257087229a4b3d83391499094e05980d900fe229c0ed87f30a5e1fd40eb88af1502019c459825314d210b40d48439011e293484c820b1b322f7221cc5d50ba21874856442d80560984b568ee10ca5094e45488a7241a097c278967118c1076e0eb80d9016601fc4578a8100ce22cca4087fd1d1a54a43f481db14d2040ca9c41db915e019c05988b111524b8c535950b165a42620ebc0b301b201fc453884d03ae479c21689f10a5a205432b8651163e040c87b85d51df21874006925283af02cc06c807f109a019c53a88a714e6197c0eb95130fe5075e0338a7514e6197c4598d0b2902037e288864481b322cc05988af150229c484988a7164229b406c8a7b1022037c8f381d681bf036453d881101662c8453687bd00ce22cc5389093115e2a0445488a71f46075c06f986304a60e8c0478b2d1b7622fc2e841d7a60229ca06fc0b301b229ecc1b8493093620447c388af00ce22cc45488a72a52037c84c89e914d21fd494a9439289656640ed40df91523eac0f081d709e2193c01896712be903660338a75116629c484988af2079019e05988af1166424c4548619126e3c0403380d918ae204402a8a7b28de17443858d0b026604bc9ed86ff114a44bc2cc80df2cd503660338f01126e02cc30c88af116622a403f8e8d102e17342e8808b026604bc9ed86ff27721664437925319861b4c8ac800d225e3a4c1304067926e22cc458806701b24ed2033d02b1e0202cc4598a71212622bc54088a714da1e5c3ab875900ce126c24989e914621e7ca5b88a70c461fd4a1c843903de49523cbca6d205624dc05988a700fe41e43cb928714c600c23cbd09314ee1e5c4598a710962367283cc619115e22cc45488a7005a00ac2e685d1093e42b4099812b025e00341328b2f27e60e44852815d0df140ae05988b314e2424c457902b15013c060598619115e2a044598a712126229c650825300fe3a34780902b8f92307c5368a731f9b342c97f4f018166186465088a704a601fc7468a77126e5b9c4598a71212622c483c913306a24ed4a678fcd14da00c42588a631b3b20cc62842538f7a315c60e40b3916622bc54088b10d42094c5368a7114e61a6453780b321263c0452690cd14ee40cc6ce8a75205623e48a687630909367653786a114e624dc06c93cf0ffa4ed206ccd9d30220362866c8b10d4229bc5398665116629c44578a8114e61a648498e4914f660dc2388d2c9e03094c53688b3115e2a0445886a114e229cc34c8a6f0cca22a44538f0114d6306453490cd14ee3894c31986b01b2284c69a8a74a19b424c7808a6b116622bc54088b10d4229bc53980b31f9729c43b1d0330d324944724914d2cfe25b44ed90690e061a64332876309663db47e54f0184a629b445988af150222c43508a7114e61a6453786650166424c1a68f0114ee1c0ca0c4f0192721f241a688af150222a44538e2530e22ee401888f92c6604bcaa44253916629c44578a8111621a84539869914de34dc84941db916629c446b8833115e2a04b9688a9114e1864aac85d1208a126c6248059163e094c0ed8f012d05429659b86d30df142761df8790a137551446d5083913252a41705067a3764fd281cc6a12dce556430c9727093d25964b28397206f055c9c24cc994ee28c46648a6c9ee7212c7b94e039c062a22816c7210e4602aa7fbc92927cd3ad69348eb49fdf24a49448ff6994706b4c2b871b03d11b5e494805b06960efc1788bff0802328c36b817d021e002475ad8570651328e1df92ea937b45346d08fee889f187c227491f801a4fca242d2fb18fd113e81693c687ab3ad4812844f069610541ea93c7090a29cc65d88bd14ea016c54089bd14de02d453f9175259a237c7fc87fd065201942e285c92ae211c42a5891f254253c248fc27f09b629dc78582a514f25e14a9a813b26b1121622793c714de169c8128a750cb6113c1a580b52dba171453f806519450f56bdd83d514fe40941cc917511bd113e2de8a6f24d2113c1788a6905c6136c48f902514ea570424285a72ae229cc3098e352186016c34190751501247e2de8a6f14fe247cbcc8a748b7b) (ReplayFast.packedGroup 6 0x1a8433780671a4642647168c9c815f29d454086890b4e02bc33780cd0b8611c4c1b960e819b29d405785a70cde39343fe8d751ee1011e023811701e902be0578a750cde03341188a72819b16e404c8a69019a3a648a540cd94ea19bc0578437019a29ca21bc66f046329dc6ee8a6c819b16e446f86a10132348c28040af94ea2a042dc80cd0d4229cc34480af1dda29a405780cd0b721a8453991d50462019c3bc8a4d06a6392a118c5b9019a1a845398a75150247541cc84370cde275c05786892cda293447c96ef05e20fac6b0839104ae5a8492040af886e16e406686a10c221b2453a82310f922a0453986890cde019c5e989393022426453488f511f220cc1f593b705ba0b5c46d91d50ffa0e6444980af0b3a165c220927d008102be46d89d70ffa390c449859d0b2e00c402080fb02be0e44057805e886f29d406687c9150216e43508a7300ce1f3c5a08bd3127230347f18a690d1219bc47a88f910660fac9db82dd05ae10dc7288ad717cf1ff47264ad7a6d6224a3e7ca75019a59b43e78a4c95171b7c0b896dc8f9f16e454086a114e61a240338eef1b0a583a3dbcc732c1d18463e78a75019a1edc30880671b4e2a042dc86a114e61a243378e068f9f29d4a36988a8f6f1f24c08987d31151de61d78a6a819b0334a3687cf0f6e08c453a8a810b7219bc0338d23213229a404c8779094e13142608a8b0ffa3c2c91191131092080c38f81af22212a2e98c8ad68f9f03343db8231150216e403387171682348ca36948111ea20cc3e1c7870f1213ac7d340cd8f6e08c453a80cd0e2e1f0c6448a708f871c5c3db80670f86131c22b8cbf0f1a21b43ba40cd8f6e08c42dc87cf019a41823e7c7b714ea520454085b90cde019c5388eef013229cc54584a70ef30e844eb42318ef229d454085b90462026453986890f9e19bc16f89392db64eda3bcd66d0ef108c63bc85b9046229a23bcc5b90ef21a846918a4c8ef3019c7168a4d150229cc03387790f9e16e46918be70c2229ac53c85a71f9629da3bcca75150216e433780672c1638b4b369179230e29cc3448778a30f1a841c68a4ca2f3019c7168a6a934326846bb849717713f8e03389391fc5064e09781929f4b3e9451b516b926e48628b0c0970721416e82d915ca2b759fc8a68b309c8f45fc4ab4c3f987e391a621d15d0e7d2e6e00795f49683019c5a0488d856a2232505c7a510a2584c7838a0a8d8f24843d888511886456c5cd92890d8e179cb74515b9242302a232c71b08ca1d5a179c2f325c9303649c8067181a42628a5d09900ce38b21b8c3eb06e12d2e0368b4a9e03019c489890f0812215c780422b880a08aa715c34b27e113262648e2aa267364c45c84c70d7e4b1a66dc49919b635e2897c33b22b543de3e6859d0a1d43be1049841109e1fd2873c97912cd437626294729a9b0ebc188911b00ca353439f50cd87624c5c46e50378f66214464a94a49e0b540cb5b4d538e4e354a5c9c34d124a1e940338bff1e0a2e4c81b932486670ccc76148d5ab0616642cf88d5008142f660c86930d2a19cc33a89a4a12f1f2c84b50a5926e186403387cb1199425e033835b2c8d1a964f486a4a1270ac4c10507989f61614910502385e2461a783c03f00761b2a071c17f275e038a681cd0309361e0a76ac57112ad341e8118d9317b61ecc4298ed491df3c1c68340c5905223ba061c171067e030ca4c80c486af0d5c8a546558d06195478f50518052272281ec15d273d282e4908b9b141615dca524ab5956a1a1455b502b807e215c9d24fe18e32576a7c1c2f31f0520be9d795f4836300fc45681b1105d3eae1ae8c069f0f58b485e4f4589262da2780c0670d960104b028f449df31c845d54eb3899a3dd2747c08d069e078c8c94cb39b76529c65985a2917f126c45f4e6b80ce18645e24e638e321fca71dc02b020e0a2c5d84defa4262144253810a9b3b023c814909700613666a2d875c98f31efc8284c61811604d2611c15b199d2f767358af4974749a45de4b2d94a645cc5424aef8e361c74c2b48bf904a1d7a440c1d504911f16951936283671e4c0d991b684cb049c82b41b7807604240db800d0f8a0994178985f27d109963e281b7001a04241328e8f0ca655fc29189f116da20ac47642658f8a016c71d82651102042409b88bf0d06194a45fca7f1e165dfc47a8a7b149a23741d78959154522c645488ab09823bd2440c1090ca61f141ff96f3036e003408481511d1e55fc29185d50b9a27c4a2582cd00560a0c98e80dd08851f160db852f1d1d06de08481b70ca508e6a4088f8836f06dc5b4815d02b61f1474741b796d204249af815d072e54440db823900ce22b211ccb69007a4d7c0ae8e8f0a6600b408483972a2206a40db81af29e63a4c35f805b0baa17344568239106622049a8861f09a222ec458878a91030e641328109110108e6084839902ba099411c8881984637ba11cc05b021253cc2e685d500ca1afc1cc868304ca4d4406e80db1176220445882389103193c47a888114cd22c63da810929e60e64132864f149a17540328a772cca0c42440cb091a62292a132c109007a22c41328b69117e0e5c45386531d1e056c3e285332a22154c0d498588f8b04241c891250a4e1dcc956803084cb1f1440882648f8b124c38d800d0f8a22c4084803b27d20bc444089f10ca5)) (q (ReplayFast.packedGroup 6 0xc4290858691d70eccb7248c983c650543ad9269091a007c8af48c595de536a2fec5fd2dbd22f64548e0091671004b5b885700820604b8386fa911f0b7493c4887867a237468b8e89076a20f441d86271a3d21d60db808b1d1a5eccc219439006260e436c47cf81122bbc5d846638a26198c32247c386aa3aaa3d5c2df30751dee2218887088d1d8e3ca92d904ea2efa368c93d0f820b7c5cb92aa8d9f290c7248a448c2305bc36f440f990229d219cc61100c629bc207833917ca520219cc611067229a40318a6b14de0bf40338a75142605c436f865f0ba217345398bd7116656aa207c6111502103c19c8a6905fa235c2e885cd09162da48eb83eb0471103e30882fd1502235c0338c391c822da435083eb2ab6103c367975f31091b3e3678b7b0bf51a868eb85d08c4f19cc840461194d617f653c82070c220bf430c818d0d4229cc31385fd0f4a2a0453b8a3120f62cecbc2880919ba19ac1a689568d4318640338937119a307cb628e8c8c4f429410346118bfa423a306c3af19ba23741a6866b0fd117f67358206869b59fc82f8962840f018c537416b94c201cc51340af8d321c0c8a897852f8a4b9c32284b3203d02b64dc816a81331c8c39098570ef5018e04c85b9015e1e94540806700c61a8453980ad178a4d343de860d163620cc670960f0d3247cc57540ad80ce02bc04c89372cc2018c10386110c4e18342fe834d015a00f435a846b274117f62fe85fb0d6211aa1a6c099015e018c49b8627069a184445585b90d4229cc0339661040e1d8c368803b27fa3b24196477984ba608a368c60d126e1eac2cc86d08ec724dc30680672cc2421c0318d8d040a23445f888ab0f4a0c7cbe181e9072a00ac145840d223221d42cc82c10da311ac020937f0155185678593ce869b184438080990b7202bc03186a114e619941a685a7283118462dc8099015e018c3508a730b4e019c49b8d8d040e235c3d28a810c220d346d393cf0ffa47541cc86150da23b3a30ac02f05ba5afc3bc83eb1b0e560a308c611015e0264031860d0b721852368c0651b4518463b180af0c22166402081370da2026405780630f4a16e43508a730cca019c49b96611b1a235c54093cf23aa275c1cc827f119229a46eb8c5f2be258441d48c2f101221044d246118ec602640578063126e16e43508a730cca081c30887ab8f561ad437e814d21fd1eae64d80408ec7026405780630b721a84539866500761d8ca1c89d68ec716e404c80af00c61a845398067126e1d8c1a68da705ae1de444c87fd279d1de6379859f2ca51d8e01d803f013202bc0318067126e598410386270c1a1d8c34193a113ea17ea3b1c0af0f4a026454080672be63bba368c0af0f4a026403182070b721a845398665150229dc47585a715762a6c3b18ab28c4f16e404c80af00c618563508a730cca081c308ca6d11d629da1acc7f5274e22621abc0410b321ac4902400b8016619204cc0af00ce0d5c49d835901320d5c10380af111e23121abc2070b7202bc0338611126e18548d5860d06ae29cc350871f0f623c7442483a106ba51ac9c792db291518560578a4d0b7249c435082bb14e51846526809926350636033941c813302bc03380990c1a2f1204cc09914e6169c10385b9015e1e945408611031a29c434c96b48c2302bc033948306ad0d663138f46813302bc10385b90d4202643d5806717e2063638b87ab00ce063204cc0af00ce520c2dc809914d21a8410387a5150224dc78e83591066387a1acc7170f56019ca648f7d043a287a1abca4d057759dc5354207815e019c8b54117840a081c15d82bd1e2502be1ab8117015e019c490953f06b25fe43e48dd5003a48fc30a82f11e0237cc3088e9302ba4a8c1e3891112ca16746dd884b04c615640068ef10a1118561ab80af06b21f2491f94588c23019c4908df31e021f249ff93850b2e52921acc0af12420d5c2dc806706b21844a2387bd1909184608b80af06ae54fc30a8359015e0d5c4908a750cde019c641884b122205749ff9513190615dc2be80671242212c488953f0fe61fdc9c1872705064fac5c9908286b302bc49080671ba6184486a8c8310964df46f4891105620adc1ac90708c230d5c057953f022e184430acdc91e163322308c0af06ae54fc4908d4500ce4d34abe8dd314d2016c5398a750cde22f45358a1302e241bc6df86de86b31ff4a8d8a6886af293430880af0c2a0d5c1ac90e5286a374c5349189142518561ac80af0f8618441ac80af26da1854a2346118c220d6408b80af14ea19bc3bc86d10f87374c6f047799242019c3808dc921aa212c7668f270a021ff447046d1815e016c5da8a728c230d64057805b14e6169c53a866f14ba24846ea8f9686b329c41ac811714f10d6653a8359015e016c539921530a202ba1acca4d142602bc02d8a731f9229d208bc0af00b616e404886d101220d6430881170b7202bcb178e7d066229a4601877914463b0c5084779a31229321acc38d0e2e1eac3088359015e16e40338779124a2f647aa88510f851de63088117015e0d74b1746118b7202bc02d861106ae0e34368ca6b1cda2932308c0af1232577a21bc4cf099a567482043598d8e02ba08bc0af12421b447f380af0f6236cc78e861506b2282a066c68911f245349a48647028231fa057c5b914ea02bc539809914d2) (q (ReplayFast.packedGroup 6 0x24a46e8418d916e212c48d8b6f26fa2594488409380b629cc5388d0b0126136c30f8617142629d4a4091eb1e9602740038cbb298a246c5b78a6b15d22932003ca7514fe197c72686451012001c1b6409380b6342c538884b041629cc0498a130c3629d4a4092131186129c38f9243111a3dcc3fa8be714fd024e5368a7100c629f43d1805b14e602d431986d5124e5cac03386830d2e13ec53c870309620aa48354067924e016c6858a711186177445a878124422b9c27d84a702ba44c48f1406380c629e41ad818d1502016c3d28a7314ea019c303861d00ff29c490a8a6c80cf024c53f81b1031a2a0402d806314f229dc381835b00ce06dc4928dab00fe39849938d0b2acd06de0c68a8100b629cc3d28a75012629fc32f81b106b608bc5098a6b02e201fc64186830dbd0636b6f81b106b6018c117806700fe06dc30c893711a24864112818d040e329c18b9038840f019c0db806314f206c449b9219045e0d6c112820717ca29c41778a3114ee29acbc2907b14e619a433590331c2a2692112c067036e018c53c81b1126e4864536835b0c3201fc1178c3d198629cc5f28fcd14e1081e03381b703620d6c30c807f045e29ac0c682070e4a57cc5914207836e018c0d8822f06b618640c68067126e486481c8a73040e1a0c34c941129c1081e1778a3100c629e40d88a7714d606dc117835b0c3206340338937243229b4468807f0f32284c60c8a69064229c42589150836f06c41ad806314f201fc53b82ef146208bc0338a75036e29b430e87c91f2a234c535835d20f65e141038a6905e23b6c03396690ba1081e85e8fa0836f29d40d8835b00c629e453b82ef146208bc50984db1c3a1e642588e3322a106c61ad806314f20bbc518822f142606c45408b2114da1e7c0db8a710962081ca409150840f39ac1ad41b786b6018c1178b2117c906c61ad81b128c629b20d8c7a514ea016c539835b00c629e43de89211f1e024690a8a7080c706dc0d882ef045e019c04987b114fe018c0488fab14dd06de49c81b101261ec453f8f8f040d06c61a88a7529020894177809314fe02440318a6f06662a0484c8a69036e29cc68583532db606c21a9c09314fe197c04883331502018c5378225026e1d8403f87d3272d0cce11282ef045e019c490962f10a251e41ae422585de08bc03380930f622e9c53f806314de06c403f871f22260e84446809106a60d746038a0d015a0894199435380ce1ec4889888d07421c7c6d48f950c0e02b45d241b1812629fc0318a6f0f620bbc1178067071a324c38b8b211efa18b43038fa70362553a199c093149a521453f42ef845e284c033833306a629d4177948101263b047168a7f149a29ac031817114de1b7c32f8a7300b613e40db8ba707ce52d45908f7d16ce5b343f68b3509a10f9e3dc806707ce1c7c1d0961f08c62cd227ccbf315010bbe19982ef0d8e2a02177c8f106a629d419987b9045e284c03380931c5a29fc535806302e229bc3038c3905de1c5c27c8a73186e525a177c09314fe018c537835306660bbc152807e86a70ccc1a8d6df00c6473c537433988ea1cea199c35b0666429453a433380ce38b41ad822f00ce0ccc619861d149a024c1a98a7e8667024c19c8a7114f229b4117801f0daa5204535833314fe197c3398a7300b62a043e5862106a24ccc2fe8a768c4329e453f805b150208bc5098a6b02e22934a5c8c8d262e2cea2fecc4d07e23174b2b433986b608bc5bb8be506b6181c2fe8a7e8667019c716809314fe1b541ad822f00ce0ccca4086070c420ce46fd8e5a8c430d6c36a83332902181c3e58db28bfb08bc0338c33149a0d4e50583388667381c117c33306a62934117893914d50d4eb33835a845f0d4c3e583530f7a0bf41a9833306b618840338a77012629fc59d87fd101620246e78921126e1ec45408a75045e29e21a9c35b0c42019c1a988d286670d6c3108067119a4174b6f835b0c42019c46687bd10ea29e41ad862100ce321c5268d3914623d745358a77112217f4540805b0666320c5398a690d0626e46c08a708bfb29dc1ad862100ce23346438a4d1eba29ac69c8b3b1012202c3fe8875112229e42fe8a7511e208be646909914e229a483e8c8114e608bc56b8b4f17dd21d6b8c835a8bfb0d6c3108067190e29347ae8a6b119a1ec42fe435b94de018cb6f435380ce18844668b1b126e1884c1485d10b9a024c53f8353208a315c24d95c286a7016c1ad835314ee224450f88752bf52c6e0498a7f00c629bc3108a7300ce4ce4b2388cd06a624dc575caeb14e9287e0498a7f00c629bc310933900ce591c1a988cd126e29d450f8a7315d7197cc444a1f812629fc0318a6f0c4236cc54080672c8e4ce45358353149a0ebc466909711ba202440587fd0e5601fc49b8a75143e29e4646909914e229a4908907d28722b5c5a795d695af097412b97b0943f444c446934a9417018ca318a6e91cf368436e88db11be41d42a3942e90af187c66d437b8812101c02088571026239c5c3857d06f61fda473c813114e1fd41bdc37b11cd27d64c08046937322dc9448df492cb016c409884b28023c9c0208725198a575249dc4c706f90abe3d48fc310a222d41574867af3e219a48cc8db11be4bcc13f9260841b16642cf893d2e6a2ee45fb814f030e311410644f59d1a50e444990f109ea) (ReplayFast.packedGroup 6 0x412c30f90d1197a3d04b3884c1175613e4b74853502ba19f227cc90d27c613e2289c7ad0e2e31541b88c5706a6144c26096711e81144e1b887ad093232f438b8c55021641344378ea0886f04cc7a043718f5a1c5c825861f0c3a53947dc8499197a06ec62a87fd09b6208c4f18811086e07740d481a7035632641b884f98baa2f5c88a839489cb1a0c33e8f1e86e34264add96c106e110de3d6871718aa315c24c97951f510f9e5d3862c871b4c841314371952a2a645278a9715262a2450a888715190d7646e8399071e27921adc34911910d4e38e91cc86a3212444b43338b9a174424a96848643006c11b8abf03fa010418bc6d901c50bbe1fc8c7f137e41644c68172848357a44de422f8ffa315c72682fb0116060c9488a72836b1c5cae58e8f28cd047616f884925661e0c458836a81df0b7c2228bf72556053c5d340c3800e030c30b8605017329ec02d8d0b01de29fc48d80b9114a1c147c08a7681df29d4538805b14e6520468580678cbe191428980668187016c539800714f623c40318a7d14da024c36a861b0c06284c5388d0b124e030c419972b023a03bc14c883900f6359453c40efa06a00e450288470f3612c4077876a823b29c402d8d0b1066249c38087050e1629dc53c87a9116a1e1c25385dd0d06243a077c8a5034241ac95840c38126249c02d86031a1629c430d8a1314da001c53d8a7300c629f4b9581b5023a030c089818d14f221445738a6901de29fc61d923c81df03bc33583a90c96191c28b85150d0624541f5837328c20bb417582431665047602d8d0b14e229b402d8a730a26018c53e818d14f22b9c534811d14fe19a440286450c961f8c3ef869701e6091412187111665047691e84250ffa047453b41b580b6342c5388a6d14e6018c53e818d14f222d44288ae714d209040da8a7f25ae02e45c4839906e106d61208807074e1f843f188a10e0a0ddc53b86431afe042a061c94d13d6016c04986031a1629c436a8a6d14e6001c53d85b900c629f40c68a79116a2b9c53480c31b222e2446b92d701721a0c1f5868107323352061c06314fa001c53d8a6d0126180c538818d14f2214445a89271c02030a0c6c79b1ab1030e53f8927116a21446058ae70186243c0ae840b11ba1b9c8094167a8a201ea049c063012618cc45b8a1314ea29b402d8a73000e059c53f865f031a24a40da8a7910a210dc08589d6836b001c53a8a1302ce29fc0c6892900b629cc32f88b714f6393446f89d70ffa06d46ed88592cdd06d60318a7d0f36284c5188f0d002653ec9fc933b036353f49ab418d80b629cc32f806314fa22dc5098a7b14d651940b88d3519ba1a0c343868b149a306472688df13ae36548668a69100a0ecc9578d5d2be62d4c1478701166229e43cd82a882cf22dc48d94c5197626e45268a6b14d2402c1f5891316fa37a2049c00714f61824a40805b1a1629c453a88c300b629cc0498a770e0a4c2c4528a7f01735314a21966a812722d402d8def14e5019e32f8e4d0fb60db2003c0671462001c30d861f0c1229d4a40805b14e6342c53892131186129c45a87b50741001e0338a3100b629cc0318a13012629d40038a6d0c6602e445587190e4a29dc0c68a7f0cbe393446f87fd10160e640d886831bd21b7c36e90bf0532059c2c589628363212c02d8a730cbe22dc0318a7d1ae2245c49483eb14d65194c4481711b2a59a411491ff0841017e8e988b7122e1fd41c287f50fe62d340da92bf0926017c30040b994ea02e434188b714ea016c539884b031a35c453f89290cbe237cc4495f3062902e645b805b14e6212c0c68a7f0cbe393469a87fd14d624a479340078126019c518805b09b618145388d0b290202e453a805b14e61c64393872514ee010c9098565000d02e602d8d0b14e229d45098a7323d602742b28a7514e2484ca4084db14fe001c7268a770ffa452204fd2690625024e0338a3100c629f430b8a6d01261e6c04f409380ce28c4049809f94f21ed449381b08127180c538805b14e6024c53f923d123a2dbc40c8e052cd629dc3818dcc8127180c538861714da12c43b08a1300c629f4033809328ca29ac02d8d0b14e635a404d809f0e1e5ad45e48683040e29dc38c80b9149a0ebc0008b3b14d21ff4112822f0eba06ec80c8310845f1c642e5849b0926188c12b825f173600c2112cf45170102e60338a311096249c63d890e812729b43c08a7900b6342c5388a1314e65ad4b958bc90d0624ac05c8f4314fe1af4454878114f212c40318a7d0f3628c438780931a0629dc103c703189e0aa495840939256293400088b314d1019e0318a7d0416024c53b8719109620443fa8d79111a29b43d381b714f2081c45b8a710962089450986330026249c27280670b121a0c46394ec844b081c45b8a71012629dc425820b0e3220443fa888d036e29e46bc8a6d00b629cc30d921514e9081e0498a771096082c38c88110fea22340db8a791af229b402d820714e2342c112948119bd08964938e01121e1b9ca764207812629dc38c88111096016c5398603031a474c7938a7514fe24a432f8a6b11be4abcc3f41b7916a18b20d8c71f116a41e2061ce012e160c52049c06314fa082c02d8a731096024c2ec88b70c1218143018a131e1a29b453a8013031a29fc32f8e4d11be53f4405880926762d4c4bb80c314d6))))) (q (q (q (ReplayFast.packedGroup 6 0x53b42cc924d01225c3c02084091a39024602f8927109620445ae94ed0b321c643f9805b0b3e14c4a1d87b117a6144448a8f510d061b9c58d88f11952016c539864514da29c466f950680bf02443508b5d04ba212c40887190fe6017c20480410a5615cca7689012c3d017e03180910d420e145ae884b102226f438c87f30d8e017c1bd87150eba1efc3e08021281630ac18f83c9064a45544f8862a86f70244350838506f62d744258811137a1c643f986c700be016c53996fd249a15445b486230afa0e4403e94df073257d404d885711be2df457e485781221a841c2837b00be016c5398b3f191e215c2d68f2b0d0a2ad46b48af68d432d744258811137a1c643f986c700b610044948ddb17fe23fca058dbc870b02441bd805f0e32212c40887f30a221cac02d8a7311e21f4c1c28ca9167e19145788f33016624642e1438580c60e144548b5d1096204404889bd0e321fcc363837b00be35e44f28633120217341c886a10aa24a8a1c2c06310962044048871900be0e146bc8633163656921c2c84b01222d745ec8917070a31ca5f2c1350c452f66048837b00b62cfc478805f19521c6442588110fe6144453986830c89024638c884b10221fcc02d8b5d17b21efc3d4805f14e629b453a809114f12f6640887190eb2300438a4bc580b629cc64785ad2ce6197c57b8cdf156d0466059985d18323cd202fc719109620443f9851116ba016c45b88391e4e246c02f8119178a00fc15b924d122e1a0c7de805b14e62cfc53486450b4e560460c8ad2978b212c4088b5d0e321fcc08c88b700b637a448b8bc5249a34725e2c8b71096245c4088b5d0e321fcc08c88390d4d046645b8b7f137a09740208de91789017e4258719116e2d7408c891700be0e148e9405f916e212c08c89172e1e204438c87f316ba491c3ac875d1f621efc02f8908823320444258719116e3c9c48d88390fe62d7402d8a730fa61a0c6f486c504ba493408c87bf0e29046628881191456285450b89951831046653f872b132a237c46d864930ba2f6413f81190dba2a6c2c6925e97b334d4c2e4bd3916a042c3d480ac978f018c53e4bc58a5615ec5e1d8650c012d764088b5c90af204442b4bab9e162b5a5cdcdc90fc22914581916314c12e5e2aa8f110b452e4e02d8a7315a62cfc87a4b9196d245825c4d26524852e1e3fa86c70fe52e0603e95f496fb47ac5714b7b924e3c144f64b77924e1bea5b7c5c30b8a01c48a74b6780c62344a204b618c3e412a5a7d2691c6a12fc6118bc6969b0c7470c4b41ac56308ca8a40999156026259ac0f106e91b0e0d486c280d701ac3b74b218e3e097491192c51d09157e54e865b154514f6229853d0abd2c6e59785cc95d349342ea42f78e4e0bda356d2a30d592b5e72688dd14b60ebc5514abf9d0e00c2550d05f22b505a60b483f3083d1f263e485d0943f0cdc8b84a0d85b60a5a505c6dd29a23dec4ab49f19e260bc471188110fc61fcc3638c2a93d718142e845dd8dba17742b096a891670ebc19b8cdd11ba19d43398807211a2d4c73d83f11165279640887190fea35e44dfc7f3276253b24dec727266126de89c82e92b4126868a8903088a31e54381833728561d8c0e582e911e61cfc4a2845118a126360fb819f000a33d24c1ce950f823e2a1d6c58f0dba534433f40a3875a33e4a0f80a292ef47dc7ce80a30756507a4b2cda11e5e255a4acd3152a61106e1f79267083626045a9826d20e524e61f7926b1f4124de814874d2e25249624d89b49243227c39a85c691a7401c139801708360862468c08d2b5d054e39181528a87150c24148cd91da0e64a7748c98e364f821bdc84b1236204c5b0837b12222db41e788a717223bea459c8590d262cc2448c69526e623d2443c1c9200921d645c878690b3256447a43b9854e31fa091c7f32762225a08fc27f136e27744fb83b9004a048c08f8859101921be1df82f1065a0ca41a481e890c71c9c39287f10afa15ec5508ebc90b3172423f8272908f201c85c4839916e24a441c8de910b249d241cc929116e49dc7f7478185561e02410ce6f2bd9206648d8c0a8fdb3c2c97147e3a546126c3ae83250ba91f763cd84868d830cb419481e32d750cce36083328fb7168449390368f971b04b3e47c990421b62376c8950dda225a3dec5a10f7e226a311d7db0c451ee616f87dc8f6316843df88928f4b1e74a7d870b237e48048ef8e488f3f4bec8bf8b3111ea23dc3c0c2a30d791b1e12e82571786010429093e313051af63f087e30e2214fc2b48f910a311ace49e85990b3e01045dc814708060b5cb69468185be0d24222427984f23f3a33ec80916a5190e45a892b23d239747008865008118861a489a08c3b304cb3e4619864a1742227c1890c3643ec6ad8bb9259e113c010460790c62ee22fec703237e57b22c5c2df27ed14560f188c522f9144e091918c89f3180c3598bfb26ea35f221bcc272c02269217bc2f72ff90dc6263860086bb2b4c66e8a9c82571eb438b8c5510220dc41a984991aee1eb438b94e521a231543fe882318ae10dc28988a909f21454095839106ba29fa095c12b1e810d76133835c8a2b1eb438b8c551046144c45a94e506e2315c24c8d7706a63ee486887fd0cfa3d047709671166a27c417d8a7e89f31eb438b8c550a2622d44548c5713c60dc41a984991aee) (ReplayFast.packedGroup 6 0x13d44de88b700be587c06a80310106101e95182f121560ca41148227112d0356290855b0b0e13ac06a4405835e212c27a89bd056a0bc445b8edb000e59f215ac56501220e1453f805b14e6103c52641919a66101207fc8b709ea1594048884b00b629cc07f803f007657e40c889170d0606bc12e87f50fee22ac3928511237203b402c8ae9167e19220d7c3850aca024402d81af14e507ae69a8a2b183228520d7ca7f132a2c8a0c8c06301fe00fc27a884b007657e445b8061070a10542b2809100be016c1f584072b0a0ac4aea88ab0e4a493429895930a9e52a444b89050fa21d447db98652c862cfc1b283291ad903fe03188b700c2017c4258de9122e03fc0c8804102b206bc3a887d0835f22dc4258de9122e03fc0c8804102b213d41c2841500b606bc9f2802f0a9e4e920d7c8b71096245c5c6806109ea1fcc3fb93ed08d60a0c65788968323018c03084f5070a105402f884b098615ec2ba87d10fee225c141902a81ff018c45b884b1bd2245c27a809101fe06444de8b8d1afa18040d7872500ba61940f585870b2e001c31a41eb835e22ac27a8385082a212c2b987f1112e5d3c81541af89ea0e1420a884b0fe646540d74191916e212c6f48917070a10540c841af8ae640aa07fc84b1bd235c403084f50aca02441c2841500be222c07f89bd116e37a448b819198da102a07fc0630fa222dc6f48917082a016c3a88d7d18da184c302819100822cfc2c3852b00ba590c2058a7f0a56148466e88df149a0e644318be480c313d4425805b116a06bc4de922300c22dfca4e8b890979018627a884b035e26f438f922301fe22d403080ad21ae2e22030c4f5035e488c42589bd01fe1c7c45a8385082a159402d92490f663bd403084c1171a4f945b48b9106263ae2056c0ad0f0d06be27a80ff10961c7c3fa88b500b607ac80682b5035e00bc9f2926507411a8620a8697152e2c1c5248f2314c91a5e02d8a730a022f8c5468c0914b507ae03184f501fe1c7c2b28091070a017c02d8c9924864714234857b09a207ac58c8a951e3630620f5c41500b629cc35086970a0232745f18ecb151a28fc0f58a5a8d432a5c5838a491e46299434bd26923a513d627a87fd0aca02441c2805b14e629fc31fd2e31c9a2a3227ac8151d1a1ff41c285650122017c425805b14e62f1c27a88b716fe26e443f8a030c7e12f638f84bc89eb2f1c40a8e8d0ffa1594048838500be016c53984f50e3e1a5a27acbc701223a3440a87fd0aca0e1402f805b14e613d434bca7f0c7f105446d8ad71c9a2cfc765808f15ee1c0c3ca928d0e7913d6425805b116a02442f584f50f0e129c3fe856514e613ec311c99511b513ee57e921315c513d645a884b0f6a21fc48791e1122205742be8ba9259512f65908c8b008110166f489051cbd0e162b28a6b040b081402f8839033a016c539837b94f229dc3818a7f14e20ade726825b90120db2102c09114e9067641c89290122212c45a8877249e51e436540b185522112048c09114d658a453f884b01622dec534805f124e244445396b70122016c0ce8c1925c629346d794c7000e5b9c6508251299e00c2058c0b1040a2b9c53c42058162212c49380910d4e29e4065c05b0e3e13ec0ae807b188a0adc9218e8508d24442058c06314fa017c9a0884b124e50ec538884b00be249c04883eb01622e347a880cb00b629cc652820504b6185c6a5425b80c6016c53985ad0b42249c37f86f522320544a4d807b025e58c4a5483650ffa29dc12d92dd065d08162d089270c4a1bfc37a818500f63a34a5440d78f9a006c31292b4819750ec02d8a73040a018c06b80b514ee29f453583151a1629a45368a710e06107c2588dcd019635a4704813d05da1a5c14d8db8840b018c02d8a7301ae02d4b2e8a7f2dba5b9c53740d781ae062e031946714f9035e03180d714e229dc53e8a6b062a29a45098a6d0e065be420f84b1019637346b4813d01763824a59869705da081c6878fc081af228c2d68ae315122a7c1cf88df0c7e0dca065ca6d19be29c2058c0630122212c493943b00be00f435b8599227a243c45486f50df602c4065818b0c624f5401685d527ea42b457640cb9096249c35b890f1152229c048913d030a032c06b8efd1d1a3bec5c3852b2be902c601e86250162062cbdc93d52b1a57d429584bd0b0d0246493884b1c020244202890b277608142cc86f51f8a13d212dd66b1e6e29da102c06304b6024432193bb0b32212c4938e011216017c3e882051125096e04893bb0b32212c4938e0112160b7cb7182059f8a3a32048c06300be249c4258e01114e22f4321943b11fe2decb5b868326861adc35c82d71fee112404887fb0fe63bec12d83d3248a04b4b35820506f60d8c4fe950f000e17421bdd0252912543a102c06311e21754654820506c6409426b846f2bea026c45285df1dc90816493835513fa02c426b95bc8123249c42596b711fe4d0c16b84490d6e1a0c5bd805f0c8650ec02d88f1249a0dec74688150fd60f4c922853116ea59ac2ea800d040a32a44fe809086f70b5c35c868311e2552cadf85a10d6659ac2e68ca901233e14452405f9096016c38c881116ba1fcc02f89270122376c1bd88ff2d6e15f435c954b249a1acc762437b9096017c49380911c02204448588c68123017c4938719109620443f98b5d00b6)) (q (ReplayFast.packedGroup 6 0x1ac4b5746378c6e1b4a004c6370011043e31b810e8a6b18dc29a45318c6e14c229bc6370a6d044631b81108d9318dc36446578cae29ca329c65314e522f6b458a72886b10d453948bbad5a29ca294c52914e503f607e8a728207040c5394109821229ca291c52314e51afe35f8a728d5f1abc53946ab8d5629ca354c6a914e514b62968a728d771aec539451f8a3e29ca297c52f14e5149e2938a72806b199401a4347800a0d1a445c613245903be1a480ee90ef1c5449148758b72441a435c03f1bb1218e3ff911e90af235cc4a484ba7965eaa25ed269097916f62de8b4e823b1f3408e4845874e5fea40ed1331f590c3e49e830e866b15dc7334165866a0592314c93312590e2e231862882330e2c08c40cf8c2e033a1c4c8b907110be63e082f88cc7169c33147d1868a32d23ddc795177d0cde19b8b568f231e44a8c47758e461dd226cc7b309b102963dd80a48f8f0d2443547ad805e5962227c34b089d132639284c88f2f1ecc86e47878e2e3aba2e9c7190ba51d4639094aa8dcf0bc484e46df925227f20fdc03b03f51b1e42996b28d8b1c5c9ce46c18f5a536235bc8ab17951a8642992488d2f1f1cbef465d86922e2a0f6c7ad03d9196630b8eb08ca3186c76c464f8e3e49fa325c71f1d0914561a78514836f21440db43a3903a0e8a1e2c4db078918d638e91fa8c671c8c85346319172517a317c0071501119e38b84668c5750c408c457988c64e4a1afcf2506bd15963288a728a9f1964539453d8f3612c48649031107e2104873453b912e224c16b81428a5729fc27dd5c111b513d6c328b8089871c7c43a44bd8062020c5dd890303d1018e03186c08967018cb2e44a180c6193a235c0632d39103e0318c90880f018c92b422d80c608b2202c06328f50e16031974086f7018c9a2436580c651021b1c0630c550d86031836486bf018c52342b780c62aaa15ac0630c5d07ae0318360839f018c1af419180c60d8a0a1c063127d04660318b1881ff018c31940d580c618c2048c0630c6901de03188ba80c3018c3e8405f8b9a11c4a13405b846e0d5400f40539cf645344b140078fa6017c0488565070a018406a800700a623c4654805b167e29cc53f807715922b1406f82b7159501de03b8af515b22bdc3ca870311be34b4452839f07660ec423c848112ae2f544bf89d30a3600ca03bca8b1e9a1a1c5bc88df0b860ecc1d8848100ee433c6ca405380c6016c59f8a7315f62c643cb8a8b15a100ce322864b0286014a003c4f500665bf400385cc8067018c06a806109ea1594048838500be212c02d8a7301fe00cc0c88a7d00b629cc3e994330d420d9c4de80430232073c57e8b0715c62bc4b1c86df0e0616b432286470e7e05bc29e41cf882a2b5c46f8cdd2b46295c52d8ead04b5046620a805b14e61f4c64781eb17920ad408c41918066016c539805f012215941c2806101aa03fc2dc84f5082a212c47881cf06f629fc0c88c8f03d62f2415a419199ba06421bdc06315f62c643cb8a291e3634d20e7cbc70066016c539805f012215941c2806101aa03fc27a84151096073c6478bc903d60ad41bd8afc856b016c53985ad11e21f4c33586691d961a5c88787950e0644344de895b12ae010c4a48a01016107ae532865f14b5073e019805b14e6017c0488565070a018406a80ff09ea212c0e7801b0c3e07ac3f987270db24cd20f5c7cd03d6154487b41eb8a6215ccb6741cf856a337452b8a5b242a294a019c05b14e6017c0488565070a018406a80ff09ea212c9348033178e073c04697bb11a24d1cb7c8399037607ac46f82b5aede13ea0f5c05b178a17547a6847117bd073e02d8a73109602442b2805f070a13d406a806101fe2f1c17e85b911e206444ca8a7e8323064457e8af11c7906463e9819115ea2b6451087950e0616b446f8c1911b60ecc1d88a8d1012255c5ea972b137a25fc4e98a01008603d4058851b0c9506460c88adb1dca28743ca834302e234d446f80bf0d161a1c1d983b112b6255c372897312c6433c02281af89be0aa20c8c6851a6a288c38182b68067018c02d8a7301fe16e40198afb16322c145708797148e3c6c0c881af11c618440e784b32425073e4ad89c70b5a48c466f848320c506be4048e4c832316b4026d0470c8d00ce02d8a7301fe23c43e99433009a323c2d68bc90232197c33586691d9628fc381834120f622940e7895b140a02c401982ed008626f454640b1896602c48714033929248d48588033108904665e485ad15fa2c1c52486610cba484c8f58703068212cc452804f246a48bc0a292d91ecd0136a19805b14e603fc08c8afd160e2b8c5788a490dbe1c0c2d6921317aa47acbbe86dd068205bc32286470966013429d92348233018c934841500b629cc46f8399032204644de967b2d39046620a985d023207aa0c8d269011a2d9cbe187f715d214842ea97bb093d03fe57b8b0f16022b7432f85ad0d0a236c46f880b10120ecc4ab836d0c8e411c8ae40d5880a0ad442584f5035e26e42b2809101fe035439296fd099103fe02d8b3f05e22dfc45b8b8d0082245c8dc868301da06445c940d580c6212c27a81af137a22dc04886c501aa165c2ba8d7d0c02619431a40d5909613d40d782b501fe1b144de88b700be03542bc85fb098615ecb2184a10ab6101a06ac6c501fe06bc15a8fd71096) (q (ReplayFast.packedGroup 6 0x45342c483f9112e05143da8a791c92385c53d8a7118c6095c12e8031127e0b4e2938564858b2f1c34186950aca57b4b408a78835b29dc5e391010662004425984a105be4fdc53a8a4d067a1054221844d07d624d453f8c4d185e57a447b80012796443c74089d714e241544198a692bda0a641ff8a79293a1ed42614011978e29dc5269101094212cc00887b514f21c0c0d68a75066e0b14540893d03125554341944d0df611b430785992ae2358cab342c5a20212cc0c4891700f64eec2cc8b76835b0b4c0d1ccbb0965004653b81ad14f21c0c0d38a6d178e1e8488084b3082a128419882df03460b143e18be907ae16242aa8557260e20cc0088767096229c47de84e68347128425982df178e29348808a7f05a629d419b8189127a068c6b18bd885a729fc1cc8a4d0966341453d800111be2374534865f0ffa512c293865702120e0ca1c87f6835b2f1c88084a109660cc40d6817d030610fc213843b174e597c2ab8c3b07c106b653b8bc72202128425981ad05a630941f584a109660b7c1cc81a7087a529c5f487fd2b1110f625084b305be155c41988511b490b4e259843d0732293449a8a7f000234145348a7b2566512a0d6c1a7178e128425983310a160b4c0ff8235284206b40068923007600fc15f8bad0f1622e4268450b896624f42858011034e29b45e38a770f42440425084b312460b7c0d1804102ba1bec236858909cf29bc23f84e68a171284259833105be2ca215ec0e925721be2005d32d0015069e5e39101179e12842858b61149a0cc425981a710461ff429541a796c21a5c15e87cd1326006c16f823d034e376c44b89350b2e167453f9175014a00c4af7818308860f0c6af8a688a1712cc2508bc722020af419887cd1326006c16f823d034e293453b93072842395c89387ba857b264c3e682df057a142c42980a48f772ebc4c9801b05be1f3411e81a7037658dc2cb80a514f257bc5e38a7f0f763c2c6318bd9800229a25e9c7cd05be00fc2cb96d70a152ebe4c9801b05be1f3411e81a7082a0b1464b844d175e57bc0be8ba6979f2f1c88084a10966248c4a78fe5207a264a3e1c93505be49b44148c3b17d21f0a31ac1030cad0cfe2d69251229a4bec94e9035179d0a8617e833b06bd083eb3d8ca10c6a0934a494037806e1c2c2b685691a321dbc3f382a1033e0e7c1f781f7067e083c20e4bcb886a194a158c2b1057e1bb25e2cab51f3d2e661f88c6697271ea4bab8fc297175244a7146478c8e03b46154b89a29a43f25c3c721099a11ba2c1c50d0b064ad25c0c181174d15fe49e85990afe3f14ae947b9927a1ee25bfc7a923f10ae616b82b911312d8e4848b6296fb0424357865296f7166435586fa8e27064422347118e221c4a5bac7a929952d9e0818b5da7a210d2141c28305a227525abcfbf00812d3e2d08d6e967f1f0449e82df0302314c93c4b359772167c9024b2581fa153a591c46920051c4e3898b4a964311c46b34b19927a0b7416b803100f6331a582c93d0f561f0416f8ddb003e5b8415e823695f74cf43c54af191da516c2ea44e99af21f0416f8c0f0ead058e194832d03c60d82085c4670e2e22d43d48fc3036e21443ab81dd1bd6080c08581632792225c2748fa295db22e46604a7396d20104a4f932114e51f5645287d511e9016e16f805b0eed21563d7871710aa07fc16a878b112e15e43ab453b8f822b421c9c7c1113a5b8444a82bf05720e4c1c781031156333417c41a983521a0c7244465886a23b438d94f516d906a63e08ad10ca610d4232856481f73f0c3d481ef0352527c01880fb0725025e45c8cc10a7600ec04b86c3072514ee5d3853b293910ce09589e30f522ad4a258fc315da0ffc1fe8ba7267a532ca458e130866224a576c7a9156a2da47e18e75156a2da438b86a50722003c60e4ae991ea2b86341865295a31c746ff4ab58e36124c3ab4a958f822a52555d7bd24012a560f18c77126e1d7a545c329064e5a844fe4a7d811a474c49b91c894e710d41cb4a47984e014a515c8c92cf528a634488e68a8315041794a038a2215924f8c8f7107a27c24fecebd26c61b0a4f8ce7b185e2cc23c8c03b0d861e423cccb31135e1c145cc8cf5000a116468c876f0f324ac24e8c7b31e6125f645c88ad0e423e0c02e8652927f1afc35d804092271594b24865690b73cf46e296f50ca5154679e8551215a565c32990e11e2204b46f247d98e461c8436c45758c3e30d22b0c7232c4112e6783865287db35544ad43758fb22cd48bf416390ca058c085426d924e5ada0b1c5810aea52840b14167923a032a0b1c4670f5261c481540cb916a059c48940a190b622d448e918101964882026c5610b5a12e44e8897d009a028209ec3ed01e20dd41b9841d083e09b412288a305da058c09e8cd30c990a6e385829b29f120de385883717c124b615c826892570ec45a94923a20259e42504919a75e010248bc4a11256100c169833122ca4402033c5ad00cd0f9e5928bc6864331141f340998e2e02620e9cfe5098a006c2d0850505b60c8414981d3112e1b640718ba6922307fca65490b830a1bda1a3c799068d24161738f5a8067228c01946118cea1842077c7b501dd02de34780b6920322848b648ff8b4e368a2dec6050b7906d63d781b4918f26f45c342f591520bd23a8d6cd295d1b4e45c87508d63) (ReplayFast.packedGroup 6 0xc6c5038a75186a3bbc62680b320da287218dd79903d20f2c6eb8399178e0c6c6118c0717fa492c557431b87ce2f1c0f483cb226e20b4bcc89251052103429c83dd07b60e6442d8c2511722d7c133831b0baa154461b848f173a159445e846b127e2e9c16a8b50984b375c53a8c25186b2abc9258a2c984b583c47b95910d2a5e7420e841f02de106a5afc8b91f05249607f892510b527ae56187a11611216e42d85d086370c6c61241e996be53140f4450387d638fc6eb41e98a065eec0f44503986a07a44f585029823494447a868915b1140e0f48c351822140cb9c85d10baa122c2759269065a0ca41b081d5043a1e2c03b8d1a986f195c79e865290ff21fcb258af88c8f16b4415869907d6191a609cad9182635ea61ac08f0c75216e489885b0b991026204810e984b4e6c4564c2398662bfa609c6850d122b92492cdd711df20ac54041e996be53140f4487f8d1215721d2c529074907a6bcc81e890572ff48f68ad883d330445e388ed0ffa07a45848ac3162e589423889248c97372439e8a7683d323bc60888ed11d230ec0478c2110da21fc41587fd178e0e140f48471215a304c6118c250c961572610c0ff0ba123be4778c20986729d46eb8bfc984b375c5fe90172c2130865e38c1111d223b43fe8925187620a443f886d08e242b424f8631182630846118dd70aba2ff43254c23983e18d2610cb09284e2c4260fc6892c1d304e57a942715ed24962ea808f1875173e04685ce905b44dc1e5882d093624946cc85d4981f18740184c0d8a4e244a604cedb2cd20cb20f4c08d256e1754929800d08c63b4c45492bb03d25c42603ca2117fa28b2601d4392849300655783411495173e24a85ce97f7148cb3d43e787ce531454043e78316534cb738331176e0f2c81742b787ce2c9c15b4bf38312186c87d4bf182924be25f7c75d03760c42345c68b16612fae0ec836497d300c42e8813311d92f9e988837315112ece2458ef891cb239447482950aca2ecc3294be58a5a15925d4c5991dfa2ea4ac6857d0df52f860068efd175200b4298474f8f821d3a3f0cacb01be1cf2218c1870862590211ac7e50fc220ec28c4233846608d43e6801e97bf49a4a2e967a97a722ac393872518c92f3e29387f8975f30841944bad864e22ac934875d122612344844b9d8cae15940ab8d9a96ef231c59e4b37820624d477e843496535a0469d4b0dad021fca49ac52f0e4a1fca491c7231b111e0626787808d2f2cdc46a400b8f9a1a5c5b080310306002a115c4e70a4e4fcc32b856502ae08aa48bc52d1ac5217638b8d6a8943183c91184a08f871c5c22197450ac910e630790d302e622e421c47bba4461c7c4de87f30a5a14bc2938d630082512c5c847818aee3ba2273c71f10ba139a325c6830ac9184e052803d17a514ae3f991950a4e00c2250d0d31619110e55a8ad1179510f647a8cab0db9100e39d87430e1209ecb5143e18cca2dea053c8b9014e3bac2fd42ef80361f349838293047908ae02094570c9501f60819353026a01f40d1c52f0cad03ae62b818307861dea005c6130036068c11580eb0082002c0998b9c845f03f4329422b8152068e3098eb6802312cc2508331178e440400882df0f82068c5408e29125208ac0d387fd104620941f08403008208bc1878a74845f393453f41a792520b7c9558ea717d5068e25080110f8212cc16f81a7087a1b5411782ef1066225c2218a790e2e068c7d14443887a1b540d3822f094200443e084b305be0bbc4198897276220d47318a7a834708bc25080110f8212cc16f82ef1066225c2bb843d0daa069c9d88589034629fc9ae856485df2f1c21e81a309420044259910106620bbc97a844285df23dc5e39101096605f40d38a6d087a068c53f8a4d067a105429580410532000474082ef0d2a23d2295c43d094200443e0852b14f2142c68b8a708a5708bc0d38a6d178e10f40d18a7f149a0cf425984150f3639140008e8111ea052417782a71a261da453d8701109a139e29687f288870b7c22184e711e9142e38b8c8a89cf0e6436a8a7f149a520400088df14d25704a25849b1f7908be21e8bc70346004488084b30ffa1b5453f822f0a5510f65e381a314fe128400884b305be2934880833114ea4fdc3dc944b17b110ee01884278206194a1fcc0ad0ac90f5e29683a58d561592182d493011645120d6c3c10786524a0b9c60f267d00460088bc714ee440452684a109660cc416f81731502001c4948a7b088a100453497d114fe0e946824173978e440419880110966128416f93f714ea293419e84152fa229fc0008a69058a0c1422181ad07fe57041eb8173066f040c6304305896610545e38a4d067a4404198801109420b7c9fb8a752fa229fc162817d030605cca1c83d713ad0b16344865f048105ce53b8bc7034e29b48808331002212cc25082df27ee29d452697d114fe0c1419e8e81082a4f2c8878b53131205cc82c8337058a5552182c1a714da2f1c3d08a4d0ffa3a3446e8a7b060a4b421ebcbc722020cc400884b309420b7c9fb8a752fa229fc32f8a77279629348878e8112ae26740008415106650e447b88f514f6373c0a4878107f10cde53b8bc7034e29b48808331002212cc25082df27ee29d452697d114fe0004534833d1d0210549e5910f16a626240b9905912ae267416286e311f2)))) (q (q (ReplayFast.packedGroup 6 0xb54c10405394ee29ac029800701ba07a4b358337026212cc0298a4d14ea5d1c50f8e290b6616d42dc8a69073633bc791830b038635544a589ab12ea4ca40b7c16f21450ce62bd8530866f0cdc06e81e900a659ac45a84b3149a246c605885111d2312ca0083991c16311449d86d3093e53ba19bc05302620374108c8b51236302c67d8d9081bb510c02940db83861cfa051c065225d014e54081e90262028c02980db04223bbc34186891b2630a45518af5151a296c06e8af70e06229432095c48423084402996d08423028c06d8fb7091618142e8805310b6281c3298ec700b22c7c07e872704aa50140b6c8332c21036e0f4813100a6028c26d816d0e9220ac608965101ba0aac06d8a83153e0b941fb92130b5a40d445289670e06273c22e40db855623cc7d0967f1512484c2d680da82db07a4098805302d9063e2978bb282db3bbc0afc68314b202ccb60865307de571a029ca8100a6041434480a302da18140f48bfd11ea0fac419818f02be08420c7ca072c1e341c5ed8ea30e42421c60b416d80a604c453a813103d220ac60882ab11e60d9c05184db149a29dc53885ad1ce62fc406dd10d184e00e450280db0fa605b442140dbadaa29ec2d6833f0006036a0b6c703136d036e28b8f2c80a7028c0f480f302be014c3028fb70aa21742029c131014603cc06d80530209057e30f85750ba22db4045863a80a7028c26d88f514f620ec53585b911ae014c4ee89e7075a14e47978b6d02c205c431d8337142503ce40980f311d904ce0f48a4c820b04c453a40f38bbe2db206dc1e90d06194c081863b16da125427240a395022f1c06d80a303d204c477784b30d1230a45518af5151a296c06e839b06e652fc20f80f30c82499c80e8dca81b707a405180db2da20412051ca81178e063c09888130146036c0af8609026605b218dcaf50f422ada0b6c8f5106626f43e4415f83d204c40c788130146057c47a96ef106623b45b685390326010c0b68a7485330f1419c416d8966293453b8a6d142629ac0b687a102e24164029915b12ae40740e593170e79063e5e3815f03d2036c259818f2c1e29346ef88b900ca1f6404588ad18760b8c692830a850f22e4b1585fb099a1584c32418f82be07a409880a314ea29ec5268a7714da1e847da8f1714d62e24509816d12ad057e09880a302671a2453a40a39502036c0f481050d7e24fc09980a3178d04ce12e8c031026149ca2240a383d2036c08286bb0d7e1a0c05185d10baa17a48568c370c6a18ec61d83cd07022dac456843509da5c24b0740a38262036c0f481050d0629d452680a31f7a022c31d8b6d091e1b642b0960e814707a40828683127e0a642ec8a7714f629b447a883b0e0a16e446b87a11e2e29ac3d08e7b00a6259c50989e7141625e469a858d014619fa082c3330ca615943048bd727b1036e54080db020a04c46eb882a81bb0c6c55140db81b6057c54040db820a04c40f48f51102623b4705813307be379414382910ff217542e6891301fe14bc06d80dd0db21c9c5b28873047a57ea0afc131020a216c07f815f0baa42b4b68856482bf07a409884b310b6172c0458c3b1dde2964b6082e51199041609881e9031e204c4768b6d079e177c3648a810bbe20ac60883eb10663c4c0c98b6902be17442ea80ff215a15548ac810504ba0e0c26a95f50b0e24620afcf130db2057a0c9c7250a4a1fca0afc0ff03262f5c98e90f30b9a057c856855522b2041412e84d52c4d177e2938657080b2cdc0849438831f2f1c5408131031e10142e885d501fe11c405a813103d212cc4158c1111e6293453d8a770e0a29b43d0873f1dc61ff447683990bbe0c0c6e68a70880b04c40f484b3031e20ac60888f300ca101405a808b0c760e642ef46618f4229b2202c065026207a40c780ff0b9a11c4259882b182223cc1558a4d14ee29ac53a8a7b242e2e245368fb5107658944ab86612d51063e0f48131105230ec31d882d0ba2175407f90ad186e2dac2b2818f021210d4ace8683270a5424202960f124b1ed4477482d826220a431d839903d220b405a8065096652042ef48ef83fa1e2a2efca7b11f223d48a6883b149a0c2c45182e914d629c41f98db90bbd20b607f8bd7186e1732414c103186e17542e6808b01fd207e34c8a9f15123fac1cd83ef1b9619045f3474994ae1a649df4133826604b420dc5d5215a195a098c41b25ae48f448e8c3b02621d2430b912c8e932f1c20d943f03d2109491e92d71b8220a453b87fd0baa4fd423887491b16509c45a8a7889f322dc27c47f9a15a4b043fc46298d520cce8578564842317445eb821102660f349a88332842308449a9802b066515465eb8c36883724cca1f841b0c0618a220dcdd7150223e434188e507bb47b453843db826604b461b85d483d353140f4431b95fe0fbc54641e983d244dc18d94d308360f6c1e58dd707ba23bc40f85270aca195c7838157287246821eec1e90796375c18d94d3083623bc0f491370636023441683cb07ba1754414855108d75a442b2441badce0c6a1f3c41d083e0f9ca588a2c87cf23e447b8c2f02760a7c633817102de106c50a43dd90b630342e8431ba98a0f740f483cb063630cc540431b87ba0c6c0f491370796375c1cc8bc70a4e15943418a7511f230d21eed2d5063707a41e58dd7226e0e645e383e72f32) (ReplayFast.packedGroup 6 0xc0e45c862c8137026c5e342b789c63c5c382963d1f762294174914f0b8e0c0ca9142758b5616a44ab923113963eec5e08346848b1c1440182448137026c54041d78b8a011c87a409b83ae026c0628053229a09d454e8aa315522a942af86631eb21b74af48c3e84eb075c062809b11ea014cb3f8fa104ea2bd45658b030cb6169c41d85b50b8909d60eb80c50136014c13a8acf25162be213ad14d11ea43f441d89dd06e2198c30f865b1eb24f7a0ebc1d70136583a0ebca6b14ee0dc430f809b03ad09160e3873c83af29ec92d81d70bb21c1447a914d1dde39ec41d83cb12ba2cc4526897b048a284c4e88a6d2d3e349c7fd8303114909164bb8d3483af014c53d925b0e0a23d48a68e7b14e220ecab8901b114a3cec02785871b7233940b88c3f0dc5026e04d86890c3d026e029861f0d261a5404d8dc903ae2a745548aa5154e20d43ca87672ae656441538f6918fe1e641b78245202a22920ebc09b0c3e014c13a84b314de29dc0eb8a79149a1e5422841d7a38658ec585879503ad09d604d861f0d2a1a4cb0688f714f60fc453c850314ee08fc3cc409b94d629dc31d861f0d2a1a4c34180c500a609d415b837114f623dc1f8896309662934304809b13a229b43d084e399fe14c204dd7f30136103a1b8c05314dd0ade1e5961084eb18ec30f86950d261a0c02988f3056e12cc5378a7b11e61a54349883d22fe27c44d3870504ea1e843d1829102e229b44e88a12856f29ec0298a6f106645fc4a8837106860d0415b818b002a1ed47988ee914da129c3d0847f09c50dc641e8b3122fe1c140298a6f106622e413a87930f4218c4536926912fa0dc213ac9dd19fe09d47ce89570b1a2d542c7841f08fe579a13ac80304ea1cf21e5cb5f18b60f2c61d8103224518ee06294808c3f031453a46099faa5f02228c7030ece58f447b95f71ed2405422897c11e76442a0ebc841107e1a54479963d03ae1d8c7ff45b5a1ea27d48ad458d96aa3e7437245878d1e200c52389568af70b941cd90e919dd15d6039941f0d220c4223dc47b08e62e2c4ab40f3906e1c2c2d384b101e634dcb52869b1f811586174914f24b21cfa2aec1c90b4e1c147b282e705d23c5c39f8517229d154656d879515b914c678b89568a2f169c33397b689db295c8e1925089ab1aac43444bb8b2212ea254c47f24391176543921f1589031696a8a81018a50fc210cdd72eb50f7e9008a78877320cc3d88e4e818b50fc1dc89331f02031402997992cd629dc5378ebf14f5031645c89332f321aa40828653018a2c8c1ef962a818b382c06243df8e5218021dcd2d507710f3e3da8358877343e41dc43cd959e1c1456543c5af72194a1dcca812f3250fc77783b90d0624cc47243b9903e29321bfc5330a9d0dce0a483b8867f1aa42fb433782ea4c5a148c4212626107a108c5a511ee4bec1dc41e9834207da0e0c4c7021a434c59c416f88f22cca0b4c8a524b22f020afc6af008104ce45d86528263097c5c841158cce581a082c6a90ac903ce239851709521182078c8b5171a2194b854053978e03c45ad882300a503c60f481310966014c0788a51155e03cc54182e5020a2a6c24c812b1f7253bc0598399210a1572082c0f102622abc0798aa3066e03c40798a8302622a8c55781e914a212cc8c1811504160b9402988230f8208444768aa707321e6c1fa93490612259c59881bb133226bc808875915521c0441a898d1a2503ce09880f115462abc029882305222a9c0798a9b1af21c647dc8aa9289e2a7a079c0f10262014c1488aa710462a8c55781e901e639145fe90d910660fac5548f1311da1c645b6849b130503ce078813100a60a445538aa30f36208c55781e914a212cc07988ed155256445b693491a26392468c82a70292126c4b384ab078903c6029882306e603c424c8af118f103c61b9813300a6208c19f81e9026212cc2dc810502be2bfc5618a992b764fec588879b0736082c3e08ad106162ad4021870d19de03c40dd9011162e2f3414d883712ce00e44b98949135a05bc0e0912a82bf07a40988053066e12cc6148a8d073604543e0830910fe06ec808410586e604cc0298823067e07a409884b30e5623b41cc8e0b020a057c5618a992b764fec588879b19de3f6c10587c1119a06ec80883db186e2c5c01880ed053620dc135837712ce06648e0415f83d204c419f813306e6014c41188ed073204140af8e0b02d21a0c35f893f0aba50e438c87f504a22fa43048c1482d3382c1cc86530aca04b495f93870c0217e4453860905f2375c84c924b1429057e259815f02d23e845488a85151223ec3cd8e170962337c865904f113e16c441f876b1b724774a344373950207a40298373020a208c34488f911ea0f7c1f588330e3223b4b7787f5232a2db41e7837f07990f7e1ef810506e6436453d43df867e29e21e6cf031d2a1f0435243c5870623321d6cadf1b022af21c1c2e72e3d0e069808ad886e704cc0298823067e07a425988ed07322db424d88cd0baa0b8c0328bef114e1c6c38e8bcb0d061edc540433f8262014c7bc81bb02660a441088cef15322a3419bc6891ddd0a46029882313c65112108c7a910462ad47bc89e30e2e04ac47696f105220f6c0968be926962124329959d201a1e2a078c0f12f9d014e0298bc681bb246c6c8885104221ed46258de923ca)) (q (ReplayFast.packedGroup 6 0x1a443438a4d0022029442481671502443c078893d0b7e1eac717965e8b7f4bc488791b70b7e58f4579870d0e5228ec55981c9240647f45a54729a5f610da386c88714611a463438a4d014a059c53b80b500225b7434585c7a21e2a04078ca712c0254dcbe48a6a814b03c40b380b50b8e183c3438f0b014a45cc54796dd0d211b2635485fa8d231aa414345c78d0e3c2c0788167016a02945818b0915b61694b0088dd076a0edcb6e953716a6255c3cf89d6814b1a1c0788167014a15d478588dd07320ebc53583550b1515d678591b71fd24b4c6a740a59e16059c2ba8fe5098a0294a4245759e1623741d79025155256e451a40f194ce059c3488a5701e2005c5328a6114ba54dc2ba92fb14a6409452897e72111059e0b385c714dd1a9e3d08ab08b8f38a42d38ae7000e293415b80112cd6284c2d39189151e138e7b28a92856f005c6a18dcb152d059e5e38a6f14ee059c15b8a4d0d0e138c50945ab8a5e2e1a271c71f117201cc008910f25e248ac45682e31a7e248445285ab1f762d1c4ab86770b910ade53b8a4d02ce00443438f0b11ba0ed41db89d7279e19dc35489571672171c2718a190f420ada348c01714ca3c2c2ba93cf14a619fe3548b388be7171c4ab4575802e29745328f0b204e33920b3c167178d11961e185f282cf29bc53b8a81149a19fc0088687142601cc0b392f114d655c42ba4167927a21248e8868b02ce1194b2f468b927a212438f87b30b42389c9438a6305ae00c40c38fc516f6057a33fca4d14de1a1c785801111ba0ed41db89d70cee255c53b8a130b8f01cc9158fbb0b8e240433f4687802e29fa2bac3af0ae90f668078a8282cf005c65891b725e2059c2df8fa5221e2bcc1ec81c912ae4bec613900512c519fe452961d05ce0ba48a7466d9ac601040c084468ccf3ff48a746638eae4ecc3af45bfa1b607242df46458d26190641d88f488cb1ff4232463b91360434b7d461f995a3f4c20740179976005a2f9cd6308910b3608182cc8bcf185c28745d3892622ea2dec6bf258d16d624990a88b1f10bc86f458d964618d22c3c93f0a6115ee9cd8e9a8abf5cac63f453197ca140e32981090081138e5818abd02d6455a26eca8f150e3394542446594ee29345098a6d00e6455a212c5650ca64afcb0d4371899a2d021afcef32be906ae3c188a90b7905de4548b69098233b20b3d78f06bd03c652a85a514ad03062d38e90813b004c3e880c102ee02745a2404dabba174200bc04d084a005a06ec79b1561028607a864c809b2f1c00b80070099014e5a589210619013600b8e2900a606ac52680a1009a03741b885a71b922294232966a81bb29bc2598a7714d629d453d8a7929021e5492d82b6809b005c714804d06e2169c45a81ab01422934029891b103221446c8846501ba4a24a00966b039e311449d8021114a351c2f385f321224ba432d8874809b014c0508a6f00a6005c4788ca90ec238a45358a75009a29c2050c017000e02840d580171c52014c6e480f12cd62ed453740f1802e11940508dc90356005c4788053195250fcab340a1802e530c00b8e2909ba169c05080f1035659ac0b386a7116a24744288d9128021a0c62288a51fd635fc6a344dd802e03c40d5966b11e2014c26e94c3195113760298acb002e02847b28ace81e32474078816688cb246c4dc44518d0e1a2a10cc2f106c22a2a0ebd0872c861eb46c1404da9d6196c2e185c50d0a484c8f5938d1ec6425426e804c8357531400b40c58cb6026e34485a72bd24e5c0d585c30c8a453482f8453203d005e5408a6b002e075c3e980c500a629bcb3f85a714ea1a2432d9397218a026a0ebc053002e204c10c845103ae031453490990f822b44b8e87190eae123471282f911764e64329430390920c0a0ebc719102638142e981d71db9086610c8bc688a3005c40985df3002005a1d5c4050ca50dbe3818795237e58f41e5896707563ffa1a3c39926c5086654080170fa6031410c834706de375c5358a752c2239ec6178a7910822cc4534899f0af629321b7c36f14d50f2e3818795269258f48d288a486df005c1a38053018a08642598a751cf629bc1b78a7907e229349a48967166229dc30487950e0658f480a8fff114a0eae0e5933707050dbe40988f711f220cc3418935137a2f2a1a3c0c50432005c40987d30ec2212438f87f5047e0d1c6eb8a6b2cd658441b78e7b287a0a7c53494bf14990dbe5468bf514b50d1e00b881310921c7c3f98527126a101491189bd16d22db41c88c311795086600b82191dde005c409868305a6438210cc81318b5075e29390e0835719b483b4017802e2f1a04dc65b0d122a84b3f89810b4e075a00bca81002e03140298a6f0136307c53a409b8b4e026c41180c51ace11c42e1865b14e9005e00b8a7a83532a8c54f944f154d005e5408a6b018a06ac53a83470966583c34a869301360dc44118a4d14f2182441a95f72c22259c0d4895514621e7468c90b11ffe0eac7cd81c5058e0ba410c89ef16b2005a1a3c1ab0136208c53c883518b658420d5c3710136208c0628f790f521c5c6b381bb08e2187c1a3836f051e22e428581ab1b8a159434186bf127e16147778ba72d9a1194a05436f94d612cc73d948111ea45345388a4d1076406c67895e51b710d1e41187a908ce0bd4062948118b63bba17ac2f5051d) (q (ReplayFast.packedGroup 6 0x1ac430186710d061a7434f85fb166232b4a03467185be1ed447a88f910660fac9e18923158e449c0ff805a89c724f43b0866715be2a2438f8849232a138a333c5ad0d32494461392fb229a335a326c7b50ffa3c2c42493c28c572e4402045618f6a185c2d085050c6615840e046158b5a1a643eb93968baf341c5ed86050099011e0238a76858f008c0e282c71f360c4421182e902ea503403c449f8b5a11645f891ec808f011c5404309a33a443c73f894d130a256c00081c923fa004c1c18905225e0c246aa88d92331011e5268025008e1a1c24f87a3236e175c1e58613967628d2304d67f21fa45fcaf545d79c9a28fa24fc7610b72236c32f8001167623745a1839903f228fc5198a35148a21243b0893d079628dc1778a3b1172180c3588be1042658ac2fd86f5099a590c2cf849f0bad084e49e97f721a507e646d866b0cd2443c4ad89c712be26b44cd8b3b03f1011e52680250b72084c34380470be71e8c51840479012202c3b080011cfe2d4c4ab897f0be60ebc846967f07e22cc434e88f50ad628c40e48d310612011c451864c8be7202c4048e7f12b6271c4af89ad133607e451a4213949a1d8401285b9082a084c3438a310bcf202c73f880906db257c4d6895b138e266c0fc4213802e18ac3d191b70e5a3c2c40482a5079628ec1b68a3e83f3072480282cb042607e400289050e123c24241873e8bcb1ecc2d085e68b8f0494093831083a7185c2d087b50036074c28784952d8d16c6357822e8aeb0fac732456197b602ac5d3451780962e047ee44e3a566226c018859909c3061c232436f80260dba22cc2ef22fe49421dec1270e7a3dec1de43cb8f66185c8129675003a2e9c3cb91051c4d0dbe5a9895b131225ccb47804485df16b48f6925125f612b41558cd6813716843d98892804b00945e3405385de184a012ca6f002229dc012836f149a014c71480070b4e026c2ba845902d21794ba341698f6a22d4428892905be608444d8577121d026e00b8ac11b1e350c3d0816880a7005c012836f149a116404d85171a1211fc0298b1d161e2bf4381931f02d2228cb4f83cb0ce257a222cc45900a60c6c3d0866f19ba2a6a22cc0171582363c57e8aad0f421824b1e969f1ff63cec0b488a10e0e287c5a5409b804a0dbc52686870002014c18d87a10cde50245618a8513ae236c04d856080a7443c27188a100a50dbe0088a6f14ee005c01284e106de38a40038bab14fd0dbe01284e1149a16c41b7910f08b2014c271879515ee471c553436f802e2c745878afd155a57dc73d860906dd16c601284e1149a1a1ca8e8f0b054a171a270c025149a136c27085178b6238a400386150a2d1796714800708b2145e00b85a7161e2bf458a87950cb6443478b85170cce170a2d8c017082a1a1c88792f108b2014c271879515ee5a6c58892cd279657a47fc9167219e01cc79f86e489c758f42714459802e4bc488788a111460b9c1748459229e1e54b4d85c289c3009452684e10d0e000488780530b620a942f0d5c113ad014e44f870900a516c600b942d114a5af454485a70b5f236c4eb85618ffa157642487ba80a71c1c579805289c3009452688a305ce0ba4343910f25e2453cae085c285df0b7c1aa82ee804b00945e344b39a32344c90082a722711166b1e88a5221e4bc42b043ab822639fc74686a907550cf6014895713c225042c884750956138200ac7952f0e46fc88784b100de16bc2d88c4f11460cecaf689632f163f0406d8951067a005219dc6a311f2051470b4025804a29ba150d10d2f0e443c8cd80010d3239fc8f689572bda3cb44a084590bc902962d785b10149036e1db8e7711bd029601489571392250424180da80df1e54bc391bf221e229488692fb05d244e4af685e1040e36e40e4833b00dd009653b80a5004a0a8400386871a123c2c6e4874719b22aea150c0a5004a38a452686870cca0a84a1987950dbe3d5a150c025000e1a1c78580a5149a38a43328cdd0542145cbfa42a1800e29347148b0b154e1b7c2ae8a4284b3040c7468404804b009453b41678d52182c2d097b50dee194c49e97b8804b1b540528a4d02ce342412c80250e06342427180112c79009655d847f004a227c38487071ff65efc8878b4a84b3005c68486d51582363c5878703004b349c0e481c3039605a4451969f1f7600944a889dd1a02476c09391430029059e0528259149a17cc3438a8105420294b1e910f25e2059c53c919b2f0e257c4cd81f71c12129c7f28a30854312cc150894f1fca264c81e96788be72934052801104b217cc34346918c161684bda86ff2686434a2f9d10f25e258f4271889f11421c0c57991690be62892271d10f25e23db44ab8fbb0ac2229215bc93d277a0b7c7ee87fd1d1a20cca1c8179147902965e380a51c5229340038ae710a2249c15b83cd150e0b946e6943b15890ade0528a4d15ce001c71485a7056e2934714866519ba138c3218aa489c7293471485a715ce001cb35800109c516fe49386250b423254143c07b0de902960528a6e82cf1e8c0e4963d221e4bc48ce95e512ae453c62140a5949a00440b385bf13a2029421c91b70d22000430780b52dba1aa41438a688d23005c5838ac11b1e58f43484439917221243da864f124610e2348c017149258e49018f491782401c8fe911b0a9a09fc5a545bf94ee) (ReplayFast.packedGroup 6 0x14e01280190d0e014c3d08119000e2b9c7858b2d11ba1b7c28040538daa014c52641198d0e006408c81779c52001c7858bab1c9a39f43704119803204648db86430fb5046636a86870032293401280538b7200045a1800715ce2a4a023c8511252597a00cca8114ee005c08c8019008e293401285b90f6a1a1c029814302ee0db498d871f10920ed43fe837f0b0e22e4435437f86fe29b21dac74911250db652682c99bae063e00083d882ef16e426d85170002074c164871f109205dc0c787fd1d1a237431a81030732554a0c7c18f10921c7c363852b118e26f4329967109e257d2164d10f1e16275c46e8b3b076e2a7c5518aa906da4f2c3828ee30e8211f44ab41d3ad823bba029c7b5004a29341648b7d174e074c1da871f00a60e6c74686350a5a02b486b80412dd2540a1dac6d5004a16e438641d3804a2df45d387b503a6185c2d0829f0d5601040ff82d5021a32e40f5823b09de52ea164c025149a14041648dd72cd65d7c2b290ad29dd0e6e30187088593074c30b85a11bae5d7c14fc3c50ded091e00b8aad152e5934172839b1ae63e84a5f908b053e15c44d391cb0591046600b8019008e293408c8b072b46237400b8b07048e050c1ac4247802e2c1c78587fd00a600045474119802e00640128047149a1d842dc811902861a1c1ac83bb0bae46dc12388db11ba19cc33a83af076a28d44ab81c92f5a40148b18a0122ba22445a4905487770eec1bfcb3b11b62a7c551867309090d663fe8f0b0e3e21243fa87f3059a1ecc9d895a706b10b363fa8a63112a0ab41704281818e513208cc6d5149a00942dc86870232091c3d18612848f236c59d910f11ba28d48ce82648233009436a85b90ffa3c2c405880900a61404b3588df01b6415a03ec71f10921fd43d985a10136225c14093a680a721242738935244626f40af8bca803329dc03e8047149a1a1c1bf80250f6a0b7c00c85170e5a014c01285171d024f2c887800105f629b44ab82cd0f4225ac4e98a7b2caa1c14968864508ea46443ef81c3046a20f41234053804a16e418d8b430dc20b3457c401986fe00942dc8001221e046428c93cb003229c42428a6c8033000408c88dd076e082c26d80530032520450988f9229a419228cc37f14e9145e3da8d071b26131c5ed902d122224fa1bfc687004a1ed449e864d0a2e22e435486b10c061c2499f86c9014e1bd4843859f06fd145e28b86610a2e1ed436a84150ec216e446d8001221e23745a183bd04ca227c2a487430376016c0ff8a710a32453417d8a7b0d0614c228cd2fb184e31fca1e407d80fa29da271d2fb2c11028e3fe855d1e1501f603e9099008e29340518687004a175c8db80250bae046446d88dd076e0ed42dc84e312be256c01490571346271c4ed85430a321d0c39e847111424d9a28cc1c903864e2c28c82cd8aba161c40a8e8d07fa097416645199a9e291439a84750c8a08d428c8247107a2e822a1d23b1c4104663fe8f0b0aba29a2051c07d213210540238a4d0ec200942dc80a3221e046446d88dd024e0eec3d084e304ca255c4af8485140226b451d81c92f5a0854802889100264152271d3cb233a28fa242c7a111ba236c093910f04ca255c4ad868f209e0e0c242873d20b60c32242cd17189a0aac0e18d0d25f649ea1ddc8dd11b6049c88783bb0f4628ec51f836d2796255c4e5847d0e82227c383929c88fb070c39782ff0a890eee46e88db024e443c1dd8a3b039246748288e208777237446d910f06da3d2439d8a3f113e4f2c6268d1725f60aac93d436d824e1524132895b0d1e271c84a85428233443c20a8761004a16e43fe8f0b101221243dd8a8d2d8228cc6d087a306d9028e00b807d2132011c52687612c722b8ca9e88f5229a23e40518119113e1c1497d8c2719ad028e00b8833152e10543fe87bb162a200441d83bb1146121203ec047149a00942dc83cb236e1a1c00080a311b6443c000893d0daa138c46e83bd07320994380853908fa46746a78a3310924654018818716f601f47df81910cd9028e01287fd1e161c7c42487f30f7642b451985d52cd6028a271d10f00022d0c51b8abd150a07248ce88491d121eec82b95128143004c99d4047808e29da026c6050099011e0238a80809b013440e4047802e1a1c0238a4d09c61ed4050814315ae2eac3fe8849112616243a34749a7621fca3a3d35d14e9028636a80250b7202842b086030e121c367858b3b15362aa43d08b428e131ed499f88b910920e843278923293a434c05585fa8143000401287090f4229b48878e7f0e1a2cec46d8a9f0cd202842d6925123da2fc4723470d8ffe0282384c6d500021d8401285b9168602842b5ca6d05de29c2050c7b5221e39fc3b085a10c2e14140508b3b0cce2a7a050c7611e1620244af894d140a2614ab288f5229a3bbc53896ef26e6210c2d680430ad60282271c687149a011c27180250f6a0b7c384870d0bae0c6c3968e4c809b01345ed470d85be1ed4608882b11e619c453a470985be1ed42718761004a16e4384870d0c461cb63fe8f0b06a221249598f6f09851c361528d070c0a3c2c4318e4d15f11c26608882b11e619c45a1866715b119c6726865f0ffa10f2271c4e30f42009428b8a6c89c71b548878e7f000200942dc8b43004a1ed416f893d0c9a236c46e86690732145c5a984e31172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f600b973e88c3005ca9e445f802e576222dc0172b25115600b913e87d3005c58a4143802e050a1dbc01715590eae00b8a648707005c569433d802e2c3a17fc01715f90ade00b8b1c8543005c5604299802e2b8a125c01707d107e600b883083ef005c52441c3802e2a5a012c02504b2358c35d81c28397202c33e41c9802e2c1c7268af48047337459d854d0002403c8198e152bee2cc44b189af136226ec4c3880d00464c5c13e867b02ea2d2481d41a391ea236c31c87de828324f423040a584b2009448b865680bf24f4052402585660964a25839103462da200cc6890ce1005653b80170032005402f8e29004a2c3c57b865f019b001c4eb4025804a16e400a805f1c5229343ca80070d0e3c2c7268b4315f1017e00c8a7900be005454080170f2a1c0c0668a6514b6294483f8e7b2f5217f2066c687019a3a041db8aa311be0a440e485c6819b1e54381907f0bfa033455183f3201d03363ca870320fe17f473d8a6a80bf1a1c0fc8a4d00be2a02058c8a517aa02c41c1405f8f2a0004381907f002a00942dc919b237e5e1c53a8e810bfa256c4af8029129a255c34a813b12e626644e789a313b623e4724824b028a050414c85d9019a072c53482a10b6e017c0fb8f0b1c12509c22d8ff5096d0a862d9865f0a36192202fc5d911f20fac2dc85b704b20acc0fb944b1c120e4422d88ab00be25a20e5c8a3225e072cbec40cd802a1e5400c870320fe00048cd91bf2f0e29d474085fd0d2a04ec4ad8999082a22941c180cd0542082c0f48e0909565302150c2e311f20facb3582a104b24bbc159c8150bbd0a8678591630d9d033632f80cc85331b8c8678e1714e1072e0e48b8f20c62d2422a8940838714b42a7405f91ea5bbc41980430a5e1fec2a7825d127d00560128019002a29e4003892700be1a1c78584f9000e293471487030f2a2efc0e188a50b5a2a7c5cf8ade83870bfc46e405f802a009400c8a4d0d0e20e402f86df000e3c2c53c87030f2a38a436a8001177e509c0e188a50b5a2b7c5598a890566046450e41c38386072c0038f0b1c520ba417f88e12c2a19ac4ab8941053229b202fc0071e1656a453c40158d0e0054012805f03f22a043ca820b0daa16e4150829114a200045a18a8315522df412c86530cae1a0c355852f11f201045b4877885231e5498f919b0e0641fc15b813b07e64c0c4a38290856f1e5438191bf263e17f401c83b3135a4f3446f42a18f2a1c0c98f919b20fe0f64535405f950207e402f801505be24f434386d50032009415b82a1014a293400083ab0e06117c54442a18f2a1c0c83f91bf05be24f42028a4d1cfe0a84af681370d3e50e447c83eb14e229a419e8461ab0623542cf825d2896318a202c3bb07db0ea4af043bb9cde1e5438191bf233657b47b5920a87572df412c94390ca6195c37886ab0a4e56b219ec6031d1a061c1e1821327b50ace3ca8bbf03860acc78b8d1107560ba417f833d0cd6238208cc93d02310eae5e68e7907d904663d58bf32895017e3438f0b004a0464301805f03f3006453c41198d0e3c2c00c8dc90daa00942dc81190f2a236c5df8f7b11ba09ec13281f914ce2d0c58b41f98f2a46fc27682a116862b7a08cc01505be1a1c00c80250b72297c5888b0b15ba07e434c914d023107e678586d51686443c4eb88dd0f2634241328e270a7e20cc5d041199b9216b47858001221a229488789d71cfe0ba43348100814b180c354846d250a109203cc6171fba59d4a1c4015802a2a02037c061061100563438a4d0232006488794330002009403c8a79002a01bc5198a3507560ebc84585fc80df180c0e48d4d14d500568cd8703237e4c7c88786d50b720eec0e481f90c363a242fe8015153e059450e40158e060054052806e8777443c51d8a351c2a3374af68963236a23aa0fcc1c92206418a03cd10f28661b542dc893d00f207e4381919b07760da403083090ffa3a3446d8bbf11ba044c82b81c305fe41244ad43bb8c06060435a86f8861324f4a1c8893112a166488241f980f2180c49e8415286616e4521869103f218a203cd43300021b5403c8703237e0c245198a3b05420eec00a8a36861350cc03c919b0e0646fc49e841500021f4c2dc81c91a921ff42308a8908fa018455991fd080a07248878e7f12ae2d4c4e989a90a360c2410a447d8392418c23897c688c3072483184711a921ff449e80010daa0a84be3806108c210165be84052872194c44a86ab22091186381845f802a2a12150c7030b5a229417482a080f3105488780010b72290c5488add0392467480281f916fa0eeca1c8abb23fa3a242428b5312b61ff44d48973070626f449a82cb225e010c784807883f3179c0fc43d9869a255c1e2c3b32bc10eee49e8b7d250a012c355934300810dfe2af91ec86db07340184369927a1a4219ac8a305da4bec89c896d166239cc4ed89450a3a118208cc68700321b5401285b9066a0462080c95719a625ac08043359e163724a1991631686291208ccf0b0032299c52f8a61145e4f14a8288f5173607d40f9942708be23745d088f706d22762029c8b510a22b9c3da86431816243c898943b00f61ae46f683352dd1006600c8007002e00647148053160e046457a81778cbe275a08cc019000e005c0298b07003229347858017160e2b9c8b98a8e80a71a1c02981770031) (ReplayFast.packedGroup 6 0x1e9450740738cde237c966827f1ff257a484c8a332ad6293c3ce87a51d02497c2a593150b86172444f8073060e48cc800400b80162f1a123cfc92db9002e0058a8082771f4c92f85470a961b742e186830b4e070a005ca75002a03ac00582470e560a9c34380c5802a1cac33792cd2bd2237c7fc827f018a297c52892f32bee42244b1925f12de152c98a85c30b9205c4bea40c58cde237c1cc827f1ff257a41b391c725e255e455380b7153e0314b9195910e1620d486c813a818b1f4c062925f04b2151c2a593530dba1724341806500e6153c50b852f16d25582153ca5507062b3454e835d2a3a3a049a483af116657dc73d867312c6497c4b790cd04fa05c49ad4247854e082c1a383b52d86091a1dac38300022a1a1b9c66519d25b72164c6830385002e00580eb14de0b2453a435584b21dcc3fa87f30a5624d412e852d078618aa164c0150f821a1c1b382df082a0064966866f0ffa237c21e83990d06070c52682a38cde237c7fc95e92af229e453d870b106a480409dcbcd027631fc2d489d3054633d20e1c2590a9e14bc2968b692805002e20a80eb054e002c0e182c914aa0eac172c0b714ad0b261728001067a0a64230838320d223d43b2942c83872a1c0e180b715110a9e52d82ff00022a32005c41501d6002c1538a550756297c5278a610cde4b344738847100a1a4c8618f6b24010a9e20a82c9150e117c0e18a91152657a438588590d2604ec46f920106e6272c4b195790f360a9c2ed88a4801703ac526800b05930004343400b802a204438c87d30f822a1c22f87150eb22b44062847103c217249f98073121214b42938a1506aa002a075c0eb178d0896408871911ea089447c41bd8f82204438a8ab509360ed20d4c07709e904ee74086270b8d03ae540813b01d642642dc80150e5629a40de81a915ee296c17f8ad9154628fcafb8e1500461e7438588351a3242c44db41a9828a06a42728e7b09be177c9a495f70f3a25744bd82c9084e2af456f84b10d1e2682164c4990f7e0b2226fca5f11662c2a164d3492bee258c4fb82c9084f513c4598a5685931cac5309723167619cc3fe880d04d6198a0a2c143028906f653a80eb213204ec5348015028605147dc86872c1e29ec5368a790c4e1c2c41a92010f361d9c52695731d0242d4153910a828b2794419884f11ea1a0c344853082772a04213841501d6426400a857d02760bfc16484e4827703ac84c84270a3a29d400a84150afa0b24b11813b14ae4f1468b413b8a7a3a04a9d8abb15ba2c2c521914d1f6642d442c87a712ae2d4c271813b028a34344d486e30bc606f426f82148a7b177c3ce87a5157a2b7c258833b0d1e454429e45df948a513c51d42c98592029228ec01509321efc38a80eb2132105428e457dad822a4454488f511f2453462e979d0e3220446bc8a85067631fa213c427150106c632f81b11c99109e0759099082a29a4213851d94f2110e53d87a51461109e0128a75002a0b2634488110e322ff447a8225adde0fac4199195118e079c4648f0316d20f0c1c840eb802a03ac0a182c9044a299c52d8a571a2e20cc4f293c4844b0b2407580150f82109c15b8aff155e00041d78cdd16762a6432f87fd08862b4455a8225086a195c2be86cb09e2057428e95f4884f1a1c16480eb02860054000842700ee29d427a81a9116629ea27ac7c1102231cc55a8b68884f55d421384e990662792272c33d08c239241f441a983522aa2213d79d2ae90b261648a4c868f294452d83ab149e140449c8c9c85931a1c540801501d6050c164834714ea3ee424d8493076a109c3fe8c571c9a163a213cfb90936124c1da87c1294e0b6c0188c1f0b1d0ed65b487c10e3220441da82f915a250e40079671115d0d1e3e0871514ea583c3418689068e0e562138c56868f2b4455a875f16d206ec1a340eb81d629321a9c8470c4e2d4a075c0eb0d0d0c36408812281d70b7c00a87c117b20c341a9807701d6126c2498b6918e62a041ca85df0b1e315a075c353002a0b7c3e08715150213941aa87c10e2a01dc5ec962307d65bb40758ab50db217521a9c30d002a2f641a984f51502124c24d8bd905be1f041ca8c5709d2163e0818c36872b2da4a2582df0f822b44a5384e9086a0e549b183913082163c13144f595020c3400a87c11f7a2f641a982df09c913a600c8a74868f10d42ea844300ca24fc1a3831089cb17545eb8a7914ea29ec00c883515d10d4e16f87c10e32204438a84e915a22ad424d90ef16d2512c17c800f09ea0e4400f842f04750c36540801517b23ee403b87c109321c541a982df0bbe0c34455871b10ee10d43a584e511f223d41f588330722225c2ce944a8bbf006480b8c10861b12643e0875b115a06ec171830d00ca3d022e3d0b512ad0dce9008e4906e6344a274c719102213a22d9d195157d16260c48bf3289600c4328950918c1012e30b85a1009659d48129285030e007431b85811d1a3b5c49e8617250a16840259675204a3bc40c39439003a1964ae943cf90921c7c91187f3076a4ec41e74015802a2f1a00bc01711fd025e00b8096840b005c102435d802e0d722b8c0171aa5157e00b8dce8a8b005caa14543802e4b0a29fc0171a81147600b8c48862b005c18a4519802e3bfa27cc01722e913b600b90ea896f005c6e34485802e46121f2c01707c9)) (q (ReplayFast.packedGroup 6 0x1f0a116cba701160a043d487170b421894360822d1c4a38ec0398031121618d416ac6ab0a6508b631285a10f523f9400d84c50a1e01040ff885505aa1d54116428196fa24f43d48ba705ce061c14042e7927a1ea45d382110503315c44988950b3e5ae2108c93d07862dec5ab41758322111204bc7a90e2e22e4645809713822df43d48717064229ca04bc7a90e2e322c45c92810601022e4f1861b00aa17447e195b70116431a036c8b90c1e4cac77586c8806f00dc5e3406b94061f7a01bca81149a036c1b3806d0016005404b828100d600dc19e8b0b154e2b3456e83af2c02237440395372f7a403a01bc037076e0e0c14c83e920661c2ca1682e705d257dc70a84b3227200e43ce876f133607a201bc6d50e560c2c10883af25e22cec66e95f7211615341868835216a392489d89fb0fd22aac4af894d0f3a26644b589ad131600dc0ba9328861b2b7c92f830d2a6e433405a8ff284232a7c55496010e1620d4819942d05ce0ba497890b50422255c252876e86171b5454e8ac5159e0ebc59d8cdd216a40ccafb8e150a9a00e482b89ad024a0484185932905ce0ba43ce84b280d729e40358686861b289c92f827d1d0501ae005806d01b6025c1408a6f0bb20d9c36a92f12c1e29ac1d78b3b2bee422c8d88c6714f623cc2b4856d0e1642d43f4806b0fcd0c065be80408503002c00a80db10220f5c38c916f00821abc12c865281af168406b409794f2005400580db0502025c172c367082a110a0dec1bd11f90a9e51c87a5159d0a0638c881107ae358c1aa8b7d2871063649e87bf0b4200640c086af0df503d647a88f707ea0fdc63340db949a2f643434075927a1aa4bda406d978e01b4005801529ca16e436a80f516220adc5338aaf15860ebc3cd88df00022cec54c854d00ea06345728b17053620dc403905701b64c0c4518bf118f903d6005801501ea01d40c680772c1e5bb434195b70ca616d45e542478f3a06f63cd8a36831f2b746898ade831b01d45be8719102250e403b89352c3d01d6a728603228a1aa409780750aca031418292bf03de0a042fc412f8c061aa421240fb80aa14ecadb40f580da375c526818f0d0d031662b812f27b501d630186a92b6e1092036cbc70d0e002c02f801500da03d452694e500022a64062807481eb24f402f8b7d01ea010416b84e11ac6315c03b96ed2b6e06442258445035a512c37986eb0936156c2918bca81eb16643558fc50aca315c28f857e818b24f4a7286d5014a20441eb80c50c3611b479085d10d5e4f0436c40c580022a445428a89146628543cd903309620cec009906b10820e7447b406d8016017c00a94e500da025c0628a990002299a062c0751499025e16f87b9127a512c1c98c57030e2dec232407580022a445428a892f3a0634549406d8f821ee438c80190b620be200cc8110611002e5e38a750032002c04b81bd018a1a2407d83ab076e0e0c7c4865b2bd201d403690f5218a3fe407a898122b503ee34487610cbe03ec66e8d352dba29520dec097003206f415b8a6719022aba0dec687002a002c09589e3012e00640a187a90e2e1d841238c8b0b4606f472687fd172636ea0dec689028606f477742478cbe57a42308e4d19ba185452b41bd82561ea44f18717191606f429a8eb30619074e05b8a9e81e3212416640978d0e2a0400a800b012e01cc00c8a4d14f622cc53540978032025c07880c5818a0ada078c00b0032025c34380150f521c5c0e9824701e229545288d5114ad03c6537866f207e03c2123c8b919164a0449f850283a732741a3866f0769025e00c801500161c5c4f182f9012e0adc533862f155e0ebc46e87fd10ba00042c78a98812f1a1c00a800b13c61c5c17c812b0032025c0e981451051074e1a3800103a5025e00a89e30e2e0be43d4809682771fa44ab866911b5006653a80190d0d025e45c8c8b250224fc1178040803310540058761012e006407dc46115aa091c5334019802a002c00c82a700e6025c3d4871701f604ec56a851914ce2c5c65485c511be236c402830104fe1c44452413b882a04ec1728a548277105421e95c12bd204ea21ecacf016e2b7a09dd47f10b103ee45c8c8b1382358c539803b0d7e04ea04bc019002a002c3d4871713c604ac03982a7289610f472687fd08662ad47e188b91916358c7d180fb012d118632f868911ea4534af48ff919ae2164473443d82563d4c219882918ad0c365b4828e854f00645ec93a880e717d44f48fb08033002c0398a81002a0b7c20a87a90e2e00640758a6f0cde4b3405b87fd10aa10f43418a710277322c281407385be0054005871713c60be454080150256278c3d48717003201cc075858f020618d42e688290ca62c8c2f485bc81d72f6452640738f521c5c424830c80172f1c075807300160adc57f80c58a32299c66e8aae801729d400a872b01d6002c039813b21321a1c0628a6882770a9c5644073801603ac00a872b082a01cc5888ad5056e2bfc28c8a67149656ec3ce92f111b6237c13f83992af204ec58b8627179a53ec3f48b531f763e4c4d490ec80e701cc53a44278cca169c151cce72db901ce34380eb001642645378415002a1cac33792cd11be0e6403982a314be28bc47387a50d061a240e18a60854719bc46f839904fe1cac740813b14f219bc46f9579082a0a8c6f38a7a860f) (ReplayFast.packedGroup 6 0x1c5c04a80b1017a512c2198c57030e3efc116804111123f143418581292a2dd4454888d2aba0e3a05ec0b1002a00640058095032200640058015127a1ea434391f90ffa315c46e81870732111c64f844c8163005400c812b0072002c01b8ba7127a278c3d4871705be0be4b2f889b030e1664020863709c207fc9ed966b2996016c1c584a7037617540328cd1150239cc52b4095974e24f43d488cf00aa073201cc0150016006401b803902ca2932042d1d514dd00e63d488b90e2e180c99f80390d6a17ec0a680ab26d24f6c7e14039851e1ea445c850b293e180c99f95ff2289008ea728119067600841a34019978e00dc00586d5002a1cac00c8095010a02c405e803901b6337433282d500462b5205eca6714be294c9808a568163043415b40398e5602f45888aaf15ca2b0c1d785ad0f3612c446f88dd0cd219ac5e48cdf0d3605d44b38b310072258c5a98a050fd242ec0584175875e0a6c15490bb24bd02f60ba83af017a2b7455d8cdd11ba19ac333849f0fd102f60ba85b90daa1cac011c3af19ba23740bf86690cd6417cafb834d0c1a270c4ee89570046164413e931715660c4405e87dc82ff39fc66e8b3b2cfe57dc1a68669130e0cdc4ab4175954e2a7c9808a9a81b7109c54e40959502006401b80db012a05d41d58a5f14a2294c52a866525da237c1d881e682eb025401b816582ea1a1a04aca4d14f2002c3018015003200dc39580950d0e39fc53583af19ba2cecafb86690c1a174492f8a3100ca071418840958016025430180db0d6a00f400c8687002a1f0453583af11ba1ff482285d10a762824b2185f881b71a1c06d8a4c8283152c1d8925e81b7002c00a8095006e53942d080db028229ba06dc60b0d6a05fc37b40959502293453c8165010a006406d80370016005434382470daa39fc82f81ad084e28e404a8a9d15620d741d795f72cfe41ac334941f166212aca0d41ad835a29acafb860d14f506b63018811287206b44de914529262c6cb3841e7abee0f620d6c719287246520b2ca79010a006401b800b0d0e1b5400a872b035a079c82f842714362a74558835d02ca0ebc59d95f70f3619a44b183d913862774866827d0b220c4405e848683cf06b400a860314d60ebc3e088dd0ffa41142e885cd15a24ff4b38849b29fe0be20d6c015016a03ec0d44085810a29320a0c6650b4e3e32042c015001600dc00c8084812b2a7451c83af11be19a4afb967f058e0f62042d4e50d0e0aec5374073a0d6004c0fa82170ed9006654080db006e002c00a81410756297c0398a572602294c04a801880e70eac20a8367001600540398a53010a0b9c18581e6810b0eac00a800b00e6294c20a8367010a06b40f3ca551422169c8ea93cf25da5874a17414181b600dc00581e7054e04340a0822505aa0b44980837315610b462138ac4844b043400a8b3f1cfe008420a8367068e08941684321893e04ea112cb3f030224f4112832119d50d1e0c0893d17e6223c2c44141806e079c153810d028205d20d4d6dd14dd050601b81e7054e043406d800b002a06a400a841506ce39fc0a082d185a22b7455d8b0b093e42d409d42d1837a1e9456f86990759050638c8811287208940a087f30d0614842bf41a9927a1ee40d482df28960d1c0c3880f05a10d1e3dc8c570062078458242d185be1f043dc893d00820b442cc8ea91f890cee49e861b023206245f98021289616247df882705ba1a5c02042a781b6002c15386b50616005459f8181127a1bec190c3ff030224f42cf830da8961c4a185c6b5030224f4180c60f0df10b9e35a8181127a180c37c42a78d0e036c01b808502e90506a1c893d0082358c16b84e118ae05020d6c93d0c1e06241ab82d721f6203a0bac42714dd02160058015054e180c0d6893d221217440208d6305ae02140ba42a78c0606b449e8119221241142e88d6316d24dda0f3c68700160054a7280db006e0b9c15682d5012b002c15683ff002a2cfc0c087bf127a0d9c15391d5279e0e643fe84490f620b7404a8e431722079c246875e854f539449e8415158a0a9c34c88112db61ec2173d4e500e6006416acacd06e62b7200cc0730f7e0064a7284db127a10541b38a6f05aa4f3c3fe83b924a22b7c3d28a3a85ab24f43dc93bd05be3f74a258c57106615d447b42ad830224f42d082ac85a3315c3e082f90e325b82156c6b50c161bf2125ca910f362a12116c191089907ae46d88df07520fd489d410d867a0a6498082a0812f2a4454493011509022e54c8a2d23122b52039c60b0b4224f493186f5030e434c62b82d7169d00de00a80370016036c5be808b021a007c5d38281012e1ea438b822d00820ab40f582b100e60b4412581030c6a0f6c05688a926c50b4632985650206141a158c1ff311d08b63d487170b321aac180865313c6040c71d8030821b16845d387a90e2e043400e81ed1c4a01cc71d8031020618d416a8652821b04ac5d3822d00822154086881118ae20942c6422da8521aac1d281fd1795022e5be808b045a0c2c156cba70e2e1ea402082e70502025c180824b020618d405690d711521e2cb74888d072d092e3d4871718ae1bb415893c905a20ab4454824b071d0c2e3d486ab06010a0e146828286031c5c329856502062d8a173c0970f520b9c02081ff10aa532c62b90d70c690b9e35587a9072a))) (q (q (ReplayFast.packedGroup 6 0x153492f412187de4c0a005c00b0d0d047e3ca87032f8a0bb497d8e5507ea12cc0b7833482370e9c470400b94ee2a0453c811b00161c0c3ca907f237e29a453880112bda4304537411b94f2046c2028a68823729e4000811f2dce1b5400580770e061e548cd907f2f0e46fc53481951e163b7c0b38a71002257b44b383a91332237c092811b0242284c53684b10fa21dac10381e9033e0dda0b3c0010c2e1f2a08fca6914f21e540f0400b94ee2a04343800b14d2375c0b38a6f045a29aa005ca77150229e4005816714d229bc36a919b080a0654354811f0496007c509827d0f2a1c0c536847f1a4e28c40df91f503ea487213ec001127a0b7c10695cd042d09960c891d50a264742125c6a9127a0624180411f86d23c2a005c41514ee2a0453c81670e061e5483f800b023d08b61cf8c19260619dc7378fa11ae6422c76a841c844b169c33291d1296601a45b742178ffa3c2ca1c889883eb538c4ee41958f2a1c0c83f88db11ba509c1d4826508f2255c2dd8b8a823f06445488a87151a117c5479787259a4d2446f8db1023e57a44b141678d0e2a040b38195042e08940d681f4844b0004b0888331dde1a0ca1986031942173423896550aca0b4c856852f20ce1f2c71a857117d5085e0ca805f035a29a20faca9114662a3c541919b2f0e41ec1ec416782ce1a1a0f7c00103be075460741ab80020b7c22783490c065cd43408c6f0b3e445c30c81812212560c9b7823282cf2a040ca86030356059c0d6ca79080a29da0d5c00104162a4454c8a8f05222a0c22785cd00021e5416f83490e0611c4a13873f0ffa3c2c0dd93bd046642b40f898411fe254120b3c1950002180c2e696e70d5215940b390ac832b1a1c0ca8a69150250cc0f041a79cde002a0cac20b032a069c1cf81ad0355079e1cf8af7127230620d5c001073e10546eb85d91832534c971854d07cd065653481950002079c6848a070355079e54081e183c229da005c00b14e907867378a75001629e20e7d4d300010736bf0896312c907160c88b0915ea06c632f8a28835b237c32f866b15ee2bfc1dd8af4834f2a4454c8291151d06565538aa515062abc55187951cde002a0c8c2fd000105fe1e08e8a82eb1aa4169843a80d71a0c035416b87ee482a08cce53006903ee72688db0cca2b2205bca71016e29ba075c52f1ee9032e5be83d7008102c6a72812e80cf44ec03540118d460fdc47c40018022000200ac381156d002e86191830bf900065e380670002002c4938851002a1c5c3d48023916a032c2c2890e80031a1c058800b149a38a408c8067001638a4526802301620054a728001000e1b5453d817f13da229c5358b3b0ffa069c3e0853b156a1d5c3ac849b03c200c4b3880c30ba10006033801529ca02c40058927004629340038e2911e200041b389ed114e233c135802f00560be453d861b0042073c73f813b133a29ac1d78b3b13f656dc15e819502c2355420f842314e22fc414e83fa8003019c00a80b10016008c52680071c521404a7280fb11ba000473f8a9115262a145448a3304961fa42588bc91ce253ec34d896281631a1c0058067124e26e4075406780ce1a1a04ac65f1591019e011800b15d638a201bcc571d2e00c2011cbc70d0e02c40058643016200dc0058a4d1c52008c0338095018229bc95e8a12812b29e471480c1012a40941238bcd05d229c4079ca6f14da03cc5184095800e29ea033c023016200dc0058a4d000e38a400a87c102ea59ac0c8806702d637f404a419185be59e418793ba804702c436a80370016001c714801529ca064453d8023034f29e4385824714e216b45ea96b50d36284c5368a3100ab12c403940238162005401b800b149a008cb35861b00aa2fcc58c96e3031224a49dd844907323dda0c8c0b1002a00dc0058a4d000e38a453d817502ff05ac53c41758f721f0420089ed167e512c0d389070da105aeb358bcd0b5a000454441658f3629b208cc0c114de1994151410d8ffa188a05ecadd00322bda058c00b000e00dc05c409595221c2c5da8a8680cf2a4c567816b235900e600981b0806f20e400540198d0a019a005ca8100320d9c0058039006e1a1c537808b0cca61fc06080b10d32309c97d91ed229a31fa045c0b503510066005803900321d8401b80bd011659ac06080b10d32199c04a87d5279e1a1a05ec037001602d404a96dd0d0d02c6060829914ae287495e8ac4812b0ed452a408b856e022c533400b8072005400c87a90e2e1d8401b800b13c604ac04a80b1021a02f40898c57176200c423e8119156a0a1401d8b6913a904665d3812b13c61ea438b8c57176200c455a81ef051638ec5b48e130b325ba4352410d812a005400c812b13c600e438b8761006e0be408980bd950229343438a6d0ad642d409d8609093e2a7a058c0951bae00e401b8a811ebe1a6414c8a890002295a04ac019002a278c005893d012a060405880bd167e0ffc18640bd802a002c01b80190072025405880bd03221a1c0868833226904360c0803b007a24f44f187a901b604343fe88dd07321134223888902ba3f12086c12b0f522ad47e184d115f5036e62b836c817b00e4343800b003224f401b91351066597c3fe82fa8163278c38b861b016260a417c40b18c3604ac3d4802100aa233c55a81ef062d0256005893d002a00644f180390f52) (ReplayFast.packedGroup 6 0x1fa408d418dadba286a00cc00b000e07ac53a800b1c5229ec00c8a70807320dca7d80388187000405a800b031a030c95b418d801606a4714416da5c614fa02ad72b00a900ae00580071e1600ac36640f39e16236c32f8aa30fda2a32015c0f32866002c68486df005605b2079ca790016001c785802b031a079c6e48e2914ee03cc5348a1314de28c483d822483d720e400540f38016001c71490251072030453d88a514e229a417680f283cf002c00081b10dbe0b7c1a480071b9238a453b8bbf037608cc0f8876910664c8c0f395ef028e467c34180c11185079e0009323041106c600083490312181c2c5418d8056002c0b6c00702673c2c07d8e28805700ac53c412f9c9a2bda090c0c322065952015c00b000e3c2c53b942708e2030c2e6402783222a3c83f918c80171a1c5408a790016009c0158a68804f009c535402b87de04849718c1920be05ac1fa92d90a9a2692005ca8114f2009c6eb974d005601dc013800b02da049612380008057009c6eb974d0056009c6eb800b0e322044075c6a90bb21b54b088eef185e20cc42089350fea1fcc63385270a5a04dc020945704a204cc01840db92ba5124866402b81b6009c01596d9153100ae01380db005603ac3ce8125147228d45199619147d04960138dd70056002c900812481d7009c00580db028600ac6eb909b2c2248043fe883301d629d4537866f11be378c38c89bf0fe904960008c7114f503ae013800b01b6050c01596111066426c3fe8dd724021efc0758a7514de19bc46f8de30e320b32075c001004e00ac005872b18e2426c075812515462aa454e866f03d503ae5418a93150e57dc979913a81b72a04000802701b65b9c00594e5025e16e40758c71084103ae01386d500161cac02180eb15222a9ca968a43306a4b8c09092df2f1103ae36a80eb07ea049454f8a35142e2a6c8198011096241aa092c3ef024903ae36a8a83146628545428a891c2a57dc00984b120665e2a06dca81004e00ac6eb814300161cac90088f710662794bce8125155100ae54881e7154d009e3438a81004e29a4005872b005606c406d80c102d644d4537866521824f3c8ea85c3074e152c92f883b040d036e000800b00ee44d441980db005a023c2ea849324d22eec3a688ac81b7000449e80eb0936124c06d92690e8903ae00089b50002315c5ca875c80570004005802714d201dc1258a71031a03ac53790c12a6e093438c8297102200b4015820f1fb24fcc14cc8ad0a5e49a214bc0010e3222b4934852f173909362d29601002229ec13c8847107a10da075c001127a03ac14c8c57053a00347ec81dd0e3a49a424d8f03177a2ee416e8297049a0a8c2cc80410d5e4eaa151c93d21e2135437a429d80020a641428c5705461754814829c8547000424d84930ea6561a14ec0010eba17546ce967b0b3e148c77b42998002061c1e9808f026a175417985d2850b000462b8c1d156a22ac38e90292cfa17543a68bbc81d7000438c8edf07ae027c26b80ea831b009c534824b14e224f400584db29ca06342d08a6f21825804a9b827910660ee43de87fd18ae0b5c46d81871f8a0f840af427991ee3dac4238a7a849700040138077001654844198a79106a29ec123c719102208b649a94dc842b156c5fd85d4804f0004013800b1b5a03d2103c3a712ae497c0d2c8452bf903d6518879d14f1010e1238abb0f4e290a013c0010086009c2ec8a6900161cac6d681b10daa022c00e8a6f218219948ea93cf0b4e0e9c07a87fd034a170cb6e854b24be2d4c0f587d7139a277c55d8a430d3a12ea0d2c93d0f7e182c2d08b4f0f62143416b972881eb1cac3e992610b85010e0008a690bb2010c36a86a9004e002c6d6807514f228c453683f50496284c07a8a7b0e3220440f981a5177200ac10393f30ca614bc45d40f5906a20dc07a41a58002315c2ec81a5006227e4238849d165e40844199439095e23d409b8c66840f000417981f5ad42194a0d2c81b03e5010e53c80010086009c0058a691b5a10541fa8a6d03ea284c0d28719040e20440f9802b041e1d740dd8a312b8229d478495e91ff209e446d420f9212247c24e42078002024462b81f3177200c40f282cf127e10920fac001004e002c534834b034a1c6440881f303d200ac0449475290e49a429793f2834b0fd453a90c3034907ce38c85272d2a24fc2b241e980022ee401881e500022eb4197404394f20004013800b14d20f546d6801d0f7e0fd40f481e10226010c53a81a5a3064d24598835314f5010e000802b0f7e36b438c88110e2a1d64b8a8471091a1adc0dd81dd2a3e14b40218083117657d40558a31008250e4ae08a7514de5c3c16b82c12bd23fe42e1823f1662227c45185a9202a3f040d241e98f7e125c2ce87152e0a14220f0c00118ae2ee401881e5074661c43af88ab1c3630da013c00b004e06c40e8c0010c063284a49802f07a2079449e8c5705ba232414b926930822eec107902921a62ec488493ad289906c620a819f94ea06560c881b0804f002c0e78fb9025e29e40058a690002073c7dc85b9082a1cac6d68a1314da29d40c883f52186460c9a48b3112c625c44c889c5134e28c400990b7008a07cc0ca8027074e121c36d88de832b06440e8821482df00042b2852f0a4e419c9fa88172cd23f7cb3d412598320484971920125b2)) (q (ReplayFast.packedGroup 6 0x411580110016026c11788491c521c7c3e987f30fea24d429397c324d22ee40e0832d00ca5a841288ae1049909460408488849b0044534800b0ec223e447a914d14da28c450983f71e52335a117c00104560044005809b06921ed416f92b31772076c40b822f003e53dc9d1900d174a14bc25e422f80020b7c20a8e2904de02da0edc8491651026e0008849045a026c40a8e8d102e2ee4047940f18420f5c2ea893d27ea061c8ac800d04c232dc460409b80021c7c04d87f5126a5f0c9348bbb011e076cb3d422d8002212438f8087161908ae0b6800a83db503c00041c78e3e08b20e0c00117720d2c19798570112076a0b6c0011172212438f8edf013e1b4c318852f0f6a22345d2414f9e16190c07d40f98a82000205dc2ed1ec902e60ef84bc81371c7c017822a8023002c05c85a10136004442889270fb632540e085bf00f609b4942840b029e101a008c09b10c2000400587b3045e3a74126809b017201f407c8361002202ec6b38471051e03040e3828c81773c2c05d816d2c690046000809b0016093407c822f06c2007405c807d0b421ecc33f801115021c5c712829303da4a84777803111762b8207cc00b0172026c117807d049a1ecc4e880f904a20a4e000871730e103e600080b90c4a002c4e8809b045e01f412685a10f66094438b8e251ace3f0c360803103ba03e4143428d8b8624c207cc001030a615c37b828b05c2225c5d393af01f2039418f8134851700fc01d8636850f22ec61b42518022071cb1a40119e1623746f188db002237e2123c0010b42189428a834f003634bc287855903f108be11787fd01361b32117c001049a026c0058467045e3c2c46e8de32c6a091c09fc53f0cca04fa123c09b0016093405c867f00222a02071c0010b421ecc312834f00363f949d187970982091cc2b80e2845f093404d80b90b42002c3d987610fa60a943178eef0d0608bc33381c727dd08be1a882db10921c7c27387f3048e149c1178030849b000404d80b90b42002c3d9812b0c2e1414934824d04a20a1c22a828b003a0d842f2849523de07e2145c00105160a4c14a932e851700042e78030850f000400580b9013609342d087b30c2e141493480f5003a0d842f290530d8a125414388970efe22b2143c0010b421ecc30b850524d20a1c00085a10f66185c282812b20cd0a2600085a10f66185c28292691942059cb7385cd019e07641b0829f092a0d9494f86af051a5b5a143c28d05160d92128c0010c2e3284746807c849b002c05c809b0ac206e489a8833049700042d087b30c2e1414934812b02ce1c8c0fe892501ee173483384ef2011091e5d3947d008106e600085a10f66185c28292692dce0a7c2e88ca102ce1abc9cd81ef019e07f45d381b905b60a2437642438b421ecc30b850502ce000438f9269025607f40ea80f70372095483342398d5e2c92008c8dd024e08e497183a7153e2a7400885a5086e453441e82430d7908e65418a8715122a3c70a97e72a6e42220e3c53f0cca117456a417b8c2e168494291190dfe05ec31b409b8172002c3218001001602e41ea81650b42026c310801d03da071c3fe88db170a089600087b30e2e61c47128031030e17fc49e816503d62dec5d3804105ae1ef20e3c0010f661c5cc388e2500622ee47e3818723f23f0c0ee83231efd026e000800b01720f540b2809b0bfe105478589d711ba049c1cc81e7003a071c1d381f1026e07ac3328669159e255c56a820fa2fe44d20f8c7b3174e47e4713845505ae0b7401880410ab2164a0f5c93d03021abc20341c783222a1c5448a9314662a3cb0089f3038e46320f3c0011fba2e04967409b927a0594424868b01361ff45c288da82cb00041e58087277902ee0008a9314662a3c3d1930e8173000400580bb1c52001c05c80fb0ffa042c78540b98176001c00585d70171046e31f8e4d154502ce84d87fd228e375c0a1800b2fc6212444a862f05863bbc78a80b28177046c05d84ec823702ec6eb800b0256046c8a381651e164b8c55780b311f1059605d811b1bae08e4317413da28e050c0058165027a2aba0b2c00b1dde02cc09ec35925c5046e2eb800a8177105405d811b016f2a0405b8a748237000405d800b07aa1ecc45c84c7054a178438b84570c42142c712878d1cb233045dc877510da21c430f40bb8002002c09585d707aa29a45388a13082a136c3b08a8114ea29dca408e6f2a424f2c861914d1a3e2d4c41d8c410ade265c4d48a7b0bc60b2c08e80bb14621e8c7cc40f5adce0002015c001254239345f187fd07322ad475a4019924e16843129631050d002e343800b0056059453c400b8032002c0038e29005629e45348a7b14da29ac41b8c19073e0a6c42386690cd604f44d2407389622f24039407f80fe29d2061d4e7000100ae00c802b018653940058e29010b0c5404240c38032002c7148a75062a2f8a00cc001005636b407a801880ab0f54000401994f200040158dad0016001c71480c300321b540f3811b14f629b441b8a13146201545384073ae5601ca08dc1e700160064061802b000e38a40e88a69142629bc53d8a6d0cca169c2e185c50e1611cc0388b8b023611ea0f3c00100160064061802b1b5a001c71494e5107203045348a1314f61c2c5e68a7105d60bb45ea972b14de28c43328d2129f601c44b184770237) (q (ReplayFast.packedGroup 6 0xa4c018808f05e62ad4934947501662dfc0c38bc4816700043d48ab524d20a3c14989e30062023c61040858002278c5dc87a9052600c404782f30f0e1c5c14e85d5175e1744249834b24d222ec07f95f50bda2bb2029c7a9052621242fa8fb10e2a403492383031b6a1e2a013c22100a600448db814f004e38a40428f0b11b619ac33488dd1bc602cc97183a715362a9451a895b25a23b8c0df84751aaa02ec4a440b3800202140a78f0b002246dc46e8de30732009c71488db0cd219ac5418a85151e28cc05983b11dc606ec0df895b08ea35544a48f6505c60124027932f291a2852029c0530443053c04280110381014e0058027029e38a404280f3124e014a0a7c221004e38a4042814f001505a63218168813b46dcb2a8a31142629b453b8a7108ea27ccb9581bf01390886008800b004e011c8db8085024101b68db85d10b9a01942388ee3157229043e88a22808f00040438046804f0214008802700da070678588dd1bc607041cf8a9b154a2a743828ce483832a3c38284dc80db07040368027010a3c2c008800b0ec2236c33588dd1bc6088497183a715362abc1908a9e84432a64541821b8c120ec409d41c180da009c000800b16be021407986030ba24adc11f416d800216e43828ee3077a11c436a838480db009c0428f0b002201b410d92e301fb2a6c3d08aa480db16e401380851e16236c46e8de301fa2a3c03687050daa0ef207ec027010a3c2c46e88db25c608c4557406d95322a0c5478a8d2c223bbcbf38673107a5f82013c0fd082a0214785801100161d840e091b713ae009c46e83a9074e094403682210cca19a40b58ab1158a11644ab40e1800224f41a5826f03120b5c16e8b7b088e01040ac86af01c20dec04497a080db021420a8011038246dc013800b01fa275c03682210cbe05b40c642218022021407e81c1082a46dc01382510442275a128c0811dcd08860428f0b11ba00441188a6d14ee11fcb2a41a5927a22e44e085ef0b3e154c37d818123f101b600089d7236e0d2c04c808b034a01b4354952e834b3c2c46e83a707521514a939563090a1c1467283bd1ef619148c181a512ad083ea9387a12ac50706000800b0f6a0d2407e80851e16004446e83990bc224f42c592cf0d02007c0c0890d185903f60088221236e03f420a80851e16236c3358669004e23741d3895703822a040b5820f14f5070600085b900162d7ca6981c10c06451411fd67d06e215ea0e0c011038229da110c0010016004404380fd082a0214785876104a22a0446e846107320c6c49e80ee81fb03f400891b7010a3c2c2dc841511ba009c54080851e1608c446d413d80020234a0793c70baa42b45ce40fd80020d2411f80851e16004400588dd073204f46cf808d089e4f1c7158ea50baa49a48568c3708c62e742b2822101fa4e12128c001010a04f404685d5049b11c4b2a423f800216e420a80851e1600444eb88dd29a604f48db8027150208c60428f0b14f629dc1d381270e0a0ef47bd91830c8a255c8bf8278804f3c2c4eb88dd024e2a4c54787051ef6009a09ec0010022007c00583490f6a0b7c11e81bb010a0044a56813c84372a143d08a8e827b29ec9688a7681672a4c9688a8e810b04f40598085000e18bc6eb83dc813f2a145439207151d021604f813d010a02ca04fc001001604f442480b30022086c118860319423a3404f42318016004410d884902361ff404f421b800222e400388490e3e1ed41cd8c8b2226248c3188143304249a4b3d822304360caa0cecab115aa0bbc562413d801604f40ce80b30fa62a04117c00b0ec208063338a7083eb2b6455b82ef15fd07b60008e8d1172212438f87b52502322c491863119e601040418f18827b02cc09e801114de1994118416d83220044332866b0cd22ac456a8a87159605b451c41c795aa118456440958cca025209ec0010016067420a80b3027a1ff4746808f228a071c46d865f15fd04f60058849002204f404f41c780161d842308a748383064432f866b0cd228fc5108aff156e05b6737836e813f000445c871f16be1fd404f888d0da504f638f87b505be0e6c64583512566168a076c68327b502ce00081c11c520044059813d001605b40e381ed0ffa23742068dd70732205c3e980ed15020d841268ecf0d0607d2076c0011d1a0f5ca87871f030a022409a80ed0402003429792c9174a11bc2b2832d047e129c34182e306f2380a100ce8d01fa010442484d11176080442f88830f1507b600581c10166212438f84e70fea5f0c0f686531c520704b4841ed800224d493487f30a4e1fd40b7803107ca0954aa341c78002002c008813d10921c7c45c81c72a1e16aca6e41c78002071c005416f926a03f4afc88ba82db38a40a18359213504f60e080b300162124714816d027a5a440b740b38002070400588491c521c7c00887b50c5e07b411780b31dde1a0c1fc822b0ffa3a3446e83990ca634ac09480d527b508ae424871f09ce1fcc49a90d7124a3f440ff822b008108be3da88490e3e22e426186312502248ca4e893f045722f432941ed800221240f68e8d102e023c2ea925322b2118c8068fd083db00040b688490e3e1fcc3fa893521ae49a44928fd12cf607fc3b8900c838338a43e98011001608ac04d822f03823a340f68a810022035420a824d0d0602dc49e8cc68383) (ReplayFast.packedGroup 6 0x34593818b1bae2a0406894bd01d203ac3e08c7103c623145958bb114f61f3c197812d11f230dc34c920115b903ae5348a7914e229dcab88a6f0e0652cc08f88a481d30004b73818a81a30004005818b164e0cc4068860f01d21f040f188c522422ec40c280ed11f103a600580d103161a1c07a860f28ca29ac5348a7914de5b7497187ed0d5235cc3fe80eb10660f5c32988a702de4e1c2fd40d18d0e39a400581cf031501e651a8a3f1aa228e200ac7f30fea0b34293852d01a253b2006c6870002002c00a800d00f203a47868a81016a0f542278125adba2b345629301156103a60008079001a005449e800b06623c3454083d503120084070c0c927ee112c5dc83eb0b3e33ac47c40c98002113c16b809701c242cc1bd40978d56057a03cc001001a00546d680e9150229e453b8097277a01e43fe80c8812f101404b407985be24f42d08fdd0f9a185c03c89ff0dea0a2c43440e9800236b416f8015127a002c19881251502069c0d585a10f9a03a20d6c00117725cd4967890d057e4eb20d5c001002a36b409281a700162a0416f800d127a0cc4684801f041a23741cc92cf0d0206044868413188a0afc11984310376372439e9556834f000416f893d0ffa4ef400f820d04fa1abc10b41258002003400a800b06620f5422796790b160fac5dc859f2b3e0dea074c8dd07320492006c001002a24f40058331001a3c341ea860f0312008403ac0e901520d5c16b8075089904fe52583451459049644d92f70889017e06f83bc801b000400a800b066236b402f8a81001a04940d6809e824b24f47ee883311ea1a0cbda400d8002048c16f893d0c0632840f781ab04662434af78c45001a060487d836a8247000430781890b1601d687d8bb880bf00046d6801500160cc4354812300be01d400f827d1502000400a801f041a36b416f893d00160cc446e83990df61a040c083eb121a104c47b8c45057e08cc21881bb1b92454c8c78d271c9d048e0008b350b15032646d93cf0cd62a1c56583bb159900560008415001603241308f0d15020f5400a80c904c204fc395800b1e1a29d454080b5082a29a48c190c314f20fd49a4900112b2548441980770662069c0928122834f0004046800103d62ebc1e98284827f00040058a811e1a0f540218a7914d2069c53b4015832a005457b4123a186460c091868f0d265aac09f4123848223d433791528193105400582611e1a02d45408a75058a0004130800b1e1a0f540e78a692186032439580b5082a460c11c86830d26048c8c588db027e201453d413f91b6081c46f41238002002c786833110221c640f981e917725e0c04481dd2e2a3a9411f40c9800209840058f0d07aa010c53480c915ee2bd40d38afe81930004130800b1e1a0f5402180610662073c05a8a69082a2a0411c86830d26004409f88330192229c2b2940f0a4e00c474682dd024504fe53b813f11ed0326000823104aa003426985650bee180429380a901922ee4afc832f0ffa06ec96687e084c300045348dad150229d4861918314f229dc9a4882084ab159411fc52f257e2f0a11cc4f9048108c635d8be4827f1a4c425410b8f7e38e2059c597109a225a008cf0b2186275c46e8519208619cc1d391830021009e000834905b1008e00087af06b500464ab8f6b2bf9002e343800b004e004402988510f521c5c0598927004502ce0088e290166046a029c0010ffa119c0858927055d004602980b3002208c409f88da84630004005802700a61ea400880b30ffa119c6b38471170a0a3417a80c0802302cc36680270022014c00580b30ffa359c484846a845f050c9ca8cb280a7000402980b3004e002c3d4829313c600c4047822f0002046c46e83990baa469c031422f8002002c01389e30f520a4c018808f0226014c00880b30ffa119c55a9269051e375c1188063150208bc5348399226a201c1ba813a8463050c65940538002002c01380110f520a4c02989e30062023c2ea8493050e07741798e2f1f85080e2d2872883d700042ea85d10ea6124c5d141a595621e9c51c416b94961e9c56140bb8002080c62b8187127a0f4c3d493dd034a053c01080e103d62dec02082d708920fac203868311f208c2059c0010016009c00887a901664f7405d816a846300043d493dd01762a02101c7a90e2e1d5c4848202817700040a787a90e2e22d449480ba82d7064400080b30016009c0a7801100a61054118823901f6236c46e8e4d127a19ac332866907322b3c5588ad5150e28e40b583a706de04ec50d917f06960624aa488f6847300040058011004e08c43d480b327ba105438b87610ffa1d5c238823916fe04dc5c2823f0182170c56a8615158908fe000814f0f52088638b82208473025484f81c684630004013801100161ea405993dd029e0084029823111b623741cc84f9127a069407080d503d62dfc62b81870df21bfc34188892aba11220d2c14f0f521c5c35489c1034a080c2a788bb18ad08c6059800b0022009c3d484150e2e1ff43ab8909040602dc00087a90e2e4f740a7822187122bb2101c7a90e2e1d5c149893d16fe1abc0c082391e9e00c20a7c0010f521c5c233835b03c6355c8948c56817706dc101803b10d61acc68a40b38002002c008802713c62ee43d482930062023c38b80b30baa3aec24994dc816700044f18bb90f52))))) (q (q (q (ReplayFast.packedGroup 6 0x60740718e8d048d005e0088a811bae00340a18bb70002005c0058b270f6a062c19888b900560b646bb92a124d2118c054975f0c0100ae6c3800111721ed4318892324d2615c015845b2b5d00ae3da802b1136224c16d81ed03f100ae3c085a2802f002c593818b1e722eda008c001001a002c1988011002e3c341ea802b089e062402687a905264a8402d8853174e02042cf88251ace0dec248815b30ae26ca040c00103125afc01888cb011226ca02dc7a9127a016c2cf88251125016e00087a925420a4cb5f94751bd622a4316404d8002004400580171e1a0f54015844f031224f40108a810d0e02d4198809f01c100ae000801700163c341ea8a810d0e0034008841514ea00ac05b86868057002c198804d0f5200ac042404d882a065404d855f11ba0e6409e401780020044006800b06621ed416f8017127a0134343805b003e083444d889d174e06b4043818101aa43ea02dc14f0c9a33dc0f3404d800224f416f87b500a2113cb3c858b1772167c2ab8ba702ba0dea00bc00d029e002c198811105be1ed4008804d0d0e005c53a801f01fe08f402d8a6f0cde275c46d87fd03b5016e000861d00021e0c18e85d0802f0044006814f009a1a1c16f800b066202441b180991e16020400b8833174e23dc1f5812d1b2d005e006814f009a0244005833100220d8c04c86871e160204088805b005a02aca87855301a605f40568721002e0394a84815b0171034e000805b001a053c026809100160cc4008836301321a1c78580810156154ca8782df0f6a155c01681230e422dcc00b80e501ce03b421f88a901a60cba091c00100b600340a7804d0122002c198801106c602643438f0b010202ac2a982df0f6a155c088926930ae03b4a8480fb0cad03b600080e5087e56ba069c21f0f1102060408b088157016c16f800d0f6a225c2aa811f009a5a040058331022200440488363013200bc133802d029e1a1c78580ab02fa02b4390801701ca542427880b981f6153a00bc0650172005c53740b980021a1c0058331173a11bc2538fed13ae083c9879526815b0004c2b93af01c902ae3da804103fe45dca6583eb29164d3c32a88f880b70004006814f00220134005833101220d8c04c81110f6a2ee4055845503f219740ef8d2f00ca615c02d8dc301a61c840ff877b082602b41f5815d02aa153c00b8ac523da2a02055c00117720b7c44b85a3007e24341348c6903066054018409980020b7c3da81db25663a345dc8089030634aca8b80e50c9e2dc2048c001002200340a7804d0d0e0b7c3da8087045a024444b8ba70132000478580ab091e0e12055c00124d233dc9e34099800205f40468bb90cba365c0aa81348123000404680910cba168c0c1890d2a2d0246000855507090136000800d029e0044005833107aa1a1c53a804d056a02644248090813329d434395d114dd024600082df0f6a4acc5dc8091013213041d0878b043e370a04cc00105be1ed49598bb90e3e04440a780991dea444c279821f112e0cbc0418e8c813300045dc80b91b85024600082df0f6a4acc5dc871f029e53dc1588d2f0f2e4034020803102f22fdc04884c10fea128c442850e81231434442934a80eb4a5c000404d800204440a787b5010e0474785804d17721e0c1b58d9f01de22a426088b1091621e43c68509125a087c50691bb065d0136000859d092a393410a40118002002c198804d1e1a0f540108011127a0624307807480230004005804d001a0cc400887a925420882008c0010016013453a86871e1a00341988099016a2a0453488b9082a024411c81950d061a4c00882990ac90246000800b29a63c32026c001001a002c19887b505be03b4026893d0bfe007c10682b11136434cae68ba6809b000400580ed001a053c53b833102220b7c3da804d003e53dc158823d0376048c0488a6f02a20104055951529aa0532055c0ab205a4c220a8cc8b0e0256520a6c091081e545449f84cd293a005c0ab9602824700040a881230632333c0ac814d18d1054600087b51172048c45592690632322c26680410c0231b40a88c688247000404382df0f6a22e43c181230efa22b2091c001023e18c444b967b2cfa2e5c2ea411f90a6165444b404d800203b4343800d029e2a043da88b9098e0a9402681231156311c6458e59106631b408f840f029a31a4096c39910ad048e000800b14de131c343814f0662044416f87b51172048c0b7812d02b202ac0a6902d2a2e2f443e392a929d2087cb4c416f80020b7c01e86a128524ff4a6d8903043e1362091c40f054a131c7858123025a4f3c35f412d974e46f2091c2a51e164f3c35d40ed800200340a7800b0662014409181cf01da18bc58484b701032c5c56180812c4903b600087b500160cc408880a9117203b40969268815322e40548eeb30ca057e5d38ed281db002c198811101da1a1a088cbf9000103b6000814f05be01443da872d01da22e4005833102222e9c02086313042193c0ff98570eee0ca40ef842904ce45da088c8b9022204b626686310c0220cc08fc68311e9044600098572bea03ec45e40ed80021ed445c803d10a6133c645878109fa18c42618ee91156225cc3298572bea1aec22a811081d712446b3409f801a1d8404f83ed2dba2b145588acb033a127c737813a81d35b74068c19515910036000800b0662) (ReplayFast.packedGroup 6 0x59fc1d985fd14f1038e000809b0c4a4ada070c0f50135035e332853f0cd228e45658acd01a741ecbc283d880a3026c00d8a81001a014405489d1019a01f646d89d70ffa01f2066c6d50016008c78588dd019a17cc53b40cd9e16017c53b800d14d65f9c064ca7b14e202e6a9b8e15211102a600580a90157008c4eb40a9832250cc0058367004629dc7858dc914de3dec46e907f0cf2463453c8a7b237e2aaa053ca390f462b2a04dc00d016a002c0a180a7015202ac07d96dd0ffa3c2c04d8ad4815702a4053800d0286002c055899511b6275c3fe83ce81572a04000801b014e018400680a90286002c1788a6d0156237c1cc932f2f860e3c4ea8df12ab6424a055c0010cbe534c1c08af68153006c05391b7001a02e4054800d016a2c245258aaf180202aa05cc0010016006c05391b7001a050c17894d3070a02e485683590cae237446d8259018f29dc0b68a7a81730004030808d0286534c1c28077215a22b42b286572582505c0ab86cb0aee3eba053c0a7150102ae57f93cb0a8a2b542a188e311be4bcc0e5895712a6277c4698739037e60fa053c0a70156022a056c3b30bf902ae05a81cf1056304415588f314ea29c47268a770cbe0b142d697e70bb9029e00681430036014404c835909f50266a1980990126577a03cc0791475027e0e98aa281332a7451c8acb15922b3473d978520f64f2c04c85fc80a35eec000401b80361a1a015c6090275006e015801b00025b9c045402b8002006c1a780b500160bc40158aff0cbe237cb6e839922822b52015c02b003601440068143016a002c07d85e12dba1ff404dc3cf01350146000834f00160bc48a08399132a237a015c01b016a5b74028401b8d0e027c00d8a81295a00aa023c6a7159500ae000800b00463c2cb7386d50416003401588dd13ae011c02f80a7154a2c0c55c8adb1c2a0ec42d284ad2111029e0c8867711ba049c6fb840280bf2b2c1e683bc808f1ed4354860f014d00ae000800b00463c2cb7386d5069e082c02f86a90c1e23741cc81050ca64afc19f85f91b863a9406381df163e167c37b402380020bc412c86570196149c3e2401b8002002c04f96e7069e006c3e6802b0c4a1684c0e8d2f0a1e00c41f180ab020a035c011950901ce019454080011e161f3400d86250b42143c238802b2dce02b40238c1b0aa102b60158dc90f9a006c31285a10a1e11c47f284a70e762c04aa68766815700043e6834f003634bcc0e8031005605d412c802301ad017e0c88f0b11ba275c0938dc92aae017c7b6873d20fe33942dd96a3157a2aec0cd8bcc813f003404f8a8101531784049c00b00220156000825900a90046000800b04b20bc40088ebd26c630ac1f58c31082223dc2a781591066024a04fc001069e002c178914107324a8c15997168137342454e8acb15622b2406f8acd2fce4f2cb448e7b263e57b404cd7e10c210086000800b04b20154000800b04b20bc40108ebd26c630ac61884110a9e05643f780938fe214bc3f580750a55015612f93530e4e4a8c40a8bce80a30004bdd8a6e8043000400592a30566002a008c00100160e6495182b310ad0036000800b0dae1a1c000800d0696002cc3082f1077e0ca421698570922508c20a80b5104a01546b380110132062449e8fbf088e0ffc1ab812515010046000800d00160efc178868d06966184194842d30ae12444128d67005e0c9c6518523115a11bc03b85f10ac9003634380010016004436b834b28460efc05a8055004246dc0068189127a09bc7df844714de0ffc1ab96dd01910046343800100160efc1a5858b0022508c0288a6f016a0034107831b0126275c00085a700160efc17891970c5d024e000800b077e014405a94230696162c008800d1a12083c2d7400d882a002c1b38093001a0266b6e80e915a9024e0c889d710ae549cab1812720861c1483f8d112319004600082df077e2ffc20089292d4d0036000800b077e09640128b3d19fa0fac16488f88017002c008800d031500665158000801b002c0088b2700020064747800b0662078c462800d1c521f0463b868717621ff4894839914de199447040198022002c59380190d0e0034003809300021a1c78596e700221a1c006811b1c5100660088687001a38a4003801901e5024e00881c0808f2b343ca8aca8023002c0088f0d0d0e011c537800d016a5b7471440478002011c0068b61256e03d404940478d0e011c006809194de0264714404781ea00347148a750cbe08144eb40118002024402380111b59011e0068e290d0e011c53780998cca0332048c00100a2011c006800702d206c46d686870266003202dcf0b01f5011e000800b008e06d46d64047801a011c006800b0662001c4948dc900b629e43438a770f2a3c2c00082df11ba1cf40408399037622a434082331da257ba040c001261a237202dc687001a001c78580f50c4638a2026ca39068a286a011c6ab0a3e153a00bc6032925004638b8022801b00040058331001a0044593818b1bae2a0400b804d05b2119c6bb88a924d2315c23181850ea223e4341921a809b00040058011001a375c5408017009a2c9c0c586870f6a03d401594650662027c47c8683038208ac38f87fd1d1a2374044839910923a941fc404d8002002c593818b00561ed4343833102e610e407a926905b20702015c0010f6a)) (q (ReplayFast.packedGroup 6 0x3d60168f0b0ffa197c57f8603019e08e42e690ad254d0366404800d145a1ff4005812302b600c4089808f039604b409281f9228a277c113814315fe529c32f817109b609ca05ec29114ed02d6301914503de04cc005812301d209bc45380d904be07642478525032634a423740ab801605f4006812301e6022416f821f036a08a4134826122de123c292846f0412132425f8d63003e08cc76e823a811b3c2c045c00b001a048c011817d056609640ad81b500620e44047963e80ff048c159825902b64d8c2c34063824608f403140518336069a00dc12311590036343800d003603d40458e288037003471480b5035201440058123003602ac006808d00fe06dc2f589e3267a05b203fc00d000e01447148a7b017a006c5b0800d00a201fc714405380a603ea000c1d7000106460c8836e851715ec000421984320002143c19108050a164fe800085072a54000427d8e9e000213cc647000109be604800084db2ddc000426997a60002133cb5f000109865ef800082c7058c0004255897a0002129d67d000109261898000848f2d34000424198e2000211fc937000108f63f180008473187400042338d02000208ec11d000108c63e58000845759a4000422990de0002077c0ef0001018e031800084431acc000421f9102000210ac253000106ce0d98000841b4e6c00042079f060002102d023000107e6114800083e70bcc00041ed9f8e00020f5c249000107a66db800083cb1b9c00041e3874600020efd029000107765ff800083b73f840004083810600020ecd67b000107566508000808b064402241d3983a00020e7d3dd0001070675e8000810f021c00041bd88ce00020dac783000106c63c78000835b3a7c000405780ae00020d5c6ad0001069e0c896a2833b1eb40004189a51e00020c2c1912319060e752800083034c3c000417d9fae00020bcc385000105ce6c1800082df5c0c000416da15600020b4c365000105760c8942e82b74a8c0004159a54a00020abc19112c10556787800082a334f4000414f9c6e00020a6cc2b000105266358000827b31a4000408f811e0002046c08d000104d659e800082670c9c000412d865a0002092c3290001048e178800082370f1c000410d87920002079c3bf000103b6192800081d30c8c00040e783ca0002072c1d90001038e0ee80008187077c00040ad83c60002048c1d5000102261a4800080a300040068e290016006c1788a7d0115006e343800d003603d4048401b8d0e00340038e291e1603ec000800d000e3c2c0058e2905e2006c46e8399265e06ec72681c9147e27cc57c401b8002002c1788cf711a1005603b80da801b1a1c540800100a2002c178801b0156003405a80150f26010c14980ad01c64f740d480891ace008c5b38c36815b000400d800b05e202ac028801500861c5c3c98293001a08bc3fe862301110056005801b001a02d400a80ad018606a4071c00105e202344f192a300c5030e000801b015a1c5c3d49871002a014400582f101560034086822e815b000400a800b05e2006c05580ad0116030c03b80e12aca583a070c00105e21c6408b928f0625030e000860f011a5334182849b25c102b60008015003600340a1808b29a65a5c2748c10802b0004028800b05e2006c055800d002a1c5c3d4987101123f0c6b3822f03ba03d44848023186e18d45ae40898002204462b83c9020602241799122802b0004028800b05e2006c055800d016a005405686d501ea01dc53580db14f6030c1ef40db9b0a0002066cadd019a169497d40c387e603340de83410185033656e8acd161616946139089100e5f2a061c3f307e2030c97980cd156647cc56f88f5106e319a061cab1158a45ecab78c74815b000400a801b001601dc6c29696802b002c028801b001a005405688f710665d6c38c919502e902b636a85d900160fac53c80ad14f6583c5358a6d106e05245cc40ad80020bc412c912502e90056000800d00160bc400d80ab164e050c0e780ad185e23dc419801522a6564480b95511cf64b7c8448a7a802b204438c8014815b29bc53583f107e64bcc53a84f9259a3fe446f896304fe105c4ac8956815700041a781e3118a030a054c00110221c648b783a32749026e51c879d15990146028809b0035014654080010016006c02880a90b42189436a8515001a2c9c3df8b61016a0bc453780ad25e6036c47b80ab11f1036e1f883f314e20336a9b80db040502b60068a6a81571a0c419890b18ae225c1618283083a0e6458940a98002168431287bf0d52242c44588a71c4a61c401840518016003400d805101372d84045405d947e1e7457b40518002050c28a82f100a2204438c805504b2042c00a9857105e50e2028c00105e2014438d871d15de10d4afa93af30ca12e49b0405180021efc7129871254600c4081808905e6360a00dc68715020004070800d003601448db809b016a002c02e8b8511be236c4eb83990ffa09fc054871f1092231c61583eb2ab647b405596dd158902ae45c84a0815302d405496dd159502a600680b52dba2a7403ecacd2cfe02b202ec00b015629dc8db800b00463c2c36a88dd00be02a47f481bb019a1aa430788b9020a0cfc3298b7d0bf611a4267970900b9014604d801b00a2038c540800d01ca2e1403e40e5801a50cc06b88db14ee003446f827f14d6) (q (ReplayFast.packedGroup 6 0x2c1b388db11ba41fc7bd8127030900b64ac81cc80271f4c008800d005a004c01a80c1009a00a40248a1b15962b3451c8ac5082a466c02880ae809b00340088ad514962c245888a2d027e2b943328d2d1a421c0c240847900e201a4918873d2466483c5e481cb16610126006800b06ce00a450d8ad51596037c5668ac52f8a036201ac00b00460134008800d10ce00b4009803515aa292c5848b11145a2bfc5578ae50a8a54cc69092f30e0612d4bbe80bf285a11e40249234809b002c0168013082a03cc07b81c3012e02da009c02d0fa60044009804d00a2236c46f827f00522a7456a807d1595014606b9292809b002c12c804d02ea046c12b81c0809b004c008800d0bb200b401a8ad514962c245888a2d15fe2abc2a288e30e0634d40b880bf25e609d43728b790ac6433a01ac02d00220262009c00b01e600443e9802d082a00940288213127a00d407b800d0246236c46f87fd04fe004c15685a10c1650e402082170dfa2ea44c7844100ad004e00887d3005a1054028800d00c200a40c68309009a2b545658acd14722ac409b905f00264cecaf640518052034456a40358016009420a800d0cca025432f86690cd6286c0268ad515962b3451c893d0d2201bc558402d80161f4c0068011003a00d4433802d009603d409e807f0daa0d84028866900e60284098c815035501ce03995f707b25f9c56d9301157101ce0068a4b145a2b940398ac281a759fc2fe40a18c2e168411889bd28724de42c1407f81ea0044006800b00fe236c46f8c13073209e45848aff0e06096a03fc65f0cd62b6457a8a3f15fe385483d85fc8097048c159825902b6012c0e0402d806a002c008812300fe180c0ea8e8d022e45142e6802d0e4e0bdc12f916f01da275203fc00b00fe00d400880510cbe19a45518af715ea28fc0698afe80a3004400683610016048c46d88df0ffa0e64134929913aa012ebe18168806b004400580f701e6048c01a80771db60234a1c80410096236c3fe89bd03b209bc0a882292f8605fc3fb857328e1012e00580f7024601dc76d808d008250e4028865f14ea24f4025806106122ea4943881704a9023607981e507fe04c2028c00b02463b6c079800d04b201540e1822b06bd00d6008800b082a009404688db11be1ff402880a10c0a00d2050c00d1e1a0464005836711b60714404815d0142065454040a19442028455b41199496065451f408d801600940068f0d082a16e432f86690cd600d43028603156e2bd451f8aff14422bdc037d07b03210146173836900dd00d600585cd0ba2023c746802d1dfa097c0f29438805b08e4118803104ae1fe2008c02d0022002c01a8e2900b6372410589ed116e3c2c4eb81211ec100a62d3866500160d9c05588df0b860ecc1d891d111b6152c014894d13b626148cc8453023100d60038010806732a40198b08802300446e48f0b031e00b410588db11ba29dc04681270b762bcc83f80338e7a01444524011831e00b40c987d30416002c0468011001a002c1b380f5018219948e891d5027a063497983b10b86236c034854b291e497c014894d000a1c3c8b489db130a00d42b68032832717643e9818f005a082c0c9808d0cca169c8ea88db04fe5b7405591d1213e4bcc034854b24be2dbc4ad8b7922d21cc423c81a1139e159c3b58a78811b003450d8a9d15aa2b2c0468acc8067146c01941938016063c0168011804601540088a80831f00b420a8a6f031e3724785800b06ce23744eb86790cee04ba0c7c02d14de10540aa80ab8cca02ac46d4155801603cc12c81c32abe04d2097c18520fe09c45808b091606553462c40f787fa097410240ab8b4e1994005836711be170c13f803d8a960992016c03d1c5202ac016820b01ee372446d8a77024319ac334873d20fe069c0cd8199114a16b431e87e515bd03de003803d815600b4105803d1b9216e446d88dd024e29dc7bd907f0e7a069c0cb819b114a03dc36a83bd0b5a063c57240f791b6372453a867314ee02f646d88dd024e16e4006907f050e1cf488e895b034e03fc4e3800509b6120a01ec7d3007a02ac105800d011603d40c580bd027900f6044800b024600b401e8dc9016b020453b403d8016048c0da80f30112087c05a8261091e07ac0dd8155015600b43928edb0a4a11bc03b8e2903ba043c01e84d701ee39340e48bbf15ed02ae0558007024102ae01680ab1b9204bc0be88db223a197c3018a7482fb37245848b032a9a068a097cdc90bb200b42dc820b11b629dc46e81270e7a41fc7bd81a7129a16dc0cd88a4815702ac016820b001a002c03f818b11b619a433588dd025e2c045848aa520be59fcafb84fe825f236c33586690cbe0a1c23885cd0c062a8c097829115fd02ae016800b03d606ec325800b024606d440a80aa805b3c2c003802c816b06c4114408d86860a42016cf0b0ffa0034016808d016a062a046c00d0156062a016c08d1e161f4c105802d016a04f407a80bd817a2a0209ecadd0cce2c4207ac00d00160d9c5578a17154a2a7c553905f01b34c7c1bf40b59e16002c0be821f03d608a403b8246808b38c409e402d9e1602343fe80ab14f2002c785817d0ffa16e4105800d024629ac05e8b09145a202c404870301b200b407a88df07320ecc0e5895b12e6011405a8afe808b277c0b88d35008a09cc37281af08a1) (ReplayFast.packedGroup 6 0x2c4540802d94d629d453c800d142657dc9a481711cf643340164097815a1f0414188bf18ae01ce047816c80732c445168a4b162e2bfc5578ac3078a00e202fc65f1c190066001800b0482017c537800310220904012800b022e062400c806d1501006630181d500321742036c00b028a29d200cc01901ce005a012c07300da002c20a80030156009400a40938cca169c8ea96dd11b6427cb0e808b8a960572044c23f00fb077c2ea406d80da01ce5408a790016000c0a782e480db29bc001807303a201b2039c00b029e017a036c00b082a00940cf8a8080bf01dc070405b801a002c1b38a2d144a0c1c513404f8b4e0452026c3f11809000e0018686800b002c052804a800701340028e290006002c0038ae700b501360028e29000600340058123000e21445738e7d1e16236c32f88dd03922be41cc81810e0a4b441b081bb0416054c3da812d024218c40ec404996fa07c2022c12326c6025c3294029801603dc2ae87fd11b6032c27c4011af860812000c00b001a22e4022826700362f6c503872102b60002002c01100523c2c03688dd13ae049c00286690a7e19941d88ad5159e00ce3048956800b00a4785806d11ba275c093801100160d9c00280330daa017c33b804907622d4c4ab89df12d6274c044804f04a2022c006804d00e63b8c8c889430c81013e04480291e160034001806d13ae237401986d500be19dc093800b06ce004400280490762255c00e807d16122b9458b8ee719523d9496884710336055c91b804f0e65022e58180b915b502260148f0b001a000c03689d711ba00cc36a805f0cee049c00583670022001402483b112ae25ac5a989df0cfe0414128851100e6288c5208b03157248742e0948d0fa204e420b95fc80e7003400583671fd2013438287e517420664671404d944e29142548abc806700a403685e0800b00a4785800300da23744eb800b0416001436a805f0066094404380730099021e3da88b90d5204145be8bed174e248c5e540338052000c03689d71e16237410580050daa017c33b81270cfe01341d8807d16122c5c382803280fb3c2c46e807387620322002c1271e1612142a2952725a21c1413d8f7b12ae069c4e98005033208d2024ca35154a0124554406d8016048c0148011001a01b41b08a77030229ea036c0291e1600440018761001a01b4039807d003e01fc46e89d70cd619a453583b112ae2a04040c6090cce2b7a03fc7b51172180c99f81d504a607bc0fe8923199608dc869887b10fa1bd203ec00b0246059c46e809103fa1c8c1cc812d2dfe023c067407380da00a4785801111ba275c726866b15f22a8c10d8afe80db000c0148f0b0022002c03681b9008a237406388da80df10d40ff83a5008101b6001820b0052002c037804500d901be10580290006145c036cf0b14f629dc46d8ee30e0a152405e404d802229aa014c04d0fa60044036802914dd01b6317800b0046024a035c8490c2e059c3cb8be080c31c7c005800d0f6603c41b08130809b0044025800b0246000c00987d30ec20804317404b8016022c025401180160d9c20a8011009a3c2c4eb88dd024e018403580ab0cd22b2c5678049147101ae0068011009a018400e80031e1623744eb8127082a002c1b3806b0daa2df402f8677030a09dc13d81f11fd2288c5208f09157101ae008804d0bc1018600680031e1623744eb8127001603cc20a83670f6a02245378111015619dc0c2826b02e65a84084843503062e9c3908ed3071a1e242658c450409014609a87971ac501363e9801114de00a40aa4011801603cc20a800302460d9c0088f0b006a013436a816500a223744eb8127018e19a40c2826b00c20194096812504525f0c49e80f302460a143c88205174e00241fe842b08aa2352030cf0b001a23744eb81271e1a027453d40518006059449e80351e16002c079800d0c060b9c35880411f7e05848a2806d00ca289c52287d1157901360018011006a3c2c20a800b06ce23744eb8127009a00440018035001a014400e800b01e6048c03083eb1ac60ff403480ff02f20ccc23886832b3501a63d994290f2e165c262933d0a12172c09640618016000c01a8135040a5f0c4468057049a05e202bc1090f6650a4a659709098210d2028c003002200d4785841500160d9c46e89d70bae049c022804d9c9a19a408c81c515f201261228184808b22e4091801b0516099c3908435083500d600580f3001a048c3da81b505be021c08f80ef1ac624f402283908023002c07980030ec2048c3e9871f109203dc8ca8011002600d43fe88151d1a06ac047812d0452029499e8e4317c23934a14842f175207d201ad19504da26f46b18229011e16ca009c71f1172081c1244011823a08b2001c003000e3c2c008800d001637240918049082a0d8405a400380263c2c0088057000600d420a805111b500d603080568007015c0098dc91e160044006800b02460d9c2dc804d02fa00d446d88dd0e7a19a43358399076206ec4ab895b025a1cec4e3806500d2292c5888a2d162e06fca7d8d5502025d1c001804f291a120a034c0d30c122c2a030c0131b923c2c005836711ba275c334866b025d015e00580131b923c2c008800d0246013402b8dc91e162c045848b032a9a01ac724405786c2020201ac035154901360098415009329dc01acdc91e16)))) (q (q (ReplayFast.packedGroup 6 0xcf43ce879b03ee0a8404b80ad0706016c09680232d42196c9b182ff00f627b449385a10429005e005800f1c52000c0068017000e00b401c809b1d92086201cc017000600b4006800b001e010c71480090f26048c01794e502c601741cc8be2805b003c00180070086002c0048793001a048c07981dd080220e44948205005a5a8409681f302de1b0c70882d7028e389c783402d801a002ca728e310071005e0078e29002e19942d380090016053c006812300e1008e0078e290b4e002400580ad0246016c5c1812c802f002c004809714dd003e343800f007600243958003005a010c04d91a300461994022803d11be0ecc00b403d807a000a022c0030f260034005871903c62044712810b02b600c41b081ec8047003c001802d0076010c00480450046002c001809b0086002409188df11b60e643fe805900c6000c3c9800d0016048c03296a10b920a1423881e88047002c001879302461c640f1881104b2015401180db1c4a042c8b78143035a00c417082cd00ea3a9c46540458016000c04d80430012048c337805d004600dc022812d03e60a14081843518ae0162022c5a1001a007400187930016056c08d805b104a166c07180591b761ba45e54037801a002cb50804501da016a016c00f00760024006800b024601b401b802d009d01c62e280651d92058a027c00301ba2b3201bc06d001202b4005812300b604b40328037235e00ec53740378012002c09180ad00b604b4027806d048200ec00187930cca2b548a99251158a182c01b871d15a207ec86980c4806f002405680030f26016c0f4848d0b42002c091812d0482020cb218c57006e263c16d8f8710d2041a036c0090076000c3c9804f00da073c056800d0016048c038812d2d420112038c00b048202b4001879302b604344128bb104fa1c6c21a8c3680db002401d800b048202b40018793001a048c02d812d03d25a8461b405b80061e4c005811b021a00da027c03b001202b400187930016048c537804f11be0e64096936503d1013e01d95c0807b563c588400f8076000c004800b029e010c01e804f013619942d3800f082a0d9c2e2805b00e2427c46f80678116236a027c00b01e600345be804f18ae03e402c84350089013e0c38210807b002401d800f0006002c0a7809b008610541b3805d0cde237c46d827f0ffa0164027803d213d013e00580f30246013c031c1f3025a10d40738172809f002c079800d02465a8402782850291016638d810a809f000c3c9800b0246019407485c908e221da007c0030012002c0a7804301e61e4c38c80f703c6045c4088e250312042c01881ed011a003c0208135085602ca01dc00900061e4c0058097008612642ea802f811e077c62b81d2802b000c00587d300461994b6e909f23aa4f3c027854b0e6e4f4a004c41900071a1c004800d001600540178e290006048c01d816300ca4744537403b801a0054004802f0016000c1cc815b021a00ec49389ed0b3e26e44538e2501aa446201dc0151c52025446f402f80c6002400580150006025c017815b104a00ec4f688a7047900ee001800b02b6126c033807d00d900be0058003002a00341b0802f1c52048c0b18169011e038c01d82850812016201dce2902460e3c1c8826300b200ec087406d8006002c0ad849b1c4a05e2033c00b002a000c091808923a5018e00380148013002c00a8401040a07740798003001a048c003883912520024b5081f3025a05bc70886c3122a00fc16b8fbf1e0e1bbc2708c572a95002600a8929000e002c200820503ba38a4001800d007204a40a58e3118ae002408782210572098c0ec816e807303cc09184491f7e0b7472886c3025a023c7814015802a1a1a012c2810015005600a8003004a00340c54025801600340a78f0c802b018c0338039004a000c00a872b00ee0f1400b8ad50cca236c84f87fd1641005e0368017159d01de0558a9c80c7019c031406d8c1204ec3f497ca80cf019c20a8039015629ba033c003002a009e0058123004e03cc3d489e3052600c4047812d00ce10cc3aa85d480cf048c147403980722a02031c00300ce005201cc063002a000c01280670006002c091828f14d629ec0268a711c2a29bc97995370071019e006800b02461ea404b89e305260d840ad8031011e0492031c063004a0054001800d00ce089405d4067802a000c031800b02460a3c20a80b680c70054001812b010900965408003002a002c01280630bea1ea41208849111a1c5405485790f15018e0018015004a1c5c00587a9102201b40ed808f00c500ce04f8a9c804b000c00a800b0033048c01387170bea1ea44088849111a1c542ae87f30f163a545978338802f19948ea93cf0282427a00ac025002e006400a8a810b7229ac0668a7b009a4bcc3859201237e0fcc01c40158032000c00a800a8033005c0128003003200cc540403992c62cc43f488db11ba19dc49540338066583c3418a6b25e629ec0268a790e1620d4033403380061cac33291d5279e09fc05592f3213e152c019925e803300340058123003200b68ea83992b16058a00cc8110e3245bc2c34017802e00645388a8100ee000c005960f0d061a6400d96ed0e362f2a00bc019004a000c006800b14de025c04c8361005e005c7dc802d0071005e30181d5002d00be01780e702b102660128003001a) (ReplayFast.packedGroup 5 0x29dc6b087a3125d00460078003150246dc006801d0012002c091841501e605940cf8013002e0424008803f00d10046004800b1ac60044b8440178006002c07991b70012003400e8123026a4d8c0348d628027002c1188013045217540ce848b0869004e005800900061e4c106808f0b96076477c84c129d214a40188d63026a0814084824f008100160078003150246dc004800d054a00140538013002a01e401987a32a4e54ac5ee4013801e000c00280a71502105400a819f002500160078003236e0024540800d003a002c002806b033e10540a18060801f003c004871700061e4c0568bb1001606f4412816d012e0034b50810d04820a4c00b94d702e5005e005800f001206f43fe88db015a20940b680972b8229bc9e78036801f0024001800b001e38a457380071e1603ec00b81770635005e0058009001e001c78588b502a6048c456820d11ba0e6411885d5024a04b4275821d06f9003e007801b002e007c78589d711ba199429f866b07622b540158ace803f005c00d8009001e000c317801f054a03f402380231c1e199400a8386803f1f4c0048761001a199c5358a6f143a383c00a8a74802f006c004800f0006002c00f8f0b002e03f402389d711ba083c1d88087019227aa00bc01f1e16006c00788dd0732005c5378a6b0762032454040178012000c3c9800b117218cc26380170212057c21a401f8042006e00d94ad0005006e0058009001e29bc079841503ce006c33289d7033e18ba00dc00b01e600240f3800f014613ea009c0290011003e00d801f001e004c4eb40238006003451187a11431004e004800b0246004c01a400f803e006c4eb800f001a18bc0118a6b00be284a00fc01b001e00243b08003001a19ac32f8669005a007c07e831b00fe00d478588dd0762255c04089ea806b00243b080030fa618bc3338a770f422aca016c65f001e00240018793001a002c2eb802314ea185c2d0816704961414391809103fa214c29b96ff02f621b4ab680730061008e004824314e9006e007804b13ae003c006800b0012012c78585b90006006c00f80fd11ba0e6409383b1002e042408180230daa415c29c803105b606cc0fe806e80470024005800f0096005c0848ba70002000c3c9800d0246050c07f83331e0e1b2c2c08ea913aa23bc16d82628037003c00480030f26002c09181b9028623741cc801702122e9c00d85d1024a04b42ea84f7044e226a00dc00900160834047801b0046030c0488031086a148c5d940238012002c0848ba700061e4c091813300ae1e14111863a802f048c9b1814d1862194a007c0350013000c006800b024600240078e29002e)) (q (ReplayFast.packedGroup 4 0x201c1018a70802f003c00480010022001c00187930526001438b822f0ffa13ea008c00700260024000800b06ce105400880930049004e002800f034a000a008c00b0002002400c8e7d01e6105400280030f26001c0e78293001a004c0b98103086a315c07581e0800f002400580071cfa0042003c0070002002438b8e250016056c002800f001a0862008c0030f26000400482930e2e38940188113082a004400985ff000a0304005836714de19942e1806723a9004e002800900021d8407d80950ffa071c8508d668023000c3c9800100120a4c38b8e2500620014006800f003a002c091828f004a040c15a8050800f000400780090016006402240058002003c00480030f260034005812313c600bc0ad8125004e0d82000c00f0012002c0008e2915ce001c00b4001801e000c8db8009150200147858001014e004c96688dd13ae004409386650cfe29ac2f983b115b62c0c02682028027003c0018001014e003400480051e1646dc00e800b259a275c33280490023004c0014001801e000c8db800d003a00243c9800b024600441b080010c2e16842f28505092a056c0ac8125011e076407280ce800300040078005002f000c4eb865f00272bd43d18a3e8003003c00880051e16000c54091b70012002c0918001051223741cc81692f86) (q (ReplayFast.packedGroup 1 0x1a1c00280010012002c0018e2915ce014a001c0070006003c0b5800d002600240008011002e0054002800b02460a3c10c8a6b073229ec97988dd009a) (ReplayFast.packedGroup 0 0x178e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h110 h122 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u120 := (R (R (R Z4073 u27 27) u56 56) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3818,Z937,Z937⟩,Z1564,(R Z2222 u105 105)⟩,⟨⟨Z451,(R u120 Z2897 120),Z451,Z451⟩,⟨(R Z1079 u150 150),(R (R Z4076 u27 27) u91 91),(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1710,Z2355⟩,⟨⟨Z613,Z3244,Z613,Z613⟩,⟨Z1275,Z4147,Z1275,Z1275⟩,Z1841,Z2488⟩,⟨⟨Z775,Z3443,Z775,Z775⟩,Z1460,(R u71 Z2002 71),Z2638⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2788,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z981,Z4024,Z981,Z981⟩,(R (R Z1612 u64 64) u160 160),Z2265⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u57 Z2927 57),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u7 Z1122 7),Z4093,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1743 u66 66),Z2399⟩,⟨⟨(R u6 Z648 6),(R u120 Z3295 120),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1307,Z1881,(R u121 Z2528 121)⟩,⟨⟨(R u1 Z806 1),Z3521,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,(R u120 Z2054 120),Z2661⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2824,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1013,Z4041,Z1013,Z1013⟩,Z1630,Z2289⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3086,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1158,Z4111,Z1158,Z1158⟩,Z1775,Z2422⟩,⟨⟨(R u7 Z700 7),Z3317,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1393,(R u6 Z1915 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z850,Z3613,Z850,Z850⟩,Z1509,Z2135,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2846,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1661 u161 161),Z2333⟩,⟨⟨Z574,(R (R (R Z3183 u58 58) u61 61) u190 190),Z574,Z574⟩,⟨(R Z1210 u72 72),Z4129,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R (R Z1820 u44 44) u164 164),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z739,Z3380,Z739,Z739⟩,(R Z1424 u91 91),(R u7 Z1965 7),Z2594⟩,⟨⟨Z884,Z3696,Z884,Z884⟩,Z1529,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2770,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z950 u67 67) u91 91),Z3854,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1576,Z2253⟩,⟨⟨Z459,(R u120 Z2901 120),Z459,Z459⟩,⟨(R u70 Z1093 70),Z4080,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1720,Z2385⟩,⟨⟨Z622,Z3255,Z622,Z622⟩,⟨(R (R Z1291 u58 58) u154 154),Z4152,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1848,(R u57 Z2497 57)⟩,⟨⟨Z784,Z3470,Z784,Z784⟩,Z1468,Z2011,Z2642⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u120 Z2793 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z992,Z4029,Z992,Z992⟩,Z1617,Z2269⟩,⟨⟨Z507,(R u121 Z2938 121),Z507,Z507⟩,⟨(R u7 Z1129 7),Z4097,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,Z2409⟩,⟨⟨(R u70 Z661 70),(R u120 Z3299 120),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1318 u122 122),Z1889,Z2537⟩,⟨⟨(R u65 Z824 65),Z3546,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,(R u57 Z2072 57),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u120 Z2833 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z557,Z3097,Z557,Z557⟩,⟨(R (R Z1186 u8 8) u56 56),Z4115,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1783,Z2429⟩,⟨⟨(R u7 Z706 7),Z3321,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,(R u6 Z1923 6),Z2573⟩,⟨⟨Z860,Z3641,Z860,Z860⟩,Z1513,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2690 120)⟩⟩,⟨⟨⟨Z425,Z2858,Z425,Z425⟩,⟨(R Z1056 u69 69),(R (R Z4063 u27 27) u91 91),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2337⟩,⟨⟨Z578,(R (R (R Z3207 u110 110) u122 122) u125 125),Z578,Z578⟩,⟨(R u57 Z1226 57),Z4133,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1826,Z2467⟩,⟨⟨Z749,Z3386,Z749,Z749⟩,Z1430,(R u7 Z1973 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z894 u66 66),Z3743,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1533,Z2202,Z2729⟩⟩⟩,⟨⟨⟨⟨Z141,(R u120 Z2780 120),Z141,Z141⟩,⟨(R Z972 u148 148),Z4016,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1585 u91 91),Z2257⟩,⟨⟨(R Z468 u66 66),(R u120 Z2905 120),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1100 70),Z4084,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2389⟩,⟨⟨(R Z630 u69 69),(R Z3259 u125 125),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4157,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1852,(R u57 Z2505 57)⟩,⟨⟨(R Z790 u72 72),Z3489,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1477 u125 125),(R (R Z2035 u8 8) u56 56),Z2646⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2804,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z997,(R (R Z4033 u27 27) u91 91),Z997,Z997⟩,Z1621,Z2273⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u121 Z3027 121),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1144 71),Z4102,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,Z2413⟩,⟨⟨(R u70 Z673 70),Z3303,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R Z1900 u69 69),Z2547⟩,⟨⟨(R u65 Z832 65),Z3555,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1496,(R u57 Z2080 57),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u120 Z2837 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z4050,Z1034,Z1034⟩,(R u1 Z1644 1),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z563,(R Z3101 u122 122),Z563,Z563⟩,⟨(R u120 Z1193 120),Z4120,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1794 u67 67),Z2433⟩,⟨⟨(R u71 Z721 71),Z3351,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u70 Z1938 70),Z2580⟩,⟨⟨(R Z870 u2 2),Z3651,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1518,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2697⟩⟩,⟨⟨⟨Z434,(R u120 Z2889 120),Z434,Z434⟩,⟨(R u6 Z1065 6),(R (R Z4067 u27 27) u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2342⟩,⟨⟨Z596,Z3211,Z596,Z596⟩,⟨(R u121 Z1249 121),Z4138,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1830,Z2471⟩,⟨⟨Z758,Z3413,Z758,Z758⟩,(R (R Z1450 u61 61) u157 157),(R u7 Z1978 7),Z2624⟩,⟨⟨Z898,Z3756,Z898,Z898⟩,Z1543,Z2213,Z2745⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2784,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u148 148),Z4020,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1595,Z2261⟩,⟨⟨(R Z473 u66 66),(R u120 Z2909 120),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1110,Z4089,Z1110,Z1110⟩,Z1733,Z2394⟩,⟨⟨(R u6 Z641 6),Z3291,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1300,Z4165,Z1300,Z1300⟩,(R Z1874 u5 5),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z798 1),Z3501,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R u120 Z2045 120),Z2651⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2819,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1001,Z4037,Z1001,Z1001⟩,Z1626,Z2278⟩,⟨⟨Z529,(R u121 Z3039 121),Z529,Z529⟩,⟨(R u71 Z1152 71),Z4106,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1769 u3 3),Z2418⟩,⟨⟨(R u7 Z691 7),(R u120 Z3308 120),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,Z1905,Z2560⟩,⟨⟨Z840,Z3602,Z840,Z840⟩,Z1502,Z2117,Z2682⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u120 Z2841 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,(R u1 Z1653 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z567,Z3178,Z567,Z567⟩,⟨Z1200,Z4124,Z1200,Z1200⟩,(R Z1798 u67 67),Z2439⟩,⟨⟨(R u71 Z729 71),Z3373,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,(R u70 Z1950 70),(R Z2589 u122 122)⟩,⟨⟨Z876,Z3668,Z876,Z876⟩,Z1523,Z2170,Z2704⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u120 Z2893 120),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1073 6),(R (R Z4071 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2348⟩,⟨⟨Z607,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z607,Z607⟩,⟨(R u121 Z1261 121),Z4142,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1837,(R Z2484 u110 110)⟩,⟨⟨Z768,Z3425,Z768,Z768⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z1994 71),Z2629⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3811,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1555 u27 27),(R Z2218 u105 105),(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z945 u67 67) u91 91),Z3823,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1569,Z2250⟩,⟨⟨Z453,(R u120 Z2898 120),Z453,Z453⟩,⟨(R u70 Z1086 70),Z4077,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1715 u2 2),Z2382⟩,⟨⟨Z616,Z3245,Z616,Z616⟩,⟨Z1277,Z4148,Z1277,Z1277⟩,Z1842,(R u57 Z2490 57)⟩,⟨⟨Z777,Z3445,Z777,Z777⟩,Z1462,(R u71 Z2003 71),Z2639⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2790 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z4025,Z982,Z982⟩,(R (R Z1613 u64 64) u160 160),Z2266⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u57 Z2928 57),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1124 7),Z4094,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1744 u66 66),Z2401⟩,⟨⟨(R u6 Z650 6),Z3296,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1309,Z1883,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z811 1),Z3524,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1487,(R Z2059 u72 72),Z2662⟩⟩,⟨⟨⟨Z368,(R Z2829 u56 56),Z368,Z368⟩,⟨Z1019,Z4042,Z1019,Z1019⟩,Z1634,Z2291⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3087,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1163,Z4112,Z1163,Z1163⟩,Z1777,Z2424⟩,⟨⟨(R u7 Z701 7),Z3318,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1394,(R u6 Z1918 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z854,Z3632,Z854,Z854⟩,Z1510,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2687⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2847,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1053 u69 69),Z4060,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),Z2334⟩,⟨⟨Z575,(R (R (R Z3184 u58 58) u64 64) u190 190),Z575,Z575⟩,⟨Z1216,Z4130,Z1216,Z1216⟩,(R (R Z1823 u44 44) u164 164),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z742,Z3382,Z742,Z742⟩,(R Z1425 u91 91),(R u7 Z1967 7),Z2600⟩,⟨⟨Z886,Z3697,Z886,Z886⟩,Z1530,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3866,Z951,Z951⟩,(R Z1581 u91 91),Z2254⟩,⟨⟨Z460,(R u120 Z2902 120),Z460,Z460⟩,⟨(R u70 Z1095 70),Z4081,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1721,Z2386⟩,⟨⟨Z625,Z3256,Z625,Z625⟩,⟨(R (R Z1292 u58 58) u154 154),Z4153,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1849,(R u57 Z2499 57)⟩,⟨⟨(R Z786 u72 72),Z3472,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1471,Z2016,Z2643⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2794 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z4030,Z993,Z993⟩,Z1618,Z2270⟩,⟨⟨Z513,(R u121 Z2943 121),Z513,Z513⟩,⟨(R u7 Z1130 7),Z4099,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,Z2410⟩,⟨⟨(R u70 Z664 70),Z3300,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1319 u122 122),Z1890,Z2541⟩,⟨⟨(R u65 Z826 65),Z3547,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1492,(R u57 Z2074 57),Z2675⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u120 Z2834 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1028 u5 5),Z4047,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1638,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z560,Z3098,Z560,Z560⟩,⟨(R (R Z1187 u8 8) u56 56),Z4116,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1784,Z2430⟩,⟨⟨(R u71 Z714 71),Z3323,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,(R u6 Z1924 6),Z2574⟩,⟨⟨Z863,Z3642,Z863,Z863⟩,Z1514,Z2158,(R u120 Z2691 120)⟩⟩,⟨⟨⟨Z428,(R u120 Z2886 120),Z428,Z428⟩,⟨Z1057,(R (R Z4064 u27 27) u91 91),Z1057,Z1057⟩,(R u65 Z1682 65),Z2339⟩,⟨⟨Z579,(R (R Z3208 u110 110) u125 125),Z579,Z579⟩,⟨(R u57 Z1234 57),Z4134,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1827,Z2468⟩,⟨⟨Z751,Z3388,Z751,Z751⟩,Z1431,(R u7 Z1974 7),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z895 u66 66),Z3746,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1534,Z2203,Z2736⟩⟩⟩,⟨⟨⟨⟨Z161,(R u120 Z2781 120),Z161,Z161⟩,⟨(R Z973 u148 148),(R (R Z4017 u27 27) u91 91),(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1586 u91 91),Z2258⟩,⟨⟨(R Z469 u66 66),(R u120 Z2906 120),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,Z2390⟩,⟨⟨Z633,(R Z3260 u125 125),Z633,Z633⟩,⟨Z1296,Z4159,Z1296,Z1296⟩,Z1860,(R u57 Z2506 57)⟩,⟨⟨(R Z791 u72 72),Z3491,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1478 u125 125),Z2038,Z2647⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2806,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4034,Z998,Z998⟩,Z1622,Z2274⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u121 Z3028 121),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u71 Z1146 71),Z4103,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2414⟩,⟨⟨(R u70 Z676 70),(R u120 Z3304 120),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1386,(R Z1901 u69 69),Z2548⟩,⟨⟨(R u65 Z834 65),Z3583,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1497,(R u57 Z2081 57),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u120 Z2838 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,(R u1 Z1647 1),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z564,(R Z3102 u122 122),Z564,Z564⟩,⟨Z1194,Z4121,Z1194,Z1194⟩,(R Z1795 u67 67),Z2434⟩,⟨⟨(R u71 Z723 71),Z3352,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,(R u70 Z1941 70),Z2583⟩,⟨⟨Z872,Z3661,Z872,Z872⟩,Z1519,(R (R Z2167 u105 105) u122 122),Z2700⟩⟩,⟨⟨⟨Z437,(R u120 Z2890 120),Z437,Z437⟩,⟨(R u6 Z1067 6),(R (R Z4068 u27 27) u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1695,Z2343⟩,⟨⟨Z599,Z3231,Z599,Z599⟩,⟨(R u121 Z1251 121),Z4139,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1832,Z2479⟩,⟨⟨(R Z760 u8 8),Z3415,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z1988 71),Z2625⟩,⟨⟨Z902,Z3757,Z902,Z902⟩,Z1544,Z2214,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,Z2785,Z187,Z187⟩,⟨Z978,Z4021,Z978,Z978⟩,Z1601,Z2262⟩,⟨⟨Z474,(R u120 Z2910 120),Z474,Z474⟩,⟨(R u7 Z1116 7),Z4090,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,Z2395⟩,⟨⟨(R u6 Z642 6),(R u120 Z3292 120),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1301,Z4166,Z1301,Z1301⟩,(R Z1875 u5 5),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z800 1),Z3505,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1482,Z2048,Z2655⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2820,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4038,Z1002,Z1002⟩,Z1627,Z2280⟩,⟨⟨Z532,(R Z3050 u91 91),Z532,Z532⟩,⟨(R u71 Z1153 71),Z4107,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1772 u3 3),Z2419⟩,⟨⟨(R u7 Z694 7),Z3309,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,(R u6 Z1909 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z845,Z3606,Z845,Z845⟩,Z1505,Z2122,Z2683⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2843,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1043,Z4055,Z1043,Z1043⟩,(R u1 Z1655 1),Z2330⟩,⟨⟨Z568,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z568,Z568⟩,⟨(R u120 Z1202 120),Z4125,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1799,Z2450⟩,⟨⟨(R u71 Z730 71),Z3375,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R Z1952 u110 110),(R Z2591 u122 122)⟩,⟨⟨Z878,Z3670,Z878,Z878⟩,Z1525,Z2181,Z2706⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u120 Z2894 120),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1074 6),(R (R Z4072 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,Z2351⟩,⟨⟨Z609,(R (R (R Z3236 u59 59) u64 64) u191 191),Z609,Z609⟩,⟨(R Z1263 u91 91),Z4144,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1838,(R Z2485 u110 110)⟩,⟨⟨Z769,Z3427,Z769,Z769⟩,Z1456,(R u71 Z1997 71),Z2630⟩,⟨⟨Z925,Z3813,Z925,Z925⟩,(R Z1560 u27 27),(R Z2219 u105 105),(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2761,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z948 u67 67) u91 91),Z3824,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1570,Z2251⟩,⟨⟨Z454,(R u120 Z2899 120),Z454,Z454⟩,⟨(R u70 Z1089 70),Z4078,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1716 u2 2),Z2383⟩,⟨⟨Z618,Z3247,Z618,Z618⟩,⟨Z1280,Z4150,Z1280,Z1280⟩,Z1846,(R u57 Z2493 57)⟩,⟨⟨Z778,Z3446,Z778,Z778⟩,Z1465,(R u71 Z2004 71),Z2640⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2791 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z4026,Z986,Z986⟩,Z1614,Z2267⟩,⟨⟨Z501,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z501,Z501⟩,⟨(R u7 Z1126 7),Z4095,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1745 u66 66),Z2404⟩,⟨⟨(R u6 Z651 6),Z3297,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1312,Z1884,(R u121 Z2531 121)⟩,⟨⟨(R Z814 u145 145),Z3525,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1488,(R u57 Z2067 57),Z2663⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z2830 u56 56),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1635,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3088,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1168,Z4113,Z1168,Z1168⟩,Z1778,Z2425⟩,⟨⟨(R u7 Z703 7),Z3319,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,(R u6 Z1920 6),Z2570⟩,⟨⟨Z856,Z3633,Z856,Z856⟩,Z1511,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2688⟩⟩,⟨⟨⟨Z421,Z2849,Z421,Z421⟩,⟨(R Z1054 u69 69),Z4061,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),Z2335⟩,⟨⟨Z576,(R (R (R Z3205 u110 110) u122 122) u125 125),Z576,Z576⟩,⟨(R u57 Z1223 57),Z4131,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1824 u44 44) u164 164),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z745,Z3384,Z745,Z745⟩,(R Z1426 u91 91),(R u7 Z1968 7),Z2606⟩,⟨⟨Z889,Z3703,Z889,Z889⟩,Z1531,(R (R Z2196 u59 59) u171 171),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2776 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z3868,Z952,Z952⟩,(R Z1582 u91 91),Z2255⟩,⟨⟨Z463,(R u120 Z2903 120),Z463,Z463⟩,⟨(R u70 Z1097 70),Z4082,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1722,Z2387⟩,⟨⟨(R Z627 u69 69),Z3257,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4155,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1850,(R u57 Z2502 57)⟩,⟨⟨(R Z787 u72 72),Z3473,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1475,Z2022,Z2644⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2796,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z4031,Z994,Z994⟩,Z1619,Z2271⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1139 71),Z4100,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,Z2411⟩,⟨⟨(R u70 Z667 70),(R u120 Z3301 120),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1320 u122 122),Z1892,Z2542⟩,⟨⟨(R u65 Z828 65),Z3550,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1493,(R u57 Z2076 57),Z2676⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u120 Z2835 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1031,(R (R Z4048 u27 27) u91 91),Z1031,Z1031⟩,Z1639,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z561,(R Z3099 u122 122),Z561,Z561⟩,⟨Z1190,Z4117,Z1190,Z1190⟩,Z1786,Z2431⟩,⟨⟨(R u71 Z717 71),Z3327,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,(R u6 Z1925 6),Z2577⟩,⟨⟨(R Z866 u2 2),Z3644,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1516,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u120 Z2692 120)⟩⟩,⟨⟨⟨Z431,(R u120 Z2887 120),Z431,Z431⟩,⟨(R u6 Z1060 6),(R (R Z4065 u27 27) u91 91),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1685 65),Z2340⟩,⟨⟨Z580,(R (R (R Z3209 u110 110) u122 122) u125 125),Z580,Z580⟩,⟨(R u57 Z1235 57),Z4135,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1828,Z2469⟩,⟨⟨Z752,Z3390,Z752,Z752⟩,Z1434,(R u7 Z1976 7),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z896 u66 66),Z3749,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1537,Z2205,Z2738⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u120 Z2782 120),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z975 u148 148),Z4018,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1587,Z2259⟩,⟨⟨(R Z471 u66 66),(R u120 Z2907 120),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1103 70),Z4087,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1730,Z2392⟩,⟨⟨(R u6 Z635 6),(R Z3261 u125 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1297,Z4160,Z1297,Z1297⟩,Z1866,Z2511⟩,⟨⟨Z792,Z3495,Z792,Z792⟩,(R Z1479 u125 125),(R u120 Z2040 120),Z2649⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2817,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4035,Z999,Z999⟩,Z1623,Z2275⟩,⟨⟨Z527,(R u121 Z3036 121),Z527,Z527⟩,⟨(R u71 Z1148 71),Z4104,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2415⟩,⟨⟨(R Z682 u110 110),(R u120 Z3305 120),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1387,(R Z1902 u69 69),Z2551⟩,⟨⟨(R u65 Z835 65),Z3585,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1499,(R u57 Z2083 57),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u120 Z2839 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,(R u1 Z1649 1),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z565,(R Z3104 u122 122),Z565,Z565⟩,⟨(R u120 Z1196 120),Z4122,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1796 u67 67),Z2435⟩,⟨⟨(R u71 Z726 71),Z3353,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1418,(R u70 Z1944 70),Z2586⟩,⟨⟨Z873,Z3663,Z873,Z873⟩,Z1520,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2701⟩⟩,⟨⟨⟨Z440,(R u120 Z2891 120),Z440,Z440⟩,⟨(R u6 Z1069 6),(R (R Z4069 u27 27) u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1696,Z2345⟩,⟨⟨(R Z601 u5 5),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1252 121),Z4140,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1833,(R Z2482 u110 110)⟩,⟨⟨(R Z761 u8 8),Z3417,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z1991 71),Z2627⟩,⟨⟨Z905,Z3773,Z905,Z905⟩,Z1549,Z2215,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2786,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z979,Z4022,Z979,Z979⟩,(R (R Z1609 u64 64) u160 160),Z2263⟩,⟨⟨Z478,(R u120 Z2911 120),Z478,Z478⟩,⟨(R u7 Z1118 7),Z4091,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1741 u66 66),Z2396⟩,⟨⟨(R u6 Z644 6),Z3293,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1303,Z4167,Z1303,Z1303⟩,(R Z1876 u5 5),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z802 1),Z3517,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1483,(R u120 Z2049 120),Z2656⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2821,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4039,Z1003,Z1003⟩,Z1628,Z2281⟩,⟨⟨Z538,Z3052,Z538,Z538⟩,⟨(R u71 Z1155 71),Z4108,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2420⟩,⟨⟨(R u7 Z695 7),(R u120 Z3310 120),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1391,(R u6 Z1912 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z847,Z3610,Z847,Z847⟩,Z1506,Z2124,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2844,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z4056,Z1045,Z1045⟩,(R u1 Z1656 1),Z2331⟩,⟨⟨Z569,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z569,Z569⟩,⟨(R u120 Z1204 120),Z4126,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1800,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z732 71),Z3376,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1422 u91 91),Z1958,(R Z2592 u122 122)⟩,⟨⟨Z880,Z3689,Z880,Z880⟩,Z1526,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2707⟩⟩,⟨⟨⟨Z448,(R u120 Z2895 120),Z448,Z448⟩,⟨(R u6 Z1076 6),(R (R Z4074 u27 27) u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2353⟩,⟨⟨Z610,(R (R (R Z3237 u59 59) u61 61) u191 191),Z610,Z610⟩,⟨Z1269,Z4145,Z1269,Z1269⟩,Z1839,Z2486⟩,⟨⟨Z771,Z3430,Z771,Z771⟩,Z1457,(R u71 Z1999 71),Z2633⟩,⟨⟨Z928,Z3816,Z928,Z928⟩,Z1562,(R Z2220 u105 105),Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2762,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z949 u67 67) u91 91),Z3825,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1575,Z2252⟩,⟨⟨Z457,(R u120 Z2900 120),Z457,Z457⟩,⟨(R u70 Z1091 70),Z4079,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1718 u2 2),Z2384⟩,⟨⟨Z619,Z3254,Z619,Z619⟩,⟨Z1286,Z4151,Z1286,Z1286⟩,Z1847,(R u57 Z2496 57)⟩,⟨⟨Z781,Z3469,Z781,Z781⟩,Z1466,Z2005,Z2641⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2792 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z4027,Z988,Z988⟩,Z1616,Z2268⟩,⟨⟨Z504,(R u121 Z2936 121),Z504,Z504⟩,⟨(R u7 Z1127 7),Z4096,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2406⟩,⟨⟨(R u6 Z653 6),(R u120 Z3298 120),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1317 u122 122),Z1886,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z821 65),Z3545,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,(R u57 Z2070 57),Z2667⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z2831 u56 56),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z554,Z3095,Z554,Z554⟩,⟨Z1174,Z4114,Z1174,Z1174⟩,Z1780,Z2427⟩,⟨⟨(R u7 Z704 7),Z3320,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1400 u27 27),(R u6 Z1921 6),Z2571⟩,⟨⟨Z858,Z3635,Z858,Z858⟩,Z1512,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2689⟩⟩,⟨⟨⟨Z424,Z2850,Z424,Z424⟩,⟨(R Z1055 u69 69),Z4062,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1676 65),Z2336⟩,⟨⟨Z577,(R (R Z3206 u122 122) u125 125),Z577,Z577⟩,⟨(R u57 Z1225 57),Z4132,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1825 u44 44) u164 164),Z2466⟩,⟨⟨Z746,Z3385,Z746,Z746⟩,Z1428,(R u7 Z1971 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z892 u66 66),Z3742,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1532,Z2201,(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2777 u56 56),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z958,Z4015,Z958,Z958⟩,(R Z1583 u91 91),Z2256⟩,⟨⟨Z466,(R u120 Z2904 120),Z466,Z466⟩,⟨(R u70 Z1099 70),Z4083,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,Z2388⟩,⟨⟨(R Z628 u69 69),(R Z3258 u125 125),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4156,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1851,(R u57 Z2503 57)⟩,⟨⟨(R Z789 u72 72),Z3488,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1476 u125 125),(R (R Z2034 u8 8) u56 56),Z2645⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2797,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4032,Z995,Z995⟩,Z1620,Z2272⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u121 Z3026 121),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1142 71),Z4101,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,Z2412⟩,⟨⟨(R u70 Z670 70),Z3302,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1321 u122 122),Z1895,Z2545⟩,⟨⟨(R u65 Z830 65),Z3553,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1494,(R u57 Z2078 57),Z2677⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u120 Z2836 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z4049,Z1032,Z1032⟩,Z1640,Z2317⟩,⟨⟨Z562,(R Z3100 u122 122),Z562,Z562⟩,⟨Z1191,Z4118,Z1191,Z1191⟩,Z1789,Z2432⟩,⟨⟨(R u71 Z720 71),Z3328,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,(R u70 Z1935 70),Z2579⟩,⟨⟨(R Z868 u2 2),Z3645,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1517,(R (R Z2165 u105 105) u110 110),Z2693⟩⟩,⟨⟨⟨Z433,(R u120 Z2888 120),Z433,Z433⟩,⟨(R u6 Z1063 6),(R (R Z4066 u27 27) u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1687 u105 105),Z2341⟩,⟨⟨Z590,(R (R Z3210 u110 110) u122 122),Z590,Z590⟩,⟨(R Z1237 u27 27),Z4137,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1829,Z2470⟩,⟨⟨Z755,Z3412,Z755,Z755⟩,Z1439,(R u7 Z1977 7),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z897 u66 66),Z3755,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1538,Z2206,Z2742⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u120 Z2783 120),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z976 u148 148),Z4019,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1590,Z2260⟩,⟨⟨(R Z472 u66 66),(R u120 Z2908 120),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1105,Z4088,Z1105,Z1105⟩,Z1731,Z2393⟩,⟨⟨(R u6 Z638 6),(R Z3263 u125 125),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1298,Z4161,Z1298,Z1298⟩,Z1869,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z795 1),Z3500,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1480 u125 125),(R u120 Z2043 120),Z2650⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2818,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4036,Z1000,Z1000⟩,Z1624,Z2276⟩,⟨⟨Z528,(R u121 Z3037 121),Z528,Z528⟩,⟨(R u71 Z1150 71),Z4105,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1768 u3 3),Z2416⟩,⟨⟨Z686,(R u120 Z3307 120),Z686,Z686⟩,Z1388,(R Z1904 u69 69),Z2553⟩,⟨⟨(R u65 Z837 65),Z3598,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1500,Z2086,Z2681⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u120 Z2840 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,(R u1 Z1650 1),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z566,Z3158,Z566,Z566⟩,⟨(R u120 Z1198 120),Z4123,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1797 u67 67),Z2437⟩,⟨⟨(R u71 Z727 71),Z3372,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,(R u70 Z1947 70),(R Z2588 u122 122)⟩,⟨⟨Z875,Z3666,Z875,Z875⟩,Z1522,(R (R Z2169 u110 110) u122 122),Z2703⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u120 Z2892 120),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1071 6),(R (R Z4070 u27 27) u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,Z2346⟩,⟨⟨(R Z602 u5 5),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1260 121),Z4141,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1836,(R Z2483 u110 110)⟩,⟨⟨(R Z763 u8 8),Z3424,(R Z763 u8 8),(R Z763 u8 8)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z1993 71),Z2628⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3810,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1550,(R Z2217 u105 105),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2787,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z980,Z4023,Z980,Z980⟩,(R (R Z1610 u64 64) u160 160),Z2264⟩,⟨⟨Z481,(R u57 Z2926 57),Z481,Z481⟩,⟨(R u7 Z1120 7),Z4092,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1742 u66 66),Z2398⟩,⟨⟨(R u6 Z647 6),Z3294,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1306,Z1880,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z804 1),Z3519,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,(R u120 Z2051 120),Z2657⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2823,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4040,Z1004,Z1004⟩,Z1629,Z2283⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3084,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u71 Z1156 71),Z4110,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2421⟩,⟨⟨(R u7 Z697 7),Z3313,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1392,(R u6 Z1914 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z849,Z3611,Z849,Z849⟩,Z1508,Z2126,(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2845,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,(R u1 Z1659 1),Z2332⟩,⟨⟨Z570,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z570,Z570⟩,⟨(R u120 Z1207 120),Z4127,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1806,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z735,Z3378,Z735,Z735⟩,(R Z1423 u91 91),(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨Z882,Z3690,Z882,Z882⟩,Z1528,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z450,(R u120 Z2896 120),Z450,Z450⟩,⟨(R u6 Z1077 6),(R (R Z4075 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2354⟩,⟨⟨Z612,Z3243,Z612,Z612⟩,⟨Z1274,Z4146,Z1274,Z1274⟩,Z1840,(R Z2487 u110 110)⟩,⟨⟨Z772,Z3441,Z772,Z772⟩,Z1459,(R u71 Z2000 71),Z2637⟩,⟨⟨Z931,Z3817,Z931,Z931⟩,Z1563,Z2221,Z2758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
