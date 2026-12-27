import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1941613) (lf 286739) (lf 286739)) (node (lf 95668787273890) (lf 3440961) (lf 95668787273890) (lf 95668787273890)) (lf 4362592287) (lf 9076770979996205891734)) (node (node (lf 117110136283283) (lf 131407411994831) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315365933) (lf 3178857) (lf 7315365933) (lf 7315365933)) (lf 55530505150531) (lf 15101239501)) (node (node (lf 102814874558611) (lf 1153058410315186392) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840803) (lf 119858042454056) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 1859683)) (node (node (lf 123705863954585) (lf 3244303) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576115739) (lf 123159664394326) (lf 34638576115739) (lf 34638576115739)) (lf 15101206735) (lf 131407143297191))) (node (node (node (lf 147339658756124) (lf 68726792429613) (lf 147339658756124) (lf 147339658756124)) (node (lf 89464347790445215167578120) (lf 3342667) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738221944865) (lf 12691900403601495457816)) (node (node (lf 118207768879251) (lf 141303419363565) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 3457393) (lf 7449485359) (lf 7449485359)) (lf 1026937276964839618) (lf 53332690034719)) (node (node (lf 4093911069) (lf 140754468831420) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782372) (lf 126455917625396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 15504007363)) (node (node (lf 3422871587) (lf 3244315) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844155546) (lf 128657893703776) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107586627) (lf 62129454227497))) (node (node (node (lf 3422724115) (lf 139104396091597) (lf 3422724115) (lf 3422724115)) (node (lf 101716705222793) (lf 3424599) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728433) (lf 136903762026649)) (node (node (lf 84628054252200188107210760) (lf 8892402629997261095088) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16040583343) (lf 3539321) (lf 16040583343) (lf 16040583343)) (lf 1035945575865442498) (lf 123710025162911)) (node (node (lf 4228128799) (lf 141303956119745) (lf 4228128799) (lf 4228128799)) (node (lf 846777897163456660) (lf 2064508) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 13134568224772871192612)) (node (node (lf 55528894275619) (lf 3424553) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311917) (lf 136355548954736) (lf 68723839311917) (lf 68723839311917)) (lf 46734814781461) (lf 16175145189))) (node (node (node (lf 1220629) (lf 62129856897071) (lf 1220629) (lf 1220629)) (node (lf 129204227498147) (lf 3490145) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 14698569931)) (node (node (lf 6789122479188201341064) (lf 16712130775) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 116558433779736) (lf 106114751783081) (lf 106114751783081)) (lf 15638143185) (lf 1585320401054597152)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280873) (lf 125357211287616) (lf 136901614280873) (lf 136901614280873)) (lf 16040730831) (lf 61029942616163)) (node (node (lf 125906229502117) (lf 3473717) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 52232641470535) (lf 58830516477995)))) (node (node (node (node (lf 1335443) (lf 62129722712109) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 3178821) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 53332287348821)) (node (node (lf 117110136348821) (lf 1080995317913600174) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218155) (lf 3441003) (lf 15906218155) (lf 15906218155)) (lf 1459221259950268482) (lf 16980385949)) (node (node (lf 120407194820755) (lf 9445854497302006923448) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148170915) (lf 128654135607336) (lf 12148170915) (lf 12148170915)) (lf 129206509478091) (lf 6778806307)) (node (node (lf 123708011454621) (lf 3490067) (lf 123708011454621) (lf 123708011454621)) (node (lf 11584834534455803985946) (lf 131955757547606) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16174948557) (lf 8781695141208057757862))) (node (node (node (lf 13691617436) (lf 132507057873125) (lf 13691617436) (lf 13691617436)) (node (lf 97318121824421) (lf 3244369) (lf 97318121824421) (lf 97318121824421)) (lf 11806208974138999439392) (lf 119311441764505)) (node (node (lf 117657945956498) (lf 132507192074417) (lf 117657945956498) (lf 117657945956498)) (node (lf 4228243495) (lf 3391859) (lf 4228243495) (lf 4228243495)) (lf 1468220762757849154) (lf 6510338079)) (node (node (lf 10537361557) (lf 770110) (lf 10537361557) (lf 10537361557)) (node (lf 11363464596172608667668) (lf 138550545711156) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 8634112179769926238370)) (node (node (lf 11476967587) (lf 3178785) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026805) (lf 126459138850916) (lf 35738222026805) (lf 35738222026805)) (lf 14698586323) (lf 13282196226605860044840))) (node (node (node (lf 3422773267) (lf 9298240007368016167116) (lf 3422773267) (lf 3422773267)) (node (lf 8560118005452542083208) (lf 3178841) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197630113) (lf 16711884953)) (node (node (lf 101715094462613) (lf 811091) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688745) (lf 3391869) (lf 62125695688745) (lf 62125695688745)) (lf 13356277897) (lf 1008928926708973726)) (node (node (lf 6375596059) (lf 1157563659344150720) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023605) (lf 119859250413626) (lf 66524816023605) (lf 66524816023605)) (lf 5436465223) (lf 130307497681061)) (node (node (lf 55528894341157) (lf 3195179) (lf 55528894341157) (lf 55528894341157)) (lf 95507501207548606221221916) (lf 12544182333624451366932) (lf 15638241449))) (node (node (node (lf 46731190509587) (lf 61030076833871) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167022243) (lf 3228003) (lf 129205167022243) (lf 129205167022243)) (lf 97322144410151951708749891) (lf 122610245066907)) (node (node (lf 7969822190145161576584) (lf 206716307046488) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030833321) (lf 125354526933016) (lf 132503030833321) (lf 132503030833321)) (lf 972891882010476680) (lf 123710025179345)) (node (node (lf 53328528793625) (lf 3383707) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184537) (lf 136352327729216) (lf 136902151184537) (lf 136902151184537)) (lf 14966972615) (lf 13208364209916567371814)) (node (node (lf 1026919682631049378) (lf 3391803) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139101174472861) (lf 12617969311018801217558) (lf 13355938164155175485482)))) (node (node (node (node (lf 1122313) (lf 68726792478797) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 3162439) (lf 31339370061861) (lf 31339370061861)) (lf 105565935485086) (lf 53332287348761)) (node (node (lf 954862087519273109) (lf 62129856946281) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12684992677) (lf 3309933) (lf 12684992677) (lf 12684992677)) (lf 15369543875) (lf 1008926177527169180)) (node (node (lf 981871590655615122) (lf 208915598770236) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 837768498751226002) (lf 1474612) (lf 837768498751226002) (lf 837768498751226002)) (lf 120410416439491) (lf 7181459523)) (node (node (lf 1008911880453079196) (lf 3162391) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 105016045559979) (lf 125358956118106) (lf 105016045559979) (lf 105016045559979)) (lf 1728595) (lf 1908841))) (node (node (node (lf 148439304618014) (lf 139104127639781) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716705222823) (lf 3375445) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389089) (lf 16711885015)) (node (node (lf 18143619768341) (lf 141303419347153) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 3539315) (lf 11879702695) (lf 11879702695)) (lf 15503777987) (lf 6376087583)) (node (node (lf 12684894365) (lf 141304224751857) (lf 12684894365) (lf 12684894365)) (node (lf 103916265447589) (lf 1753174) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 59930162520133)) (node (node (lf 12013854883) (lf 3457315) (lf 12013854883) (lf 12013854883)) (node (lf 33539064504365) (lf 138553766936676) (lf 33539064504365) (lf 33539064504365)) (lf 14430134467) (lf 128108608659625))) (node (node (node (lf 12013707411) (lf 9298226494919463764140) (lf 12013707411) (lf 12013707411)) (node (lf 32438613270563) (lf 3391835) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933595480224) (lf 1558297154224275530)) (node (node (lf 101715094462601) (lf 2023651) (lf 101715094462601) (lf 101715094462601)) (node (lf 62126769446957) (lf 3506557) (lf 62126769446957) (lf 62126769446957)) (lf 15638143175) (lf 1843297)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (node (lf 35737953443865) (lf 128655343566906) (lf 35737953443865) (lf 35737953443865)) (lf 6375989323) (lf 128108474179749)) (node (node (lf 99517145063587) (lf 3211569) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 117112149942421) (lf 16712016041))) (node (node (node (lf 46732801155093) (lf 7449927759) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944579064422562) (lf 3457381) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 15101288653)) (node (node (lf 50031738740763) (lf 1693419987324829752) (lf 50031738740763) (lf 50031738740763)) (node (lf 1080961229026328744) (lf 136349643374616) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1044953874766004360) (lf 141302345490593)) (node (node (lf 53330676293661) (lf 3178765) (lf 53330676293661) (lf 53330676293661)) (node (lf 1116994424494424216) (lf 123159530176596) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1712209) (lf 128108608643271)) (node (node (lf 56628003282983) (lf 3277117) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697964) (lf 122610110881991) (lf 131407411962059)))) (node (node (node (node (lf 11275534473) (lf 62129722662957) (lf 11275534473) (lf 11275534473)) (node (lf 57727112224777) (lf 3162443) (lf 57727112224777) (lf 57727112224777)) (lf 35738356260897) (lf 66526426865689)) (node (node (lf 1252017190694215698) (lf 13577312605488510992432) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1433647) (lf 3309935) (lf 1433647) (lf 1433647)) (lf 14295867589) (lf 1135030265628426396)) (node (node (lf 2214830107) (lf 17249050861) (lf 2214830107) (lf 2214830107)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (lf 981897982156300482) (lf 15772459235)) (node (node (lf 2885984291) (lf 3490073) (lf 2885984291) (lf 2885984291)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (lf 5704933395) (lf 66528037642343))) (node (node (node (lf 13825851550) (lf 139104127639725) (lf 13825851550) (lf 13825851550)) (node (lf 128104984289445) (lf 3490133) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171377) (lf 136904298930389)) (node (node (lf 48930482233365) (lf 132506789224625) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819226795) (lf 3424633) (lf 12819226795) (lf 12819226795)) (lf 118211393151171) (lf 123710025195735)) (node (node (lf 1548445) (lf 141304224686273) (lf 1548445) (lf 1548445)) (node (lf 846777897163571364) (lf 1884262) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432133) (lf 59930162274341)) (node (node (lf 8338730055520019054755) (lf 3211559) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860061) (lf 138553901154406) (lf 68723570860061) (lf 68723570860061)) (lf 8043744303020015894674) (lf 16712016103))) (node (node (node (lf 14161207443) (lf 7584211051) (lf 14161207443) (lf 14161207443)) (node (lf 10994736881380318609451) (lf 3342687) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 4765294659) (lf 12765570287405265141786)) (node (node (lf 119307817394325) (lf 1859763) (lf 119307817394325) (lf 119307817394325)) (node (lf 11216124835161333678124) (lf 98966247473176) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 15638077637) (lf 1585320401457315920)) (node (node (lf 12819095707) (lf 3260675) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703145) (lf 116561118134336) (lf 106115288703145) (lf 106115288703145)) (lf 7449862223) (lf 1044961022799544484)) (node (node (lf 125906229436579) (lf 3195187) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 972894631594852500) (lf 61030211084363))) (node (node (node (lf 86321931657363) (lf 132507192090831) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 3408231) (lf 3288703013) (lf 3288703013)) (lf 15235375299) (lf 16980336853)) (node (node (lf 10404369013426501148690) (lf 136905775456441) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (lf 58829979623499) (lf 15101206689)) (node (node (lf 10625756967207516225564) (lf 3293453) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 34638710399019) (lf 131955623329876) (lf 34638710399019) (lf 34638710399019)) (lf 1513262256791076940) (lf 135805324288167)) (node (node (lf 96218610196643) (lf 3309887) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808193998979228) (lf 135804116066455) (lf 1071986469458690218))))) (node (node (node (node (node (lf 548883) (lf 62129722712165) (lf 548883) (lf 548883)) (node (lf 126455112851618) (lf 3522881) (lf 126455112851618) (lf 126455112851618)) (lf 4228341807) (lf 9076798002144061472918)) (node (node (lf 99516339658901) (lf 131407411994799) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 3309929) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 16980386005)) (node (node (lf 120407060603027) (lf 1153058410315186360) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840787) (lf 123156577386536) (lf 3959840787) (lf 3959840787)) (lf 12175328519692063703115) (lf 6913040483)) (node (node (lf 123708011454623) (lf 3260687) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576050203) (lf 125358687682646) (lf 34638576050203) (lf 34638576050203)) (lf 16174948559) (lf 135805189808295))) (node (node (node (lf 1417373) (lf 110016382146554406048989228) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 3457357) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779568176) (lf 12691900407449987498008)) (node (node (lf 118208171548823) (lf 132507192107217) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 3482023) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 6510338135)) (node (node (lf 4093878293) (lf 7449862207) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608782356) (lf 128654940913716) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 15504007331)) (node (node (lf 6644129827) (lf 3277083) (lf 6644129827) (lf 6644129827)) (node (lf 846779546229620890) (lf 131956428636256) (lf 846779546229620890) (lf 846779546229620890)) (lf 6107586579) (lf 66527500738601))) (node (node (node (lf 5570207763) (lf 139104396091565) (lf 5570207763) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 3473751) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728417) (lf 16711950553)) (node (node (lf 84628054252200188107194376) (lf 9445818464107209818288) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8781505959783715651750) (lf 3187075) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027382981) (lf 122610245099727)) (node (node (lf 6375612447) (lf 141303419248833) (lf 6375612447) (lf 6375612447)) (node (lf 1515577) (lf 105565599039546) (lf 1515577) (lf 1515577)) (lf 1941709) (lf 13134568226422339960868)) (node (node (lf 29140078370853) (lf 3457321) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311901) (lf 138554572243056) (lf 68723839311901) (lf 68723839311901)) (lf 48933972254741) (lf 132506789388457))) (node (node (node (lf 29138736029715) (lf 7584211023) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167038635) (lf 3514795) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 14698569883)) (node (node (lf 7969714099905612644488) (lf 16577781975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849705) (lf 117657945423896) (lf 132503030849705) (lf 132503030849705)) (lf 15638077577) (lf 15101321433)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280857) (lf 126456722931776) (lf 136901614280857) (lf 136901614280857)) (lf 13893198023) (lf 61029942616135)) (node (node (lf 810742502202319010) (lf 3506485) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557138589) (lf 52232641372183) (lf 13355938164705535475786)))) (node (node (node (node (lf 1597587) (lf 68726792478821) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 3195205) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 66526426882133)) (node (node (lf 810733705035423890) (lf 1080995317645164718) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879686309) (lf 3457387) (lf 11879686309) (lf 11879686309)) (lf 1459221260487139394) (lf 16980287693)) (node (node (lf 120409073901723) (lf 1153058409375531192) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148170899) (lf 131952670539816) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 7181492323)) (node (node (lf 123708011454617) (lf 3178773) (lf 123708011454617) (lf 123708011454617)) (node (lf 11584825526706189451290) (lf 136353804124246) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 132506252353741) (lf 9076843046387410583718))) (node (node (node (lf 385055) (lf 139104396091627) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 3342673) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 15101272279)) (node (node (lf 117658348617879) (lf 141303419363537) (lf 117658348617879) (lf 117658348617879)) (node (lf 7449468967) (lf 3424627) (lf 7449468967) (lf 7449468967)) (lf 1468229558850871362) (lf 6376087639)) (node (node (lf 12684861595) (lf 7382745150) (lf 12684861595) (lf 12684861595)) (node (lf 103915996995749) (lf 1523770) (lf 103915996995749) (lf 103915996995749)) (lf 7315529805) (lf 1876069)) (node (node (lf 12013838499) (lf 3211553) (lf 12013838499) (lf 12013838499)) (node (lf 35738222026797) (lf 128658162139236) (lf 35738222026797) (lf 35738222026797)) (lf 14295916739) (lf 132506789404901))) (node (node (node (lf 82814444134824463330082835) (lf 9298240007368016167084) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118009301034123400) (lf 3227993) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 9150593986187843240088)) (node (node (lf 119307280507029) (lf 811059) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446959) (lf 3416479) (lf 62126769446959) (lf 62126769446959)) (lf 14564335815) (lf 1008928926708908190)) (node (node (lf 4228112407) (lf 1157563658807279808) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 123157785346106) (lf 31339638497305) (lf 31339638497305)) (lf 6376005711) (lf 125909316706469)) (node (node (lf 10773132750418941878306) (lf 3260715) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 95509714830349899919622172) (lf 1531270608053633044) (lf 16712081641))) (node (node (node (lf 46732801122323) (lf 61030076833839) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 3375461) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 120410684874907)) (node (node (lf 7969822190145161560200) (lf 206716307046456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607917) (lf 126454038577176) (lf 132504104607917) (lf 132504104607917)) (lf 1044949476048404616) (lf 123710025179297)) (node (node (lf 53330676293663) (lf 3178761) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614182553) (lf 138551351017536) (lf 136901614182553) (lf 136901614182553)) (lf 16040714439) (lf 13208337187768711561254)) (node (node (lf 1026919682631073957) (lf 3440955) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100905971885) (lf 12617996333166656798742) (lf 131407546245323)))) (node (node (node (node (lf 17716936713) (lf 68726792478765) (lf 17716936713) (lf 17716936713)) (node (lf 26940786647049) (lf 3211591) (lf 26940786647049) (lf 26940786647049)) (lf 105015844126878) (lf 66526426882073)) (node (node (lf 1237015) (lf 62129856946257) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 3342701) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 1135030266031145116)) (node (node (lf 981886983952629915) (lf 25502392380) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 7181459491)) (node (node (lf 1008911880453062808) (lf 3227927) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 105016045559963) (lf 126458467762266) (lf 105016045559963) (lf 105016045559963)) (lf 5839167571) (lf 62129454243941))) (node (node (node (lf 1433759) (lf 130307900350669) (lf 1433759) (lf 1433759)) (node (lf 101716168335497) (lf 3391829) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744825) (lf 14564384921)) (node (node (lf 18143619768329) (lf 141303419347121) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243183) (lf 3252619) (lf 12819243183) (lf 12819243183)) (lf 14430101703) (lf 6376054863)) (node (node (lf 1319069) (lf 141304224751841) (lf 1319069) (lf 1319069)) (node (lf 103916265447573) (lf 1785946) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 55531981545509)) (node (node (lf 15235080355) (lf 3522851) (lf 15235080355) (lf 15235080355)) (node (lf 33539064504349) (lf 128658296356966) (lf 33539064504349) (lf 33539064504349)) (lf 14430134419) (lf 136905372803303))) (node (node (node (lf 14161191059) (lf 9298240007367613317292) (lf 14161191059) (lf 14161191059)) (node (lf 58827831861283) (lf 3440987) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 1558297154224275482)) (node (node (lf 119309428007063) (lf 2023635) (lf 119309428007063) (lf 119309428007063)) (node (lf 62126769446953) (lf 3539325) (lf 62126769446953) (lf 62126769446953)) (lf 14564253833) (lf 53332690018385)) (node (node (lf 12819112095) (lf 3195139) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023593) (lf 131953878499386) (lf 66524816023593) (lf 66524816023593)) (lf 7449731147) (lf 130307497435301)) (node (node (lf 125905424130211) (lf 3244337) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187741) (lf 14564368581) (lf 9150666052579048063144))) (node (node (node (lf 46732801187861) (lf 7449927727) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417261) (lf 3506533) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 16980386011)) (node (node (lf 50031738707987) (lf 141303956300009) (lf 50031738707987) (lf 50031738707987)) (node (lf 1080969475564880044) (lf 138548666662936) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1663051) (lf 15101272273)) (node (node (lf 53330676293657) (lf 3195149) (lf 53330676293657) (lf 53330676293657)) (node (lf 1116998273120665752) (lf 125358553464916) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 53331750412365) (lf 135805726957799)) (node (node (lf 56628003266595) (lf 3162431) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401697948) (lf 122610110881943) (lf 131407411765419)))) (node (node (node (node (lf 368669) (lf 68727060930637) (lf 368669) (lf 368669)) (node (lf 57728186064937) (lf 3195211) (lf 57728186064937) (lf 57728186064937)) (lf 35738356228129) (lf 66526963769369)) (node (node (lf 10256777031044749778962) (lf 13577312605488510795824) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3288719403) (lf 3375473) (lf 3288719403) (lf 3288719403)) (lf 15369609413) (lf 1826911)) (node (node (lf 1946378261) (lf 141304224653501) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286613) (lf 119858847760436) (lf 33538930286613) (lf 33538930286613)) (lf 1053955576194228418) (lf 15369789635)) (node (node (lf 3422855203) (lf 3522841) (lf 3422855203) (lf 3422855203)) (node (lf 102816351084699) (lf 138553095848026) (lf 102816351084699) (lf 102816351084699)) (lf 6107619411) (lf 62129454243881))) (node (node (node (lf 1204243) (lf 139104396091621) (lf 1204243) (lf 1204243)) (node (lf 101716168319113) (lf 3539285) (lf 101716168319113) (lf 101716168319113)) (lf 106115557171361) (lf 123709622493337)) (node (node (lf 48929945329673) (lf 141303419117745) (lf 48929945329673) (lf 48929945329673)) (node (lf 16040452267) (lf 3449251) (lf 16040452267) (lf 16040452267)) (lf 127007486173379) (lf 123710025195727)) (node (node (lf 1302559) (lf 141304224555201) (lf 1302559) (lf 1302559)) (node (lf 846777897163571348) (lf 1917034) (lf 846777897163571348) (lf 846777897163571348)) (lf 1712333) (lf 13134568226422340206660)) (node (node (lf 1351717) (lf 3227943) (lf 1351717) (lf 1351717)) (node (lf 35738221977645) (lf 131957099724906) (lf 35738221977645) (lf 35738221977645)) (lf 1744981) (lf 136904835915945))) (node (node (node (lf 12013756563) (lf 62129856929871) (lf 12013756563) (lf 12013756563)) (node (lf 102816082665643) (lf 3375457) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 14967070931)) (node (node (lf 101715094446217) (lf 1728691) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318524526761) (lf 1245208) (lf 97318524526761) (lf 97318524526761)) (lf 14027366537) (lf 1585320401457315872)) (node (node (lf 14966579355) (lf 3326211) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703129) (lf 117660629778496) (lf 106115288703129) (lf 106115288703129)) (lf 14027448523) (lf 1062975421309026468)) (node (node (lf 99517413531813) (lf 3375413) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 1761367) (lf 59930565173323))) (node (node (node (lf 99516071190675) (lf 132507192090799) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094042157) (lf 3424615) (lf 4094042157) (lf 4094042157)) (lf 8338874188302428700867) (lf 14698586269)) (node (node (lf 87421711769747) (lf 136905775325369) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959857203) (lf 105564391079976) (lf 3959857203) (lf 3959857203)) (lf 58829979639883) (lf 17248821409)) (node (node (lf 106113677910173) (lf 3326221) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638710399003) (lf 136353669906516) (lf 34638710399003) (lf 34638710399003)) (lf 1513271052884099148) (lf 127008828350631)) (node (node (lf 127004935774371) (lf 3350935) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 9076798002144061571270) (lf 1071986469458493610))))) (node (node (node (node (node (lf 548899) (lf 68727060930667) (lf 548899) (lf 548899)) (node (lf 126455515512999) (lf 3547567) (lf 126455515512999) (lf 126455515512999)) (lf 4228341791) (lf 9076798001593970114710)) (node (node (lf 117108525703317) (lf 1080995317913796814) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 3359083) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 15101239453)) (node (node (lf 120409073885339) (lf 1153058410315055288) (lf 120409073885339) (lf 120409073885339)) (node (lf 11289668610479358230546) (lf 125355600674856) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 113813212455107) (lf 7181475939)) (node (node (lf 106113677893785) (lf 3293455) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834534455804051498) (lf 126458199326806) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 132506252353743) (lf 9076870068535266394310))) (node (node (node (lf 1679517) (lf 110016824881924623630434348) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 3178833) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568160) (lf 14564384981)) (node (node (lf 118208171532435) (lf 132507192107185) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243499) (lf 3506545) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 53332690001951)) (node (node (lf 10478020867438799962132) (lf 901214) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11363446580124630417428) (lf 131953475846196) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 15772442819)) (node (node (lf 87650737709102135901454371) (lf 3440925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 855786745484361882) (lf 136354475212896) (lf 855786745484361882) (lf 855786745484361882)) (lf 102157552558725185994768402) (lf 66528037642281))) (node (node (node (lf 1812127763) (lf 139104127590605) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123428) (lf 3490135) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115288670369) (lf 15101272217)) (node (node (lf 88520954929301) (lf 9445818464106941382832) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 3219847) (lf 1450033) (lf 1450033)) (lf 14564253893) (lf 122610245099679)) (node (node (lf 2080595991) (lf 1157563659344281824) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542185) (lf 116560715481146) (lf 35737953542185) (lf 35737953542185)) (lf 1695823) (lf 130307766132963)) (node (node (lf 55528357437477) (lf 3522857) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810925) (lf 138555109113976) (lf 68723570810925) (lf 68723570810925)) (lf 1531272257522516036) (lf 16712016101))) (node (node (node (lf 46730922074131) (lf 7584210991) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816082649251) (lf 3539297) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 14698504347)) (node (node (lf 7969822190145161576596) (lf 136356019618006) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607919) (lf 119856968712216) (lf 132504104607919) (lf 132504104607919)) (lf 15638143113) (lf 15101321425)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (node (lf 106115288604825) (lf 128655746220096) (lf 106115288604825) (lf 106115288604825)) (lf 14966972619) (lf 61029808365639)) (node (node (lf 1026915284316102818) (lf 3522869) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472885) (lf 12617996333166656897094) (lf 13355938164705535475754)))) (node (node (node (node (lf 1597603) (lf 59930565189709) (lf 1597603) (lf 1597603)) (node (lf 31338833174565) (lf 3227973) (lf 31338833174565) (lf 31338833174565)) (lf 105565935583406) (lf 48934106603545)) (node (node (lf 954848893111279762) (lf 1076488969238724782) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12685025453) (lf 3178861) (lf 12685025453) (lf 12685025453)) (lf 13758931139) (lf 16980287645)) (node (node (lf 120409073868947) (lf 2072701) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824099) (lf 136350717116456) (lf 12550824099) (lf 12550824099)) (lf 129206375243971) (lf 6913024067)) (node (node (lf 864779649745649816) (lf 3227925) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11584834533905444192282) (lf 138552827412566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16175079633) (lf 9076870068535266164902))) (node (node (node (lf 647199) (lf 132507057873101) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 3162451) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 136904298930391)) (node (node (lf 117658348609682) (lf 141303419363505) (lf 117658348609682) (lf 117658348609682)) (node (lf 7449600047) (lf 3473779) (lf 7449600047) (lf 7449600047)) (lf 13893165251) (lf 52232909938719)) (node (node (lf 1286299) (lf 7382745150) (lf 1286299) (lf 1286299)) (node (lf 103915996995733) (lf 1572928) (lf 103915996995733) (lf 103915996995733)) (lf 7315497029) (lf 59930430972003)) (node (node (lf 15235063971) (lf 3277089) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026781) (lf 131956697071716) (lf 35738222026781) (lf 35738222026781)) (lf 14295916691) (lf 136904835916005))) (node (node (node (lf 10134659219) (lf 8855504637150434525356) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034107016) (lf 3277145) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 1794139)) (node (node (lf 101715631349911) (lf 679987) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737416605737) (lf 3441021) (lf 35737416605737) (lf 35737416605737)) (lf 15638077639) (lf 1008928926440472734)) (node (node (lf 6375858207) (lf 1157561459784024256) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 125356808634426) (lf 66524279119913) (lf 66524279119913)) (lf 7449747535) (lf 130307766132933)) (node (node (lf 10773348923201055662114) (lf 3309867) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 95509714816837451367415836) (lf 1531272257522401300) (lf 136905372803241))) (node (node (node (lf 29139004497941) (lf 7449960527) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 3391845) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 999919527894007962)) (node (node (lf 1269787) (lf 206716306915384) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 128653061865496) (lf 132504104607913) (lf 132504104607913)) (lf 1044953874094915720) (lf 141302345490641)) (node (node (lf 35736342732825) (lf 3211529) (lf 35736342732825) (lf 35736342732825)) (node (lf 864792845361676440) (lf 117661971955796) (lf 864792845361676440) (lf 864792845361676440)) (lf 16040845519) (lf 13208364209916567142438)) (node (node (lf 1368103) (lf 3522875) (lf 1368103) (lf 1368103)) (lf 139100905971869) (lf 12617996332616565440534) (lf 131407546245291)))) (node (node (node (node (lf 17717067785) (lf 68727060930661) (lf 17717067785) (lf 17717067785)) (node (lf 57727649128485) (lf 3227975) (lf 57727649128485) (lf 57727649128485)) (lf 1581121) (lf 66526963769429)) (node (node (lf 47830433718291) (lf 62129856913489) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906349229) (lf 3162479) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 1135030266031079580)) (node (node (lf 981886983818403986) (lf 208915598770236) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638579237) (lf 105565196386356) (lf 31339638579237) (lf 31339638579237)) (lf 129207314800843) (lf 106993846205060452603936802)) (node (node (lf 1335331) (lf 3277079) (lf 1335331) (lf 1335331)) (node (lf 105015911276715) (lf 128657491050586) (lf 105015911276715) (lf 105015911276715)) (lf 6107603027) (lf 66527500755045))) (node (node (node (lf 1695903) (lf 130307900350637) (lf 1695903) (lf 1695903)) (node (lf 101716705222821) (lf 3424597) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 136903762043033)) (node (node (lf 18143619751945) (lf 132507057660081) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040468655) (lf 3375481) (lf 16040468655) (lf 16040468655)) (lf 15503843527) (lf 6376054815)) (node (node (lf 12684861589) (lf 141304224751809) (lf 12684861589) (lf 12684861589)) (node (lf 101716973625493) (lf 1835104) (lf 101716973625493) (lf 101716973625493)) (lf 1679563) (lf 59930430971973)) (node (node (lf 12013887651) (lf 3195173) (lf 12013887651) (lf 12013887651)) (node (lf 68723570860085) (lf 131956831289446) (lf 68723570860085) (lf 68723570860085)) (lf 14698569923) (lf 16175145191))) (node (node (node (lf 10403111059) (lf 1957999) (lf 10403111059) (lf 10403111059)) (node (lf 10994520702001000833058) (lf 3490139) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 1558297154224209946)) (node (node (lf 88520954912905) (lf 2023603) (lf 88520954912905) (lf 88520954912905)) (node (lf 11215908654132681343016) (lf 3383707) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15637995657) (lf 53332690018337)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023577) (lf 136351925076026) (lf 66524816023577) (lf 66524816023577)) (lf 6375989319) (lf 1062977070778040516)) (node (node (lf 99517413499043) (lf 3309873) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472891) (lf 14564368533) (lf 1925227))) (node (node (node (lf 10182836931263069331474) (lf 110620845065368920025317422) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703019) (lf 3539301) (lf 3288703019) (lf 3288703019)) (lf 14161600707) (lf 15101288605)) (node (node (lf 10404224882845128286226) (lf 141303956299993) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1080969475564880040) (lf 98967321215016) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 50032947060803) (lf 17248821465)) (node (node (lf 10625612834976808796184) (lf 3244301) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1531963) (lf 126458065109076) (lf 1531963) (lf 1531963)) (lf 62128917192783) (lf 131407277777095)) (node (node (lf 1324083581899038754) (lf 3211583) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9298023808194401632412) (lf 135804250415255) (lf 129207851638955)))) (node (node (node (node (lf 630813) (lf 68727060930605) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 3260747) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356162593) (lf 12691900407449987498068)) (node (node (lf 1252047977422446610) (lf 13577312605488242360368) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 3288719399) (lf 3408241) (lf 3288719399) (lf 3288719399)) (lf 15369674949) (lf 53332690034775)) (node (node (lf 4093878299) (lf 17249050813) (lf 4093878299) (lf 4093878299)) (node (lf 31339638464533) (lf 123157382692916) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173398221003) (lf 15369789603)) (node (node (lf 6644080675) (lf 3162395) (lf 6644080675) (lf 6644080675)) (node (lf 855787295844221098) (lf 125359358771296) (lf 855787295844221098) (lf 855787295844221098)) (lf 5839151171) (lf 66527500754985))) (node (node (node (lf 1543675923) (lf 132507057823949) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160357) (lf 3359063) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728441) (lf 16711885013)) (node (node (lf 84628054252200188107210772) (lf 9445818464107210014928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226791) (lf 3473785) (lf 12819226791) (lf 12819226791)) (lf 127008023044291) (lf 123710025195679)) (node (node (lf 2214846491) (lf 141303956250849) (lf 2214846491) (lf 2214846491)) (node (lf 828761849185206420) (lf 1966192) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906513101) (lf 13134568226422340206628)) (node (node (lf 29139809902627) (lf 3309863) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221977629) (lf 136355146301546) (lf 35738221977629) (lf 35738221977629)) (lf 48933972369477) (lf 15638257833))) (node (node (node (lf 14161240211) (lf 7584211047) (lf 14161240211) (lf 14161240211)) (node (lf 129204361732267) (lf 3408225) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 14967070923)) (node (node (lf 119309428007061) (lf 135255098540210) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751783085) (lf 102264782405656) (lf 106114751783085) (lf 106114751783085)) (lf 15638143173) (lf 1585320401457250336)) (node (node (lf 12819095703) (lf 3350935) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184565) (lf 119859653066816) (lf 136902151184565) (lf 136902151184565)) (lf 14027448519) (lf 1062977070777794724)) (node (node (lf 125905692598437) (lf 3391797) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 52232775721043) (lf 61030076801099))) (node (node (node (lf 117108257235091) (lf 132507192058063) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315267629) (lf 3457383) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 16980336845)) (node (node (lf 102815008792731) (lf 141303956185273) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557187619) (lf 116559507521576) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 141302345375905)) (node (node (lf 123705863954589) (lf 3162383) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064487963) (lf 138552693194836) (lf 33539064487963) (lf 33539064487963)) (lf 14027448525) (lf 135805726941383)) (node (node (lf 127005338443943) (lf 3375425) (lf 127005338443943) (lf 127005338443943)) (lf 4362592315) (lf 8191327264458147414166) (lf 1062978719843958954))))) (node (node (node (node (node (lf 141841429446674) (lf 62129722712141) (lf 141841429446674) (lf 141841429446674)) (node (lf 126455515504802) (lf 3457347) (lf 126455515504802) (lf 126455515504802)) (lf 11732417495893935505438) (lf 1777753)) (node (node (lf 117110136316053) (lf 1080995317913796782) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992683) (lf 3391851) (lf 12684992683) (lf 12684992683)) (lf 1459212463857246274) (lf 16980385997)) (node (node (lf 102815008776339) (lf 1121531562716496056) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550840499) (lf 126455112319016) (lf 12550840499) (lf 12550840499)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 123705863938201) (lf 3326223) (lf 123705863938201) (lf 123705863938201)) (node (lf 11584834534455804051482) (lf 128657222615126) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15101206733) (lf 9076870068535266394278))) (node (node (node (lf 1679533) (lf 110016824881924623227781164) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3211601) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238511067168) (lf 136903762043093)) (node (node (lf 86871620378770) (lf 141303419363561) (lf 86871620378770) (lf 86871620378770)) (node (lf 7449468971) (lf 3359091) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 6510338127)) (node (node (lf 10805813403) (lf 901182) (lf 10805813403) (lf 10805813403)) (node (lf 11363464594523139899412) (lf 136351522422836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 15772442787)) (node (node (lf 11208532131) (lf 3490077) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (lf 14430150867) (lf 13282196226605860044900))) (node (node (node (lf 3422740499) (lf 139104127590573) (lf 3422740499) (lf 3422740499)) (node (lf 8560081976655523119240) (lf 3539287) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695665) (lf 136904298930329)) (node (node (lf 84122774184073) (lf 9445818463007429755056) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 3375485) (lf 35737416622121) (lf 35737416622121)) (lf 15637995717) (lf 1008928926708973774)) (node (node (lf 4228112411) (lf 1157563659344281792) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542169) (lf 117660227125306) (lf 35737953542169) (lf 35737953542169)) (lf 5436465227) (lf 128108474425541)) (node (node (lf 55528894308389) (lf 3162411) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 1531272257522515988) (lf 136904835899561))) (node (node (node (lf 29139004465171) (lf 7449960551) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167055019) (lf 3195235) (lf 129205167055019) (lf 129205167055019)) (lf 6644392003) (lf 122610245066955)) (node (node (lf 7969822186296669536392) (lf 2039929) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751766697) (lf 123155503644696) (lf 106114751766697) (lf 106114751766697)) (lf 1044953874766020804) (lf 17248821471)) (node (node (lf 35736342749209) (lf 3547567) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184553) (lf 131954281152576) (lf 136902151184553) (lf 136902151184553)) (lf 16040714443) (lf 13208364209916567371846)) (node (node (lf 1026919682362613922) (lf 3359035) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139101174472877) (lf 12617996333166656897046) (lf 13355929156955920744490)))) (node (node (node (node (lf 13020446866) (lf 59930565189677) (lf 13020446866) (lf 13020446866)) (node (lf 31339370061863) (lf 3342661) (lf 31339370061863) (lf 31339370061863)) (lf 105565935583390) (lf 66526963769431)) (node (node (lf 954862087519248530) (lf 1974385) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 15906250925) (lf 3195245) (lf 15906250925) (lf 15906250925)) (lf 14295802051) (lf 1135030266031145164)) (node (node (lf 837756402579759250) (lf 25502392428) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824083) (lf 138549740404776) (lf 12550824083) (lf 12550824083)) (lf 129207314784459) (lf 6913024035)) (node (node (lf 1008894837821505688) (lf 3277077) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 105016045559987) (lf 123159932829786) (lf 105016045559987) (lf 105016045559987)) (lf 1080987069898670284) (lf 9076870067985174806694))) (node (node (node (lf 647215) (lf 132507057873069) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 3277139) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 123709622509721)) (node (node (lf 1253401) (lf 141303419347177) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 3506547) (lf 11879702699) (lf 11879702699)) (lf 14430036163) (lf 6376087631)) (node (node (lf 10805813397) (lf 7382745150) (lf 10805813397) (lf 10805813397)) (node (lf 99517816152213) (lf 1736788) (lf 99517816152213) (lf 99517816152213)) (lf 12249124497688531386436) (lf 57731139264549)) (node (node (lf 11476983971) (lf 3359011) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311931) (lf 136354743648356) (lf 68723839311931) (lf 68723839311931)) (lf 14698602707) (lf 15638257893))) (node (node (node (lf 10403094675) (lf 9298240007368015970476) (lf 10403094675) (lf 10403094675)) (node (lf 1400875) (lf 3359067) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 52232909905995)) (node (node (lf 119307817394327) (lf 203416228479026) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695672361) (lf 3473789) (lf 62125695672361) (lf 62125695672361)) (lf 14027382921) (lf 1004422578034032798)) (node (node (lf 10805829787) (lf 3162371) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 126456320278586) (lf 66524279119897) (lf 66524279119897)) (lf 5302214727) (lf 130307766132901)) (node (node (lf 95119098552483) (lf 3178801) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 14295916693) (lf 16175145129))) (node (node (node (lf 46731190542357) (lf 7449960495) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944578930204834) (lf 3424613) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14161584323) (lf 15101288661)) (node (node (lf 50031738724379) (lf 1693419987324829752) (lf 50031738724379) (lf 50031738724379)) (node (lf 864788446912544936) (lf 131951596797976) (lf 864788446912544936) (lf 864788446912544936)) (lf 1044953874766020744) (lf 123710025113761)) (node (node (lf 53328528777241) (lf 3227913) (lf 53328528777241) (lf 53328528777241)) (node (lf 1116998273120764072) (lf 119860995244116) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 8781650092566125297862) (lf 13208364209366475784230)) (node (node (lf 56627600613411) (lf 3178813) (lf 56627600613411) (lf 56627600613411)) (lf 7084401006900703232156) (lf 119311441748167) (lf 130307900137643)))) (node (node (node (node (lf 11342651529) (lf 62129722662989) (lf 11342651529) (lf 11342651529)) (node (lf 57728185999397) (lf 3342663) (lf 57728185999397) (lf 57728185999397)) (lf 35738356260921) (lf 53332287332377)) (node (node (lf 47830836387863) (lf 13577312605488510992464) (lf 47830836387863) (lf 47830836387863)) (node (lf 8707709976289488486564) (lf 3285391) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 1135026967093543068)) (node (node (lf 1286173) (lf 208915598770236) (lf 1286173) (lf 1286173)) (node (lf 33538661834773) (lf 116560312827956) (lf 33538661834773) (lf 33538661834773)) (lf 129207314768067) (lf 15504023779)) (node (node (lf 2617548835) (lf 3424537) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276699) (lf 131956025983066) (lf 105015911276699) (lf 105015911276699)) (lf 5704933443) (lf 57731273498665))) (node (node (node (lf 1695919) (lf 139104127639757) (lf 1695919) (lf 1695919)) (node (lf 97318121808009) (lf 3473749) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744801) (lf 15101272277)) (node (node (lf 31338296188949) (lf 141303419314353) (lf 31338296188949) (lf 31338296188949)) (node (lf 11745452199) (lf 3408249) (lf 11745452199) (lf 11745452199)) (lf 15503909063) (lf 105784551419033653416149022)) (node (node (lf 1286293) (lf 141304224686305) (lf 1286293) (lf 1286293)) (node (lf 103915996881045) (lf 1867876) (lf 103915996881045) (lf 103915996881045)) (lf 15906480331) (lf 57731139018789)) (node (node (lf 15235113123) (lf 3227941) (lf 15235113123) (lf 15235113123)) (node (lf 68723570860077) (lf 136354877866086) (lf 68723570860077) (lf 68723570860077)) (lf 14698569875) (lf 132506789404841))) (node (node (node (lf 12013723795) (lf 62129856929895) (lf 12013723795) (lf 12013723795)) (node (lf 10994736874783114616866) (lf 3318163) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 1558295504352788506)) (node (node (lf 101715631349909) (lf 1859795) (lf 101715631349909) (lf 101715631349909)) (node (lf 11216124826914795126824) (lf 92369177608216) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14564335813) (lf 53332689952801)) (node (node (lf 10671579287) (lf 3227907) (lf 10671579287) (lf 10671579287)) (node (lf 66524279021593) (lf 138550948364346) (lf 66524279021593) (lf 66524279021593)) (lf 7449731143) (lf 1062977070778040484)) (node (node (lf 125905692565667) (lf 3162419) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 14295802005) (lf 61030211084387))) (node (node (node (lf 10182981046451145187346) (lf 132507192090855) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3020251173) (lf 3359079) (lf 3020251173) (lf 3020251173)) (lf 15235342531) (lf 14698586317)) (node (node (lf 10404368998033204142098) (lf 141303956299961) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1080969475564863656) (lf 1376296) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 58829040083011) (lf 17248821457)) (node (node (lf 10625756950164884652056) (lf 3260685) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 34638710399027) (lf 128657088397396) (lf 34638710399027) (lf 34638710399027)) (lf 62128917192781) (lf 131407277777063)) (node (node (lf 1324114368627269666) (lf 3277119) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 9298010295745849426076) (lf 122609976533143) (lf 1071986469458690250)))) (node (node (node (node (lf 630829) (lf 68726792429645) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582308) (lf 3293515) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738222010401) (lf 12691792317210438565912)) (node (node (lf 87421443301523) (lf 13577312604388730732592) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 3441009) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 6510338139)) (node (node (lf 2214830101) (lf 16980484285) (lf 2214830101) (lf 2214830101)) (node (lf 33538661720085) (lf 125356405981236) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173263995074) (lf 15772475619)) (node (node (lf 2886000675) (lf 3195163) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844221082) (lf 126458870415456) (lf 855787295844221082) (lf 855787295844221082)) (lf 5839151123) (lf 66528037642341))) (node (node (node (lf 1812111379) (lf 132507057823917) (lf 1812111379) (lf 1812111379)) (node (lf 128104447385737) (lf 3408215) (lf 128104447385737) (lf 128104447385737)) (lf 106115557105825) (lf 14564368537)) (node (node (lf 84628054252196339615170568) (lf 9445818464107210014896) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16040452263) (lf 3506553) (lf 16040452263) (lf 16040452263)) (lf 127008023109831) (lf 123710025162959)) (node (node (lf 2214846487) (lf 141303956250817) (lf 2214846487) (lf 2214846487)) (node (lf 846776247694688404) (lf 2031736) (lf 846776247694688404) (lf 846776247694688404)) (lf 1679557) (lf 13134550210374361710628)) (node (node (lf 55528088969251) (lf 3326247) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311925) (lf 138554169589866) (lf 68723839311925) (lf 68723839311925)) (lf 48933972369429) (lf 136905372803301))) (node (node (node (lf 7748434236364146507923) (lf 62129856897103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102815948431523) (lf 3440993) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 14967070875)) (node (node (lf 101715631349897) (lf 16712130791) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849709) (lf 105563317338136) (lf 132503030849709) (lf 132503030849709)) (lf 15637979273) (lf 12986944728738332016672)) (node (node (lf 14966579351) (lf 3416479) (lf 14966579351) (lf 14966579351)) (node (lf 101716973658265) (lf 123158187999296) (lf 101716973658265) (lf 101716973658265)) (lf 14966989007) (lf 1892455)) (node (node (lf 125906229469349) (lf 3424565) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021021) (lf 52232775721031) (lf 61030076801067))) (node (node (node (lf 99516339626131) (lf 132507192058031) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009381) (lf 3539303) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 16980336797)) (node (node (lf 120407194837147) (lf 141303956054201) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187603) (lf 117659019165736) (lf 3557187603) (lf 3557187603)) (lf 12175256455500821782594) (lf 9445746397715736690848)) (node (node (lf 106113677910169) (lf 3211535) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576115755) (lf 119861129461846) (lf 34638576115755) (lf 34638576115755)) (lf 132505178595533) (lf 135805726941351)) (node (node (lf 127005338427555) (lf 3408193) (lf 127005338427555) (lf 127005338427555)) (lf 4362592303) (lf 9076798002144061571222) (lf 1071985919098699946))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc6794dd3806221d44c28a57153128665618a1887e711b429984a087e30fcc01183f09ba324e46e8868b194537464908dcf8d1a34726a1c58b1a85373602b80a699470fa46514dcb8a7a14e43aa4dc983fe1e2a6e3c5af0b4e1a5a6e2c87f03fe1e1a6e1c68719e224843448ca29b8314d428c4d83897e360a6dfc54300521a244284dbd91c6003425e8dbb8f0a36e63c5887f040136de3188643170136d629f84a09b6721fc4624db19b5236be4238c249b5b1c5c3ac4dab9b52210c6124da99242369e1f38c249b4b05440ae8450984b19fc6124a8592d22a1455387e30c9e233a6d1c365031603a26d0c6450dfd367e1f2833a9b3b12d43c24d9b8d363572624c87f1891366663a88c49b2f2af44754d5d90aa24924f2c9e51aba23aa6cac1331a39364e176844c9b2312443ac4d8f986a23a26c6c8c7056a22f24afc95f156e23a26c5c1d11b1307e41244d879a2a23a26c2c4b51b0721f43c24d8190021d526bfc01701d135f64788d7b992e2ada6bcc291005135de1b189049aeb325c2e64a3d92d228f42f24d738c92241a6b8c3fd1a11290655d8a409adf19244854c27984e17926b6cad5147935ae62f8a6a93ef00c42038983152e27da6b4c1df0f861d5a6b3c1df0f86359638c88290ead358e4c88ac31351348e2a58d229ac3175c19f4d5f896e13ba65fc359197d35764b38ac09ab70c1c1e783389ab30d64176844a930f29644aec03112ba261a6abc6a31a5d355646c87f89aa704343364a3394662b2c52e4d51821a0e926a7c83d005127164b389c493832aec4e04d4d8fa2241a6a5cd411225352641d8d47893a1d526a2c841118d350e41e88c69a3b210468e4d4197de277a69fcbef146934f642e8d3b8e061d9a69cc7030ed534de381885d0f261da269ac873124d34ce25b87849a631a7c697c85d124934b615e80389a57258452f4d298f662402693c9dd13fd349635386df1a4715344924d2190e2249268fc35d1209277656589dc94db2b2c5364d1d908600a24ccca631331346e4708c569a331f2c4804d17893a1d623b7c8670edd34564b08ab8933b2b0c4ce4d1395722aec5004d1182c21042687c9290ab2249a686c03101ee25fc4cfcac5133d342e1fd8d098d4624a2683c6ab1a0b0fec4944d0390c62492680c2ed08a533fe1ed839e99fb1aac4944cfb90ca249a67cc7c90ead33de24f802899eb164c2e449c3875e244a4b1c963138533ce36185150cd933c6423802899df12bc3004ced8f7633ae1b3890299d321c4673c6a71249339634d892499c7244c670cab719bf2b2c5644cdd92be2b244894cdb91c218b466cc9411201335e313890499ab21cc4974cd398ae189c2b4860099a30d744814ccf8c622402448c891121d33361b38ccb8fa23252664c7d11925331e34f8928998b32e43c24c6798ce088a661c6c50c09330634d8928997f0bb422a4cbd90aa1e1a65dc787197321544934cb787520e1265ac5170cd932ce49a8cb18fa2240a657c96713c932b63168c64994f329c5194cab8d3624ba654c9dd194f257c652cab711d9328e1f3802899432adc56589dd064925964b28a38993f24d44824a7194e22a8c51b4c9d864a326e51c8c9994c6278a64bcacb146532564708631120d324e1b08906992330ac4f04c8f8e1632364338766991721744934c898922003a643c767190b317c55a4c8395722aec54f49bb956626ea4f3c96913cd32062f28557124931fe25b8c6898cf319c4e14c7d8f8212742784c7b8f5a240263cc831124131de31e890098eb21544974c7386ba24fc4814c71896e1e2a637c981142b2acc50a4c6d8e16233a635c4a30ecd31a62d386250c01319e4b18abd11dd30ce61989dc98cb24f44804c639346272e54b89ca98c30bec1da832098bf2b5453b4c5d8a7e00a262dc7030e7931661f0802898af169c31385fe98ab0a6c12a4c5388b6149427f848914322b0c5044c518eb21d5c2a0883f005130f62b58c3c989f09a43ff4c4d8e0a200c3f24c4b83f61eec3c54c4990fa00e2623c8df11b93116382880b0fc5310e382880b17fa1f8c620cac7187f2b545424c3d858200e261dc7050fd130e642b8b9e986f096c1d04c3594da30ce5658ab694fb2a8c53e4bf597ea001a618c0610b8d30be09c839e985b120c39d4c2b92c629c2613cc27147930a64a98006984f25a45184c09800e07246044c258cfa00a2611c30d18430c3c0074c1f8ff21ffc14a8537005130763198600983725fc60cc021182f25544b94c1590ae1da2609c95100d6253e4a7800698231c9428b87fc981f1c94393800e981b01cc605c007181300844a78ac312e1301e3cf873c980b00c42bc8c0392fa2b0c5124837907220dc0144c01860e0f3c1cf4bff902a2ff61df891097f712dc2fd4bf9895a2fde288847a97eb00c44a98ac512fd2fce4bf803097e3243c5f7c96115992fb65538ad515692fae238846d0fed2fa60fd878a97cf1e644754be58f3e23aa5f1c0870bb12f863cc88e897bf077c3ac4bdd96421e645924bd997b22f3a5edc34916592f665e881df17af2cb45eac35315ed2f4e5ba879916f12f461a18339179f2cb41a48b10979b2f345d78bb70f262f025e6cbcd17521e645d64bcd8f2a1e7c5da4bcb9706183c5ce4bc997922f2c5b6860f16e12f2e30a860b17012f265bd8b8b0c122e925e3c1290051) (ReplayFast.packedGroup 6 0x2b144b9890f102620440104f9f84b60b0a7cec8331f37126c3ae4f9990661fdc29987549f2f056c1cf4f958b362db26cacd9512413e4e416882f00513e4613d827906413e3e41b89209f1b098c1ce497d92fa00c27c5c5090fed3e26144826c9f0f0f1c4894f858d5224a27c1c06d078e0c8a7c0cc231ef20e7a4bcc02114ae25e27bfc6ab0b3617927bec8c90e753dee68a88ea9ef3041c0074f77900a24427bac8bf0a7a23127b9c15508a53dc6470863512093c7e78f88969edf1a7c70d4f6d831211427b5c70316e5254e4a980069ed31d5424d86989ecf0b5460bc021182e27426aacd5507393d96010848712ea28365598a0c9ec7099c1ce4a0b958a282a7b0c3d5124135be3e88d6e9ebf200c5bb4f5d809e04a40474f5b835207a27acc01701c13d5e5ba8b791aae2dc27aac1b1035e0e727a9c85509461e127a8c0170c9203a27a7c85d16e92b265658ac912213d36142839c9e9738445b84f498d3e3d1e4338924980715ec60180309e8b3aa45b74f4384d20e722fec8d30bf93d064708d4c9e7f23844834f3d89221d5279dc1df1ab53aee1878eba9e731a6c2fd4f37895e17ea79ac5af11b93cae2518f2a9e67053c093818e9e63093c6264f2f83a63222796c47d1e5715c42744f29913206ec162824295371f344814a77953629da793c51308f53c962cd8b6e9e47250c2c688c49e43226478fc91119be2a7278ec49b0ea9353e1d2839d0256307a425c83f1a9d2126424802710953c6e16a803112fa273a508cac314213c6639e87430e0e121a78bc7a11c613c564938f1387fa2cb2788c02500462132787c5350051315e25a878a881f05740b08c56881b103c019840c9e1b2b3452f891302421b6a785c6b512513c26346868b00513c1e343868900513c1634f8e38847b08f411d84f09e0715242f24f01804a009c1f74eff8c1238b277ec79511d632143b54efb867a0ce409a808c9df32d441d78b649def1f347144ef59552233a779c1d30ead3bc63df875c9ddf0bec5954ee9838e3ba47324eed82ba1812775c7030e0a2eca4becac312f93ba664883209dcf11b428d4d6b8ece35ac39d4ee5826a347271ec8cf1c7a179254acac315293b8e018809913062a5c4ca4ee185f60c8276fc5c514e21cfa76ec0b11c493b6e405890e9db320044874ed78f261cea76acd3f0b8928d655d8a349da7377c2e24ed1912e3b3e7558a9c9d9b18447274a6f957629ba4cbcabb132d3b2e3fa866c9d93241448387cb129539ee40a8d3d1cf6243a75ac6251d693b1e31586fe9d8b020419d4e198016015470c4ec387f61142760c815121d3afe1b2844a9d572b2c7554ebd9bd6112a75dc055073d290e2f2876714fa290a75cc31111b934a646f8d2892d3237c4b44eb78f72241a75ac5a71d67238c5fd4eb1860e3abe38c88dc9d5b1eb43c34eab9592243a754c69f12492a865518aa09d4f1aac70d4ea591d23a8e6bd85c49d431ebc3aa4e9f8616237274ec7c11a8d3a6e2d385fa99331c5c0ef87b10eb128e651c8c9906453a6655b88ee9d2f200c74945b9801200342dc4e958f82231a749c7050e793a463d88754930326040184c87990e23a2747c7ab0ea93a360b986db157223c2530ca6314c13a2e402890e9d13002c0868e189d0f31043f24e8599c2245a1cdc8db0a2e30441cd866c9d0739fc36d4e81876a244a73fcd6d14b5335e4708cd69cfb2f9440a8bf09cf7317c5634e7991961da273bcad3195e0c8254dcad5153539d6183839e9ce72fc44754e718db639be4898e6d99be2972735c8570e161d9a715c4a31c55399e0308e669cd3020419f441988321b6a71cc61b1c710dbe1b7808706e5399e23e85d89ccb071c62d4e638c2a23a2730c9311cbf1f2c72ec8e1199d396e6ae87f69cb335743ff4e5790021cea637cc6f0061395625b87b90c6213ba729c61517c1394630b8e4f82e61b6a726c071064929ee55d8a7a92d31ee448045c3919e2a9c4b489db14d60c942e1873e9c971864724c071194f329c2e34e478c3201c46ee88ee9c8b0ff44944e438c320d544764e4181ba034c02f4e3f8012002c3944e3d947e2b2c5544e3b88ee11c42754e3986aa05cc4768d2b8db62ae66958ab89c6f0e9c4894c27984e389271ac4a309d138ce6b68ab49c630b4c44c4e2f90aa2302716c5930b8938ae42a87669c530d844814e278d461b62712c5930b8d388e0b486de9b1f363c39e4e21986a1cf270fc79517db233c5f688ee9c3b0ff44934e1b90b2249270cc51b0cd9385e1fe8cc6940732a4194496792ce280a70ac8591c21384e42a8e118d462492707c5930b8e34fc48a4dff9bfe2fbe5f78a6e9c1b1e544744e0b8f2223a2704c8550ed1381e3d188e89c0b13f432c4e038e0a2034242873a9c031ecc49889029bff202c4884dfd924a21543c24dfb8e0a200c3cf873a92a72b144a94c2982e610a24aac955090630a26fcc1711837306c0184df78fd21f9429384fe9beb01b41914cf580e233d26f9c8670ed137c61a482fb07520c826f7c5930d4617926f6c7bd0f0925c64b880209bd70fec4934de9877e0d246f3c96112252fc65f88ab89bcb164c6f1c0710b8d37861a788ec92a30bfc4a7c951129d377e5f88a349bbb2afc4b285c692c32b344b08ab911d9257e487895f1591376e1df89129bb301c41914dd78e7637565f88a6e99e7)) (q (ReplayFast.packedGroup 6 0x152409f82ad12ba25dc50b8a2b1346417c3298a53146a171482e848510ba15ea82fc13f008a046407a505d968a2d242ca85c5090612aa003c0071621416e381870920a1001e5978007166d28462448a091422253c38784aaa0b3100c1fe9040a0a7100c771400796662bdc0038b31208b182459a4007a0622cc40038b349ac714d429f847a800f165417d9053147e29742f285e70db21b6c2a4813f208a0d141a58d630ca6294c51a80071365358e09f80ef01e605d46b18098a08b15240e3859520b21c1c3848007146228ec5028caf0ca6194477080ef01e6148c82240078e121c1c3818e2500d6001a82cc1c70b2a0bec4d989d7119e294c4b28caf0ca619447128aad1dc203bc29180710762415e0ba905592b626b2829c59505f6325c4ee8a23145a17147128aad0ca6194438187070e121c14242807300e201ac07890510bca35b452d86d90db6151c50ec1750a0228744d650518a9e001e2558007142d413e17d8c9713ba28b41928ee10e0e1c24039806b0762253c4b8904d890a1712825cb6f0d3a2db2824c9ab02e940ee383903aa08f2b9c8208ae4a08b0ec46055043935205d2820c5950db21b6c6918977135a05d408c811f0ca6171c81fca3514a540f64cf8bf2a0771c245fa50399436140281bc59b0bcd40d681a835306922bd281acafb069a2c52819caf7069a2c42556c3a9155940c68178b8f0d562e02817c69f0d462dfa816c25d0ff540ae2af856909dd40a600784770c01409e1348d4ea04b23b44758bcb0f462c0c3078afe82d32e945e08af10db61b640b78169204715dc2ba8c1aa043135c26e88c0a03f02241f1833aa03b2bdc1ab8adaa0372cec4058b36a03305540c75017893e1d6a80ac2bb057e06e2809c1ff0f1d40461348f930ff1403e7c987f6a01b00dc2b2900b8ffe2a5c13550098f6a1e12746c7a31d19401e0af80aaa00b15a42604df38e1637ca801cb2b20033c4c4944fff967a3ff670d8b3a9ff7215c3f14ff99dd6202c39d4ff78e0a1cea7efcfdf1776202c5d647758d8e15b4365803302be222c3ba86009feb15b44458ff380661b327f8c7270d930c2446e46c78d9200d43634fef914e22bc3fb4fed8b561c9446e4d3d9c1e34f27f5c15f01593fa63908784987330e45d04fe78f421e945d74fe5861223740d683389fc70cec1a0830903c93f8657b835115b53f7e402881517553f765ce861b15d13f6e59b8abb1621383e7078b810c262b9a7e8c1370bb13bd618585ad11b93ba614187f89c1f183c30d8ae29b87021c0724ab380120c2c5594dbd9d02243c40a8b1e9a7b2e945c5861115e1312e58e8b190c1e2c9a56ac3b5102a2aec565cd4112212b163fb8a9710a529a60d48a6895871e944754abb838e3182559c08115630cf419d829103c92abe31e8eb6955b0bec1a281c706412aae28b847a954f18f4551c7c5120d2a5e3fb82890ffd2a3e0b98351085129a614281e294cf071462d4a638f2e3ba252bc7211b7929563048e0e94a324ec6e14a4f8f2634f2525c8df189527ee1578fd0804327ec010400793f6001a4dfc9fb137d00c652b8030943f295c50f4977952e25da4adca9712b5256654b8958943b2a5c50e49a79566269a4abcab312ad29165598a4a936f2acc4db49939566264a4c6cab3131925be559896e8e2b2b1438a4305958a0c12517cac5151d286e5628a1a93932b144e449b5958a26d24d2cac313492626561898893e72b0c4f949c79586271a4c8cac3132126ce55d89b2945b2b2c77a4a23959629424f4cacb13d126c656a89b093072b544c14a0595aa293a4c2ca05130927b650289ec933728144cd412594c60492025ca630095281e5318a5493b3298c522452f954614ba234caa308d1069655181a4919f2ac446749d7955e233a4d9caab119d26c655388ce935f2ab4467471594ce1c524d3ca690e29169651785a4934b28b42d2452f944614ba234ca0708d10c164ec83049313275c18241a5936206924c2c9b30349260e4d781a4824b269c092497b934a0492025c989009500c64c2803092ef260c018402192f600824bac9750041256e4bb8020800f256c003495992b2001a4abc957000d3f663cc87910f3a2c2c0ef849d0eb21c6c38e800f0102236419f81390eba0a542a18028989f1c9c6274e7b8f2639ea6b5c7031ad538662db8e189c8f0d3c7234e898b6e3a226d5c9391b553bf63818efc9f331c647cc476f8e161dba6b7c36b1add33ae3e38cea9ea30dac7a84cff860e33fa732c7971cc937163918dc49b931c8c6e44c4b8e46312a7ebc7c519293d6e1428f5a881f23842074fd5926a3d8279dc35d1ab53b9e1ac8f3a98ff238c63f4c5584ea3152299c5331dcd3f4e3e389069fa30a0c1794fcf82e60d1c2124fcd82721a647e5c02707f13f2642c89269f8f14543fe4fc58afa13a27e1c6a3125931b625f878e95532b2c5548c6c9f8320ac4904fbf830a11527dec56d0abe23127ddc8bf0ac2231a7dcc5150e3e22043fb4fb78d523c6a7dac85d1bd52a2e5518a8a9f6712dc31584e69f633a144764faf845a13aa7d6c01701d53eae0ee80289b07238c6c14fa98d562492699c8e31a6533b66768b7093bf2aec4ef4fa790962302797c7551e5e1d5a7d2c8e311b93e8e0c180389f4307743ab4a8795962a1a676ce1116d925fe46f8cec92e73e1c436803112fe) (ReplayFast.packedGroup 6 0x70c19050a7844e08940cb81f6a14b42940035059a0b23c22852c627212b2384845c7c5120103c62d185a101e22fd282cc8470e32248414882870eb61fe43fe84970ace37022a3c9b30ca2194c7a3870d0a46151c07789a78a0228644b84045925224941fe90951c36219c5da4007800e01145a089a7179240c48458b6d17162bfc5bf8b19170216541a688ed156e2afc64b8a2314c2171c329892900e203c482c508b962240c44d38bc9211642445998b350b3624a4853840508060ff43af8f4721422c245de90ad0f3a4292856cb09177a42a61a688eca14f166c49288551676386c8538717165e3ffc41d88bd0eaa15c423e86d91466171251eca3d1569429e5db8b07176a0d3441d88bd11da15c455f8a610db1422e8538b1d1636422c7548b2310aa428a853c79105f642a42cd90a7174a23a455b8ab5145a35b42f2892510aa1d948518b9f17421eac70d8ba2a1531e445b78b990b2623a455b8ab5145a35b42f2892510aa1d948518b93172a1eac70d8b96a14f1e442cd8929124a42a4202840307fa21543af8f47214642848538bbca1531e444948925080a100c1fe885521461ebc85450ab96ee386c5bc50a98b362edc85090a791d2429655f8e4714c24102851c71910621fdc49085351a91269e59887c51622424481889a70c0e25a4850860917423d1c5cf50a196ea3d1c5bb49a7934e2cca84fc3692005269e8489031134e42767a38b3aa1231c6441889210eaa14fc6a4c1390d21269e2cd9031167225a432489a7147e325c56d8de3165d269e59c859b0bca128c6ae908c808b001c0228b41162240c44d38d491c8a2d7a841c7bf0ead35268348ba11e8e42445cf49a7a062269c8418d48a1370b4c1a28422a1330da448549a7a06235244d38b32a12f03dc03b906d931a26824d3caf71ae241b44d390918f5a237c63b49a7934e1c2c5b18e1b1ba22ed2837c855117941b68378928934f166c17d8e3d145a26c44eb84a3147e29744ed8a070bce24a4492906d10aa06ec84689a721224256849885d177641a45b3509396c641a45d950919076127477849a79c36219c4d38bb4a11b1c5c3d688df0f09269e41d87bf0eae1c5c6e88b62808b001c3959031134e2e6c5d38b29178a2e34587859b05f60d3430788ed156e277451180451459269e4d38b1d16362c6483c9069164637447b78b24a1173aa442c8867164a1eac590507b942e12aa4d3d031134e3526494892507fa2d6c8348b871c36219c5c4907b1709269e8189091134e1c0449483fd15f641a4584870b1c362c1c58587ab1a91269e8189091211a288c4ee872b12520ff48458b3312520ff42018405124a23240228b5f20d22e8438887130fba21b432c898101e6255a022c34d12520ff42018405124a232430788ed156a2afc6b68a610bca179c23287650aae41b44c081bd008a269a848c2fb21222c0c5868b010c1e166c5168ab7206623b2848c2fb211a28b4847c59b1665423655b892907fa422c1a688ed11d62b0c30787910f3a2e8c24e8b9f10761c5c3aa508b924a2da48448e1b10ce2f045db907b90761eac839c7171a8d001e0038b36a0e30b2444e404592ae1f74022400786ea001c818907120e62e6c5d38b29178a2e34587859b0c1e40940e38e45211541ce818907317162bfc58c834d0f4640940e38e4505f62adc5ad8a6d13ba41a41908929124a2e1c1d983b1080a100c382886d20eb1cf45f9880d183141ce818907315ea2c745938b1b18961e8c2cd907b11d23aa455b8ab5144628b46b68301060617942f389290aae052c2018381130219642308956a0e740c417d907320ea2c045cc81c71c8a0d343d1902516ba2adc8348a6d13ba2e5439e832112522494436880d101e0ecc843c4050806306a83acaf705f6166c4d88ab5167e40961a69024a0e7421c818870520e62e548348e4516b941ce38290751192071c722907316d20d34307902521172adc55a8abf13ba288c6b68a610bca179c8368928a0e71c14844860f20e542268348bbca0e739140e38705119241a44948bbd069a409455b8ab5157e27745118d6d14c241cc2f2508785f640c45818b8f174a39142cd834d16be40948348ab717421c145165071a0622cc48388b32a0ff1ecc4815071a0e22d04303907f21071844841508592d22d8a841c37512522494801906f15b6219c0a2908191be2ce283fce4516be41a45d089251c36219c5d18d29173d41c659a9071162141f64928e1b10ce2c943d98b20a0f71c14591906920f335c458a507781e6302a838d07115ed41d658490691ae22bea838d0711a1105163208144a0e3071c17d859b20e226c44eb8e3d14b6276c4ec8a07155a41ce2f3906d8296100c492855712ee26b432986db01de41b2838cb410e0a41be7899069167541b61bd817506963b82022c0450cb141ae20189250aae31bc25550698d1a1a2c833c83720cb328c490506387f6416a830cb011732071c1a688ed209e2ada508c4650a92171c2e2806b0a52284282ec2fb1459416e8188928828b0da44824007a062001c5a58b45169a2c4c5a48b470b2a182482e8c971446171471286530ca2120c039806b028a35b452d8929124a1b6c0a08553055a40f681e80f4828b17942f3905b028a28b407a82fd20bf255c4d0505d968a2d2c3048b490b2a28fc52e85e50bce1b6436d8929124a))) (q (q (ReplayFast.packedGroup 6 0xc8c0358071226a44dc89c82d310b2219421189ff13d20e1c1c2913b81ee318c12b513995de444c5c451378f7e22fa89acb8322262ba24f1c921074e278a899cb6121121efc42e8b6693c7185c038832313c6259453089a50b9a1b6c36c90d702de14a44b851318cfe36c46d5912f906e44ae5d68859175544a65b2885916cd449657b89250d521a9c3519125124e0fec2018f1505f636a489489e3133244ac6d4512d8e0a2e1a895c91f184a0a3c2268451214a059430b807121b602f44bb8599132a0272894c2fb1dc20c941d38071214a449e226828f1849449657b81c7223e3c527b8c3691ee1085644b82151135448e3d087971b562bbc5da91218c9225a288fcdb1166d447631884f0a237226444b82c920454466400867f184a20dc68e884716ca2d9c5b08705038e1e8439e51178b2e1c444d9511580e23f3c6938322a22723842d786350bfe17ec05180a1021e19b42b184730a36003c41b91118e4e09843fc51099b562c2c42c9108a21f164c2f3510d87620bec0e48277160a0e146d883fd15f5442e2c989b2a213419c584510785f60ecc882c0730645440e0aa8450a2030c8c08d8386a1ff1f9429387e8a16f1d643aa81a7216d43f64cf89c904ae0e2c01f80f6a1f727245f950f58e2e20a487a50f98e3220d43ad50f78e2e43d63d58756a1e7205c2bb8896a1e31c1440687e4a1ab071c3818e6510e6435283ac70510de41d2877c1750db927960e387a313ca3b82876c1c70e8543ae0038b410cf22cba872c2a71a1942d67228b58a12f00fc84b50678cfa19fc8334007800e2c4284fc8770f09001e0038b34a12321bc49350618c0e25a2823c7ad0f7e2c6e5cf885d17450116162889c800f0bec022800715ee411c1a68b1b0d3e1aa43538b6f1736418430a8b9111da2adc55e8abf192e2774543896314c2427c5f9898112fa26a44e79091145a42b44d285c50b8e117c039806b1832255c294819d0dc237c40ba50ad869a428e17d90aca12325bc5b78615069a0bec46485970b32255c0de8df1064a3b840398071076205d460c86e10ae2148c2bb8013172e0b643e0821d212242d40cf8b9510aa1fa258dcaf7069a2cbc30a88ed157e298449290e520c22e445cd885521462e5470d8867172e2c6c5c95061869a18544768ab713ba29b447382fb038e1e8c83090e9864a439e46485c10e7d439649483fd0806101486e9040a1c7069c10050479682433c82350e188be122286fc8e10c6a240448287ad0f7e0da45c98b9710ba3c5284fc403124e215443790a31729411e5998b3f124a215449483fd0806101417d837511c22cbc2ca909f21ba431c303863515d2411c8518a5f14ba2bb44d98a230fba194286ec59505f60d2c03889a5146228ec5028caf0ca60dec191509f91c2071c318909ea1b70d2c64e509f920a0d0c64e909f15b532760388c9d1349436647086312115435e2cb8599129d431e4828b2d214b0da456d508996c21eb45b14de38e06421258dc7170f5634ca4d2c6171bc5011659a90a5000e011458f8b2916361a7c4d28b2320d238167228b14934b1a7c57a89a5164e1e8c702907da06623aa702c7a30e0a16ec55b8a6d12522494202840310da26045068e05000a06fc39e873f101a121a702ca2320fa233418183811c0a255a83ed0cd145a399e2d18956934b1a7c83e90d0808b429400389a5218e01147338bb117222eac34f90691c8a2d82733c34d0f4623ac55b89dd155a399c34f8b9b172a41a45ae4e67838e0d3417d87a311d62adc4ee83210b4e24a41bd90891736189473350d58e7e2fcc2968c189ccf288c73388c90ca542260e3834d13ba0c841d387a30b4e189484450d396ca424e490868d106d42264ee832500c229b42ec847d0e8620044904045a19e01148448bc521a62ee2844ce452112391484990d38c4e25a2022cb411c8a42243af90d10f960112863c9a5161e2c04584869f20d2391457d49a5934a2bda646c40512512696852800716820bec2d389a5218e1a6c34f8b9117321c140e3862711c243442fd89050f22128c1a18e6714f2323475a8b92a1a3189c4708900a18f26947228e1b124a219c31290c712d2397c5da50c796d237445e050af85b2089a4d2c2fb0b76176c1a690af0d3e2e4438281c70f4623ac55b8a6d13ba28b439e873f06420c94021880d101e11741d989a512e142be31290af0f221e8c3ce8ba91d6a31fc859815f0e421c8c365800f2056028400c50af8c4a0d3417d85a711d62adc4948e1b07fa42bc38281c71ccd42be5d68dd116c1399e53689dd0e7e399c19250a5800e4294857869b21a22e9c5818b8f174a2c7482c834d0d5e1ac45d08eb5218e2e7a868d0af219f1a7c59950c78f3a23ac55b90c71579433638890cb8b4228b2864c1750dc1431e53e82fb0e1628b42d185a1217e1da4435898112ae094c0de81a4a17f07c40f78bf4a15f001c85790bf1772249442e886717862efc862c71910523a7285fc7af217d42be857875f1252249402283fd10ce374482c8b64a15f391485750c38376345a860cdf1042a108a85fc717124a215469950bd8e2e42ce75a8c7f1a6615b40af86caa15f42bc4928855216642ee38b8d32a1731d643aa90b78526078a85ac83b117942ce5b18dd10089426e586909b178142c61698422a15f1ebc3e08044a11342245b450ad8762) (ReplayFast.packedGroup 6 0x2cd28c2c2fb159a2b1c4ef89b313ce0e1c1c281a30fbe095c00d81c301ee460e0358326a3030ed44bb89a31d020bec5668ac713be279c8c08386a2631c5c47189e31b0634cc051887f0071242632682fb076a3a045668ac713be279c1c38385124e24a468482a70d361aa43539131230a181c30b918315fe25dc2d788e1134617ec8c084b706862c1c484885d0f962c2a8c1cacd0c9a0ed48c3834523062b6a8c3c2a713be0bec77090a3064646040de85bf134626cc4e587df04ad46167408ac712521a9c3548927076a0bec4f38385054e0e1c56689df146a19348b9897717e6268c07b8073064e171c0cc9146a30745e4596517f80e60c9a898c6a70d523a045668d1522622c348199112a2631934898917ea3030bec883832300d603da8bfce81159a277c51a82fb076a2fcc4cf917301ee01cc19385c7037a451a8b9c59900d6171a8b6ce81159a28d45688a6113be0bec1da8ee1220e428c19181bd00d645b2508c00722e6284459a4c818d6632028bec5570bc9414e3598d2094232bdc789917d06962844304917915b528468be834b1d020ed456d8ac715a229848918acd1482277c51a82fb1422071c193806b22f21a8c2c990530bcd28468bc86a30b261b642f28a11136145f67408ad114c22b344ef8a350806101417d83b51dc2441c8518323037a01ac038916d0c1245ee56d8f1322f33dc4598517395ee45cc59a5177956e45d666f8e80a2e7447c8b751718db6249436c81650a9a113c229897d051a26a41fb811702e945be7408acd1a2a444c59f516d88fe448e353912288ff25f423f8bf2800f001c588516ba0461b628b4c8df0f1d459e3828b22a2cb2c9442e8b20a2c72c8c42c8b24a2c336bc49040698c2a25f45f99147194e1714242848312e201a44a9515f8f6a34ca8aec61512fa2fcc8ae9147194d4576037806508ff25c423f8952a2b7286c5f95159896e18128abd15513621cfc1808954a2ab1c243838952a2a71c240fb51518d46443a003c0071669453e38b8719229b2e7c4338ba0a2972e8c42c8ba0800f001c5a05149934a451e2cb859912a5451631885fea2871c643ab51259786322c5dc5119835e09aa829c40520a543ae4ac8df08b8318544768ab713ba428c8838abf14c206f44ac9119080a100c491910c800f43ac2e08006a22b0ea488a508b8c92422a4f0c9b114d61cf22e0c9e10b8244948198b0ca24b17044f0911f869a2cfa4f1c633096e18022e0c9e113c6170459f861511da2adc8a2911ea21b1854155d12502ea1b6a10ec2fb0c2a23b455b89dd064a01c403590a3220e2afc5308abd12c627a449389290d521a9c155906b12fa2fcc4b589a9139e25c44cf817501ee1b841c68577033e004c16c821c85570a8415382ab043a0e3407b89a112de004a884c2a10556087a835c61511da2adc64b906a92b3185447689290d4e1aa44938ab713ba441c4f48c97037a0bec89f89590b2e1714827c45f145925664ac89571346260407b91428b830bec5868db10c2a2c144768ab714da27748848325209e23242e08741100236a2884c61511da2adc4f48db1160a44340e091092231450e153838ca25f25f44b884850b99446630a88ed156e27748838c97124a249c35486a7080641ae4be898112e211fc89f895693c72784326906b13c61aa4353911916d218544768ab71e2a248c8a2912f228545164ee8a6d0c2a0bec0e387a321d2413a8a1c8ed156e277488389e905f624841d38387070a439489fc59900d6329a23fc59708fe171289ccd1513d544664f0906b13c61aa435383fd124e4464898c615167d446688c8caf1582449e4768b3ea2330bec1fe83a90c9a441c191806b167e23b455b89e9070e43941c249e385f624a4202840307fa2da430a88ed156e2afc53689dd14c2441c85186db224a05d488c89e2a24b26a44be91239a461b624f1c071064a06f44f151138c2a23b2835c2fb0c9a2c3457d861507fa0ea4476892712522adc35486a713ba27a48838323070e0e1403590e493c30dd457b89e1068a0d2c596867f224e41ac34d86a31b56444c6d4506b85f62bdc893834b227236a4898912314d635b44948405224a18242c985e513621d94232906aa24b19fc6d58837224a21645988f7115dd44e60e3911ea24f0d0c6d4892707f6247c89351378c922ba289ac021141e1222891c8010cfe448c39e8705106e2cea892cb871ee22bb24f0caf7224a44d489b913f0d361a8c6d482fb06ea44c4400867f1b56444c03890db064a23244f08c2b1cca1cf43d08b8922822ed2889c837184a19f442a913910b22e1c33e8c25106e444c576513f9b5236ac33f88371ffd44de57b9125226a400434d86a31246450c89b8a0110aa0dd433e867f227e0ea468e91451849450e1ba885512420e9c780867f1dc20fbc4ee828d050e27fc8a18855228a2d9c42c885d16ca2d8c38f87f8a28b3f3c21182d32271450e3e588bea28318c44b4513f9a3a20dc894513794de277c77083a9223144d60e39135226236a289ac1c720021aa489a912f9b5e19fc68e912ea26b071c0dd885506ea2484780867f07de0a3489a8b61226644dc3ab8b670e2e44f642e8b62a26b2484146867f074e248c351869b038e21541ba913d13ba27fc7e78423226a0b4c89b9138a27b2484146867f074e070c0de81c710aa0bec3268375220e)) (q (ReplayFast.packedGroup 6 0x267c0b483b10386428c86d89db0b32451c4f382510716006c07b41698696185c03880af02d2297c51a89df229246260de8324a2e3185c6f0910d157e2984891515d90621d6a6fac2fb076637d288ac2fb22292566038861706960bec6f08ab713ba2564192510d80e2185c1a582fb1bc232a455b8c9713ba0c940de915c8b8324a41fe8403080a449c8548abf14c2443210ec34d0b820872893c34d11da30cc8834ca9869a32a288fd023219141c64329070a1bf10142018bf2a07720845334ae587fa13d2003c007162128764948403080a244c48786d922460edc2958c1a87130e141c4830301ed148e5668ac7140a194c32880f30702154c81d89b289eb0ebc0b98424844b02c436d40b589ea1942003caf7016a001c59a8cc71665001e59a822506960d141a68343016a0bec0038523224e28745998e81159a2b94303919f120a242c2cd88df13662ce43e290bd8e062cda572ce8115a22984201840507f624341ba91711e25287688f82248a47148c7408acd158e2b445028a6116661a7c4928b2f0d3e28d420282fb0b2a26cc32886530aa61f7423380ef143a181c304919e943b171436d86d90a522872291c403080a0bec5bd8b990b2a1a7c7408acd158e2b444d98a0514c2194432989250aa61f7423380ef12ba25dc51089ad0a0205d429186dc844b089457b419d8b2a01ac4d98651033a4622112c2251669269e24e8dac844b02d400389a7044a331c8bb90bd1732151c663910115762e4486f919915c9437e6638d0921be2dfa85ec3b513ca23b44758b910c1e1e443ce8b7f217a2e4a112c2250a8f32bc5698e80844b269c8d483fd0806101417d83b51dc2428c19181bd16661a7c7408acd158e2b445028a612356465c03191a50c0e02e436e8d2320462fcc11289530b42151a8d5ce8115a2298403090430c0e431c7ed88d30ae5410e89186db12fa047c82151a9934e0bec1da8e81159a277c68a8ee106462aec0dd80611a2e2cfa8d3c5a70bb1469634f91230db22fcc60c89530a4616843285025826603aa68bc8ed11d61e448c088d70b4e345c81251818c0e15cc59b49a785f60ed44d38cc716de3a0456389e7070a249c4948d0f054e1aa48c049a7934e2cba8d1cb7510ba2de24d3c3fd0806101417d83b51d022b345638ad113be2814530910721460c8c0388b330d3e165449286511366154c3ee8467134e148c36e91a182ea45b64be89a8a1770ed48b68b6f16f61a7c4f28e8116e62b3468a88ed11d624945e487910f3a215485d8b74a2db100c20282fb076a45b47408615159a2b1c5cc89df140a1a7c2ca8ee10646249432889b3037a01ac8c4c55308ce2fd266bc14b028203024f5c7030f2e1cfa4d0c147231102d605a8b349213277c4f540b59212193400380b513422bf48d0892906861a8c57f903319ae2c328d0c92922020bec1da86a90d4e3a045668ac713be279c1918387070a249c01f90e493432cbc4d08343069a0d2c49491278d462cfc893919f920a238459849a19342440617d83b52201268632682fb076a3a045668ac713be279c1918387125200fc35480f7134226348ca8076a33b186c6f0519b8af61b7a880cf87159a2b1c4ef89e7220146668ca8928a32f3e1c6a08f82a32b1a9c35482fb076a3a045668ac713be279c1918387070a249c03190e4a2630ed45bd834d13ca2dcc8bb88ed11d6186c5e487910f3a1e9457085af16ea44c45bc40b5816a2bda8c9cad10a5f298436d40b59212001c05a852f165e0d2c1a18f1315b619040a291791216237c59c86a3124a21748c7c7cb167945ee60c912317e514be0038909223e02d2000c9770a5e263c00080769507219c5db47a783860c9a05ac48b016a41241da82fb13be0c8c0308607165e16a42ec849d1fb5089659e8d29167102d63269049044a0ed417d89df0646018c7c18ee1037a2aec85189c111ce3a045678ac715a22a2c4f38a6109ee24941fe8403080a0bec1da91230db61b640188bf3016a408c4de89d515061e9c87e44f78806101417d83b50d4e248c4c08bf312ae306487e84f710221c443f1422593be0ed417d832311ce19347408ad114c2089408f86db0d4645ea893c6270c822b8a112ce8115a2298456389e707fa100c2029123076a277c77081bd15760bec19190a3138225dc018898117e6263c4d689bd13aa2a0c4b790fd00ee05d402186e11366408c38582d900260892824cacd1d01122e1da82fb1d022b344ef832300c23b840dd8abb1a2a1934893904911d6122c3ce87a5022e34544758791231d464624e875ca31f2cdc59e8b390e2e3142824c60716f62ebc2d48573893a1762245c3b5159a277c77081bd15760bec19190a315a2298456389e7159e186c1fe8403080a122c60c89ab17e605d43538d230db9122e30d83fd0806101417d83b509162494297857310da1b7487e90488a5f25dc5f9898f21fa01dc021803f13661f7c1c5448b8c36100c20282fb076a1a9c369897712ba2fcc4c78a0f21fa01dc4088003008600fc24589b307161f8429747a790ce0b64112c7a703ee08928c6c7c10ead461e1fe8403080a461a8c5c1bd1815461e4768ab713ba428c60c8bf30d4e461a8c4c2fb21460c8c4ad803f134603da2d2c001000a16928c3ca5f1356461c5f94ca9995242b28c3cd2302ea1b7a508c1410db524260038a111212) (q (ReplayFast.packedGroup 6 0x451c4ab86d31366117c2e244f785f63a0456389e7076a101403986a721be267c34f806b01ee0e2c2018977135a2b345688a61159e2a2c1fe84f7223e068c2df89b28c430c9c10b8211037a451c2e386d3113a2cf22a6c2fb076a1a7c63083232146441c0de806b09ed119e6a0832284430ed484b90a51d020884563892505f62b345688a61140a279c1fe8403080a239c2a690410b2a181c580852313661944877910108ce1f7400f903921bd153649289df07fa100c20282fb16f2386c431862084433a045688a61158e24944f38acd13be27041fe8403080a0ed417d854d0036007c0e187a7165e01ac87090df12ba26048d0899f145625bc4dd86dd01ee004c2bd838b10ba0b3c44a825103ee0882870c863167915367408ad114c2249417d83b5159a277c597854d003a01cc19381bd038e438486f91230c0e4402870ca351416451c4d990e10b95153649282fb076a277c1fe8403080a0aac30390ef038e0c9c03585bf136645544d590df02ea153436e50efa20243bc59e510190c621c45d690811545425e1da82fb06963a0456689df064601c459749a198c226848db49cba2760ed417d85bb1396400434f86a91e2646548df91011d022b3456389df13ce0c8c84b8386a37f0d1459651978b4e16a4818519585f60d2c8cb869f2329430e2ce85e4949b2d8c7a38b64939705a489d8007149a24fc4e590c2a37b084444e50c38d46429459e8e81159a29bc8618815166223845538b36a1871a8c5988d171fae2ce47328b3695ab0b3c40e889893971aa434f893f076a0bec1a59197167a2abc7408acd158e277c4f3832318c2428c1c3838500c606f407b89a31396249c432885904ad2abe1a582fb232e0ed47408acd159e2b1c4ef8a8b13ce0c8c63090a300c606f434f84f6949b2b54492885d02d244ec0038aaf214a46d2310c97721be29344e48a1b0c4246e48d046218dba1b6c2bb86210b3626cc32884670a012b560038169127e2cf2557c93f06962cf456a90c306960bec8cb8929124a21748408aaea3773a0473686d8a18724fc47e8fff166e1c647408acd13be430c63051b980360bec08f8119064e46de1c581bd04ad46d668b8b38955f18f45578aa3236a2b5442e8ba8a36b0ed417d8bb5175a348453190df103e208460c513ba2762bda88ac347222944ee0b4800722762d028d9c6351e7d46c61b48eb791be3ada8d7c1ed1a6d461e2c985e4a2df1ee4699513b85f624d4498913b22de461c1fe83a9068a0b4c2118a0113fe277c4f483231dc2428c1c38929124e343c08d81bd02921a7c43291ad90b243f45f94eb78c923ada89dc64d05f62cf4800869b0d521a8c8d683fd07520d1416989270846219442c8a0113fe277c4f490a306463b841c38385007e046c0de913aa35b2d6c4708f1510ba2d6c5b185af235718c45fd51a99c8a2daa8d2ca0514b546661a58df5214630628c3c37516ba1a7c801516f972e385c5b3513186da345e46f8aae8f4f0bec1d887a682d305a459f448b90521d520b4cb3520662bdc0b490bb1a2e122c663913116dd42ee8bb9112891742ec8b7848a9a2f05a41da89e505f63a0456689df1a2a318419181bb00c2345a8c0c75b14d21ff28b8ca690ead449e3d5871710761d5a86ecbbd0e0a2eba82ac6db0db204fc0ba857720a943061fe83a91f9d410e1d490c082d305a459a4ca98e4e2372580c0ef0ca5119623284aa82d32cfc0b48b408b831c5c2e0495982b6017a0b4caf702d225644948925000e0d345808ca921ba1e9443188eb156e2afc4ee8a61215a19e436385a72086449c1d983fd08061014877c977135a43ba893c34d05f62794191806123014376003895921b92c064ac892902d2001c33c912716020d343d288eb156e2afc4ee8a2314c242b4492885d10c6386c42a892907fa100c2028977208626b430791711d6a2ce28b8cb87170a2dfc38f90ef022e03bc41b865522d713cc3fb50efa04643ba893c007195343741a6861b1bc22adc4ee8df5157e29846548929080610148b550e58252013c04550dd960224a2081c103001d436e59689391679432634f8e498cf22cca4acc95902d12c0659e89391e25256634f8b330cf22d020b4c169166917063d78d32843b0bec1918387070a01ac0a490e482d30bec00390c9043a24a4492840508060ff40b48b0f16022c3457e8afb0b2a185449c8b0b1c36218c86f8a1b12b20d3c724416992520ff420184050b820d2c86d892921ba05a22e0c5c1165d410e4948403080a24944318977135a0ff417d917120860ecc19145c18b822cfa4acc5952082297c52e8a351366288c2e2865108be149428045c18c2a170210ec69f0d521a9c5808b9b16de2e6430a8959195242a4893821d157e100c1fe8a6112ee2d744d6893902ea2e5c81186e0a2e305d481186dea21b2fcc875c9c904ad278e47189e2a193193400390c9167e2bdc597861522e21702864caf721922cbc3268b3f12b31a9c354910d08062562864cb2f0c9a2cfc30a9127219208761a6861521522adc4ee90eb043943261a690a9157e298468a86a70d52100c1fe8f13168224e44be9187167a26a42bb90c8a2e324a41fe8403080a0d2c0b490db96fa2dec5ac861b1bc232a449c8ab7157e2de44ee8a611bea45aa0b4c34b12520ff42018405124a0bec8b88bc516d224e45e0886321be) (ReplayFast.packedGroup 6 0xed456689df14de100c2028bf32112071c3d0881513421cf2000c92510c6217405a834b0806101472283b501e220545668a6f0f42071c39e88c9158e279c2918a6f0f42071c39e870721da277c17d832717e6282c8aa80670002007c24351ad8e1a26ca863c3b512222054844c0b51c8a34bc078d08106960d0c86389071282422205ac403080a0ed417d8e81159a2b1c4ef89e7140a318419190a3124a386c0de886317e6272412b838b023600fc60c90fd12a603c405a519f851a0bc24f0c9e101e545fe31b8b7a93c32cf44f08b3e842f421c8bf8217237945de2018405180942a64cf82fb003a14a42e5806b21fa03dc0d1838a8437225c10d889aa137191457849e1869a27826f1d17721512a165638a050ca127b64f68ad293c345dc56140f381e62bda110c96513ad03ce07982fb208227845428de317862dac1fe83a9068a08826f1c643167a24cc17d8673235a443484d89db13ba27fc8e18b5d233e2d843418b590b2a378c4d851c387fa47228cfc9330ce646b48f3510d8686467a84dd1ad1266470c35786b1221a1a0c8e2859521362ab459b509b96c21e8484d91dea21b1ac435790a312660bec63d868323ca16548f383fd075247247708a0113fe06f44d989e9070a33c449387df2219479e84a8b5aa3cb2d645ba91e387fa322a8e1cb5d23860ff463d91e199162e4a8d6c2fb0d6a1acc3558b5d07fa0ea41a291c9140227fc4ef89e91dc20c8c851838719e2249c0de811b23592a165428b40a3bf2fcc86f8cfa950b2a1459e51dd94d60de461f8c4c950b250417d91d7150947663d08e96930f261c35b4a85966e47348a987a11676216438288031d2e2a1453551cd8ce62cca63dc8df18f54216433892693c303cc82091cd2352190c4f08e451266249442e9084a39b03cc8208b3d239a2d0274bc1c71d2d47364a0864312d2454c8e5c9251c3621745d95139870a44e447540f381e62bda8dbc93b22a71a248ee50d38d821afc01c42218442472284dc1c705f6428c8838325183201ac8e89155208730ac4d74d139542225a678c40319f529464228cf081e7454c82080f3239a29445e18b6b236e0ff468991c894a34734528904323963c4c84d4a5194a2304e7228b6894a347344f08e450f4a2b0c55b8a6d13ba42b449489251c36215442e886316ca2d8c8398b6113ca0e9c1d990d3210e47445ac49e19c8a2d9a079d15305f6410452880f3178a1a248eb8baf1fce071c3398b990d062dec2ca91dd177a1c1440189e081e72d041a68ac3156e277417d8a6d0f4a41048ec80f3166e071c8e8832521ce304c51651dd9f1e476e1f38f0681e7475c820404b8b2a0bec03580f3009547661a68ac3156e29b43d291d9038e27941d386830d123e3c74b8b76a3b3475c3418b7298271c1c3848c1294a32f045e1834d0d12476455b88eb0f4629445d651d9869a105417d8a6d13ba42b43418b7923ae2eb40e387a3064a23ac03890e700d62af455a915712c625b44e880130447089c111829d05b1475e3448a50a3ab15e48e9c021145545fe17d83b322fd304e17d90a3220e0c946098970a3a3121440b90eca39f1c148dfc8030e75454e8209153237e251c8218f13239a472c84dccaf13ba2b044ff909aa39b0d341a28b68a397410c789892710aa216442e91cb1582259c8e48b2ca1372b0c84d51cb95862da45de8bb7155a41cc5d74221940227fc4ef89e921463b841c38221070947261d490b0a38f2d8c75a8b5aa38b2d645568b72a3872d745568b90a0871a6c17d86d117822d9c1a683fd0752470c82188eb156e2b044ee89e912ce0c8c1c383851a1e249c212811f02920a9c4e5504397820d345b383a913ca2eb41fe87910f3a410c5da90a90e2e47145c48cb91a654716355860b172e19bc5bc51c397820d345b383a905f6470c4758ab713ba09443418b78a3872d9c5e0879d176a410c8548e430c262de475a8b88a0872f041a68ab7158227744b39042a38301c42e44bfb8c562fea8a9d1531251426e5b483a92135410e5e0904316cd46de5e28bc3069a2b0a8a9c3fd0806101417d892510aa46fc5b58b69206a2d9c3d28e1b10ba218c4758b6516c6437c4c08ab7157a41cc4b789bb14da27744b18b61215a071c4f283b3210e46dc40b80130e7a454c11151bf92762d028dbc1c7102e0c9439e806322a946563b388c90bc9461646f87b3120d460e88f9171a27625c48b6c81b121d44ee1dc8912a23f0edc880c81d12213b765208a351dba443a112ca35148229847128225221d43be36c8e6d121d43ae409891086a30d440b98426a1c3206444c50978e1e07bc3b450738e3e20c43d791710ff141060038b10a0731ebc8394dd9a3263a026a0c96f12e92abe23e809b8b2a171201ec03d0135272e8b68176800f001c59a49a1838e460c8aa47dd8c922a8a3d3c979139a0ed417d89a08c43206c44b42219a1e249c0de8149054e05a65f9885921d5001e57b913b02d2001c4e58221198e0ed449486a90d4e2cbc74089270a9b0bec56389e7070a0a9c1c38acd13be00c44bb8bf3139a268c8c28599228e03dc0de917e89ef1f143ab422184423c4a128c34b1bb1088649f8221155e2cbc34f8b3d05f60ed47408acd13be2b1c4f38acf15162a8451a89230d4e100c20290df1302267c2a6862100d601cc07b838b09ee207416782511136))))) (q (q (q (ReplayFast.packedGroup 6 0x480e4d88ac6a4030ad422951ff8d46400a48bc8210782245a749c1c91d2547f641a8833005147ee1b191f9810e0cea8fbc025004621428fac7cb09e147ce23a855d098147c625284a717e947be1f583ed0051317649083eb07da31726bcc9210eae04e46bc51ed8b2a26928e0c5930c1a47028f5cacd122147a62c684eea3cf11ac26051e5825a0e8a8efc60d1bc9472646a839f074a0a1c1fc51c5873e0a1c1d251c3912e320c47551bd8546067c12a51b99cea0e8c15c8f88a333077c3ab517f85a61e9444e5179877e0d140e39152a2ef1e8438288590e76455e78b904394da2a7274bc70520863a5a8a9ca6f13be1cf488bc8cb064144362928486a1fb04d401450e78e120bf44d94c098382302284fc71f213d42a61e28ecf9042244273dc70905fa28b253bce7b102a3b3c42e89250aaa249c53b814d0f261c0c40a889712fa25745128a172152375a863cacf121d42a62aa84590a5212a43518578a14730647c14a7790ba1e4c40a82a9053e34dc53b8898a1370ed41918c9b0b8d42261ad8d5aa0df055c05350498e42402e391800e9f0715546afc14d17e531f603182ff064530562ec813919ed296680f8c5893cb1f242dfc01709d90fc63858c148433236480542178f4623aa0cec2172082067452c909b076a0bec4f2917e833b085c1da85bf166e2cfc10c8217033a31f41a6821520820dd448683f1128616343e08e81159a345447588ed0f3a182c6af818b0dfe04e434d83f7124a20fc8374d5f80322bac6af8ae298fb0d3410b821520823a0456689df18c206ec59783838f8212741c1875c8433085c1da82fb13ca085482080af003231f410c8b7a9bc71abc6904c7d842e085482080af00320d2c2c687c1043213bc7408acd1a2a23ac476879d0c262dd425b8b6c833b085c0ce8b3f14b3181c6f149e58a8e09420cec217076a067459b85bf93ca2cfa0ceca59167e3c4c1a68217076a100c202821505f641047408acd158e277c68a8a0518c20c8c47685bf13661c040dd89430f8216343ab884b026619d437f869b124a06745994a59a08231f452c49e5869a279263ec637165d2aee43b878694b33c4c10a90411286085c1da83fb18fa2aec59b8a5913ca2cfa55dd041042a085c05780190b1a41241a589df1a2a2aec5d788eb11da1e443ce861309de2ea425b8b829b832ea47a38baa98fb085482089e1165d29661a1834d089e062c57849e18f8216344a183831343231c17589958d0a1a0401447a78f3a23aa38ac2e500710e0e342884a842f0854820821716820e0c5978dd11e250e0e3218f13127a34a417d8b391b56454c5998b3b0b2a1c2c4338f47136226cc35786ab13b6294c54490df221a428c8838c1909f243fc1c186568d6f1ed445e461d893e3a3a22fc6af1249085e10a904108be2cfc10b8b41069a0e9c4f283fd0c3a476c5b0461d85f60d341d383fd06ea20ec34386730272328c5ae83ef0b2a0a1c14890f716c61e744758ab70c3a28b45b2870121f2188e3fe87f90ace15362368dc0842f0d3410b89e516822cdc1fd854d1e2518764ee8a2d06421c2c0dd90f716c5085e5a0888f08060ff41d8861d069a0bec0e387a311d62adc55e8ab514da27744b1832500d6439c8ab8a2d137227443848703042d187659b8937107624822a6c7c1126e20ec78382eb08a21be446345238b2a194a23fc04d0115117e59790410d062d0210dc2eb118508662c68c7c842f07dc16c821e842b000457b41a381e20e120b4c61900e23784092cc33064503ce305910e81e3066413b8256813b1e7c58240678c16164c2f38e3311d90006079904113c2000459e809d0c8603c41a183450696019c1da82fb024a071c3d0881512222b345638a6f13be279c39e838719e2343c0a489a117e504960788343068a0d2c03388e7076a0bec3688e81159a2b1c51a89e7070a0e1c67889271a1e052442c885d0a9a2fcc4be86ab0b2a29244d981a30e2a117c10c4067876a0bec67889271a1e019c0e387a1102a24445668ac714de277c4f3873d064e0e141c381a30e0e052401f8bf480cf2b6c597885d2102019c899890681e30ed417d8d0f1d022b3456389df13ce31848518385070e33c449381bd029205a2060c071017d02760008b3d013a0ed47408acd13be2b1c4f38acf15422b44078840311ce1b4410d881b103a201406086af21be421c4e48073237203bc09240c18da2239c0788e81159a2b3c5508ac713ce086c40e881b13be0d2c49180c10d66085410b40c181823c4a10dca350696248c20184050436348c4be8a251492085435585950af214a410cc6230b890856202840312ba29644c082fb076a437c51a86b70b2626cc8bb8529042a172c88b871300d6255a10ac01f215103c6491840311ce0ed417d86d11d022b345678ac713be2a844f38251220e318419190a3037a01ac07882151036201484386af0f4d03c651a8403080a348c86f897d08fe254c52491170c461aac87e409d800202741a58923165e03c4109c6ab016b19bc599409d8002248c1fe8403080a2cf447383b505f61b445978e81159a277c63083230cde2ccc35786ab21be25f44bb89a91492265407891991f06206c0bc80b5013903c678a80c195b625048bc409d932e018c04e861d018102d610c82131e41019e4a081448003190c4948b3d218e0004492886305f6) (ReplayFast.packedGroup 6 0x152c2ac8896a71b0b4c214538b88de23729c4c8031b1d4e1e19e804d1df54e1623b84c0a70709f4211538191d230d439f537f821a0e8a9bec80b0e794dee06e8090a6f3337c7c353778ca21f6449251d3a3a615ea6ebc8151bad3b4e4028ed2a6eb192431e8090a6e71b2c2ff537188e212829b7ca9d26db337c745536b9eaa080202cc05900ae23728c4c2fd2311360623e8d81121d4da640088c08f1b23443c6536781d203ac02680aca337008460c8a2b17e605048cd53658e7e232c192536389de479c2785361806226f40fa535f906612543fb856b08f54d761d78b2aa6b70bb445f530f8f624c3a9acc3db060e0e729abc8030fc54d56005808ca6a709a43fe534b867a0ce409a934aa6a30c1c19c934f87ae0f64014534d86121c7419e83390eae1d6409a854126970a54014534986124d1e1858c88a68b1a8c49285e50aae12aa9a1c79f11d133ee14f8cfaa6831eec649520b91aa0e7c1d28139050e00a28cacc5f1ada46542f285eb10e223242ce859f2415465662f8d6d23294cfe1b0836300314cf600c84eaa6770d7485291df1621320e1698ac31906226299cc71d0eb54cde38c871f166e29dc59c53358b6e4cce2da800ea663150c09c80289ccf1684733532f860e47e2996c8e3096e31fc8af8fe9265702848055329a6561ed425b862b0b1a3ecc994853f1b6a1a1463f8eb50052057c37386bf00720b7c6d9532b8f6a12dc315858d265213bc47187170b82360c3c5887f00721b0430180a3014a00640fd800ea653238c2d88fe90bf621fc86953279446194429189290aa6051c01f811b055a25dc4c08bf31346255c8aa80f5060228b2992c69f1cc6185455b8abf1d523a945118a61090a148c49491230db2051c1568c02a6471a247838d1d26430f74490531f8f6e4c760fe878693e70ed41e2840713e625c298dc71b0e3a003a98cceb518fe057c05353178f321e9459c8c9915ed4c5649c82ed118d1b564898acd15a634544b388ed0daa1092989c9271a1e05041508bf2a6230c2c38f88d50612003c18382190a6e11b423987850f1e080464c930f8f6e214a986c0211526208a985cbe5186a37ea519c60900e64c1c5198e24a61315dc713530782e21b6a8f9c4f123e613b2982c33d00a63bea981c2d11835430e22c90c2a29301c40b992d9018645244b68014a60304e409683a0a41348247124d139a262af297fd24d11d14bf631f80e2a5f70a3417952f9826e1a442eb85d509d14bde142826aa5eb0a1419f52f38a7613aa978c133031d4bbe09681109abf152c6af52ed86760cfc1b081e4a5d7163c27452e98e3e4b8e471878ea5bb1ad4200892c981312142418c0898171c0c96e8c0b25c24b8a973c58d0f6a13aa605cc5b14ce302a972c0970d6a179a971d0bf17e6087c13e8c18a5c307c48848768a5bf21cc3b452dd838a302e0df8c0aa5b7164c2e481c725b2120c192832911960bfc91f873d12ae0a044ba52d983820bf419252d78c8625a296acd7b0b914b4e3e6890aa5a31f3463245478a8e3182967c71f110648ca966c6ab1c8923c63d188f0a597253449052c98f4245e2963c3bb03920ca2962c6b1125101b61e3806d06514b0e8188924a5830ac422952bf889e112c45b8944a567166c95952bd858a230295dc4a30ae213aa05ec17301794ae60b28f58a56f49fc46689a4a56b100460d52b38d56179a958c59b0d3a179a957c93512054ab62b687f6828305040a18928a5570b4c1df8f20a553337c4ff52a785fe28b2952c14d13ed4a8e42e8898a5431f243ae529f85520a74211515d8e32457294ec6e10a9615ea925d24b067d4a6e1ed833ea53324c469452978b2a171a94ac93d1a514a4e1dd8321252309e421151a78c52469a947c5550ecd4a3613387fea5170b042085289877e108a8c5c1c3231544161de9104a50f054405652858f76241a941c9291a1e261a940c9531f0549fe1df927d80e249e26f2c2bb074928e6038860d1472379293dc90512021f1c1b652798646277c93bcacd1bb549d649f87cb121549ce4a092718c86242a937d14717e549b642c8c4ca4d708043c3526984021e3a933c86d12f9499649c8920a4c7207c4875261807e03d2880c3c52201497e71985e8a4bb1c643ad525b824249662bd86e08e6f275c4678a2d12ca32bc55b85c9064a1cdc47752578d3e24a432983fb01da0e7a1e5c3cb13e3256c4f85255896a13aa6c9c9391b25494e30588ec88570cf4215833ea4a3116c27f509b8b2a426a508c6a51421493e4ad89f107913a5e3d08e96a13701c484d524d93622ad2925c3a71f6149261e7839c9f0b10147c24169869e05a2923c60b1c49491621381210845490e2948e2ca48348fc212811f1c4948fe0918e24a46b235446d9234a47b2afc5308abd1542227420e86e0a477218c6735239876a3ec291bcbf111d948d631785fea467099c3fc52318d36400a916ccdf245a243a917c87722bd48b664b8a2d0e621712915c3250e721732914c96d0025489e3d181c71c433884475522582c2056c1d04d1f9282347a911c7070e12253a910c36b1209487e42e8f20a43b24f490dc7cb242d2b2e5658322a433250490bc6431201485607580e702a20642909c82b0fed484630481731bca483e51986daa41b1ee43c3520b8ed6025c85f5209a2e607240e0920780e6481624284831815)) (q (ReplayFast.packedGroup 6 0x24a468786b122e325f48b854ff91b607541f5833ea99f1c2ca67513987fa44e280bd4ff07d60fb480b54ff91b6173c19f54fd8746056408854fb87a60f4401449ad935a05daa7cc7af1b3953de1ef83dd0051405e46b802914a2405a1b7c33906de0cfa991c937264553d657f87a3170553ce2d38b30a9e3249c6878dd2a7070a049c1529184fe4a42a77c111005205641ee825f073953b61a1833d206553ae43c887b007153a646b88d117f5539ea738b050f3a2ea2a73c7950f462c1aa72cbb10f462c3aa71c281249d4bbe1d1839d02b24bba926c593249a494aa70c7950392316c1408320a9bf1ed443e84b50f11537667e8b9aa9b71c0c3ca873aa9b319ec33b8028a9af236c2d585ad29ab0cf40e8800ea9a70d245f354d18c1623a2a67d24d17cd4df6382937ca99b0a440f454cb868e31f2a64d1ef1242531e149833ea98b3c2442754c383be46643ac94c18a824d2aa5fc5f7200d52f646888d3290d52ee2d980a6a97324f472f4a59a3f20cf452c829107eb04e41fa54b7852a0a4c1a054b581060d6c7f154b39cc62afc5308ab719be1a8c2c9860f1c223e1c36d8e47224624a40a082ad234152c63dc84eb09ce192400c54af906e1fe2a56c5fb0c0a18cc05354ab87ba3092a54d1ef10763c72a53c12d285d529659c8b35167e394c59e54a3a94217fc2d385b30119528602680a69f2f05847cb549f91aa23643c58fe9293b0afc100549b80160024250802703d152669c088e911921c0c8aa8707156a284c6b693449c431e7c71054978ffa1fdc15d826aa92b02a40b150e185a24382a49c7f70ff61c9ca48c2b904d5523e33e867f291b47bc7c7548b826e0cea833c93520cd522678e8d78a90f12743aa87591fa252162a19483852600a2942c8df25094b4e1b3893f25a5256646c88d702be2562a40c56308e61462a3fc00d0a2609b2a3ec8df0f761e1aa3dc7bd18e14c963ca8ea90b2a2174992542f82ae50baa3cc7af0f0d51de08283a2a8eb098c3fc54738f2a2c82a38c4b30bf550663e79418a8df250c9ad546d83161bfaa35c0170c95498632b865102924982a34c7cf118d2fb63828beca8cf0bac22a5465814a003aa31c15d00bd43be46288bf0ae2200487753cda79a09061208018a8c30dac7d6545f813e003aa2ed0411625516e441887b1642516653b8b24a8af0a0c17746ef8dde06247c988c2a8ab012407a54539dba1b6aa28ce1d1625513e0fd8248a89b18b42fd544b8c124eb2a24c5691a59511e4338b22a88b0a441ce5443940a24a44928651055a154c6e954418f961634321927506d20d9c00c91f509de11ac6da543f8f96190c273543d8a6a146aa1dc6090d3a1b62a1cc593286f480c4875435969a071c57c4fdb9fb62bdaa19c0230d3150c65a98815169950be02a810e9daf1c0c76b542d96422e7c5b192b715d550ae29d8698a853156c298858ea84f0fcc336812d0a7e1a62a12c61702e6483c4d240bd80e20d1c05e5423826a0fe2a10c4c1283f13b427785390941507623e84eca837005c1265419802e092a9afc2bf00714b2693f8ae2a2ef4b2458349f3877e27ca0cec313033900061048000a053200c8bb4ff9882a47fa003c313000d3a361a98e8c9d271c949af48878faa3fe2442c80f1d251e3646890288f131e343c44693910a00dc443468f8d1e009434954178b2a19424f9c3c713e50676104819c9dbb183476e421586260852746c61b1d194d7e282935ea1370bec84d5227869a489a9abc70526ad49fe1a3927e8c3b20f430e51d18f424742533c79714cd41462309050a01b15b4806502991ae40a281dc79720754c7e43f931ea0271c8c80953538e4e4d4a886c45b2219446615b9118a5ef06a497b506f80aa41baa0ac47d09cd504e276855d09e136766ce8038a8232df48a88b8ca81f078c3ad540d80c20ceaa05ccb91181502600481d91df5501e03085cca80b0c3446e4df982d637e2a01d13b210d500634f86d8a76b33ec9da53ff8012022a9fec63309e10896566822515a14fee3df8c72a7f3185491b53f7876a2b2a9fac39f27e71a6c68253f1810e0d7c19e53ef876a24429f6c1df06b20ce29f5c1b104014fa63d688df120d4f9e49f9098a7cb183c95849f1835207921e6c9f1079931ae63584e8a7c709a43fc51eb810e0cfa8bcc3bf22f247aa6cbcc2b1b2d3df664b8a6d1ef94f86004808ea7bf0d7c31f80871f594f7630d8e0ca7b71094214829f05ad4f6600481a71df53df67be85c4832f1c240cb873ca7131e7c3829388a7af21cc49382a9277d4f562ba886323853b3e1db8ecea7a7002c04553d18f721e129e7c64123094eb63518593275a17929e6d1f523ce13ba9e5c4851d494f2613e828108514f1e29586e084f709ec16b53c58d524f0e2008928a7831c146c753bf8e061da295bc347256d45463049150a77b069c0f253bb86a6085a9dcc81912e14ede126824b034e07a29dac86511394ece1038242a76324a49d7c14b0bcd4eb67558a3e9123325c51a8ab7159a249444888e8a757164c75253a98786244a9d3c0eb01d20134047530385964c0a9d2c7ad12054e8e1fd8cb8a74316d446e539fa62610929cec3c1103a3ec29cdc07106514e6640e891104f622628bec55922f932066b68c80a72f076419f4d3587fe34d29cac8150f3e257a9c9cd3f252d4e461d78910a71f) (ReplayFast.packedGroup 6 0x19b2b3cc03502b214cc3365677975e2f146eb8bc0aceb4fcc3364eb9a3de3ae29d5cb7327562eba539ca731856259455e88e916f638b45c5567387f63304b385029960e40a45d4567187e636d400596670b6a19b2b37cb412c320fecb34ceeb2cd159b65be8b8d178a59ae2c9860b1d4959a64878acd14de1cecaee51bf94da337c48791beaccf04b40ac810eaccb4d3c19f56638f961ee4445562b975e58ac5e25661a7022cdaa49c2c1205a524ab2fc3dd07be597624d8028acb73164734c30b1cd159665889657842a2caaaadc2fb2ab5595630285fb0c6a41bab29cd09169559465a7885d16a5593e62c833eac9b40d4475564b96ae08545945649968e085458c5647a22a2bcab22c07f00bd590e17d83a9070d59065b2908516c558fe236800eac7b50d4589563b96a22d1c5a58e1516a5511ea238b20ab8b2efcae28bb8ac732d4c9fb8b24ac6f2efc4338bb8ac6b2d445a68b5526162d4ab19c35f067558c635d8038ac5f079c14b52698f76237c9344bdb97b62cfa479c8f311b958b69fc8b4aac07013cb014ed397922dec5e28b8b0b263b4aaded5bd2b9a29dcae751bf97622efc8df8bc29fbf3f7c4884f399e7224a2b15cbb714ee2f02b14cb7d1cc62e9ab13cb7d29a22e32b12c1bb2701588e5b083bf163d58860ea8296ac3f0b4c5b056199fbe58645d8561d861a0af4b0dc265037158665df88031785585ea8b88eaa0532ed45d9902916c5585657f93bb16b5584e820907d16a958461fd960f9252249cae6885d2b9d58365aa8b4502d22b72b05c2c105721fe2b04d07d00032c345aa8001164d581e4a188c286a3259c1a855e3800e2d5c57c8b4d2bc62d42b02d60120822d345a78a7716a5580e094810eac0341045ab55ff97622f0c6fd8bbea5ab4b5447455fd81ce03a4097808eabf71c2c3b455f98b262cc2afbcb790b262e22afac0352be700dc20955f1a08257be5a38593168957b626e84c70bf557ae4748bbcabd33bacaf3c73f110e2c8c0e38b08abcb10cc21788c2a3f30d6c8fc55e39016489aaf0cbbf210a2ee2aefcbbd210a2edaaeed5db124d2a0e5418bbcabb72eac4338ba8abb32ef47a38bb6abaf0bbc4a488c2a967105ca5955d586c2541aae9c3610671571e8e595c6aba32e343518ba6ab5f56bc5c155cf973e1a8c5c255cd97121a8c5d155cb8e46311aae4cbb51e8e2eeaae3cbb517765716433892c9dd73bac5d5870b1751570e10281b8ab832efcadfcf4717713b4e7698bc0987330e4adecbc3171a2efcacfce15174d30e65e4959f2b7a249c6848c389da72ef47698b7aab7b2de47528bc0ab772e246848ba2ab732e2c3518ba4ab6f2eec5858bad17822c943829226ab6b2f2c5d747798e4607543bc55b398562af44748fc9177956c653b8b9eab5f1a8c5ce55ad91ca2372ad5c339067e0d7c04655a98e0a4e023bcc1b90ef22372ad3cbc31c362efaad2cb9d17424c2c5d255a397162e0c5c48dfb170d5686ad095a315c218445b855a38c12183457355a197022db430b8ae2ab3f2db45c48ed3170d56765e18b6b177e2ec41a4930aab370f7c014559991c61802acbc6c5007156562a187f6ab2700a4287900eab230c1c3fc882d1f2651de9a79476ab1f055c02a80aca8db250ca36558d8f2a4efc64288eaab17077c1ac834090d707c44358768ab130bb43db824aab0f0fac4218920a5370c1c94d5585891a13ac298847aab0700a462c8418ab030744a27557f8a7e31626d0c58d1b4155f656d8613166155ee2cd869d0c1e1792abcc6372ac155de18189b0aaeb2374ab9c3092ae30c2c007556f91b20cf2aa7c71703f6553aab6c1db068155ae0518038aad3021c8d355678e2e1ec43c3507781de41da858c353216154de25b9536aacb0af4100556387e613aa996c7b5265953e638b94f8aac31c5c3d79486aabf47644019156aabb2c0c3d28ba2aab70ed49f789ed070d55660858038933b267407a54718c4a51c2045c5d91fa2022aaabc2e10485555625e800eaaa70efc2125551a6be1e2aaa7c7b10f15553615988c2aa97483c2e355499106220401c5547918a22f414782ee936f26dc4ba55458a2e525aaa1c4bf007155063d28b06aa7f04dc046553d803213ba179c24b04920a2c179553b9df6023401181e4aa730a2c17855378f7a1e22a9ac1d9067954ce67089c2aa6312cc2fe552f90f654b617188c0aa5706c40d58246aa53164c71e552785620bc2a92c543126a5494228844d02660da4014828907420e74799814f061e19cc08855258a860a3c014812d26020e7c157830d05e220ac136526786ce113422782e7026600a20dbc7fb0fee06dc135525f90de499a301c60b0b26497ca68441981060cea20bc60f0d46180c489841724a62afc53084191a11105e20b8d088c071a8c5668ad11a2a29849298d0908361b6a2fec5fd0c0522de30c8de0915f22dc457829698b30f8c62c552391ae1ffc54b9118aa4316dc007551f8c9235da693c4231a4e0c82a8ec93f1cbd546e47086271d3554661ee8f8caa2f2b6c1aa8b2caa2b2484a89c68b23dd54461f288d50672248414985431099543e46f87b9255d543646b85ab0b5a1274007950b83a61d62a84c6851f250d461698350aa0f074419c550383b21d6aa80cab719be33c4a8095032a0b218c22f5503880a45c688f9170aa0333c455b8cdf223e))) (q (q (ReplayFast.packedGroup 6 0x2c0a7e3c53f0f6a10ac1ca846d08d613643e784dd08e216d423e879127e6509c3368675073200a46088fc6a1bb15bc01c4fc7872e0e4c1cc88dd1f8e51b4b5688e49f8f23741fd95df11ca3bac1fd96652bba0acc14b81bb0e7e30ac55e8acf2c822d049dd8edb16110e561ca849d072a14fc7e387cf0bae1374215847d0f22131c3de90dd29b20f4433c83fb2b3a098c9d3872711b25b1aaced619278359a4af050dd8cf219bca6c83fb278243749d388d12c225364b3282c1205a197474d50ddac32577c58896692b393f1e1ca849d08565b241ca94d907a2102c2048fc70cf2175c33783fb08fa1e443e996d121ba3ee401c50dd92522f2cadd95b321ba5696819907d2b4a2adc3518a6d2b4556ce183833b23f20d0c69e95b2ada35a7475a56c9872a1274b6456cf882259e60b09678ad97238cb6656c98a7e10ac1ca85d729b219bc33c8fc7278216a41fd847d0f221f4cb6496cb04c61c7c3fc87732d9b308c46e56cb962224a45e595bb17b65694351912da25a2e0ab64c3fb19823ad29e0c307269e5b227e3c395093a0e5433c94d90bae10ac29f83fb08fa1e443da93c10812102c1e882eb1f8e0c1cb64cc39050a0754b63c3a32c5f04340074fc796825b1c1318fc72c5d5b1eaef907d2bba5b1655b96c394da57a2b56d06f0bf94f0629f87b509b2131c1ca94d90cf2175c33785a909ba10ac4a4954d27825994472841102ba042c0b096792d7e2374b5696c1861a079ab5fc8d90e4e5a1ab56c26311ba1fe4454838eaccb10440ae81610bf94f06a6c8307269e30e414283a30216104261cc3072cc90e5626e842b0a7e11f43c88db50e8e1d4426f84c709b21ebc3e487c1072a19d40148c39274f582c13187f90ffa14544454c398ce619d41fd8c392bbe2d0483e96ad156e325c66f96952d1e24a434d84312782062c9d353c1a7821734b5ec61915b54f060388ada987319cc183934f26a24fcc19f8431128e4f041b943959b6a11f41ca859111b616bc2db86630cc2196c61c96bba6a6003a61cc3fb0d2630e42b78c2507ba45841d1894d2d6f0ae42058038872b5adcb0596ab072a14543fe83990cd90e56b05888b0ff20e5475788e50bfa5ae60ae8038ad6f0fecb5ac9272d672cecb58c86716715abe59d880516795ab6b33907d156e337cb4a8ddb2c815a2e61283dd22c1599e5de8b0d176e2f045b48b27100a526642b92aa871f0e541c78296a783035c37f442ba7821d1c215960b2cce1f14a4c5667801a599c80681610071526621593c10e8e582ca4c86610fee1ebc3e095f51115526621593c10e8e582cb56866f29325a2ab56c4dd08564f043a3960b08fa1e4426387af0f921f04b55841302ba17f447296a32cfe0004b24d66b2c915aae32e87f70ada222ab45c42b27821d1cb05849d0e8e11f43c884dd098e1ebc3e487c1082605742fe968b2d532394b5156a793862d62b52c33906820c2c04656678b6a599ab51c8dd1fe255c2b33c00b0a2e599a6d8c9351b615a8633a8028ad3f058447186c31a5a00e4160878e88574fcc215569d8d8600e2b4dcb7d0b262e32b4cc6b90d325a5eab995f288574f04248842aad1f5a3c5bb5695964a3a2c591569390aa4b8ab48cb7b16aa2ef45c58bb7164e164c716870b05f60882b47d08516e957ce09b8139067d10ae9e0849d0855562e62c958a88574f043a883fb09ba131c26c87af0f921f0421586730cfe57ccb07568b97920004b29d041168a57bc752442b8a7e103421581370d3210c4b2c8c5906720144b404431886210cc37f442b881a5964b29842aabe716bcaf95653aca65a06184800eacff2d1410a8b16ace318643058ae2aca70c2c21554938ada00e29e0d3c12d02524aa4cc1610825524eb3f93c108fa137426f84d92ce216a433785d70cf25364247965329321f443dc9493006a00cc0ae81592cc64444007805f06165812a49c40d29b216a420982c12c164444468949306d2051421b9366a93319bca6c85a907f61e44b458035006605740a9815901c634f4b47800f0076017c185960f0f7a00048208b4d168e52645a5568fa222215444587bd0ee63fc4820968d968e38445a5568b8cde0fec209960b0e3e583a7e3c26100721c9c7e356538cde16a41fd87910f961ed43e788e52d1a21ec20981590cda1fc4b4590412ca62d1ab46c40d0cde5364888821b2bca10dc0758d3d001e00ec5599041169a2d1c5a58b55293358f4a4c54938826582ca49800f01562364332805ead173bd47f8800ead130ed41d78b14ad0f017c00756858e06375ab41cb4d13862d82b3fd3c12cfe5a060b0865d2926104ab3fc5af2782131c26e85fb0bfa23440ae960b082559ce62c833aa7834fcc9e0554d85825532b12c34103aa003a9e0d6730b525894b3c84129897312c8208b51169a2d5c5aa963d10164f02b12d6730cde00dc26c85330a7e131c2d4867b0ba657cca6c867908fa137cb1287cb0f725842b12c2b9057a0b0401985a907f61e4420696251dd659ec3da87bd11aa58ec33695bb2082043c62c91f9156634f41a189292b6756ccad286a32b4558963c883fb17961ed410d95e52bbe5774216843726ce22bc69e9624abe759f42fe853302ba57cab3ec5fd285e19b2b3dc7010f1e3baa5e5d6192cee46fc55b88e917961cec6158acf121e2e9c3078b8ca37f58648df5667acce) (ReplayFast.packedGroup 6 0x2cf20c7c0ff2d521dcc3de962b128a509c24c84c709ba0e4c23e87910cf6175ca6c818f1b7a55ccb7b4dbdac561de46de96dd966a183c598477997862e345dc8d57174d063e74d967d0bfa234446a85152dfe1de401c825d0ff20afca2d800f01422d040c78dbca8b7073c0dc418f831e3f723bcc033014a222cb6e418f8072063c16d825d0ff2516c3bc8ab711d6585c1a18452adff076c19f833d2c9e0e9c143835f2c2e1fe455b885519be244cb7ecf1516ad4bf697e80e706ca0642b7dc03311151de65368cdf0ef23a0440a94db169d36f64748ab719be36f2b7bc1db067e0cf4b2783a706be585c55b960999be4bd64898b409b7b1de46de939516991de65a98e8116491dceb5480ff08fa36d42eb94d90fa61c7c3c896090ef2003c1858ef50ee61fe414392f4ac135824b259041156e50c45a6963d14da1d0ab54d6d901fe5bdcb5456f983b60ce2b7bc7bd2de956feadf95deadeb2ce4b79cb412de32cdcb77ca7716795bae53b8b66a7df4fbc58e56e196f229dc5ba56d58d3657268e595c8ab632e74ad88ba2ad5303fc23e87911b6a175ca6c94ed2d524104b258b4d16a22d4c3828dd6ad531e443e987792cee5aa4007477986121de40ea8287067d5aa6b548ab2ad7f1af4b1856a986865b52b30c69b1ffd578e5668a6f2bc503feace80feacb7410459540ffadb203fa7edc92514b32cc43518b3481ff29641c9847d0f223f6c29f84dd1b6a175ca6c94ed098e1f3c17587b52dc63164b7080ff114e11446d28155029e5afc2fe96a881ff5b8c62c80ff2222003c185805f2cb647e405281bb050a34f43fc87012cc15b8629f8c591b6a536417594ed14b20e4cb7088a708a211341ad92f0adc314fc62c8db529b2175c88896eb0a2a197433296e10ff2234446c95ed23f202acb4356eba05a1fec10c92f72c9d5b8e8208b55169a2be4b1e8b13169e0d34b7156e58c02570e026800e9fb7296423e87911b6a175ca6c94ed0f9e13643da96eb00663f6c42a96ef0cca1fc43f996e52d46570c46a800f00be2ac404f8372ab870c240ea95c2addf5bb4007810919ca19b2b76c72704c21ff27edc94911860a0c145828d0ff2236419f904116823f6c5aa56eb929253ac461828305be1fecb6fc515007103fe07f81092dbd5ba65aa8e1d16d15b9e5ad8e1116bd5b968208b55169a2be4b1e8b4f206a5b8e4758c3513d55b8612e8038adbf5b740144fdba06641f455b8a6d13ba3f6c5a68af92c7a27ac5a756dda222003ab6dceef1621296652c96d98b5236d2b6bc6a31e8d5b465a795cf2c2739145b14c4b970e2e84b418d0894b3567423e879118961a6c52c86bd0d72137426f87cf167e5b54b69834326ce062c80155bf925223acb4196c9156e29b444395be94b311f43c887cf2da636d424c8b3f2da2584c4758087068629645599680ada72cfcb689493a03a23aa943cba515e2185c5bd4bdb97b62c42625d4930f6a1f3ca768eeb09be137423e8791284e175c59f96d718965b4c1ad80eb15664a1c07356d3ada62cfab6bc79108fa175c24c95ed11aa5b541a1901d14b240cab6ad6d111d55986b308b3eada734f4b6955e3abc62cdab69c8e92da32adc5368b371682578e59d901b1fed312e62590412bc62d52a49d4ed29255b265a683fd16c1524ea1387b50f9e5b245a08eeb08fa1e44af688d50bae354c5668a6f1a2a2caca4995db1e295b2659590031e265b06ae78b311a1242145d056ad96ae0ff45b5569f90ce3872aefcb5516d20ff4aef568396a20ff45b2566f838e2ca2acec6791b6953b63378db4a927221c39f8bbd161206eca7682169aa75a0c4898edb1df10e4e6a9849107254f069e0885d10b22eca9e0cbb510ce2eea215c35d06750e3e1ca838e872710ac6a983990b6a59e4238846d072614fc23e87cb0fa21ee43c885b527820feca49959cacc71aec2b754939faa0f74208892125960e5447953c187f600a40828cc10cd9354e1c98d530e8e1d4427b4d53a78214fc1c987cb08560fec26384a10b5219bca6c87b904c64e9c3938d530cba546cb074d538ff60b04b31856d1aa6003a9e0c3930f8a14fc1c987cb08fa1e4425086790f7259ba1cac3072d810e4e1ca849107254b2e15c82b3052d3f1e4028b66872710ac1ca8399091e0e4a1ccc47108da16d43fe960b17d60e64336816129250e4e26e84d91f8e0e54238846b08da16d4215847d0f2259e41c98c250ce64f0434992cb2cd32f248e752cba596102401c86c30add4b2e61283dd0ce64b2a8e7ca73239e2dcc5bd8b791bf62dda9e0c79127822f24b34869b2156473e53995a3275659ac5de91cf178159a61ee85b50cda0e5cb5692caa78316d4b4f9664872710ac1ca85b52cf214fc26e84d91f8e11c4235846d07f611f43c8961927e6509c33a802927821e442da866d072e0e4c1cc87bd2cca59a4b56c409007215bc3b988dcacd359dc1fd841105660a5c0dd9668acef2ebc5de87052ced59a6b0c892722561d0c6158a73157a2b3cb0a890f0c162df2b32c8e30bf5578639d8c2b14da2b3c54e889917863b6c5dd55b3ac3229ccad1873b27553f1e1ca848f072a11c4236842b1f8e3094ad995bb84c61ff2ad9cfc70856309433987cf0f6a0e542da847d2cf236ac1ee879108220fec15c82b3052e06ec59f8eeb2bba4e0439f8c2b157a5a3cb2093bb0c2a)) (q (ReplayFast.packedGroup 6 0x1f143dc93712d0a572295fd4fb07412ace7758ab3165e5a645984da9926a36a26e0cc370cb61a6c29f97a51b823fccbbf84a126e21ee47fa96ab2f2542ae22888fd08953706bd28c370cb6197434d94ed08e25afc3b9978e986f1f2c32dd7a10cb65982443c2bb056e4b8a372c3dd186d196e3728c252f42196c32f83930d3611f43c884910f6a1f3c4438dab2e51221e1ee8e751b563702372d77f2f42196c34d847d0f221b94443849121565864b3b95a7121e2b3468a8e6322962492443c53f2efe1b9434c8139026604dc01197a10cb6003432f869b072611f43c888870d8a5e943da87cf03ca576495f96e32e4a56faaecce751682576483e8925156e5b0caed4887aefe1b94bd0865b0d362f2423e87912cda1244baa8a730f6a221cb9595ea8dcb5dfcbd0869b08fa1e4435c86e52f4a42acb3b966b170e386c5c446e58a7e19d401486e50dce5afc16f8d9b11855e96248865aaf47338c47457a18cb6366c5f5579f9fde2482bbfc48f0cb70e4c066853f0cbe482c32d979f0942308cbbf579f8cbe5e76a6c8c21af3630848e2579b861a097c1d255978d86565abccc56d11115e5e35e8038af2b0c1c46e578daf1a00340f3848d2e215e4e238846b001a49a4ae45791860e0f3c1ae9790a1db43b47fb8b22a1db3fdc8768b08af230e74157844caf1f1ee4ae4578d8ea21254b88d4fb2e2200a2b69c2e508a1304e5aa95b918255a0e5df8b6517422bb45918ef92d063f3a95fc7912f1a4afc3da87cf2dc60d6cb69578d92861aec38a8450ae535ca4492578b962e071c57e4395872a22babc4d34f07395e1e2468028872b0e541ce578587a25c4612d9710af071a6cbc0576584b65d9414b5781ad662492bbfc74711b95df67a38b089e870c347a1577b826a017aaeec30d2bb95de6611839c9b835764b268ab714da3bac4928dc1288e1cfc0e38b0710ce2c22af3d64d156e29b47758dc12bce5ddeb37873e9bff2cdc5a08dff16755dd65de8bc51bfe2ebabb9c03902160e92bb8c00f2edf0c3c46e576d861a1c8cb0d976b83fe00e2bb4c25f03715d9e8ec8af69d0f20147438f76aecb08bc161566facde2c3abb1ca870fc95d861df8f76a71b2eec5b2938d1611577613483a49e9b03341c983072bba14fc2eb94d9269e3d3461c575f893e30e2baec69b1e8d577606683930a7e36d49a78e75021a577206ec33f01ba0ce2badd2cf007137fe6ff8886aeb32e847088b86aeab2f249d5d3ab17055d4633483a4ae9f2ef45b293bb16115d2642c8b3cac37586c01c56858fee1dcc44555dd8ea20c1c24d934f18720e7473a8bc72b3b097c00740cdae9656740664ab3ad925772066c0cd0f722acab12d0412e425c8c5a68af916262d0c42c955e956703343e58ab29fe700dc7f94ab3aea25d2c06687d12c0a5a14ba78499019a1f44ba5835d18b22acc2eb962529b15a1606687d12ea25d2cb029751019a5d3cba585d729b25d245a085a908fa1e4480197552d0a400aba4c8d511f25d24148833aad0b5a14ae7575794ee2d32baac69b2bd95d4e10a8b1eaea35d2ca76574fae9636d2adecb372b7a5722ba6c2c300715d2e3e280ccae93235447c833cae7f2ea45838b63155a2c82b42cb3d2d0a2cdab4cc5930c123b7a07fc33f06720d8c04640cd8f2203fc3a3875109ba033426387af0f921f0459f86732cb619cc33f8c250cf214fc23e8c5d07d62534b4c95732e920ce41ad808d009a17f436186c50cba00e43b996d4ad332f24ba480612e955a0664b8e2c819b03fc3e08b3f019a03fab24cb5717722f0c8f18b6a819b137429f875108fa1e44263849d0f9259242d780cd2cb25a6462c96812bda17f409b88d5009a0ce4064808cae0f34bc5a956818b5e14fcb4c964f11aa57b2066c4d9098e137429f8791128e5a04b4c80cd0bfa04dc0268699011a031437f5681a06a23ac55b8cdf2e86592a066c5af09b2131c26e853f2d3257b42fe88d52be60cf434c8373019a1bfab24d73f2c925d1cb9d974518b25d24030974b2e0e01ec1ad968106715d2e4748ab7192e17345975749aae6593ab9dd5332e755d1e5a2966b168d5cee47583532e755d165ac966b16b55926b24967eae87244cb448b131bb62d0aba0d6892e0a2c4a7bdcacd206a3deab9fcb7d2cd62e32b9ec913121e3be44028b5313862d9ab9dcaff29a22bf2b9cd0352e4623ac56089671656085458a8af507fa42c2b9bce452e6b44f44925733a17e1daab98c2152e5f387458a572d973e2d2cb4f8b5eae572adc64b89252e56219c5c28e2d16e95cae5c38e2d16ed5ca6494968310ce5c72b93c80511315c961a18340ae472d4c10a8b24ae432d4410a8b22ae3f01540074cc38b5e330ab8ecb4f07fa2d8ab8dc6a316615c669e097179c222cd2b46d6e71c3a5a32b8ac21516215c4e12e971185ba0a5a956c51525595c3e5a586a3168d44f689e8b66ae1b1d94492570b913a09f444b5709ae0e2e2c5bd860d15e15c1eb388b6d0c262b821c5c38b070e0a9412b5705877e2d0ab81cba107e22e7a07fd59d01fd26deb068b12839726dc0e5561fac3e2c12b80c0392026003a092c12511d5594649289291e265942b6cc373156103feb6c80feadff0d6419e40ffa9da03fab70cb732dc22df23b9c7f705761ff20c7c34f15b503fe07f87730f7a063cb7bc69b2d5324946decb3910ba) (q (ReplayFast.packedGroup 6 0x4f041ba839d074e56cc5db8b0d17822f145de8f77100a1c2c5668f211d0e29ec16782c904aa0e54ae4892713923e0aad9c3a716821e44671907cab4f29a49e0869305160a440eb95a2ab4b080cba655a39bd60e7446d830f04060b0c01c8bf997f2003aa26c0cd0eb5196e534865b03c551161ad9582a867057409b805ea85f4c0434c523390f648ca7b1d60b1ec54eae33896a0a37f51140f150298a2a21e43fb4ff788125b4a7e3c3c521d53dee0f08c389bff4714a6c4bcb90ce290a4c1c1bd05fa07bc4c14ab3821a0e7a539c0272865251e3368535269e22e673a83a3057209b2457c1d9001d1d1e14883f88cb70a441d04395976e323c5de40cd829e1ee4066439386ba2ac217ac5b50072042c33640cd829e1d1c33c88af0f6a19cc1c980cd08d619fc2da865b08da19b4a17800b021e0bd45e4847d0f22473c5f58855072a2492457c3932b7d0e56aec95b887271d1c33c8673184a053c32d853f072611f43c890dd072a131c1f993712b7613743da96652cd11d1e0a7865b098e1d1c066800b0b6a11b4336812d285e043c17a848f2bcd1d1e32d83930e8e16a4a6c8f7b0e8e16a40a7865b0a7e0e5426385d32cca19bc1c994d90bae30dc23e866d021a22bc45c8471201522e63c895bb2c3259dc3de95b720fa569455b8eab2b4d22be3da814e8e8f0e5429f84c7029e196c23e879107e64dc425084dd0f6a16d4b3294272cda19d401495bb2cee3f1cb0c890f159a29bc68a95a31fee53445b943958f5e053a17ac8e31985053e0a783951b52196c5e5853f0e8e12842da8fef0fa21f2c1f9866d0ce619fc612800d00164dc423e8791115e043c01a80332d0a0bd4138962523de0a5c0dd8ab3166922be32d8bcb0a7e1d1c25085b5072a3fbc0a786731b520fcc336867f184a137c26e937108fa0f74add810b12423bac0c8958f11fa23cc07482f92b422cbc5988593044238b21cacbcb0e8e0fcc29f84a10b6a196c0a7866d0ce619fc00584dd26e2131c23e8791072a59f40878bc9006a22bcb4291ce915f2f2c3a383f30a7e12842da865b029e19b4005867f072a043c0198673098e1374b3e8c2526e222bc60882872f3d22be3e78bc90942003423e87911dd609c453988b918ba47bc45781bb0e7e4eaa45ccbc92ca65a421cacbcb0e8e0fcc29f84a10b6a196c0a7866d184a13649b884c707260f74add810b072a1f4c349856f00720b6cbb2439597961d1c1f9853f094216d432d814f0cda042c61283dd09b2131c1c987cf1242229c6ff8394829f251c5e5853f0e8e22e43e584a10b6a002c26e84d926e20fcc32d847d0f22509c3368675021e00d40a796850dfe25045a095e31aa53fbe47095ec928f2f2c29f874711721f443e584a10b6a13649b883f3098e196c1c9847d0f22509c3368675021600a4add86930ade00e412d894712825e44bc649478d26586477591bf278240a453c8a9d0ed207b416182c52bc222645d648b98a7e2f2c3a384a10b6a196ca13867507e619b400584df09ba13649b884c708fa22e4a17810f2cfa00d40a786ff128e3fbcb4249478f223baca2687d32b66251c6d19708a89b1e443e78943289a577a45ccbcb1172579e23e8791167e5766597966b166122e629f8bcb0e8e4dc41f984a10b6a196ca138675005256ec775866d0216137426c84c7072611f43c885fd117258ac3e98693237e15bc55b803911d60b6cbb283d729f62f6a45cc5b50cda41bc00687910f9e080c59f8b371172229c6d080c5186e2d04b62907c8e8f1d1cadfc4912e955136b3697472e765d1286ec8db0cc647127e3d0dd170d1d1e3e287469f3f4d3c18380fe9e9b2384a2647478f821d443a3865b0a7e0e4c7a68c250cfe19cc1ee9161129a5c4426384d9092230843498f9f09223a247e34f4d8cb614fc1c98f4d0052041409c839f11b60c34187963f0cd956f628b800e9e9b1f043a3865b0726131c26c849118421a4c7a68f9f8ade19847bdc6652b393d361c987470f8212446108f4d0f92008c5e587510cb614fc23e87911d123e7cb368f7b2e223f1e01c810b2f36003a7bdd6671ef63f1a7cfc7c909221e442d795ed001e23545a0825f073a0e9ca7d8f9f1225516e37c84509f8f244c48796951b820efc7e34f9f959a3454b268b3e9b832c8c6ed8b64917316d4336810b117237047cf8038a1bb2ef4b358b769b831614b3148b991720b7c86e4bcb9796123c0664bcb9796196cadf84c72a3619bca2d8679072656f4a6c8dc104c63042adfc7c51795516e3e58bca986f30e418382852f112f2e337867929b2174c2d4865b072611f43c88c37093a131c3e984d9091e03346e086931dd656745e5810d0cca042c2fd800f0ade234446a803904be07e4a2d4c21984256ea61bc48f186d37fe12d90dc986f30dc2d4865b0ba614fc24e84c70bf62354468867929b20e4c23e8791019a482c0868665001e56ec12f839d074e37fa61bc48f186e19e424e866f29b216a432d839308fa1e440668f4d0f9e3704775959d021a003c186825f073a0e9cbba95e72c9a56bc55b8a6d2bd25ddaacec66d2f364714187963e9b8353641318dc111b21c9cb1791c4986f123ca6c853f07260334a7d8c23073e0e74086959c83cf53ec1318f4303ce30da6e0d4d90ffa30863328c20986f0baca7d82968cb7196c32e869b0a7e30dc6e086c32efe) (ReplayFast.packedGroup 6 0x5c96181837f217e118461d430594362724182518985922cda83ac943151b062c6d0495185923bac44787912e4a243483a8bab16462c2491381c7069a23ac55b8a6d13ba1cfc33c852d16ee120c4a88273184925461a68825151a2a444bc807323122544192574b838e0d344758ab714da1cfc24192270a5a2af453e896325c22b044b389dd2e5e21c4bb284012e955d961a6897d151a209400d94e105fe302aba5d383104a2a34548897d12f205041de8424ae5f071c1a688eb156e29b439f8483157a29f44b192e1069a23ac55e8a7d212e1d9c3b48ab7124a249c2aa814d1f0642fc8a392a6a0eb0b24b928eeb0f225cbc5838b211752489c407880d0cf22dd46d58b21160e0d344758ab713ba2ea40e3973f169e2d8c4758ab713ba29b4bba886d2e9624a4200907500e60ef4194574b90da21bc4758ac112ce2adc4ee8c9714da1934491976520ea5d2c3059240aecb1aa4bb2577596c623ac55b89dd192e2494493814d07fe5dd499195ceaeeb19342ed974b0d4e5d963398b9eae97261c60d806905fa4412b97d7251b565cbab9ccc8f0aaa37cc4758ab714da27744428e03210a053415490a30062441c4fc8406ae5f5c9416487910cf2593455e8a7d1be642141548867124a323c2aa8ab7150e277453690351dd6193459b972f15ea2c5458b8f83212e0ff470189c91436451c5168305860a000c27f87e30fd2203c8de572f855205342aa88852e5e2bf44be80311c0625c44de807325b207d2b97c885055215540ce9227038e5cbab92c2c90f225c9420a973917722ec45df8b0f2c6e2ca41a688eb124a563455e81f114fa5d2c647573985921e44b9c8b3aaeab23ac55e8a7d124a1d9c4938f8308b25d365058486ae9742142aa814d033a27daba2c64d0bb65d1c42a9744ae8f250c2c6821b27555d164758abd14fa2adc64b89250ece425c4938555029a01a44c350d590e24352b9dc1c726f95ce683e8ab72e562cdab97cf830e7e20344e48a1b08b246f427f8c3aae57337c76d572585921e44b269711956e337c59b8b3b2dd33b6c5a055e7895e003a6d7cbb51be62eea3a2c35306aa2b5a223cb4f10ce2d42164c7452bce1f0416484470e3220c43ad8daf176e2f0442e87c916aa5ba48db95a5208136be3e495e70e8a111c41887190eb61f0416487911b5e56948db965a9b5f36bc1d39739052220c438c81d923de143ca4b56e3968a5b1670e8b58acdb5cbc5894dafa2c219cc4a64447acda1f0416487452bce36bc22356c1a7825a62858cb3d15ee42c459644478cfa309433991ef03c245843ad894d11ae236438d871d2c9e0ce40078447009e0a5c13880370a365b54336566d8f820b243e4966cad333c54595566da78259b459542c98e8a36bc16456698cda04b48fe47458e8a2cfa5f1c63f17c5560e3038bc917c634f23a2d6990e8a1f04af387910f9259a459596c50f2223ac80e834311d236f4af3860717c61e443268927124a3c545978403080a5b042a295830e9e20cc8fe8c592da7020c1a055838e3249743ad96852ae607842879582ad8b59a45a08dbd157a29f45508ab719be249c4928af7167a2ce42018ad5212e243c59c8b3d0e32200440d925d0eb607840ec9497001e143c01d8029022e25d485189572d871c343b356698c9a2d04595966911d223ac303901d17c65724b298403080a2cec59e8b392d5e2cbcb5096c097c716a45f156c19cc6182c4c356a1a71e155454f8a7b191d59a69e08ab7157a337c5438aa12b92594c59d8b3d16725abc3858f77271e59a2b4cc7450f821f24b2c56918c0a13442ff4e9f8b6e3a7ab45c3b505f60e12b3bc34d06ae2b62b36c92715ee06745885669876e0ee41bc90ff210d579e3a6814e8e8b0b243a7874523fa579c18395f2abcf0b243e48b3f10021e44af3907caccf217459c5663aba25722b29d3c1124d57b61e895eb85120e72ad1c94508a91d163e082c90e9a1d143e495a32bd3150c42755a3851e0a2414a8693072a4f041d0839d02160c34ad155e7956e578e66f8ab3921e2d02164c0cd05922acc38c875b2b4a5a2caf1925d1843309438c93a71841578e38c87c3114e50ce53487f8956750cc3e082c9184a0f749e08deb11b22acc98d54338f920b24066875b0f8250cc0eb8c24a8671d6cad28a690d26078c148916126fe19cc4a6800f14d2078c148937f0b6a2fe4a1995e18816577e2048038abb35b044945559861a0e941619558a6ff0c3c9bf55a583c23092a19c1e3051629a432d810b2b4949762da95be85930b2438c87c124ba4ab432e9684a4bb0b2438c87c124ba16d42db96bb0a2a19ac99a82692bba1fe4b05888aa4bb03343e082c924ba1c64adf94332d765764287851504d2075c3fc80291116582c9805433861e0434743866d274e582c2878515005250cc01c55d9819a003cadfc51708f61fdc2b59684ab674d4c13481b90a2a1fe415f888a85931f0416495b32daa0c1c9e088d7124e0fec743931aab671f04b6a82c9019a1d6c3e093c11bd656ca4a3c307021a251aad9c1d9266a07640f083071d0e251c332830711ba239400795a7895e11ea164c7c90f820e5416488d711b24c6cb6a8e87821a47141cf866d29b24eac09c85350d310b263e08395019a0b24085875b14d2196c18683a4872b4f046f542c9a89a1e4406687c12b4e078c186819514d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b640a0897d144a15ec242852b0e7501a64948d210e0624343ea888f08025d2c03497a692d75eaca8c959a80d318544be896b06a6309436d8e8d04e610740098069037e089a2efc2c9166e2bdc2ef8b2e9caf2adc5368cdf2e8a40ec89d8d21210e24a22efce570f22177c7318b348bbf09f4878834d0bbe395c5a08ab7157e298466f8d152e8a5dfc59a50f18bbe395c381827d041a223c3c888eb124a2ad455f885510e221cc6b68a6112525e2487897472bae009401385212b26236432f92a7174e185436d86d90282300a953c92907f62adc5368abf14c2337c68a903b254e244cbbf83a7073e2d2cbbac3b9210d575e3c895d6ae8f1e44164827d1cae177c4928855041a5d1c01280270a42143cac988d711b21c9c392866d03ca2d0438188eb156a35b455b892510e621c44949789157e298466f8d15254e244cbbf83a7163a003c027833eae8f1e4413e8e570bbe43c438188eb156a35b4492887310e224a4bc4820d2baf2d0449483fb156e29b455f8a6119be3454ba2903b254e5dfc58e898928062d2a878c70311d62ad46b68ab7124a21cc43889292f122afc5308cdf1a2a2dac5af9745254e5dfa2efce5704fa0b24106888f0f224eec55b8abd157e337c53e8a612f36177c5be8b71122e5d14690892908022fcc4be8a252f1d177e20a89492776223c49285df10aa009c416850f0b12575c46182af0ff5395e13e820d1cae0d4c492885521e1262662c83072eea3002377c87b05ca102437784508bbf10543818ab714da1f5449485df2076262272bc2c9041a09f4ba397af16b2357472b57af8f2223ac55e8a7d2f361c0c55a8d6d124a348449488551cae2dacbd7978916b55ebe49483fb1a421e4433885db254e400c58a97ada69e0c1cbd5c39f2eeb0e7408297a4ae8f2cbc20a87910e0623ac55b8a6d0ce21f54447974720762624bb257478f2223ac338888f0bbf105455e8a7d2f361c0c55b87d51a4224a42ef8989aeee5d2c59445df99be5d1495a427d841a46244c48b3915ee1e442ef827d11d5177e1a985de84fb09f45974a2f957e298455b8a6d02e6186c9e386e10a52536a412c6a9157a29f4bcd87030d4e2fcc5178a0b156e29b45608967104a3064a6d8c5b02e2121c22c87670ed6248c105842684fb1e4455e8a7d2f362adc5368963192e19cc44797470036007c53381c504fa27ac11384832eea5ea435386a90c2a302c4be859912d6004c03285c6aeeb2adc5368a670e062af453e8ac112ce258c64b890d0faa5d2c9c197752f4f5e9c58e57478ce65d1abd4cdab16bd5e9e1fd83fd16960c1ca8c8c249313262459c525ba212249c14f82a9043d262657b87911312496cbcfcb351cc62cba92dc9892312223c3c88b2f16822af453e979b156e29b481d8ab72e8a2afc5308cdf166a1a9c354861512fa45ec4898a2524b55d1e3c8974716692aae3928aaaae8f2af453e979b0e062adc64b86a30d4e1aa4b92974713015cbe35386a917e63e8e9d48c189313462434d820d0f2226249dd88e90c0e2cb42c689431cae1bfc43c887b1f4526268c4820d2e5e0c4c4c48b40af3707c443993beaeef0fecb568307269e0e747a1839f04c607945e3833eaecb2b044b38ab714da5dda4c4cb2f156e5d143c88abd14fa4f5c536903b19be325c368864d2f3e249c68788552eca5e6c0a08e5713120d4c5964989956e2af453e8ac112ce262487857a584c600a2878ce5716592626536903b0f221c0c66f93a9084e109460c8971075e284c87890d7145a262401d800309521dac105873d10022cac9d582632222304400757a1956e337c9d4574599be498ab97c7910e061f54447974516522df4b97974b10aa395c5b557458f222cbc32686d1156e29b481d979f124e21546878703187e2af453e93d719be325cbb292a71632395c81a9744a54f1c0c55b8a6d187e40ec55e8a7d19be071c7c3873f183225c44ba8483142643c486b92a712ad5d1655e8a7d27ae2adc68a87032e8a2cb493b8b10af3f1c0c55b8a6d187e2af453e93d719be325c491814d0ece1554bcdd765130d5e4e296890eae8f28548784e57ae8e20bc9d5414f8f2211f472b814eaf1f30642bd81710db95e3614289f0af1303cc305924d0b26052c02385e5006247c44fc8301080d5dfe30a890f1e1a2874a718912a56b4ea495a420d841a2ceabbbd38314cd5dd61a986a90d4e248c1ff90972e4a260453381c504fa0a044b78a8f844e2a3c00957658d6a182c5f996e918315d16536903b19be3b64ba257258d5201a2b74d23f122543c600281ef09521daa61fc485103e1cea106c20d167125462a89250841b254416487912312083457b430590ce23acac68ab7157a29f464790850aaa0ffc0a68031130226f450a81f50bc20684516420d9dd60c141a9820d0bbf36ac596420d9e8e0d4c4338eeb0c9a43c453c8ab7191e23a4842820d14d630ac61f85dea1e3337cb7445df8aaa177c87882a5187643fc23084a909fe286c50950f18aaa0534018898113f2285420385e1095226bc230837f0fd108366f9820d26fa2d02182c86706261934475958d124a2adc55e8a7d191e42140a68555150e07bc0f888671f06260487889c9142a38742f08305145943c60a68555150e07c4018898113f2285420385e12e4a28b2182c305003e095487845e18aaa1784231c4630951) (ReplayFast.packedGroup 6 0x44f442e9165295e2d3c1a4824f07520bec89c57e9afaa0b2403487d32fd25fbcb5257f18c0e363abf7c01706b20f9461281db05ce5ebc19c8309040e0af415b844d12320a5ab52c35907ca19e4612867f03b65a92bf6c6732fa95fae322835f0106061c7d657e9afaa19ccbea8069129a523c9e0867d184a47bc49082892ca65a641fd9358afcf4f045da8b6715de2eec1aa8305860a2492bf2c3051e8d5f8e0ed8028afc3574469757df973e186c575557faad255fc2479572aaff55a4abf91f8afbb2dcc30c8ae8aaaf07e4aab57db924e28b415481a126c15f660348b3cafaf09a40dc57d580d20b24b7a57d39a5e2f0abe8cbdb11d55f3e5d68b6123c62d32be6c12f02620cea79bc8d51e6e55cab7ecbc310ba5bf2be5cadd15be478c57757c995ba2b7c4e18af280ef2e2453b8b8c8087010c03b57c78b3201d2abbd0d72aee253abe2c82d28ed5f0e0f281ad03525172bb4c30d2ed15f0618683a2a207058488157bf85720e7abdec2fb13615eee149934aaf73096c1ce57b78b262cbabdacf9310f640b2bd9d4fb08121142874ca6d13ba43a451657b1801202326bacd75156d5ebe1ac81db048501a63e780689c7f38fcbb757a9938e46f2bd3d1bd1bed5e3e612865d0cbe5e261ee82632b7623641d1577f86324b52bbbc3a90692108abb2cb4705f62c62baacb4b05f62c72ba5c95d142e1782702ce0516255d1ea7d97aaa8073b3ca014bef910a2fbc854519b905e466ab53c3d703b60c1c19c5545801a1c94aa25621928632faaebc1cf04c20a5aacdc36503161152a49cb4f13862d8aa45d6a7168951de2879352a8c704dc0144e87861e3a1ca318038a8bb4ad428787fca7bb522c01452b5860e51dc014519b87ae0ba413181db052d4626adc89249313289c4c450f1942a12a286ac5af021a0c3c7438cf3074a42be36282670071409e393830d204d3e8e17296be9caf4d4c7a1850f29f5388e1878e8697c70ffc95a49f98042306451589f8945f21c4253876693f32fcc2bd8e2280d301a459f498997e615ec0b586dc91534d4cb174825903e375461f427da0762fbc48b406980d24622106c2612c41079e39285172b4d01a60348679041a01a41c78b390f220b24447820d00d219dc13e80cd0cde20940f38b0f160622a48208af9124a24a442a83fb145d22a65f18ad727ba186c55b8abd157e3454786974514fa29849eb8d21233609cca6c41e78f220b24447820d00d219dc13e80cd0cde262483e9041111e19dc4128415124a24a442a83fb03ce28bcb1e8b132c020d3455e8a7d2f362adc536896319be5d1481d89f91f0e02bc4bc88a912e928be33b94fb2f563d0c46c830f2b7a1fda0f3c1e7169526263c880cd104a2f8ca498791157a29f4bcd8b4112520fec4c48b3513f32adc536903b2e8a348455f8a611a2a395c56e861b1e1a466a412c825161e2c0c57d8e3915ae2f8cb268af5114f345493b4825904a593481a8925156e2af455f887110e6337c4b18a61114e2d7c58a8b6b038e3e1c93190a9233625e44ba861b115327544b78013215d229e494840117e62d0466f8a6d2e8a40ec7d1482597c620949dd88e916be186c56f4825956e29b466f8d2112520fecbbb97ad2e8a40ec41294031685209672285df969638e456e427d80d219dc59c820d00d209f41c7c82f29b109f606682c9041a01a43378791071e09f4475882520f909f65878b030bbe1a8c57f86250d521a9c2d48ab7157a337cba28a7d27ae2fcc01889f904fa2be489d8c191fa209cc014427d882a0dd413e8855080e249a2efcafb0bbe4f74b268be315ad177e55b8abd19be5d1453e891727ae5cba1c7c0cd05920834034866f0f220e3c9dd88eb06860d3459685df28ba20965f1901c8bbf53ec13e8855114e22a449383fb08990e3e066870305920834034866f111e1e4455b8abd14da337c53e979b104a10541c785df12461d9c5a0903b2e8a15540a6803113f2500c20345df956e29b466f89270bbe4104b008b13169640ec7c386a921a9177e55e8a7d2f362adc55f8a6117c653641398b411a1e337cba28913166a1aa45f9897d1832289489d81210af628bc56e438f8d3653ec13e8855124e0fecbd5839b184509f62ef81e7a9f6536413e81e705d60e3a412c791157a29f4bcd8ab714da2afc5308cdf019a01a4337888f104a2dac5af903b2e8a1a9c3548bf312fa30645128f870af62c544898be302422b7c517c61b0dc12096066820d00d219bc447879121e220941fe8b2a904b0d4c68a9765104a4104b009277162520962dd87d517c60d4c55e8a7d2f362adcacd8ba715e628bc412559b99be5d144e1972f169543c61a98791157a29f4bcd8703156e29b466f8ab5041a01a433785bb21e20fec491814d0ece15544c08a150bc226c417c97ab269e2d0481d97452eaa5cbc4f581c7163943c61068069124e2154a6c82630ff2236413e83a725e9177e9a7830704fb536413190f10ff501f603e800e80d32ce413e82c9041a177c0348b369d1b41045a64069911e1e44339806915fa2c0c7318615156e2afc5368a6116061c0c4928d2110e63a32034c6730f2201a2953c5490ecd01a60348b2ea1e319941d1406980d2249443997a91cc62adc55f8a6d14c243c2034d3bb124a2adc55e8abf10e6325c4b18a6100d143c66908703111e5ea430a8e8d8db6)) (q (ReplayFast.packedGroup 6 0x3834a698ced15bd31ae4ee8abd14fa293c635834f1c1e2d64bf28b769c1f0d3c0388e4725b2451c8e58a130bc133b630d861916e131ae56f8aed06925f924dbcb25163a2c8c58b97ef1cc64e244908ab70376253454382e718d508fe0a797e92faa0b2403487d304121e4411f8b2115d60d3c475896d956e2afc64b89dd13322bac1a78679184a19cc5ba8273173e5f7c0388e4725b217348a390d7090a25b44b8801502de030a4b5d71312491d9e5928aef17462de45a9919d069e186403882fb156e1cdc8748125192e16641d98c090b9908fe381814f2fd25f5416480690fa608243c886790cfa30943398273047e383c4748ab7157a29f43b38ca305ce46bc42e8d37149e33b44b5892513ba325c70785552e2626dc5c08ae3168e1aa4038834f19e2441c89749b7a3be1a8c573496b84c63044b6f47678e0619cc70788e9157a29f45608967156e19f433c894d20aa49bcbe5885d1a6e293c4b5876705f224841d3960d02d25b124b5d7131c091d9e3b38b7116b243045a24767992e477c4b58b5b21822d1a272d4290b1e15843fb423fafaa309413986730cfa19e438180cd029e5fa416480690fa61e442ed85af03ce26dc65182e7047e181c27291af10ba5b7c49288e9157a29f469b81ed10ba293c3818ab7192e08242aa97130ece06ec0e0824306862cbc5958cf12e4a2cd23b3c8e9157a29f4527855510ba34dc3818ab7192e1d9c9c0881708b212a45098a171416121c8b9895303e6249c0a6895cae27155458e8b130d5233c4ba597daadbf0b9caeb967dafb2003a8d7c8e9156e325c5928b7922e646ba11fd7d50cfa26dc65182c900d21f4c61282e72bae03342d781e70cf25fa40a7867f012219ccb3e86c30cbe1974362858f2d0a2364007805f007217dcb89823f09d159f6bea867d136e328c16480690fa6309417395d7019a16bc0f386730cfe19e4381814f2fd21e44007803b235e5f64bf897ed09aa08fc2fe967d2e260294b6f57f19c1a23ac0c797ef963a186c56c57d984c64dfa8d7cb2515de2e8c5bc834f233a186c0388e47156e233464b89dd21d217340dd8c09052e37d41318b52936f1e4403497e92faa19e4339894d20aa49bc42e814f12425b6c1d38f15136d415633e94f712413ede612891905ce11327a5c2b7035e081a795cd2f1781053e0a78b3e9e5338d4527414f829e2ce26d3c7910cf219f46128b7519460b9c30a8e6327122adc0dd8a8718d73cc414b414f859201a43e98f2b06ca005c3c897d918d620040a7860709ba23a455e8aa114fa46bc7944c6b9b4e5f6416480690fa63cac1b280170f2203340a7860711d22af45508a7d1a6e07b479488031675053e03482c90fa65f5479597d91e96369cbec82c900d21f4cbea8f2b0ce6005c3c88679029e2f245d088e9100631aa7a5c673002e18cc59a814f90ba105410487910cf219f46128273165e18547318ab7157a2afc5368aa114fa298469b814f0ae2163c44e86d90a8a0a747db4da7afb20b2403487d32faa3cac33980172fd25fbc303863f0c66369c42e879111d22ad455e8a7d1a6e07b455b8abf14c235b43818f4a9e532174794876692d72e0458e960f0b260fec82e896b16953d2e1b28415015e3094139883905ce575c1218f5b18222cc47a58c972fe21a8c8a892470db6047c82a57f1801e2e0458e937f0b2641745a557efafaa3cac6d397d9059201a43e997d51e5619cc1b280172fd21e4433c867d184a19fc41c82e72bae0334bf78bc911d22adc55e8a6d14fa34dc0a781ed2852163c12185611eb61feabf7d7d9059201a43e997d50ce6005c2d781e72fda529459757ed8b5e2adc55e8a6d14fa293c0a784a32852163c2af866d2c5e59f2904c5af03ce44e6050800e9e572cfc59c80691e565fb43c882c90fa60824bf491391dd60c149e080172faa5fbc5b2880324115fbe104801727821e441828e1d0cfa4824a7b880316a13cae3c8806905921f4c10497e922723bac18293c10c9a1b447958b6316422ecc1a488032fdd3cae16480690c8a5fb43c887d304125fa489c8eeb060a4f0400b97d51e56200c5b28b2329a62adc55e8a6d14fa053c70e858729ee2d42bf6cb3900d20b243e997d52fd244e477597ed129a2484400879104120c149e0801724131e4433c8c2504e65fccbf88b5916be2d9430a8e6327122adc9048c6aafe31e44a698349157e31ac53086070c665fc2bf9c791162e2c745918e6318d618cc70a8b18a4133df464b863324122d6abf8d7e517422e1c3518e2725ba4c1c49683ff20455fbe98588eb2386249455b85290a962a1c2bc87e3144a28649284305a7822ed45b38b2517760d241825139a2722cfa10ecd0f04395f4642e9698a73f1a6cb9b47678e065fc43b3526f96ce2c949cf83a916a53cae16480690c8a1f4c00b97e90f225f44635c85d0f222adc55e8a6d154229f444b8571029f1e44381885d029e31aa3b3c70310ba316c5358a6d18be2a743b38f2b112d44e6bf497d500d21e4433c8c250cfe19ccbf983a707ba5a649cf913d10ba219443191652fde0d245cf8b75169e1c0447582fb22723e1455b90e9145a0664937539f976a2d9c5d18b2516f22d4c38183491cc60ff417d8ab7158243a451689670382451c9cf9776afe701a4bea8673129a19fc7c742db907227ec16d94af0ffa159c44557ef90aa) (ReplayFast.packedGroup 6 0x24fc0d680f1166906b617b8bb929262b3451a96d111c22dd40d69691285a18d44f8c36b120d06b64708631120e0d0c1b18c6081e32cac93f88e105ee60544838343021e24fc32681ad2082591ca1a836b2e4a03c20d6d27f11c20bdcc0a89070b5e17ec539810f127e0fd41b0933f1e6e12bc6da91f5116222ac29d8699026e57cc97681bb13e206b43fc8b411aa62b345378b3b15ee5b243cb937cb02b18c493f4c3185f22334618833aac0724946848acd10e6100451a8a4121ce45cc8f885e4a4ff043c49f9602a0f30bec93f4387a0f20bec1c35079a0f22c62a1ac3430c9a591cc0a8b5716865d0c1df8acd146a277c95b8add06d65b6ca1a8320b02b591c1a1904106d6602c38180f0ac8f2d14c0a836b30314b2669f92b698c72dacb569646870f0e1c5c695d116d648445794387ae862b344d9859325922d6a087c10f070d31865a78bb9173e2d8cb8e8aeb29264aa427a43879cbe605a078cf1301e22bcc5b59115165103c678996db2e865a245668ac713be26cc4f38599210a3e144938385070e2c44630887301e2441c631581996fa2b845ac8b172e864aa48605817966a580e5958f131a122cc264ecb6d1ae22d62087c10f06860d741b38369166a397c64e410f85ee043c17695459472606434c4a398a865512087c2f712062384c0b82f7120623544698a3928121a642a185350a7619b445e88c7056a223401a9603021e00241c94a3985ee28e417683672c7a606609c813308a958f67c986992a8b14ec4634a399cbe0bdcaa296db302e0d0c1b48c9d174e2dc45a58b1d17022b9c1da8a38993b5b6cc0a90412bde2c4cb1e8c9d15b9605eb6d890b0c92605c5d38b7116962c745818b8115ce0ed41a58a38b02f5b6cc0a90412bde2be4589963d15ba0d2c64e5815a0822d12aa2c2f714e631cc1ae88d111a6238448594270c920064a048f930d323df4aa28589098213aaa04c3e3026e26da17bd4090cf20bdac09cb1f10062c8a78bcb1f15ea3c5c58a58118cfa30948f7829312410bde03487c505ed603e8b0867d23dd0bdea04867300d21f4417b580d88aa57d40a98d2c85ef0bdcb2d580b96c22d3458f8b73173a2ba41fe9114ad2341045a74fc38442171217bc0690fa22ce40349409300e0bdc59e98050ce63f0c47085af2d2218c4a5385fb08e6158c33e851ab00b601c6d4893506ba19fc1f29511184a547c14994b7300a0ce2c04cb77170e45445d042f780d25024c0382f7291e419c49998091f872cac59a91e316b644f47898fc2b0132d4cae69736b00f24c4ac38c24b00b014404658038fa20852a04d40916710d2e1a58adab0035c545895753ae46592cbab8a772ea55ffe15e8206affb21745e157fb90ba2eb29d9cf5b04ba27ec9d956fb806a5beabfccb5716fa2e9c5798b6b16525ab488a51cba3962bcabf8c54310a51b2638e86c8ae975f34227540980d21f14bf84fef8612502217bc5af00d2238431885fb095e12cc79b96911fde3fc446e94a72e96080cae187f10fea0e4c20682c305ee5fde145828d067d5fc6bf88b40afc35f845e14a5597122de452a8ba2afe35fc4b785757aeae2d4abfacbad17562e7470a8b82afe72eb45ce8d5717055fc63e58068afdf069c00757ed82e6030ab64cbab2d924212bf4c86716ed5f9e3058b789afb182c6be9246a94f529c33657e5984a198441c96eca217442c5c557df908e075c3ad57db83c21d6abeacb4b168a2c4c5a180bd15b95f2e2b3851aae9b2e840b98aec824f049c0c84511806a002c288810f0cd95d2eb48974b014a00e2631cc6301ed5d2e0f3800eae732cd45978b11134a2b6ab92cb1f0e062c82b89c67523f9386602a912f1c315b7e53996698a2e59a4aa24ffb8e163feab62c515152d59ce0a9815d01d10c1618282d4ac1b0d640e88340ab2b0d64b3953d5976a3b045d452818a1e5652937c2e70895472e5be8b8d23be2ca2711c5b71c4546be38c9028a25f14d43364f7d9f2640a2765cb7d0c162e32723cedb171937fe32f8dfe9c1f0d942294da7ad122442630cc61162131ae46b810d1d964dfa555c02329b126de46a833a8ecf1b6c3b3496d8b6a2aaa4b5cb8d0fa72d6c4e18b468ecf2d7c4e18b4a8593005c1b286332bf90a7653e8aa110c24efc14e889880d30b240348b36860b287c4ea42a3919a44120a7c703029d08fe33f8836829f316c604873a80d32cfc3c882c900d21f4cbea97e9029e08fc40082090c9a19e4612867310723bac1518b2115d62dd44b688b685474f041048767060a0a8c5974767a7822c9458e8b232fde2c5c4748ab7157a29b45438f7d154229f470193571132293cae490852476494467d8a1b1f050c169e097e716f21054635423f80d208fc9e082c91dd6053cbf497d50fa61e4433c867d184a19cc1828bb516422bac5d98b75173e5f7c1a788b71c8e369c9c4913f26162adc4668b63181227748824305a7820824182876712d60a8c5b88ae116ee2d141a7880305f64c2ca678c8b23864f5422e90df0a525d324b5cb1d162e398c55b8abd14fa293c4b58d36860b4f0410494f7136e0c1420a8b2f18d60a8e15188b71cc62b9a151cab7157a29b464b89dd150e29f45278d371c1e2b9c5768615100637ec6268f47210a45cc0cb848305464a02635caef17760d3c45b8abd124a29f4b9c4305860a44bc6358ab6a25f))) (q (q (ReplayFast.packedGroup 6 0x561e41c9788aa1b1f24a8655258b2a195aa62c88f2989416633c9058a9df24dcac38f0698171e5c6055149868e45229a2c60f26893ae6a7b8eb89d0f043474352fd8c7e4bf208ad4ef0229320e3d08c82853b1e4c14e48b9860e22e248fc91f2a49532601394c8a96b008ca5a566d8f2a4f5a984c609261146e618391b883e71c3c0f9565588125e425fcd33517f158ee3cb979a986f009c61b561b91c25952b00c30d2c3521ae385886a817b185c05e549f801a527a9fbc2fb27ed3cde46d8f36abab008cbda553585ce5ebaa62c75f2781079e2da81e693071c3c4c1547f861257525fdc8e317f551c62d39470a8f31c5ca3c547b8a865312a1fc58d287d506e471947aa0231c9c80853318e3a5f7a4a8c52512a14a7e1849534a4a300dca3f52038a4a494230ec7170c3946be14a9330a2870bec9018e808d4b0d94a0d41758b26269436c86e10d4a05d288ac073248d3da6418914290c31a940b586da83e721840f9876899ab218494f8768999f0ffc66a423d905246ba078c2f701e23da46678673222a08f49d985af11c218c42ff8907294e4cfca1483f309e108f617b80f11ed2333c33991150b5e238433990670c6217fc2fd89071202529c25794292c020fcc88e80d106da090411e8c25123a2464aeb8297001e1fd402b8f34ac03238438c883109ee3cd402b81ab062144560788ccf20ce3da488a53b38e3220c4ad2875685b70dac324890711a20b6c418875703ba309216dc36b0c92241c46880171ade419c33e867f184a247448c82db2bae13949d984f107e61ff2954ceeb145949f629b884c999f333c07889351ed25b027dbce1516ed39765af8b6516b61a8c7a38b62999f03c43398f6901e20bdc33e867f199e36c45288d7911a224043189114999f03c47b482f71f6e601472e8ccf2c753ede7b480f105ee49f4b2c8c251b520a3c149867d19460d9c7db980d048949f67b482f71cba4456b448b2a9dab24c44158921184a0a346d58b2b1e263b527b4c0f10ce603c46d582f716563c4c7b44251a2c220ec12888d1184a24041468291118e135c7784f69b00e24c4820867f184a34741748ed5997222fa630c3232f7a276a128c67d107635e2078c2f701e2094447085af18c218b466d8901127a3b54b6087191e6e237276ac2510b5e2384630862d0bfe03c417b8901127a336cb60871911ba015c18881ab2e261d5a667d3c11e29318693e8c6106ba0d9cb2d4c61999e252c5a082f701e20944470927d199e23fc76a8c6106c60d0c7b48b389dab16bcb6f8ed49ed32cac88a96c915ca3da288acf132c812b964e192a915c9333e12888e105ee333a630c25111c20bdc3188901129609442d788e10c6217ec25780f105ee49f476a8c6116ae2df45d38b6b16525804b5691149dab16bc2ff8719105223743ab80570356003a630d27d16721934630836b2cb53186b6d8b2f1daa59b45a58c6115cd59b630b8f6915b949f61288fd701e149ce9a681df049a092417082069ed32b7cb4f8aec9dab49f47b48b4b1daa2b9a7b4d743159a2b3c5638ad115a628d45458a6112ce448cb9496830d521c2c433966d1ed22d0c95b8adc9ed3249cbde84030b2e2fcc50d914704a637da128c2f72eae09441ae927316623da4c10534d83b24d32938c4a328293da617b80f12eae09441ae8c7311a250244258f689aaf2d2c6ab8b529a7f2bac7408cf59a7e477a467cae72dae2bb2128d75701e2606c5a0825116560bdc4a09715064f0d9c938425185ee0c9c1288b30864f426438c8829235e1d54321858d23ce6074a9e425196562ce459796db1622164c17b909912820ed456d8b3b0c1a01c438588cf136232bc5188251064e33d457b81bb08fa33ac4688758b037606c5984dbd9b7a2e7ac0dd81b30432cd46decdbd1c2151863249460b0375d5c07882f7303e606c59c581f8e3220a43aa965b303b24fc96982ed09ae231ac0dd81b16962d1cb6b8b50b0370bdcbab9041127e0bb4aa2c3672a8960663239752b02b191c1b1890aaeaf5d5cbe7cb2b165a2ce48f18b3caeaf605c07882f727995d4e1b5890aae5b41e456d53cd927a190c2c6890112161bfc46893cd030e4eac628884b0516231ab77c70b24055b463b992f70ff95b26b968ba0ad133c4cb074c9d993a2d121c3d5a1193a5b241c38ed5aeaa31821c3d6d1070e1c6441488c90eaa11f476a4c61ad122d7c6308b1cada30e1c3858c4aad932b9c56f8d7115c5327664e8b70ac8f0d8c3ee4ed59daa5d0ab02c71b0ea950b61b587dc81e303c45a04da1927a190c4858da1279942664a08647213103c60789605128250b417b864312160d741b39658ac0b58145d4942d2f9d581659c942d2ddd524e251857109cd50b6078944101e224f417b942d11c218b4480542d81e250b417b94932c0a368649e858d1b42037c8fa84ef08d653b2b02c2f7279b24f42c686ff02664eac0c6803500664f34ad8c8c7118a20bc44654938c8603c2a16c0f1127a0bdc938527d969e2dd45b18b2120f22baa0d6c64915d503c607881ad16722d04a1694352eae49f4ba9836b167a29dcc05527d86860d8c93e5435ab622e9aa16c35d06ce58120d6c1ad167149fe17d9438835b03c40d697e101e25bc288ad11506d62bca93ecb2d13862b4c4b38ae515b531861a3927c835b0bdc64a410f809e04a404640f1821e) (ReplayFast.packedGroup 6 0x218635186091bb648445668ad1146a2904530917322a221847714c2191ce05d403b97171682094612893c110621c643e28755092230826ded1c504d928ce25296c293831efc2454955820a0e9220ec36b154501de58889551c6e01dc5ad895516be44f4708416f82de1b6a16dca9f14be0b6c36f40779662255403b8dbc85b724b420e889c80ef2cd4a2c8b2f00ee1a8c42e8a3314862bdc1a282d3038e164c3c9860914de28d44e089df23a24b6cbab822700e248a203bcb2f28b2255403b82db0d4621745198a4285b7531416d82090c12265c56d54c5a98a3842a2cc95516790b6e3e882daa2af455c7324997946a265c4ef914880ef255403b930996422c7ca2c8b2880ef2554473817506ea01dc3bc51778c9227c63e889f0999f145c17a4a438e0618242c987931486129c52f8a9f2612333c96e90e192fa43844b84077a86a252cb7080771c6f5fcc5d4407780ee2e14ae78b63176a48446ed881515d62b346b7917680ef38dc03b582394e65fc24aac8e702ea25549d0c9310cfa19fca7b8d1d124138de30493a11a1228440a58e3714bd580e1878f97238a508c02f53a1a742414c6848e11055a27da4aacb1116822cc4597859312aa2d845ce95af0c1250946ed8ae9159a2b4451a8a4114c23bfc2f286d908fa1f2c324949292ab164c4479603173e2d8c3048ddb159a2b1c51a90e7190245cc68483ff12a9580eb018b34b04324a449283fb10aa409ab01cb2d27431a8c30485932c06376a6b9c725274126263e58d7292ab1a8c30485931bb62b345688a3514c2413477f895513116016019810b0cda14d47e68a730d320e8c09b8e873006146c006826cb007145c134800eb003190c3e2890aad13600c59c96892de55c1e03b8b829ee70e1c4a08f730c86607cc004f73870e03c435d8f72870f03c41c38b4f1626600c34d9706b00703c435d87cb2fbf24f4321858d12164cfc9b157918c862a8ab75d6eb16c105d60ba8b3e9b03325c66f8d811dfd5d4e0ef934d1d1b093412482b1040d122e38c848a82eb05d47468f2aae972b3450e4e8d96723a34598982116625a245a087cb165e5e440788ff308261b342b6855f0ad224fc1ae869b18e6318c4858fbd117a235417598270c0e4cf4ba98541074e5d2c0145791965e24fcb44835d01e205840aa844f074e2cc45a080f10d361f2c49f890b0c0e609cba9cb3512262b345688a3514822984712910f0db602c456d56899b62419cc024e8d81e21a6c5898e8d1a5e2c92885c915147d3cae91880f09c6f29048a84cb1adee03c2609c3611961245664b8cdf145a38dc618438781e21a6c8004175af221a6c1938b7b176e2d540ba86bd0d7600e403497df070e1c0c3858baf177a3cac27fc94305ca20a443d88be870f01a417d8b8b0b262edc34d864d20ba442c4d88a7915122b34535838723ae2ebc6d58bc1179a21745278a2f125e129486f8a1b09fe46dc5de44ffa6ae380c27f43878d7a1aec01c869b178a3cac1da894305ca16344638801122905d61938b55176e2e2c5bd97911792304c38087030e162ebc5de8387082a3fcc0ba88311b565aaa609c32716aa2dec5db9689070f304c193d7910d360e1c35e86bb064e600c5a780390e061c2c5a68b512ea65c1ac01c6bb300625043218f73042a607e1b387d11215600e34d96130d361aec35e97370e1642f4bcd88291c8a2d92bcdcd3f00715d4e4148d3e864f0e1c19397530ce62ee2ba9cb75170a164c8a18b4ea73f26c45638912a3531f34ba94327af220e1c35d86bd0d360c9caf7803923523dccb8351a98ce65c1c5a18b57062634fc4008bfd159a42d6b6d89b2864f0e1c33983269aaf0db44854327af220e1c35e86bb0d36355c85a980312820c9c10a50b59aae3dcec1387cb1dab190c2c692d31b1b00649b14d57a16a5e6c2c982fb062646a44d88ac71b4e00e440097371a7f24f43e5858d1b190e1ebc8869b1aae0e1c5a78d3f304a584a69fc387170a2dd45a7831317725a447a88d3e870f1a6c18987030e160e1c76a8b4d16a2249442e8b530f7e607a76ac3871daa1a6cc11838730423b561898e8d8f964104631c93f06ce0bb47de86cd02c23dca1c3cb2b273e1c0c189838704a23bac74687cd1da90e1e1898c9d20821f347a8831330160e1c63158259b62419c7754d57af221a6c6ab8b9f16ea2e145a786090b260becc12905d1366275c52e8acd12ca5b7cc148a1d177160a68338dab176638545da5825969e1a6cb094d57af221a6cbef98251aae608e6978b889aaf60946ab9829304a1a6cc119067167a53144925823b0465f82c15cd2f174560a6c12869b1a5e2de2c12d8251655609e1b4864924e960966d58b2f16622d04c11c59322853d4632480170fa240ac366815f02aa3d42c0dc34715b5603638c88292c155f7e918979098c7318c5d3425192621efc128414fa2e6053abdac00b001a0c42bd7c53d0b1d5e6e7228b5aaf2303c459f578985ce07743524175974a2f141da870f0e1a1c0c2c98913159a2b4451a8a611dfe5b7c8b9894f135228240ba8529091135162c48d44ad135a24adc8d2eaeaf4134b4f8c192dbf01cc2e3569f9032072462d56899716164c8a18bc51b562f02993c595264d25ce4378972a5fb005c97e411580120452641c35319055a0e3688006923f247c7ea54a98f8252a2a5ac3e32969)) (q (ReplayFast.packedGroup 6 0x3a11ec1e103b208f44e088290732003c1c880389caf01dc7ab88e702ea4a043df8719047a270441492330eae4e3453497f3092253ec9bf8039001e102c72b538d8f7e60727abcf572e314bd651a91de9eaf3d5c59c88e702ea01dc45494fb2c225eac18788db1e861c6497a963c915351dc45452f580ee239c0ba960f07f64bd472b96092bb94bd603b8719271a583c1fd88e702ea22a4a7d97ab05f20c3c9d6880125ea003a9d6c6a30c1250e4b8693acac7b60ac007869b0a2e4bd43369609820a47f2454d3351151571e1b487dca8ef20cca3b55918cda041434c538d80ee36c4bf052f58a2e0e6c7fa87f6a56b077cae9407780ee2cc21ccc49507325eb203bc07725032ce4899cb352dae2cea822cb652e9a4e3252aca5517853d46a1a93c11c2123e61fd86a32b8d01de473817500ee4a0447c83070e4e09a4b04959110f200e408583a32f8a4d3a47cc07711ce05d418388f911a259f48028ff32502239c0ba8077060e601c47c88d11ea259f482294eb200a04342088039238a0e7c2af91af05de1f2c4605045a00a043446b8307304a3e5c4ac95a1305d401608688d718d64f743364f5191f2235c46880772502239c0ba8307233659f40868f511fe6099c336850f25693d46473817500ee0c1c8999281300e23e4468967d021a0d843e689070c0e1c947a894eb082200e4bd68e23073e36d48d7857f200a0e9c4608b2f208a55bc03092f4a08b08dc2754f5191ce05d403b83072502601c47c88d12cfa04341b087cd120e181c8cd88d7006a60941c8983091f301dc94098072266239c0ba83072c123d4482285b7021a40a4ad988dd006a6094c14807f2f8623dcb5588f92fb20bbcb1e57c3860e582481480350b6e0434c12982900c25684c168338a08b3d44473817500ee4a04b048307300e44ccb3e800f0a2e5f0c01a8a7305ea0794177869b1f2e57cc9a7853f12da128c3e5963d11ee2ac40308b2f208a309e2c98c269ea3239c0ba807725025824183980706c2466c7a885b7021a40a401a982507225684c18d8292ba660be030982d874e2cbc97ace25146a2b3497a5029821a104401c839f235e40a21c8c10d0b6e0c1c01a982530520cdc9bf8f97072160a608685b700be401c743582580f6027c02f4f5191ce05d403b92812c12003cbdb8f50ac1321ec13395909ea3145c03b9281300e239c0ba83072f8600d417a869b1f2e0e9c9a7853f12da128c7a895a10bca582451f57c3807210447be80252f5959f66b9800ea50344cc473817500ee0c1c94088d111ae1c94393948f1296003c0868c132a3e56ccb3e96ab18d639d47f98f9708215aae0868307269e0ccc287805f200e19b2b3ec8d726a2143cb7b866cab675e340f2829126fd523e1ed967d18494a0689988e702ea01dc183928104d2523cad981b92d56081415e82bf1a9d5aae4738175060e46bcae9548f91ce05d403b91332502523ca1a826903a20754be192b50a6e384c627548f84d2002418383db26b251fc1d18105106e03fc9d397c2a503239c0ba8077060e523cc12982906720cfc1b1810f074639d4131826708225aac01a800f111601fc9408028b0534d3c1eb850f2d56003c2db810d2fe219b49569684b04b239c0ba8307304a0794bc6829305224e9c1ce582591ce05d4183836103b65aac00797f128ba0e4495686cd2d0a3e5c9eec50f269d0e4608685b7060e388c33683910a1e4f72b55d7f12b7f16d428b95bf0ee65aaca13548f860e0f6ca479825067223dc46e8d732a416096183982503ca0a4c9d39518b04b076c6125757804a5d5abbdc7570eb215047cf97578046213ab61c719060e0764beb513391ce05d403b8e3722665b0c3df977b2eae609446b871d263629cc4a3c307128e043480388b90666017ac12c307304a0764af98c50b04b603cbf99802b01f008c0f08c50b0074d3c014810511715d5ebbd807722665b0c3df88e702ea4d34c0180272fe6235c38d9757093616240ef933d200a251c0075803860e4d3c9a8833b03c2043c45c57f3907a3c72bbdd6c311ce05d403b9459107a1efc78e88d12c8d5d5e9a896cf907a126c77856c3a2665b0a7dbcb711f6e2de2b61cb35298b1a8c7ff514fad5e243a899c8e702ea01dc71b83070e3244cc3df823d138220a4919875703b2078424d97ad269e00a41cc84111f2e003c2db807f1d0d44ce03b88e702ea0c1c899914f11a622a4b0897aca8b30d8c91448a98e3220cc28787732d0a5aac74988a90cd94b6e3e38361298548a6183934f26a20cec0f080830051453e99a8eaea2671c6418381d904d256cc41a904790664ad271bc307301e0f6c71b89190cfa19fc61295a501fe4d442db810d26fe23f467f825b2d9e1d7271bc71910625694610c75b019a1d5a430cc2504c656ec9d382518cca0e8203bcb3100ee2cbc6108b21173e18245b1859311ce05d471b82511772376c5638c811a120ab44304e379c222e7a610c07711ce05d4b8b82511842215442e904710ce453c5d18ba1105208f43ab92330fee1fe401c82850216600cac985b7061e60147cb815f2ef53086473817500ee5c5c1288b2f18422dac58a860910aa164c39586a310e6219c89e913316ca1c64414823d138248cc3fb87f91b0200e423e8a3f0276600c77f85e5007628c43b291f105fa26c2610cb2f2e2e308443888731622) (q (ReplayFast.packedGroup 6 0x57f43ac87552eae1d1aafec4910936308c00789550eae4beebb4884e92ab29a44aa87468de31af40858e2326364eac86e959d1fc90bce3e280770c86005cc0c836b12660bcc01993670de2388c05695fc85e70bcc10381d31eaa4bec1265609861a0e72aefc3071cea0e74082810d2f1a03fa7cfc2931f3d56fe1778283051a0e72ac8c29303d15566019803705764d7c1d2839d048e04143a3554585662312a5fcb4d169e2d4c53b8b5685bb0b74bd9548f8e32098c8fe87fc847f24cc11f5477af6e2cc2a1ed70717094fee5758aef14ee2ba29eec517275646bcadd538dadd62d8a9bdc14108493f963ac82930ea93dc61878eae999f33340858e232bba003a666c033006a333a0d9c035300901de03b81b301e21a6c1cc951d2d5106ce03b81b30d3633341cc951d2b91386621e9208836701dc3188ccd073223842d791330bf617fc1b49827014612cc2578e1900721a4c007840904ca0c341ce88e10b5e241446e84410366556272cd7e916e938fe187810d0072017c904813526f5333603b8399199a3dc471f869b11c216bc654800f2b2e1c9428b82671cb13dc631888e10b5e17ec2ff84b3095e32a42d7800f2b8643542048e869c7f1b1436195df21a93336666839900ee23842d7893520ce36c448f8f711c7e102c20486312d3a3f92666c077199a0e6254dc367127e2a6a93dc207049540a62a187549e5700d4019810b001e0bd41368535257d0e661cc8f2a8ecf5f240b9876688cf1f3472b439987321f2c03b863111c216bc4838467060e4cfc1b188dd20523d4425984af24f644762d7830711ba32a4007810d200a1b14a5f803900be0ccc904502986c60c1c31888e10b5e1c64364871b2266003c36186c5021a00e4904934f06625b3a233c39900ee18c447087cb120e119c1b69029271a5e0c31888e10f96241c9d085af284e17fc2fd80d1096612bc88e85890a3656429c6d3a10f9618c447085af22c21b0c362938d275a003c38d93d5892242e29d6c71d28094e36187810d00723f34904d7bf074545862ff85fb014212bc98d9405001d40a603b863111c20e643e5890708ce0db49d085af22c232a4904869b271a40a4007538d8e4a145cacb887b251948262d79427241217fa850c8c7117a0ad41774a4da7ba1fea233c46700ee23841cc87cd0c62324c72b8e5f126244cc59a869b2b8242846358a4c88cf01dc47083990f9a18c464985af1cae32a472f893108ce1a6c3628cef2053341486a4cef801e029c6774c6b96224b2456d44679f9a16bc2ff8467001e029486a830f18d640a415c937ea6770b8c1254ca9861a32a2964d2c91bb549eebc19132818701c406151338b5e17ec2ff8467096644ca8b0c8e113823abc2488c22a293212c3aa509589de13b429c858e99630d8c8d94399873232c27a0c69b2ca1395e1b591b28fbb4f545dc439980ee18c43ee894b073201dc72b90952dee23842d785fb0bfe12cc2578f41226741bc857d43d0cd93d0659b88e12a3e3d0284ac7dd129601dc47088f8932f185c4cb4e578fba252c84a80768fbb0e6403b88e10b5e1f7471f8631073201dc4708e572cc23f9282ac61722913f962d785ff08ce41bc0538f578cda00d4a1e4f5189da11c4a0f4e5787321f7403b85af1cae2cdcb3088e10bf612bc0078f511e820f6c7f24f5186c63d069e08eb996222cec5968b3d2abe2bda72bc86100ed38dec098b249bbf2cdc59d880316791f763ee863100ed303e0ee875c812304d404847dd80ee23841cc87dd0e361c74007810d2cc2303a05ecb11165a2cd405e8ada981f16bc2fd85ff1c32158c33647dd80ee18c403b8399181e38dc2d788e111ba0c34187966111c216bc00785fb08ce11ac85c867d1d72458447e87dc981f01dc3188c0e9a1719fc6128a511f41303e3e385af11c22374187830d1fa62404007836b08ce1b14053860108d624643aa44678b5e17ec2ff847320de19b21ccc07711c216bc1cc83071fe23abc46e8d73291e003c86a810d200a33cc36280392516099c9bf934f07ae143cbf887fa8733119c48683990e4a1c9c00796f71f9a31aa0f5c29103d50e66233839900ee23842d78c0f280a23842d79770981f2434c1195be98170a541fc446780ee2d0447085af047e119c11f88d9181e043448e8cf3074642bc63549a58c6223e63e88900847f08fc82a446788ce2372430c36b0c6a3d02233c30d061e003c48c978f07350e661cc894b00ee238484588e10c6249ea1ccc8a90e3220c4a7b886084a30944add407780ee2cc211ec4671225088611089a480ef302c03b88e702ea0e6411e835d060e0f3c19d8f3b304e043c1d188f92f19302e59c913316722cbc59a8399047a01dc6d588e702ea2d0459b86a311f224fc3e58b111a16240c1a185930c12414c38190a526762bdc0388a31146e325c51a87971a12309c62f89b11856258c52e8f0d104a284425282ff1815342e46a88d10c12384442a90ef05d6564c0128d0b2e8d23e66d5893f05da1f34aa24779adc250d43048ba9176a2ee440a8ddf1c491256bfd8e10873308f41cc8f51166a01dc47381751b5230941478399092a0d9c47c891e892b24d41ea88f908990e6611e807720ce1de41c8d6f1167108f603b88e702ea36c472b8f3b079e0d740ec81e11eae1efc9fd893f11a2595411e88b93006043441e8755092a) (ReplayFast.packedGroup 6 0x10ea7dbc87d1b3910ee9d08e2301e21ecc46f9427127e3cac1868dc50072042c1cf890306d210eca4a4f2ba742388c07887b311be3edc0078a731e5612c44545427a742388c07887b311be3d541868dc50072042c8e2839f074a06a409c83f91df60d8c054819302c53bee4c48efa9eab4e8471180f10f66237c7db800f0b6a3d5423982f50cda21fc08287870d320ac49eec5430a7623027dbce2324d23e4c0078105266a32d27aad3a114e603c43d988df0f161e14007887f26be16d4136810b25563f341d0432781e20c9c6f28e23279a237c7db93dd284e3d543dc8c569eab00346da8f5503f653ec29d942f896a52c2a13d3cd01e24cd4007942717ef12ec5fb53dd806e29cc46f87ad18ae4f74af487570eaa069c29f826d285d4f764409027211a12ec00753cda09203c27dbc0f11f6e4f343dc830d01e2237c797888905760e9433195caa79b3edc07883271bca388c00787b911be12c486e52ab860e311a7dbc0f1064e37947db982324d13ede6f29269106647f4ba381052602236c3f7866c9bcb247c526c93512fd1b967db8b6c864f03c41938de50b5e1b947119823284e41245268fb925554e9e18695caa5574aac1868c46a55729cc007955508f614d434c9301110e09b2372c0f11bca16bc37284bf0c625992372c67d0dca1c7c74490488dcb309433e85af11be094479a8e89061a308c95595552b3a1b9486e52ab91be237418695552c3537960788de511b21c84391800f021a388c8e28c249bcb03c452688df006e00d43dc8d9d11023682526c0f1149a388c8248a4d1c460c9c07888df30461ee493490dd0962308c00788dd1e5e198c6f28888a4d3333cbad50dd8f161e1415f8888a053409c802c883007129360788ed5149a03c446f8c2521ba237461187b91f3f12c4a4f46e5984a4374128847b0cca1b947b9c88924d13dc65bc885916ed3cbe3c381ff035e5dca526c0f1149a3b5639087230e3e19f4744800e949b03c43dd88df184a437446e8251184612c4526878b03fa0bd2128c67d29ee309433f883704c609426d0cb3d1b1b2cd4685cb3119eb385459d4a4d984a11cc33287850dca22221cdc837073522a63c5935f0f090c9e07887ad11be0c9c4a589031c461c5c84588a906da0c1c62385b5115e5eb424d9028915f1eb438b88af2ef522a6193894b01e2237c71187ad0e2e304c5398fcd115257a479748a99c463d0c3a3c00f086312c4248896c872b11cc00743878ace158c3c2432781e21eb438b88df184a3f9486e84912d990bce38b8d0a847f24f43e6981881e301dc04894b900ee024435c80f10ce65bd42d786b91e9a18b447093ad22c212bc8998f71001d024603b88e701220c9c1c38f7312820d74c009688812301dc321809105e649d4c1387cb0b1a0d7476a86bb288210c411f42f380ee02444a08643303e0bcc1838f3b079e0d74b2a95393002115419d978d0316043c1d142f380ee02444a086730c860bcc20584090e8e00e435d85810dfe10c49d5818b120a23441ca8801274e58621cac39526111d1e204840b1282190cc0096310812102c218858100711bc64a08643303e42646c642f3812201dc4a08643303e247c17996f489ef4fec5794395adc22d04a1e93fb19ea243a179c077012208fe32189410f8a240446a88d1303e19c4a7d920b073a041453480292bda13da048c0770c86024449e87cb0b1a08fc17986bd02a61bfa11fc0770c8602443e5893d120208fc3e593cd0d761af4bcd883f27550bce9459545082108fe6d086710cbe482a048c0910e8e0e5403b823f0de20bcc338934f10a6008cbec8f9e85e70c1c17987270e4a003c08690050d761af401c928b0572293490447478e8e024445495df07b65bd2454c747012201dc32187c50ce622a495588d12bfa57ac2c3849b09e24f7400c55eb860e4d3caf5884eabfb1d5c3aa81d903c2126cc0153dd80ee19c4a2c531b8e161f9297dc79b1c614aae3e2830700ee591cbc892ab001216dc08691c5128d4aae03b8673060e4c6c46e933503b25dea454c8a92f5947265e18fc9177d1d1e0488077060e190c66488d125b61f441b0890b12665bd2048c09107f6594c03b8747047e5bd2378c7190de125561698af68e8f02441fd96530e3201dc04886f1ae260bce9d393aa82fb1e6c955409181225bd43398076812301dc32187c505e6024400c8d5702fa00dc37b936282fb024417980770ce61f14378820502fa00e435d8e230e8d1bc603b86730de1024617980770f8a255401980ab239216dc187810d00be024490451c9a63600cc01b91c9001e07e40e99600a39312447f293aa92ab01dc17986730f8a1bc40be80390d76388c98d89552392074cbab8bf90eb23d5424d976900514726779895497f35d5c605495599122fe20bec6730f8a190c35e810b1c4602a40b1817d23921bec48046f18de24bec01c46f18d7a333a179c0770ce61f1417986f112aa0c3c08691c52755255698d93dd061a09941ce83a512aa041460587569aa30c3c6a853dd991242e2378c7c50ce61bc410295fd0072422c35d88d111aa388c3a38673115200e4bd586bb0a2a4f748d78e232d7557f610287c512661bc401c86bb1c461d1c97dc5150cea523c9d54747a6361d1cafe96090922126c3a992fb001d58263ac90b914d25822afec7550eae124453497788e8f))))) (q (q (q (ReplayFast.packedGroup 6 0x143cbf88e5a999f25b428b81b3064e1af4078825102c237947db496d83660c9c0b080f1199e00cc01a888911be0c344b64ccf9b0a03c2375d78d07450c9e07887b9036603c446f8265007230f4371832711b65d42193c0f1274e03c446f81b304ca30f401c86e31aa22fdc1288fcb12820c9c22886eb12010c9e128867129f509460d9869b01e2237c12887b304ca0c9c1868dc500720584334cd5d1e5d0c9e07888df036609443d9826527424cd4955832710ee427c3309593020a19a4795850699772cc4a3b85e48cd330f46678038864f03c4128933525564e840d9832700661af45398fcd04da4892193c8df0f66099461e8327001e00e43718d50864f237c3d98265001600e47e5887f17ee24f437488c484cb15a42b6878484a306cc07888df064e094418695cb0cd2099401981612bba22244b6c7b91e5d0946078896d064e06cc65d816104a236163dc8ed4997703c40d988df1b0a3a1c46f86731f9525b619381b301e2237c4b688db0cd232ec132803302c20e94aee81af11124832132c8df007209941d290158f7230f265dd33512db03c49d380f10f720c9c07888df19762374187800f096212444b690dc9f971b34aaa88a8997732ec19381b301e2237c76a8fcb0d9a22a461e90d52aa93f2e76a8cbb01e24aac0d9810b1e56003c28b8fb7b046366c3fb4f2b82be0584b014efb921e244c40a96229dab32ec19381b301e2237c86e8ed500663fcc3718c3d1aa2555276ac0f1064e06cc01c810b02c212c4711cc231b7b36f41d24cbb81e20c9c0d988df0d7a30f4bcb8cbb199f220c13387ff1aa256f265dd66103652fde15a82b10f0d1ba637486ed12011b8e15b82bb0f0d12ee37186e712010c9e07888df036615b42b493d083d709b49bf41b3836603c40f5871f0e2e1c8c39088d7064e25044bf84bb072e003a25dc0f11b6a2fda193c0f103d61c7c46b8327072e4122193c1b30ce603c40f587230e4200d401b800f0822388a0f5c1b301e207ac19387b3127a21f42c288c5117a0a3c9d5432781e206cc25d87b912820c9c07844bb81e21ee465d84bb061a03c40f58037006a237c62b81af0822198c1d24cc581be006265dcf2b09752fde2c0942e958b42644a0864309de607c00c44bb81e207ac99a81b3158a19cc46f84bb0f5a21240668bf72d9912ee0d980f103d64cd401b88df18ae0e1c336810d001e12ec3c285610402237c32184ef0466241a627c40100612b1644096c5275507ae0d980f103d622be49e87b3064d1986131882f0ff107ae0d980f103d60e6e4a092d6864f237c90b41eb81e21ee4330830d064e03c446f81eb07365db4019810b11120e8c0d7878687370c340d381a90f0e3ae41ce41eb81e2237c0d98661064e190c4838673115e07ac338934e83d7237c1868ac503d65db401988891e5e0fec493839b22552b1618681fb28fa222415a90151d7208ecaac48af83660034004867301e222bc5fc875703ae4eaa330c0f10f720c9c07888df266a43741cb85078962003a193c0f1036619cc1938ac50a0e4e8c3308c4e958b333c81445079e560c9e07887b9036619cc07888df0ce24eac1938c3d1c4649a400788350a2e00e44418ac4864f03c446f9335199a5dc20d9c0f103664e8419388d70e461c7c824810d072e19b453980370a0e4112193c0f103661ecc46f8ed51b8a0c9c01a8fb6864f03c446f81b30f663b546e2830d064e0fec61e840b021632ec6628efb225e4d3c1eb91af0b120bbc7e591698f022302897c30d00120e8c0d480ffabe603fa77dc00906c2074477d4cc58f66237c6624cbb9daa0c9c0d993a1061a03c446f87b3187a102c08583fb1f9a0e8c0d78cba9f97237c65d4f73804a3f2a7aaca5912513b5607881b30f66237c99a8ed510fa0e1c3c2866d097658ba76ac1b327420c9c07888df0f6630f4205810b07f63b54336830f001e11cc66241b381e206cc01b8f5511ae1c84391871f001e043433685351ee629cc822c69904da04e49bf4f7383663d5446b80f10e461c84007810d0cda14d438f8037006a0c9ca7b937f1f123f542084f5583660c9c1fd80f10f7203c401b803511be32e46ce4f2b861a572c0784e8984be0e8a0d9c0f10366235c38f93cd072f04348978e88836703c43dc832703660c341cb83fb01e2237c61e840b0216252c480890306863cac75c90dd0f0e13140fd81a7035e19246d683a32c3247241d38911167a2b4c4b38fc920893cae07888df187a042c205830d04d20e8c79591af0ff93cae4a580f111be2404287934f0c922cb45978b4118d62cd276ac0f1255660120d9c32701e2237c0d9840b1d0e30f20d9c1b31d0f1ee407841b3872e0c9c07888df187a3a1c86e9335021603c495581b30cda11cc6114e878216333400785b71d0d30f64548d2d187a1e1a743c0f1255619b47e685350a2e1a640078137061e10ee9048e86872f03c476a80f10f720c9c0788397061a572cbf28eb911be1e1c696810b08753ae61608888887703c41938397061a06bca5583a287372cecba48eb8872f237c6c2933311be361421d88dd072e19b433f839b001e11cc7b982c1057a45a21cdc39b001d36162db976e8877237c00785b511ba0e5c33f866d073611cc86e432781e20c9c3d993a11c4610ec2d790491b064e9c7958f5488770c9c9d08e2301e21ecc46f90491b0a) (ReplayFast.packedGroup 6 0x6094209803908a615f44a284eb0a82408297ec36511aa0cf411481d1136e565400b818b02fe110c6b7982f01ce18cc472801706ca2354aca833d03a208a40c5817f136e110cc1780e70c660f8c97e88d1298635bc1f083cf223207f43bf87830072307c7ba946b0afa60c6b30856eb05f005c067982f03fa1e0c01c857d09dd60be1038037057e3dd484a85f9305b1304c15c00b015960a61b2801728c203847d685f511c9609604f982382fe3d62c0ec4b12b09018e1a782ff00c60c92750c7171d414aee3058ab7156a2afc64b8d6d14c23bfcabd86d908fa4aeac0cc5610ada1bfac09c35d203d601e3e2863d2979601617782af05660e72c01c3e5126a2482bfdc93312421a1c8f757edaa1a3cba700c8df1c01520e183833b26a20224a4157e998121722bf2c71923fa1d6c0f081d91e1e525abf0c6790d062d2434f8b4a9f4b1c5c7d257d9818e17f2be4c2550fcd5f1636188e3096e4372be1cb5b0c162d62774c82f1dd222fabdfc28f052a1142bdbc1e10ead5eae3d89198af37093c98d413d827a04644e5579795f60d5c56f578f96ee182c5c3577b83b23082bbcc7172ae9383e0bf8e0e8bd327642f4506da0da01d2bb9c10b215d5dc641f88c0aedf2df45bc939516e55d4638b87ab0f0933b66768ae10c2a2b9aba4cb53169a4e545ab573f835e0802b8cc6a52e1b069c103561b9792586c59e8b41111e529455b8cdf1d162ceab83c7050f3e4bfab78cb9f1c1a2e72b75c72315615b3e0ef875cac37586c5be56bb850a09b2b55c1df06be0ce2b4ec2d110122262538d04d14e2380a167c809059e2262b44c1bb2a8b018494d4fe7813a2f04aa28bac813b3f9c04e8b0cacab002cb2a567d83b60cfaa35c3f32852558ca3584e6acab12bca56563d802e5d4ab18cb9f0f322e8ab11cbb517723a2c5d94fab9f563142b0dcb7716ea2de45f0936da6da2adaab1d4292ac50eae9818c190756108aa26c3ab183102c655b8ab5157e345464b8d6d14c23c34712918701e61b6436d854901610fde418944d1ed104c6226845329f6316414a813107ed02c609f80b1234158465a197bd162958261e08c1aac0747645b04aad966e2c445568af6a0871ef482155ff96e203cc5c055fd91660abc3fc55df8016577a06bc45101ae1132af6d2f108a157aea7388eaabbf483401c5339a67219b22dfc63f0b7d56f60fe959d802e091aac9c7b500d1556600b9362aa8b1e8c5854c2996962b746148b42a98f46bca63550b8f92542aaa1cbb9164248e45a7553b831e2c42a55c1dd0489527e3d787171fc94ce62b18473215d35fe1b28d7e9fbf076499c4ca1994223aa620c7e318823f7aa4ac3071bfd5106b0c8a6d19be243caff542f8a521b62a13c4b108f55016592879f163d4fbe5e18bb91762215c68953d1887a110c9b353cd966a2b6cbf68b2ca7431984a6c533383c243e298ec7191fc94abe17481db049938be2b88e2e83af1c740eb8756986b383461a94daa4d30ba41268293118148861af94c2a42f2ec45949227161d483608490aea393545c47651ab85ce112c11582968e9b1d34066512fa7de2d2a689c8031a2623a286ac0811f993afe0bf8ebe992307f4ab34aad955a32448ec50458962139a821c1fd0f1140a60b884249f9b0c1c61c83d7050a0e8a0c8c19126cd3f2e8f39094883b190420e4191826606427dbc8571e3d3cbe38c94869baf1e846eb4f2b801600341888fec9dab163c2734eb98c7a33226b0d1af05263582743c641244138fe1b096a69c475cfc5a748f98c7a23e263bc7c518ed386682188969b8b0c2c6234d5191064c72631c8df235529ce499890092db0e1c23988a88be754ec55845f1a252249a25dc8010eaa5862216c8830ffd0c3e1b18eb684a3309c5c341eb8a76163a0d9c0f10366094439087230e3e07ac08581611bc907ae07881eb0f66094439188d70366237c187842d127e2a6c63989031202412425d86c30be638fa25dc6cd1fe60804a6f442d861e07ac9d080f10f66094438f872311b2235c0d988df20920434334803710fe3fcc9048fcd085a1e2469684ba885b17dc2f8805f0666241a193c71711ae237c25b86311ea2180448380d100310c3e07888af03d703c43dc830f01e2094438f87230e4223640d988df03d61b0c193800f0be2550c08689011c32241a0f5c96d061e03c4128871f0e461c8446c81b311be1b347f9800f0ad215b408687891b7a08041b3897f255e10b453981ea92db03c43dc825103661aec18789410d7203c4391872111ae237c84c8903120233440558e3f001d0c3e07887b901e206cc1878c630ad225b2631c0f104a21c7c391872111b206cc1938037001e0434334c4111b790c9e1938d2d1d721e22193c32700721e2400784bb856e3542193d79905763544007430f81e2237c25d81b284a306cc34d80f111be0c3c3d98265064e058412888db0cd24cd2128c1b3064e1af4078830f0f6609443628c6302c2042c01988df1b8a21dcaee926a9b8b03c4128830f064e00cc0d986bd0d8a042c0b087b318c6371446f94051bcb00cc7114dc58f66237c00682011b0b12c43c54ccf9b8a00e24b6c4b70d990c3e0d98327021605844b695dd266a06cc1938161021625b4aee80f111be333c757830f0e8d333e0d9832704a20584085896d2bba03c46f2869b199e003c1879747238a)) (q (ReplayFast.packedGroup 6 0x34b4a9a86cb0b0e5112117cfeb0fa2027c17a87c92afe028c05080690f9e1e440658365002e361c741800d095e16c427485711e5a009401385870afa14c4088803908f60b8446887252caa3004b0c826f0d3608bc7d6844b074e0cdc12181ed0dba244c5668a7b1a2a2ec47db8e632e062e8a7dbcbc1176e0fc45de4bb196ea2de47db8b768dbb2f145be8ba7177e18549f7422f91b21c043c88165018a55bc19d81bb045e0e9c16188550dba29b466f873d12262ec236eca5d153a225c36e8ba29e5b032c1b28f2d1f5a061497e4f2d86ca020c06280ce9d0755cc00781d12aae00e425984e90afa316419c4d8785ea028c050809f06ca005c6c380c5030a3a0c01c92fd091a003c0e895569d0700dc741800d091a081ca9a80289d0755cca6a4d8785ea55fc7f587c9098e11f43e8809f00d21f3c3c880cb06ca005c7d680610106033c24695c3032a5b84b1591cf128a50d422786151cc60f3c96a97491b0e2ad446485950b2e2b345cd8b972aee460a719ce8316fa2f245b98b7b272a2de217ac0cb06ca0bd49ef808729ae05fc2ec80ad0a7e607217ac09f1fd61f4403487cf0f921e44065809306ca005c17a9367015a05940c580c506162f246cf92c31d062db45bd8b6f256238cc4744e8397924b0c7968b9917161a7474192b09e5b23a455b8ab519be35b4c14982f1e5a3b045c64f2d91d22afc5308ab7192e180c2518eff1e5a1b8217acfeb0fa21f24ac787cf0f22027c065809306ca005c01a803302ba05fc0af8fad0106033c013946109464e1426084730a860bd478396e12c56180ca1e42f5801a60fc17a8cff0d1d60fe17b9031292e3ffac1ed0311ffd51860ae80cf28c2570cc1cc48d305951860ae80cf0f925184c16c53b09d1529ea1085c6a8c300346da54218b2a164c5bf52c3974a2e8c5d393951739473e2c38db509d140860e8830907ca56aa7f5c09f01960d9400b8feb006a028c0bf927327be40840069420a043032c1b28feb02fe3eb404180a3013e005c01a93631d1a076c29d80289fd7027c065809306ca005c7f58fad20425184a08818b030a33248e780390966157405684f100120c2c6cf8e8d040e076c125802905da1264c1651cf8196518404f8365002e0b84352824b03a24b0c05095e69fd7027c0658365002e021c03d8083018a3624ae18feb09da12bc0564d89801a07449a68d89007202b4259941e9fd7570c2468c5900520b9ca53409f81960d9400b87bd2b0260ec04f8039096a518427784ed010e01ecae1856109223d4469980ac813f1ef41b280172b02032c04f815d02fe003c7d684b1010613bc2768539019f3164937802881970d9400b86070c92191406586331fd61ef4ac09833019e00d4c1c83a707ca316429f91ce819f005c1b28feb0f7a60ec0659021019e18cc31f86450c9200e425a983d18b260fc1a082290f162364aca583f98b21ef4c1d8039096a60cc056800b0616367c250845509d6160c4a2583d9fd61ef400b853f306d60ee0fe82e10495473e049809f001e4124258958509d616d42c491ceb073032c7f587bd20420d9400b9581019e0d04a358039013e05740079049089612c4114878ab06f12d4c1ac57d09d560ceac5849b1931473e8e7983317622f0c9a18bc4b067244c5668a41305260bc9ca8b9917164ac45d2582f972e2e8c9588b88b0532e445ce92b117054aee34e92baa39f2adc55a8cdf1ada244c5c68ba725622e6a7f5c01706ca032ca0886330c7e19143248093305e3fac1a083a707ca473aa08c7c924e5473e5e6943d2dc250d4b1594d1156e2ad466f8d6d122650427f5c3650126192432280cb0c7e18ccc17983303be60a4c168c591b3e0c2c056815d1d7e08e47f591ceb0672364ab78d9f03be60b2c17c0cf01960d9400b82ed0f9e506435281a703be529c62c83e33052162471d800f0e5260947c994eb118160a60e881df0c6618fc06586450c92024cc14800f30661234c17982cb0670744c14800f0c66032c1b2801707ca367c46d80ad02ba3afc11c8feb2b0960be00b87cf0b123fac275582983be18cc31f80cb0c8a19240498365002e0c2c6cf982d0f9e16247f59828b05b2f34a1e96e1286a58aca688ab51ada4542c14c53f09d5473e319958f03a2076c0ef86490196033c31f86450c0e0d9400b8c5928d6529c1768bcd2ac660a4275847d0942002c056803502ba222c2278945239e33fc48c81b6b05318cc322858f006a02b4c0ec30b2b29529e93d946b806e00cc170824b1a5a112aa30c365002e3eb427784ed030a14e497ecc592ada00a27f5c365002e3fac05084b3095e028c0078d8b9b1600e27f5c365002e3fac12586a5034e4b0e1038037006660b27f5c4a301260d9417682e125fa1104224960d28c23eb4961864511b60c2c1838feb001e11cc25694a7111640c410c8ffea5fb024c8108365002e38a4961830b06123a34056832b02ba05fc22752c385da0d946cf9221179a58aca1e86032dc247e421f93dea0430d9400b89b72042092c220843f1ade3eb431988e506ca26dc00b9021049610fc7d686330c8a03849ef82e105da235419e81d1079e565446894c311a64b0c01c809f303a003a961c4b52ac61e2442a856d294e4b0a810c36511aa0cf40e889b7079e56546cf88d111a6005c11492fd28c23eb4322982903fa1dfc3c19585001e) (q (ReplayFast.packedGroup 6 0x9440308f5902fe14e497e8017001e12342248d2d08e312b4c1a444980ee1924322836504a2018417a8229088614e497e844d05ee251415f93dc8887094403082f50452027c1b28f590a724bf400b941108860bdc15f8f752de90bd604f83651eb20d0421f86a484a30d9400b9411013e005c1b2825102ca038403d80770c7e192431986070892128c17a853906ca0bb43e7941901ae1a9400697ee889301dc319863f0c8a1924303836508910bd65e696e12c5650f42c982f484a301dc319863f0c8a19243038365002e09442519411089311c4176941903da11245c58b8509b22e0a224c44916f61b36adc8c26889311245b98b7509b31e547068c851a7111262c98ddd2de2164c6f78449147d0bd66ee88e884a314e426c8251006e01dc319863f0c8a19243038365002e504417a4539813e0d9404181851eb113661b28017282200cc03b86330c7e1914324860705eb0bd417b82ed08e32f34b70962b287a50d473185931bb9112664b85c685ef0d9400b97190495094603b86330c7e1914324860706ca005c128807b0072504497e82e105ee0bd63e7806905e90bde01c824b26be0adc17b85891182150427542f7aac658acb0d85430ff5094603b864904a20bdc0348039013e005c1b280e105c251ac19b86a485ef01dc319863f0c8a192430382f70f921f3c17a42f7802e0d9417b80770c6618fc32286490c0e035c93982f481af0d9400b92af01ae00a2128c01706ca0bdc03b86330c7e1914324860701b2504497e825105ea1f3c06b42f5a5862f3417a88e9156e34ac64b94a720950946324801700d2003c24692f281af005c2c484eb019712340074077813e0d9400b80e71b462ec46bf8061010e01ec0b2817f0196035c22482f70d9a094429c847100ee01a426c45398892027c6bf817f002e0d943de983b007111c623884d9a6c613b484a8539255e00a2238c7c90f9e1f442384251813e005c1b280e700f6035c6bf817f08920bdc36680cb02ca021c0308bb11b46003c2588b6f04a21f4426c4251813e35fc00b836501ce01ec6d18bb1010e032c06b844902fe0bdc366800f096211cc5b7803905c2128c03093631d1a092c93981db26be0adc014853d0b121fec818943d286a5b843bc86091e8e09425b7c07700d250ac9b146cdabce17f2224c0d7013e54c4366801706ca027c07380871762368c224807700d22dbc17380290afa361e29f84f096df1b3404f80171b460d94073808700ee01a403d8bb104961a940d3800f03be076c99a84ad1ea2561401446cd9762005c3de84b509de15f401485e383b60b9c3524449806e027c6bf817f06ca005c2f187d11ade4f44224947f24f5178e065809f1afe059400b836501ce01ec04380611b4613642f1927308e1178e1b2801705da160c12586a509de069c256800e88e32f249618bcd05ea11c471944d997921e443e487cf1c664b0c17a847191d22adc55a8d2b192e35b4a538b6d16de178cabd42f597922dec5cc8b8b294e1a7490740d78196027c00b836501ce021c0308da301ae40ac2b4855f0f221f243e787bd0fa201a4274847d2c565b84a1a861525aa16545cd8b93172229dc5cb40d7813e35fc0bf801706ca039c03d8da30d9a0bdcaf3801706ca027c6bf817f05ee368c073807b1762035c17a42f783a2555c01c42f5802e0d9404f80e704df01ec00740d78d9a00342d8878d2b32180447086cb00d23a34ac297e28197027c6bf817f002e0d94073807b010e2ec46d19021001e032c06b98390052076c17386a50f7a1f4426c80690d95035e25784ad0d99032e00b8365013e039c03d80871762408400783e51afe05fc6d180cb096212b401c82e1045e035ca0c82bd1b2508be03b8c2500d2076c74640d7813e005c1b280e700f6021c5d89021001e35fc25783e51b46035c21b90311f1e3ffa06bc09f1afe005c1b280e700f6021c5d89021001e05fc256803905c211dc23a84af09620f9406b893511ca08bc19788dc845f005c1b2809f01ce01ec0438bb12042003c2578da31afe05fc256803905c240c423b847304860afc15b87ff1ffd032e00b8365013e039c03d80871762408400783e51b4617f4c1c802903b654d4ad5908911b20b9c35287bd05ee1f3c10382bf056e52bcc1e409f86ca005c065809f1fd61f4403482f52afe02840518bb1045e0f94810800f095e16c46c38f37295a367c19c88d1018a076c11c802908961234137847109d1361e065809f1fd61f4403482f52afe2ec411780a12042003c25783e50146005c26c80390d960b8449d959a89b300dc2af820709d254d4bc344c78a861a42117c22f098e09be17a80a30142027c7f587d100d2032c5d8811106ca005c26c8d8705c20af4121953503a200a4007848d0a1a12bc137847a9b0f00e420984b3079e0c1c1d1826304d200a4007848d1f89136605180a106ca16c400781d12aae422420944c7845e032c7f587d1013e0bd43e4957f014602843e7879106ca005c4248d87001e3a0c0e8847d09b2131c1f9955700725b84b1586930ade1afca1a8e6328822ada6c3c0cb17620bd404f8feb0fa201a400b800d095e16c4137847109d2123462c802903b654d4965820697630d9404186dd830a3eb2238c4d908f614c42ad851c84df0bd42d884af0146027c7f587d100d2032c00b88d111b211c4b2a84e90abe) (ReplayFast.packedGroup 6 0x433c59a453d8e522b4a052c62711c2178c49987d1120e395c29e80a5093a15f2394c9670ef515f63e885e31e12246460740a58c4e23843e88c931cae178c49a857d0b4e02942ec867901161a2c78490e50012002c02680512dca346c46e94810d361ca4ac39650814b178c2be80a511c231a42598d1b126619e4365815b081e126424789350efe1e0ea7b8c23073d1dfe7a08d1a814b19e43e88e570bc615f434684990efe546ca4088e128e241bc247893500521e0c052805700721f7448e920908191e0e8378935001e247448c96ed0ef24f043c18ffe8fbb2384a3889350b4e00240528057007224648e288dd0e5240b442a96a90f073c54bf0477f926624d434d815f014e1b2c01b891d08223aecb28477b966a2c4456d8b2d21822caa3bcc30d1d111b36b7c80288bc7238447c457d8f9a24c4868453da63231fc75a80a50cf21b2c815856d046654da29cc817277114be41c8f068a0f20ec74e4505838e1e8440a915289c324fc68c420b88b212a20e5cc5b1132065c13c820b039512ae35f9530892b24cc23ac92107ba3c1a238c9dd145a39ec19482ff129e0ef44b84449a4461c4441144439cf60bf44118713145910d61df9278882746bca8a43378946507217ac91d23f50ae61c3851a845f257450b8593221e17947718003095507a6bc4965c81b3005c1b2983b03d2181c31f86330c8a03620f4d6730071036606c801706ca60ec01c817f03d20b9c352829108a907a600b8365307600e40ac8161013e07a446b87210e3e42bcc1e41e980ee08bc00b8365307607a401c840b04d605640b0809f0572234c3c1877f2ac61ffc336983c857301dc117801706ca60ec0f4803902ba05fc07080d91ade027c09b806107f6023c00582b90f0a128c17a8929184a40c217ac2f516f61b345c542f592525744ae693952b5d0ae63c08db509d50946818892e83d3092c12482e703d108bebc495e1002e06dc1b2983b082605fc0ae80e1001e01e4014849b0a863a8206cc09f002e0d94c1d8077086a10dc12586a5007259cc0ae86490c8a18fc070894501b207a438b80dd01ae5fbc0dbc4b1092213aa06ec02914a23c7206cc02303ba023c029949b00a213ac3bd878311b9027e00b8365307601dc17695890d4a07ec01c817f013e03640118293050a0a448d584552ce624e44a1863f0d31036600b807705da0d94ac486a503f6027c0bf802903d2035cbf784b1092213ac06c8e0f08aa057409a80e081b322c475040d786ca01e4c12409f804a009c2c481e90936212c8b484ea80ef0d9400b809f0a7203743de983b2b0206dc014807705da562435280cb007205fc070807b01ae12c4bf740cb8b1260dc43e8541118101de03b863f0a7206dc014809f01ba005c1b287bd30761914065830b00f6609401c98331eb215f425a98372ac6150406c824b04a20f3c88c822f0ff660c2117c01701ba14e40db80290f7a0d94c1d80cb00f6609401c983708fa0bd40dd983300ee1914324822f0c7e18cc303885511023b4cbac97f527122cf2128c365019601ec185833a81b310fc19d40cb8a7206dc01480dd06ca005c3de95810196141c29c81b7005203741b280170f7a5604c1d809f001e11c4c11807701b2018429c81b70052005c06e87bd09d614f42b8863f0c8a3264ab1822f06ca19243909427092a234c2da8fe90f16215412883370452568a128c0770c0e18fc1178645036e03741b280170f7a560431986a51ab60ce41629497074e586452a889b153e2a7451a8cdf294e244c5be422f8a7206dc01480dd06ca005c3de9581307614ec224807b001e12c424684ea836f03743de85e281bb14e403b86330c7e19143248365002e0944221822f09ba138426880dd25fa00a403d80d92a6a4084bff80ce81bb0f941b280dd1b3e5834185800f0a6a125206ec06907ca0d9403d80d92042003c06e82e108960b0415c90311ffe1c94a5740dd80f6408400780d900d20f941b280dd036e0ce446c88db1ac506de0349031006a222c01382390896102c7ff88370a1a06da06ec07b2042003c06c83e506ca00e4282849501ba08e423a844a892b236446d847a88eb0fec01c86c7206231d42b7422f84a214e403b86330c7e19241b28017045e0b9c1708029089201ec810800f0a76123471d84eb08ea56b41978e8c88930f9404f8365002e367c7ac960d061605fc3bc422f84a2110c29c80770c6618fc3228365002e092c35281d10892367c17b88d9057e0adca57822f3079112635281d106ca005c125825107ca01dc06c946b040d110e29c80770c7e19143e78dab1a3a4c5429d869084a301dc32486330c8a181c04f8365002e094403094111eb20594224830b16de1254176941908860cea24ac25100c20d9404f80770c0e1924322863f0c66005ca088f5902ca2f3424a8bc5174e589c55f95d10a5d125600b836504a20184a0880770c922f34322809f1eb2059431f86330c0e5b84b15943d286a398c55b8abf19be298448787dd092a1b6c40a95cc8893027c1b2825100c23d640b28017282201dc32486330c8a181c2248b6f8f221f3c03492c316de23a455f8a6120621b6a5b7d2c317822e645e28baf1716205434e9193121d112604f836504a201847ac817f0a724bf400b82f503a2112412582e10ef311c400744d98e06363a238c48d08e200e2224c09f06ca)))) (q (q (ReplayFast.packedGroup 6 0x47a649a91e924f22d7293dd4fd26b147a61ed893512662d7c56f867923d149e61ed893512662d7c56f91e90d3e24d44988b67060e386c492892923f62d9489e83fb188e608467f805d0b56003a939c627096e1ee475a9265a05642528fdcb671c3624945b2871f227947a618381b316b22d7430b869f0b2a47a436c857123f628c4907ca0524ad47ee2e285c708fa018419d933f11fa23fc27851e98b2a0c1c52e91c79446495a8d5c30707b6248463c8a51108e04b4af981d91171464e3a796d2a3030fac4904f5f9ebe2dca8b5c811121d0f2e192832102460a041e55169a85e1712860c8cb05fa0bfc4ab90bf25be2602825c63723d1215e42b92faa04320c438c91809fd71ec438b878a9c3f1c0c70f452f8a5e11d27e2c6570a4e243a7e0c59b0d5619442f284610a013ede2c687cf09dd3dd617687cf1e4506463e5917711be06427a8c63d09c13d062ca89b09e4b190c7924f2db00e2a9a792c7cb23d13c762c684e89e2b1aac6974ef58f5e1e2276dc02304c652ba769c9391f813aee41a94749d1b16743888a2c872b0d841ca48bb929645020c8c641002e35bc1b58191006a00cc9b188bb28325c341264e898c5612dc2fe4e8382721a5a237c8e3096e507c7a8846f1fd21e2c5fd82bf21a53626319801706be028c0508d89001d39be47185f702be22a2723c2651152057cacc4e3b8d3e5092719c06f0b8d38062419327124937be25b8e5522de158486e4db991be1c5c8468db7a93a1e2a698c9e322be028c6244ce387ca20ec9324cb18a7e0cfcaf985d70d212e6e6848b4696df4d8c01a902b031b1bfc099818c9527238446f86430f8a163449e97df300200dc1ae933f2a8e15ac277486989f621a43f1498f9282190cc0f496b99c623aa224d1af02721c943ad853f08da00a414387fc8887125c8d7875a80830d64b53400399be325c2ca8913121e171414081230a5a25c44ad8021131e283c549800300ea0c5c22184491459000e0018041245a1222221cc970b8a14b48b98443129d251e001803f2a4a148c495c5510a011f666988b3889eb24341ca8361115e0cc43d988df18e62dbc6dc87d909ea2cda3ecc36306c20d0c3af869b232e1a7c3518eb5238e2dfc5718ae5168e0c1c95595cb0e3e1c8400787d907ae251a27acdb9072a0d844868b6f06c61ecc46f8c7309ea2cb456d8b3102e6184436d8a5d19be3b6c445c929124a400c59d83fb10aa0c1c38f90270ecf3fb477a800e89eb36e41ca8361121a2dbc31e8d29267e0d8c1a188af0f66237c63985a71caa3ad425b8c7f0b0622ac3c4815f1a5a1b2ca4a876709ea2caa3ecd5b31cd11d9e19887b311be31cc4878d531002427c38f88771d0611cc3fb44f595a6259c56d8c0f09ea2cb21cace8907290eb61d6944c872b22bc52c83948bdf1a7c5cd43958662380468b87b311be461430388af18e638cc1ca8b7116b22df45b68cb115c205cc36d8a5d19be270c6f785ef16890e5671991851b6e1ecc46f8c73115e46147008e331c76181c1898e6f192e28d452e8acd1e1a1b6c36c890f122614ac140839512d632c43b38a1d249d0e563d988df18e60cc445791851c02345c7198e3b146a2b344898281074e181c5188a05060e06cc19d8395196217bc4458e470b2a194427d8edb0fb22d845f1892a8bdf1ecc46f909f0e3e17bc9554e47ae9a2d921caca35159a325c52e8b831046391c041807b170e41241ca4e6f8f66237c63988af230a380468b8e331c76181c7448e8d060e06cca53806106760c3c1d38e6f10453a365ad8e45168d3a2631891849c7718c45c64e33861e38ca1cad09f10ee40441ca900e9c6722bc59a87b311be31cc5968331115e380468b85db28ee38cc56d4dbb87f639d22f9cab1009a17ca5cac72108d636ea375c6eb16de18c494c4b6f8dd636e45b78b410f66237c6398b2d0f6632c456d88af066205cc597857d1666185c2ca86db14ba337c511890f0ca2200471d8b9496df1ecc46f8c73115e1bac65881b316dd3a0e46f871f1fe237140074b6f965a3f845b74e3b8e3e21dc8b546eb8dd60c3c56d4def96e63b6c5bb46eb9bde06cc19886eb115e1ecc46f8c73176240c46dc8b2d1c672cc40b980af2b421b6c52d8a5d19be297c51a8b37165e2d04640904d122e2f8c68446eb860e24c41ed89211a3a57cc09686ea9bdf22bc3d988df18e6605a6dcc8af166936ce5c0859316e1358e35591869a332cb49ae8b40990b0e8c1ce8159251531d61fd839d181d2ec65d8942116d931c642a9698981f3c4c5954b95a0362d02445cb911736202c5ca4331866207643d9871718a20c24af943318662237c3d9888a97635084792488b892212c464c8c0e90472b8c5c08e4f16b50cc63d988df1762240432188df0f661c5c007830b25b62ec460789031202222cc078c732fe600a426284b5099627046d6833118e200e4aa380fb10aa31d4411815d1d765a3263ac5b711722e62638cbf71b65303e38b8db92ea12ec649e89310e2e237c0078ef5061623742db868e973340c48014a55b01e212c78e802891171ecc38b88df001e360c4458a55096e22a25b7cb35165a2d0456d8ae51655295638b830b25b600cc100488b8f661c5c46f8c7090470c2c07d96448fbb1f34649477fa7ee5c145654729a38a508c1cf411d921e244c293811d29c5178e29e97428afb) (ReplayFast.packedGroup 6 0x4e1e80e837311d64e1c55e96d11542200444b8b3ca923507c3c581fb0031521637b8920a8ff0f9449d89212a7e531c78352878d823574b80404dae12238ca2686070c0259940af804d014d33b66769286809b5c244718607289a1804b32815f00160134a3f830b2cca1a6c47188dd0e3e3ffaa3fd4750f6a3124a30941f0f120064119822d2add51d638b87af28c151c614981e4a8c3099445453dd8f624f72982c8db2609513625b9708a8832af455088991679041eaaa84bf00720f3c20581071ce94ee638f853729024ee25c8cb9d0d3e2e42a17c8d5067150ae0fd81b8a847102c1ce5421ad6e5242114c077045108e611c8454a0c72364390872304de367a114c3e506b250841144c578f0e315c4444229845224641f28359284652dc2a196a51e0e4bf40999063089d508e4b6953e8453508c3de88e312320f944b683590a8654fc1a0833b2c1a4bf446c955502661e2c1148454a8470f941ac94218616367c19c807f290945664719158a83b2cdc9a18b3ca82316c40074eed82c23bb29f7d343166d4f7638b94c2a6231c1459b496d92da150c3664cd1926a334280fc7b705da0912366c359203e3164366496d86120c2c007848f06160c2446c800f11b64e2c9f787bd2622326442482ed11aa0c2c18488d9001e236c1ac8c590962509c3c2896d11424f729f7c7bd26222354185830911b2003c46d83591ba2123c64c9411109a0a4c9f7541191b623649c553ef909a0b9c12281fd0962509c3c2838711114f7622a815302614f4655b8cdf121e53745c65311a6220c2446a88db01021c7c007848f0962509c9dcc7eb0f094e2e29b9426a6231c7c3de93b911aa35449c5854326214ee61ac91af06754c461ac94b72b165654429887726214e2e1ac94b71e1114c643b871f105a230429887f6a6ef3d6c1235373806609ac9aed4fb081611429a3c18b0c8a35fa997c93b1946113a77ac7190a2a00dc01a88811f7212d4b6287ff29f247f44198ef511a6235488c9747020a59d2993c4b520112aee38f8abaa6331c7c80752fba08600e2979cb730f3e2de2977c28305e14bae0448028a5bf2d8c3ce8afaa5872adc51193769f6f191400b8fb6a56b14fc09c86949b1312bc6c4527b86be005c3e481df24424d34ba993471b591f6e3ed8650a4f3235448250d5924a0ab44944d0186ca34027e5c60f0db53d063e48d469cd311d471fc68914a12f2e3558bca9b8b3ea45984dbb86ba2504485488b8d563a9c4454d878f8a3cb424e980718ee4cfc37b84f091eb184c476478d8e3220c4a4446358a7e35e22e7c62d14e511de3818f4086a31a247c7408d9e12173ca7f407b86ba327a02ac3db060e18d449989351262023400483510ebe1e3423b807b0b5a020402a833b25da4cfc47e88ff004e176486a81071f9623ce01b841080f71e3423b83fb0c6a49ec0468935126601ec18383db1b8a043c029804d241223cc82d84111f2e4512479c8e120b51e361a8875f24f602340048635126224d4499807b060e0f6c95a9279003236ec6c392091cea1e3441887191cd23abc47988f51c7d39a6029833b11fa23fc71fc4110eaa00d47e54d87a4f649e431a893300f60f6c18392b500320234080804f067623f447f86910a76361a6ddc07b07b60c1c95a801924f249ec04680090c6a24cc47085b311ba3abc3c68101009e0cec94d88fd11fe1d2c3488b5d8a7613c23c6c3db0f1a22e21a8d27b011a18d44988935126601ec18383db06a223842d988dd16ba49e438b8eaf16c62bac5ba8b9f17264f040b986170d3e1b6c52e8a230a4624b40768dba96bb0d444708307011a16cc46e927b001218d4499807b07b62d7402a8dc500c2043c03f8e3f11721c7c5758b75173e2e4c0b986170b2a1a7caa54e3f804e1a426e2d27b011a002431a8933060e0f6c976878d804e008c348405588ee02342d988e124f618d449a8933060e0f6c7348627014a103cbc68411074600dc02a937286a349ec31a89330f1a2e141a8906308ed29967e48b8686a301ec5718635126a2d6c93d8931171224cc5c09031011a0c1c1ed92b524f21c5c57f95a11b8a01744118e7514ca0fec1a8478d9c7e1e3493cc08d07b639a40f08f088f1b0f6c183807b24f649e419d810f0f1a39d293cc635011a49ec71f800b11ee2ce407f83fb2ef2017467f4e3fa4f611dc3c6c3fb01fd11de0468009060e0f6c67f804f186e4bb207fccfd1665023631a8931126a24cc03d830707b6246493d92ef011a3c243468e3f0d160a1412f801906720cfc658800f11fe23dc2e7878d11ba00d423b92ea811b03fc0d48285001e023409b8e5b06761c6c47e88f727161d52046c00f011a00a419d92ed0a7e23f4b024635a4f218d493dc679036549e61ed89210a8646ac18380091cb63e3c01491b9009e532272dc023026e4bb231ac3db1242150c8d5830725de0a24784802901fe04dc0d492ec80f70c1c1ed8363265e0ce419d81b3010601ec8f48285005218d42a189208c6b0c1c1ed8363067601ec19c932f0366020c8f481a9001e0a140148933126a18d4818878d006609b441b850d0e4a396a3c6c307022248242088e748c6b0c1c1b1833b00f6020c99781b311c218d400783070b6223743c687250146044445c51e9860e0f6c93d4b5d926224d449983db16be47a41b1932f03662d7434f830f2e69)) (q (ReplayFast.packedGroup 6 0x2b6775836d01c6024c056815d24165b6c60789d7136227644ed892f3012219c71143119262248409c831111be23841cc853f0052328ca7b828d181e231c45f885507de19e4341825087df14fc048858d0d210e66188893112420e640138a390d0e19f4345853b117a0fbcc018055181e2154470867d0d0e09421f7c93111c22ec48188ef107de3f5421c82ed1216420459b96db11c21c0c4eb89d9165e2cc430391870946609c99e43ef8272428409383ee87330c444988921027200a465194f7051a231c2c683988de72e143558b92873324c445f8855181e238412888df0cf20e62188d3751262248409c890312023bdc01491ef194653dc14688c7117e3eec37988550c9218f42658d490732427c43f878b19560c4446e933514960db2188c1b1062132ae2db95df181e32aa9bac931124204e446888d712023bdc01491ef19460a3446388bf1f761bcc31e9375099635241cc909f189221fc82489592bbd3bde49889030272009c51c86870d1614ec21c90a1024e3bdc1f74ef192621efc41d96c529122344481892102720a3421c80290a7e14ec77882352141522641d87bf12625222b62c83b0f7e24c446396c51b9635e2b62c83b0f7e24c446388d11202248451c81390052135c1488ef0ad6f18c43dc84b718c615b48e756a7860e0f6c94d83a3009e04a48f44a1faabe2c424a8c55104aa273450f80310d622542b52c18b12861152b3ac7c12fe5563e46084411179519e24b875a87cf3c1c1f3946699631c3c51681a10ed50fde38c915d07ee32c26dbcdb70f09561e184958e898f131c49054ff87da53fa41cc93507ca600c7c788392b0d59561a891af2ff53cfe3518b188c5b238479f89030c5a252ab23d0270b65464e8c991fca04b020c81254bb96be38745a55265a4ca42542fd85fd006a52eab22c6310f8a395425b85c10ac24252b13c7c52c8e234446a95cb2aee0fb420c491b8e2e077cbd58a5112365b4ab0dc9332ff6579c1f68a50aa1f0d74a874d499a922482b06c71d03c53a3e38b8e8eac0b0bbc4604c5da35620c463c8c5d02725f92af3ce3f1241573603f800eab97211cbdb55b38b724eb2ad6c10f067533ae49a8ceaab57234446a92daab4723842d99794ab1f0c1c185963f292d10661b18418a1071c644149082ab17113c22a82b305e1561e09b835d2812304c7f155778f8a03722f4c5e913ad3cbe31e8f2eaa9f09a438c8755223a15349a9412b82565772aa5c00d00125fbc3bb8756a58f4b1c19292d906520bfc1de920488e30d140e387970e0629b44ee8e650e7e4b1c192852d0906233423852a78b663e9242fc79310be4a9c44b553599fa2e22479c03511e541fe46f907e8903254c2408c18a28b0c1c1d1511d91ae40b63fc85670ff931b64408c6c99a7334c4708307006e099c904839d058241bc8a2833f067654c465488dd223a0794a3887250c4e009c81681b30a3154c646b85b10b5e50463fc87ff0a6e146288ec037060e32a446e860103ca51c4392911d004e14648165145860e4824470804f021e169c7f68ca9001d334e66988e1060e5494bc68269067e16cc46e8725001e570c027839f282200e40b09144a82300d42084cd391c20c1c79d83cf06ba5e3419d839d28460e8c2048039021e41bc2d38cd28b6716cca0854fd9cbe56829cdc3bf27350cce46b934f0666509629f85d8a4cf0b4c3d0821ea19f04848d041cb8f265a7c40c81ca90c30c642e54127966a06cc347805524ce53f44988127165e218486791fba84a2494b5491fb10aa45ba430c861024f06cc347926700aa049c5979031166a5094596412786d63adc0d9868f29fa2474498926722ee2354093552587460e740ac8410824f0dac3e880170c92549401a803708224d9c093839eaa4b07ac9b1542596662c4456d8595284953f64d28b35165e53f493381b30d1e01546b78adb165a2c449088b30829f29b464b814eaa2b16e4ae554ff9e222482a7ec1b32062269647089a4a4cf06cc59981b30d1e24d44bf8fd50a860f5493383fb06ce1a44099845505da53f4a7f8ba310ba24bc1b38ccb206153fe34f81b30d1e24d47ea854307aa341493354fd973e331c5c954dd8cf603c2a6bd4fb073d53563549170a9935f4c5dc54c195fa2dcc5ba87030f2e1cf29c9d393121d52de38b8dad29821d5a65ac5b5196952b613497c0a94f21cc2018926950b2a1448750cb8e1a432aa4ec49d2a15526e2589491891e139aa3fcaef0c262e22a26c721097a4a1eb3286bf239f5664737966499ef1ebc0268607111255824d3c7570eaa078467b48898b5a16ac00781d9134d01363039709289a238c02688d70b6216cc0078b3f11121ebc0ec8fef2a9e17043ab83430032215440084ef0ae2228c9c391c30f4a2b5c30c8afc9113181cb84944d19da01342d985b111c622242fe84ab0d364a1a444c6072e125134676804d167e238c46b85b10b66003ca4887b5270e1ef400c87910b5e236c44481af034e1ddc053901d260a00d41b991cf28fe128428c84e90ffe15c4b0c91c3292a18647b8549590b22bb2444c04d0c0e5c24a268b3f11c6235c2d885b3001e52443da87bd0f2216bc46d92e31112029a9c3caef0c322de2444c8550032003c6768607006a00cc0ae8157111240748e795dd094214642748571270e51fc59b8b3d23862054579861916f9) (q (ReplayFast.packedGroup 6 0x1dfe25a8789046613bc2c08583129504260848038872f08843dd88df12024a141b3834318e622bc2d48159006e07f4821953728fa2364824866f1682252c7f982e3072e10343bf82c309924dda3bfc5d900c2439439496db166e312c588880b0efd0426824872311b24a141b381090a221a6c0b08dbd200522be320836b250908860788221108f0dac75b42b9ad6e34ca110c0f111be088454d81b301e20ae442382210f76237c0ac8cad2ff214f46a9484782b20ae411080f1036622bcc0597f91aa62b345638c4b0e0a202c4238c9d12fe2e045ad92c9163125fe51a859313665844baa92b70d463812423cae115ba2b6493f8ae284430ae40d98159044258644bf8b4114965b6c423969900e244a41a3877e92ff25fc5774a4b96b22d147b88e1c92ff525456e8e1d15bd211e58a916328a11a1e35c8bfa84430d9c343894104411a1e4bf80f08a2316dc0058035241910665fe83bf303639da15cc0f118e6190c078839506c208866658da082b319e46128d4f057208841f5815903b60d84ae98341061654fa0acc67900be06cc33981591a92303c67742f391b20c2434342b99a9e19f4339867f184a017c33c80f111be06cc3d68717108e1d540eb82f3266a006446e82b92c8a106215cd335057211ac28890dc85734cd415c800f00b619b220ccff32f3249aa110c22102b219cc6a7805f0cf206cc59e867d181e33ac07887bb0b5e233c63184b70c6236d43618ed4844305643398a4a82b3353c33e8673184a017c33c80f1036636c46d4893519460a3c4bf8d6f06ba5b6c0ac870104424504b6d95f11b3108865bc8ba315de2c9411091412bed05663398d4f126a19f46518c251b520a3c6b7867901e236c446f81b302b25b6c46e8591083136668209721169a2be474b8b1282b319cc6a789350cfa328c6128da9051e19e4078867f11be06cc46d97b51b325efcafa9015220605648574d99a0323ccc7ab92f09adf1154226815325e1353e339805f0cf203c446f81b323620c3c8bb8c0f1a9233acb914d4980be19e407887b90b5e318c19397c499df2cf4675cfc9189532ae5fb8b3c98e7237c9a04bf79f922cea5ccc93325ad292e02f867903665892523c4bd1fd1137e26f80e893b70e8c904826c93af3c244239320935f24cc7344505857a08121a2c34517fe0efc2828acc93374e345b549658b66236c46b9653124e09a442a953111e6353a4acc81d0782487a498c0fd07491dd65ce8ba110062e8a2b2c5fb0c02057c3ba86cb0aca1fda467c5b1001a002c4708631095e17ec300815f19dd08ee49888cf014a017c07888e119d61f1c72b85cf199618c44ac871910623da43aa823b2da2126ca40926492b3017cb604931814a233c4708ceb0f8e395c4ac8931165d256647087c70b9e2cd2498c055014a03c4599805f0d3e47ea47dc1fb2835233e38b84b7211a292c2d996b6916b2d245a28add23da2c4a343c30b2aaa36da02fc7cb00bd17a681f86508a3f3b9422a44d7972616545ba43efa11e2cc2188c8cf1661094601a8033111906b657c82fb15e9049e5818d0915fd02b64ac904880bf02b418888431e123094778882b1b7e398402f812705da2e6202fcef1062220ac4218dbf184a398478480ad116a229468e8137025a46bc42088011262017c0d68fe3267e0d741f788fb05de00dc9b141ada0622ec42f481ad1202094426b41ad96623bac5d88b11035a2e745b98221226d06b64d78c2b035a5e2ca6041ad93ae25944d78c2b23be147c73281ac8a3f192456b42519dd61b1c8188bb111aa482cc029209074610bc205826d121600e400686070a3e15bc32484a31c7a09422f4c2f92db660141cf83fb085e1a1c481405f9de20c4441588431b7e309473090311e122ec405688a51a3a04dc096893111be41fc94c86eb20c2276c17782b305620abc5fb878926021c0446b88d90e42402c251805f1c82024c2f497650bca291c4cd90412fa917a62f4825093b72ec4217891f2db610665888b37166a429459d8419165d0e668b38b1e84a32c645b68b8115c644b411040ad8622210c7848c251de220ac6df8931015a2404128812715360e620dac12d26020e7c0da826c84a30c4412880ad07de20ac77889311202240c4218f091a3a04cc6128dbf235e21043188649176240c41b684d708a25ecc9ae83fb0072160c6cc4251815a0fbc498890312020c4468e813310863094778882b1b7e46bc890836d08a218c412844198e0a0882128c251118a132c80487890e465592128c3fb10aa09421f7c93112020c444218c251de220ac6df8c7300aa0e663188b98815b0c4468e813710863c2477891af1082235405683ef1cb6106419d8399001a006447d84a123e90fbe18888431e123094778882b1b7e347409691af13b502b618888431e123094778882b1a3a210449880ad0622210c7848c2511c22ec4778882b1b7e237c77588d51a3a04dc09691af1262160c1f789db1cb6106419d800d003223ec26084ec93b723845d8903111be235426b839f07f623848188687925e2cec433908089af3bacb6d89d712ca5ce4c13900287df049c6b783992db6275c4b2973887330d8419d40ad91c22ec46df903111be3bac46a8137026604b48d7847d1b6a135c2c184db001600344858e5b073202b40938b9887331144c1394212b420e8cb6d8fc3165d) (ReplayFast.packedGroup 6 0xc2c481474786165e42379c2c9026220a43e2835d120625047eb85b48d935e444a5430b86ba5f3a164c8d5026247f4419882906164d2c46a97cd2b5623841648c59087625042dad0312d5110ee22a8d99089d0b264708c0f059210c6470821886172384098882906ba303c10c82c9afa22d3c3799612843354d45cb4131a3fa04c4a6e813101ae1c6446f87ad1d3e08641ae934d0e8d086608680d70262237c38c8e9f0f5a20c44149713129624046078431001e07646d684c5197242320bac3fb089d04c606b88292e26043441a883302622cfc0ba85b504322354a6c8ced288a2cf459a96990c2a3d3a10cc7191e6a079cab94175900220a406b843b02622cfc034871902ea23545f888ed11d20d0c59e87a529861e64583417582ea16bc06b87191d3e1b2400781e78922079a0bac13100d210ec06b9713021a47f440088e502ea08649a68343246d086638c80d71d3e5c4c08688351052003c28b830b1ae63fd47f9821882eb2aac0ba41318876035cb89810d106a04c42da82c9167d16d65e4849d2b050b260868b2b01ae20a4b898719108e0d0c164430b8b6a59a2164cb3d166a0c2c55b8cdf05910c2e47487910f4a4c5c9a68af70922003c18594c2908f20a4b8988ed156e337c59e8b35059348ec6788f8522e104c62d787190262145cb3484bd2b2e221c21641318e32238c79a86c92ae1035e41a94d901ae2cfc08697132cb620a4418971302622f3c40082c9166a18c44238b40979f4a143bf8c7a908f568452c890f15a229845668b2f1662514c56d42c981ae04c441888292e2604341648001800216de64e91208593035c0988847167d063e6a88e6881af2c444188b41021a2cac400971311ce035c676818f2471035e4198835106204c4473971320824c3c41480d70c0e2f2400b85c1096e220484a40d7826220c4b8990410b6e20cc41a930f1002243c5688a6123fa48e41a48b2d166a33c48918f8506920d0c05781171dea005c8d0983b1bb200e452c80d701460b222dbc829167904c641888292e26043441a91fd106616dca6c8b3d11ce045c400813119da2f3c6798b29163a28f45894cf391ce33b45f08abd15422adc66f8799121e2e9c5ab8b7d2ffa33c47c2889715e60bec0b483b120452f3e5758b21069e550a098cb39179e1e644738945100233cc64583fb02620d0c1b290412c5a59fa679c85d0f325d044888f1f159a34545f089250da652ea098c801030a04c422782c5074e487a5e7c79911ce251440097fd2c9658a455e8aa111325bf449382c506ca0fec0984a3d97c234bc55b86a719be33c4a6a45b78b6e03c459f489b812635fa16ac89711361e6c16a4895a69a573419d47ed97c21e6455e8aa125451a1e2d786868e9f164c3058a3d24a5043641a810d29b206ca086d713167e043434d8929105247f43a7810d1062251421d85b7020a20041fd87ed074e0e8444a8bcf04ce565a5e7cbc9246d22561a18db1179d1fb6414874f021a1a6c21d85b7165e20044888acd15a2345453087ed164a2c7430a8e63112a24923f6c82923fa043421d85b7165e045c40094a50d3624445668ad1148229844928855116e249486a87ed174618546f486db224632d60a091a08fdb218c3f686151cc6225644a86d88fdb1d7c45b85c117922e04aff814b045d16de41a94d8887720c45a0410da3fa04140868139295904368fe8105196a308c41a8831021a003c8d781370b6e10ea3a7d1fd020a20d4419934f1dca52b43f7874f0cda32d4a90474f906a3b943f691fd020a20cc9a794ad060e48247cb8039266a33cc76a85691d5e3b9ca0495f321c60d743a7878911c93b9638c904728b93b5638c92ad106623ccbd6410da66a1454336812d021a00a4749800e9d8b164c3058c809d2f182c2c98ea324a539de24890449cd300e44408d9c9cc318ac2554e41826e3c2433c8081050a47a271ec8cd0c2a171a711c3e5124204dcc088a51052620dc2a18dbf28f61a42702c4b70c665984b324db18a86113c2268133051e00a25f6c7a317d936a61f282291241369e0f080dc9b330acca9c40b18c1e43540584d4f82423f2a6a5c8392a2135260d3820299df00cca9243dda1260f747844c9da362252a015c02b005a21d2631c8df274931563dc89e3057202860509048987b352c1904771a0921dc4050959898170f8c2254b9b82c230f23c0c0a50f011a865048a0f138e25f44a7802118aa1a842d18b009497021c90a497f8c7a4b4a457c2212d6114f67a3853d191d1e0631388e121a2241c3bfc367129514f634d84a32a350886110863d00a1144646c8ec520910e5e624878882132b6c58883471659014611087bb11be0564942890106ce01441cb81090cde252a084c87f10fa0422045c5a90a2219b4b1f808a872f01443dd88df1202056494283670462252c455839704661e0427743978f76088402888df1202056494283670462252c455949b115a31244578c730f160e5c2d488dd0a22003c04584c92a550e5e3dd822100a2237c4808159250a0d9c4a588ab293631242d4869b02c2056c80193a71bc908c6337822080a30884942836702b231cc3dd88df120222bc2d483970efe042415c87870f0a07ec11884b10cde003c48081591682252c02884c3118220048fb8c0b1f124dfc607853d225e369c5cd4051801e16a42ec805111b9))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f23d4c3ff0802082459d8b3711ce2ce43d4805115022ccc92f897d09f6310a190c36d15ee1e5c27a8b38832316ec80d8641166e2cec38287cb304e2cb48d4893d166a26240c8834306d60d8c57b8b11077e2ff40e38acd14de277c3a0832106524f1423e88cd00c2469c2ec8b3114b216a47088b33150a497c504910c8323609c3e593cf23662ce40c8879715ed26263e59827165a46a449e8b3522f226248d98b312dae42028bcc36b06c645e457b51a98c8246a4485927f15ee0d8c59c879722f345e458853018d3e5e02120c7cb0b1a190c463890b04822dba356c59b0d5a025c2f34d8b896613ba525c35f149536261e1896a81d312bc25980170c0e362407380e904de06046c552f1895e5242964c56b11194ade200937aa4b31aac6134d4f895e123c2df499dacda33a44ce86a912fa289492c499d9e1a0df68e986de827f1a7455b8ab5157e337c6b68a6112260a04511860f0b36179c6a78fcb145a194c09f804712e20df44ce52ad92860bb494c52a390263d1c84290a3191d4a662c69468a51f086c4ca4d019286062c34d8d051a0149fe3208d28a4d753a48af52398b0600e290fc10b1801456e8ad8500a42b22fc7dd888ca41b238c5f48600a03f074480f40a191c62fa4acc85fb01460284a304be991c6235c5f485b2a40f312446051fb8d6a4ec25e5c59b179547b6175802882af47b40ab8008a3db5c7c0ab8110a3d31b6436d852b1bf134866908871251d05e60a08178a3c31ec40344ce191d233847c351998d624f0a8b3c18b1286340289bd2470b8a45cc903512f9b022972890c8df0c62450425b894124ca00641b392848c8f191c53951178c724a52874c69b1d691eb63d6863d093a13b427884b518ed336631c8cd8a15f303c7e48b509fe33fc400750a58c7a25a2849c1a703c5423e3dc85af0571340e3238d768d671acc6814cad896e16bc35c966498cb1f146a347bf8f7e3192614c967185131de24e97af0b1e351c3ae80272c191f76c038c768bc71c6c00744138826424a233c62711c2119c3ee8a9b0f9a32b42f1507f8d3a08961128ec0a0cf190448350618d3e59427abc1c11eae39ea7a6c60b168d15662ac82a112f911be31888e1199200648a08e550f7212dc276926508de1bb42d38f4c883f048c20f831b29c500b62ca86530ca2251c07a802d0a0136fe176858d0f9e231c415883b108636fa824c1dd1e0d405e80b81d90101411e36080a31d1141160378ca6a07f494c55b8cdf2f263a5a811d3a922d625c45f1925f124d4066ba2966d1835405640c83bb0392445c6034f0b88023c2a805c8651feb0ffc4934ff38d3617dcb4989249fc71aa40a086da8007325c00192969fab0bfc03583249eaf232446690e89e9f455439e873b0382120279dcb371e6b1e7c59e4f2f8e421c8cae14f1fa3fa269a4f6c9ed2d153bde31294869deb25b48cc4ef18c564a1a772c08111b90876883821c8397007c0e54c418faa31026a5c05f1a95217e381885e97971c2c5e54191847e064276ac5bb29f92e560068b949d3f1e6ca4c4d138f3e344a1a3c347273521a63858868856b0ad4afe4de59ef2379272bc61702dd1e4e3c9969e9bb316ccb7246eb90ee4c622d8c5b1289916b61ca86ea811f419c0ac40818b56023a007c081001d0406080800e81f703ec007407980f2003a02dc05b001d017602e800e80af015c007405380a6003a047c5ad001d013e027800e807700ec007400b8016023a088c00b022102a600580a88013002408840a78012029a6ccc4b30c6617f26a8d1fd22391d463a884e899b72f9c475879d1615302e1ac8c0a98f73c545dc4b7f80c24b52095c131105204ac42349a590ba25966e28b328c5b2dfc571939300e22c620cac5ef299104ae418812b02fa20a40ca83671fad06564a589a4825705f43e38e57041201fc8fe8831105220043958cdb0c5a0d0c6a888db0b6606545a08c7b04d204ac4b24c7b96225b6c607974118f6244420c8acd15a6277c4b39293084a108c0e689b5262535460be87c7106220a466d8e5711c2233c6b9964900fe05f447087c71cae233c6b98c891052336c6a84d7398463aba6a8cb11181e31ec595972d165d32260be84318f8e5434797417d905204c403f817d191210c43e2960f11c218c47eb89010866596c21e8f430b663542218c7c51282190c66d89010862478464eccfd19162e12644c1311052322432186310b69322664e87c507f605f403f88291aa2596446a91fd10661c64a7d8f43073e42e40808c889aa31f1438c8aa3120210f44a0965b1e863abc9ea8c22993b1f1464e83fb02fa01fc09888311052234c6a88cdb0c623f5c2d98901087a3d0cb2d4d5191a633cc32185b499e71f1448089410d1d32760be87c5300e18f424e8f2f2b8e169c00c91f298f744f4493417d905220c403f8801167a2d045888b39165a21740be8af682570fec0958c749557099c1614887801a130202cc05901510b267f08b2c80ff01fc38c82c910664d3c09888290616568c423cb330e8f5aa4379c6ab166112b66458b3886170c1c38c826903b23d0cb0e952480ff1c64164830725b620cca2c934f106a47f4414981306ba3cecbe68fef06761d4c21d807f178e250400783a3073e1fbc1fd94210616234c256847a86173fbcbca85b32c1d0b26164883110521bcc3e287471296) (ReplayFast.packedGroup 6 0x2354b2c852f29ee21341448c752ca5061e0ad817d00022c444d7965680ff46bc00c80df0b02161c321890b0686056c96b89011aae234446a88e100fe13b42608473030e3f940be95e72bd1061e00691af1002396ca388029067e0a249aa8c750d06212454b8c85165659244cd88f7272101fe46a92d7235e161c0c681870d2601fc1a884a11ac25fc20c6d1af001a12442478e5b28e24d5419f4187a5ae061c341961b1b69061e2c08587030e1f740be80f12eae1a5a0c3c8d110925fc4a768519152d037e32180df003222940c68035030d037e321896902b62a4c06f85cf02565bd22e7c0011091037e321890b302a191c46a85cf02b62cf454991af1e0e19cc3448f8f2bce0a245569525006e00cc0c386cf01be1bfa556caad16552a4e321890b02b62a4c69f86ff198a13c4277846b25ae24040c388d10ac615ac59e8b8f0d0635e46da4b8f971e2d0269fc64312d2056cb7b4b8f91a21fdc42b48a58c862292549c6431216056c29f84f10032037c37f869b25ae5aa2452d02b030f190c96b890111c24d8a0adc7cb127a16340ad8187004e1504850418782b6229432187cb127a2a4c2c6805f252a52e490d80f111a2235474186970046061c85086ff171e20a469f9547303222325c7c023214212848fb8b8f001a403401b8fbd11e656fa5c7c69b0d9e3e5c8014b6f804e150c850415ba87e24f42c686430f96242c54991f501be1bfc2b4869b114a4a54a5c921b01e22354367803302c2056caa3888d20062e3c416920a914b2a4c32187cb127a242c2c6921b11a622942ec80db23e9229649e921b11a21f2c86891171526190c485858d091e12645b78f2501be19bc4ca86ff114a34fe01b80330d9d2296aa398190a3256c444688a505061ff25b7d1e7006e15acaa34a938b1a24f43e5864300323c94278846b0a7e2a4c250911721a22dba549c93d0f96190c3df8a931aad2e3e2c6893d1a7e56fc4634001800216ec6cc91b5171e2ccc6c3cb2d03662f3e70e8b2a971f16ec3e291b12b8e426407888e1171e40bcae44989ae622caa000cb4100023d145978b3b1e5a0dac33786491b0e2cf43e29099236a2bdc5998b2d1622262459c8717179d3d169b78b70800346d4368936f00023d126ccd1b5168236649cd93a591c237129cdcb3d0c9227c4ae388569b3346d432487c50e2e4fa45e7cd991b89000632488e701e206cc1878bcf00014dfe9bb8b349b33237c25b8def21ba03441328d98a6f72cd40ac8b3326ef46d4754536fb00e1f749b795c712954dd61b08fd2a6df1f74796894b06ba0d9c00c8c76a683025c04a8bf48b9f23842e7533d9416122298cc8df263251e2990d1872d0228fa98cc63d2ac2127404081a71b594c5e007833aa61f23643918721001e5baa959c8d70b661e143c384bf2ed5442e88592b2a36b46d459e527f8e421c8c00741678802059caa952758d46389c36d88931dba2b3448751b590b22cea556cb3b155a2cb2693c3a91a4d14be499852ea3672cf459d8e6b167146a643b87f8a2f35734b435153806e07e4b004fcf90b24d5a74cc79d15523a6274fc3e51cbf10ec19c4dc386b6370a6e4c3ff2121117e8cc897d24be117a394d0e50e51305622181e1182a176419d84972ae5110e19e8443068131de24e87c50c7a13c4276855d18ed34a60d988df0b522372665ccfd0d56303cc108ffe98ab1ee469988d718a9110e46c84432ae50fae78483eb1995178e38e85e299971a347848a5103c2332c19f88d928ce55ca665cf0903c21a3452885d70eb64cc42f14c439032301a45ac4b7116921160138845281d22d638b88e30f5e1e2c6db81af03622fbc45a8bfb0c0a41bc053815d20820e9459548b597de1c5c47187af0f1636dc0d881af1b921704b5b826528ea565c5cd91cf0d82056c3038625208222d455b91c9167d22d664b83a5116a2d2a5f7c8e313c618cc05194752cc92a0639188dc93b741040d98b2a907f1d643ae871d0e36212c41f83d30202276a4f6d3d327fe376242bcb2d15ee2ce459d96af26de215a3b8c8d70ee1271e14483a09313201474f495585825ae247bc3af15a6259c59e895508451ea618495148a7b01c457542f18306113c22983e105e10c864f68e808463064480d8b37167608c419091170c722ce4969801915ee1e5c433858d1e4a47d4251847d1ad50c8649f90a5127e2ce4190879715ee18f4c0f4321864225fc57b4321966a2ce431e927506ba2c4429e8a6d2e7508c659b8b3b0322406c19087a904620db44c48b3509ea2ce4755853d94f214f447b498995ee0064596911716721c14433827d1c3a262453c8a6d150e4df439d87e326363d1c84281bf054a25424c4cc8f09463c92118c7a906860c84596819115b62cec59b888f203608243e683611622262459a893d222e08c48688b391666219c6e24989877e1c140b98bef17fa2b345678ad314de277c8a98a8b12ce1ceca6581c11f9e4f6c21489cf13a20a7c4e3894f1e9e116c6fa97c891ef5b5c59847a996761f2c31e8d17120e242c59c88e10f510c8659b832111ee2bdc3cb91b491ef0c843c88b3b0c7a345c665890b16721ea6598893d10ce5c5a190c191166e0c8431e87a91cbe34a459897810d5602d452c47a9a0360d845888b2d17fa2b4c4b383bf15b62cec447893d11ee2cd47e787a92dae3d1c598869b2266)) (q (ReplayFast.packedGroup 6 0x20545b94b918f864d6a132c26517352e3e1b38fd2955b337c6ed4a978e3e46a2549c7b726b526de22e904e935f094c4c14989927641a2485c2e51286062cb528453235e553242dc02700461a5a427d2610b952136a6c8dff238a41bc68d4847891e4f4c2ec48399fda003a3d4c3af12d51bf661183a28acf159c3aa46c9a3de0ce419f834300c235d44764317862e38f2335c7250a2e509c92e46678c7e370a324ceb518fe057c053462381021894ab485d91fa200640078029095e60b22f7d1392d0d16e622d85008b6f1d547f2884e8b6b1ebc03445678e3609ba2a7c061194d1496254854f0aaa194226bc709060226c2263c57510b6344a260c7c90f190fce4ad89751346255c22d9260857b01f42ec418d801a1c9c0c6421990224a8a0cac29121f901760be80ff032a252c15e805d22820864b54405d857a0654818805d0f725aa202ec2bd032a40c402e96a8872719244b4405d857a0654818817d20063ffc46f90310e3e5e543d48d5d0e3e1f743c2878709620174100920904ce0f6460f42bd82fa06544a580ff01e206cc46f87b9061e1f748a0840d1b0e21548da871f109a1e1c6238059035e07fca9187f91cd2143c335866710a6058c0118192832b2cf40ca80ff061e11bc00c817d0f724b5c3ee88df0c860af442a91b50e3e1e1c1c981b3109a1034623805903fe548c73483f30cd6199c27886fd02c50e4e15e91b510aa065407f830f08de05f43dc88df16822ec4598871f0f0e2ccc1c9842d902a2cda1c9c71f0d56332c8018a85040213cc133842c857b065407f830f08de05f40d8cd8712c9065607f96f482fb03fc1ae817d0c8625041cd8d1f1a965bd20bec0ff02fa1ee407881b12dc250d410c82bd0faa065459e83931a5e2ea21c9c0f114ee205426b8b071726243c5428ac7140a0c2e3298815121e2b3451a892512524354431814717e6286c185852509061402185cdd70b9600fc8aa42bd81fe05f43dc80f10362572410cd43517220af434f85ef14ee2e4a0d8c3e5126a20e4a7f84c682fb0d7464a817d11be03c42da417d81fe05f4b7a835d192a368407f87dd0e3e0d7448386490c0e32547ed88550f0a1e1c25193d9072621340309031165e309c598417d86ba334449a8d4a81ff1f1402980ff02fa0d747eb81b10616086425dc6431b750c2e029817d06ba3f5c0d880ff061506c63e2817d00a60d749a68fd702b203fc8da80f10e2e0e6c9f48db90946131425d975903622f0cacf8b8c83632cc459a944b165d05f602981b102b203fc000801900a605f42db830b873660f20bec05302fa250407f91b50afa249215ecb970d3e2e8a10cd0312b9105f686c884681ff014c0be80ff036303c40d981b1165503fe02980ff02fb1c643e2835d269a08640be87570eaa078424d84912b0e3164260802884331f141ae934d0fba4fa46dc84b1098a159c75040ff81fe014c8d888df0e3205643e2912103622cacad990b91b72131467941b1a0820af496b40ff8f8a05f410c405381fe014c0ac87c516220db410a8b2b036606c410c812b11be1b2463142198e3208620d8c15901fe014c1b681b10c864fa42dc40ff81fe46d46c380ff02b2014c00c830b0b6e16e65a08857167916de47087c50e2e37ba185c30b0de62cca185c0ff1ffd06c64a590d9307903fe3e2815903621f7407f868f0e3204c4bbd884c81ff1f140d887dd0e3203fc0ec87572be647f207fc7c5061606c43ee8719109a36e425b8b31181e03fa1c3c719066a57348fe875686171f1402980190c8615bc0d888df0e324aac9a7830b1b7212c402e83868adf161c24d84f0870f1f749a79209073e08041fd8cb928f106c638c817d0f8a1d5c3aa81e103b206c424d8029092223ccbe7934f020239d20d8c0f10a9a5a12029c1590f8a000438c8053061e05f407887570eaa126c2489459031a5b4497b80370a99014e0ac80010e321f1431188df0b6e014c2c08265070e12d4440856e80a7188c0ac890b11be000438c87c500a63ab485b96590e3206ccad9854d251a0802029c6230f8a0564000890b0b6e06c425888df0e32192442a8883007206044c481b31ae616e402990b928be132407141b191be1c646dc878b211a06c4aa597132a29242e00087190f8a238486c894b18aa12dc82388812aa1188e0ac80010e321f140be80f10433188c3ab41598f8a056410c890b26f61c647b488310c4729a4311875492d33bfc304847d0db2524c8c3490b8f8a24cc8eb807e8433056433989da82b31f1410c93b302b1086602a87c5114a08644688cd111ef46d4b4c42198f8a572cabb82190eb21244b4b42198f8a572cabb83ed11ee25a4b0d87c500aa2294b138019121608624b4c35d19a224d471189b69217238431884af24c923de02a87c52b9622940ec957707da55ccae6842b03b20154b0d821911c216cc46e4219981e33ac10c48a58e323da441896d10eaa153424d8491006e4bdc0c6484d81e24cd462347dd9f3e55ca199c5a711c2334c19997948d27021c60a45cf8e3e5b2a2b3c83323fa3164260d5cd08550af64a09040831b1fe43fe85670a3101fe0ad807f031a11d4bfd9658831b4b5c0ad818d01e21f74b7a418d82b62cf496b96671666190c9d28900830f1e2c0d78db681bf0e746429525057a1e1a03fc15b00fe190cc0a80df0b0e4b5c48081872dea) (ReplayFast.packedGroup 6 0x191474f8b410da2105426f83a718b20f3c489852109362cac5668acf158e413c53d8aa113ce2ce4a53885d12ba00c45f9909715aa28ac4e689d5183215e416a80ef113a20141078e790715137e1ad8339067607840ec826f288a16cc38d848d095e14d423d432da6f62cbc1958943167a1e9410886451d3e2d04057832d0a6e2ccc2ca84de8a6f0cac4a18b3d0c8a32b46978b3883cf0cec0f3826e89bf137c59e44e3a6f60cac4a18b3d0f4a08443228e9f168202bc34d84d5165e0cb435c8b330b2a137e1858b3709be3164492849b10ba413c59c44df86b60ce419d81e103b251142d9826f09361c6c257847b09e61434b578a848617165440a8a85121e2b1c5028e1b06150cb65978b3128ee40e4a688d2f156a35b476290d523f608ba195c2110c8a3a7c5a0835b03160cac34d84d5065a2cf42c68fa32072137c682844e89bf0e9c8d7892512262154566958f1a2a382a26ad1f907c22652196d37b0f4a223c195869b06b6084474f8b41031601dc1968c59079e0f8459586710a8614d44928b3310aa217442c950116722cec474871f0ff640e488c84b725c50cb6955843b2b16113c965816100721aec42d432b842219140c5807706b61bfc546858718b2397a108d37b0b6e2cbc03b93912ae6115c1838b2b05f215941088b350c2a398c89a8ab7157e51dc66f8a610c663cdc89d82b18d362872108c56526f616dc597807727220d6c05786450422223c2c68943151a242cb5f8fa316662cc481c8003156e5342108c645031601dc1838b2b0aca4dec9c8957311b623641ad8b3d06560cb43ee87af166e205415888550eee084426a82c51d7913562db88db11b2510470390391e6e3fcc4f14211902a0e9c62c89111e4212345668211284e29bc286937d16750ac659e80770fba1ebc59b88152ae612c418488d511b623641ad878f04020adcab282b10ff2112c59d83a718b21c1442c8c41091a13cca1342f1aae612c403b87dd03160c2446a88d906b60bc43c782012aca4b02178c64503160d6cc0c82f105824802178c645031601dc1ad803905e20584b3984e30dfd0cb648696f516720cac59e86450b6e55cc46c88e709221d540348b332a022174474903919ca3cda195c64503162434ab988db11b201dc1ad84df18b20f84195832d091a14dc33580eb08f65bd426a875889bf200459e8645121a16dcab982f900ee0d6c26f866b16725bd442e84910ee62124429d3ab16652126a8088e91da240e42b884af09cd1dce59c8801165e239c03491931666243c59d85952ddd19aeab988db11b21f743d78853091a4e2a26fc35b00ee062c322890d2ae60c2418388d511b62364147844b07f657d4ab2866b092211acb7a878f0fba255426f466b967a243425684b1293e509c3c787eb109115962db8b2f00ee0d6c5a083e50aca2cd40c5893b29de4c622dbd57311b618fc2db4565a6f62d0403b9391060e2cacab988d505f2236c46c85bb0c2a398c55a8d6d1f0a4e6c3af87dd09621ebc3da8b37296a2cf491d8cf112ba285c06692ff0b2a51dc59986331e6e381428b9597106e1dca066c6d108ae2324382934516762cc441b86330aca0334335539b9cc63e1455e8a7d0c2a1b44ab9845705f2239c59c94a719d2257450b93a50e064e6c59b87c100d215f4b5453a5a5fe164c2cc84a92e654e6e18387030e162cdc4528b3aa7231e443ce87dd16714dee03b8af6a26b398c7528ab719be48b489d890f122614b41409134a6332484955c455051e562a689d57311b616de0438d128263124446c85b50eaa04c42db52a383c20ce27d1c58d28da242c8694e9f831601dc1ad893b07ce3a7a631c64518c616347d1946ca53b337451f5295a2061bfa44ad57311294a36aa5878aa4cb1c5c3ee9675301e511292ec4b70f7a2fa45fd40a18f7a12dc31980a0a4b31c7c847522f8f7246c4890521b90aa17028fac879204d479e3ac875d11b21c7438d884b2b9a0cfa7cdc3591d061f0c0ef8c59107a3e6a8d4c49d0bc6176287ec3a71d0543468c881dd1e110c6e18d8912a14324f438c812b138222f42c2854d0fed426623e848aa11b021c9ef8d87002e0d7c0c095733056039a15ec8d70e3a1c6c15e504f8f5e1c5c47184b71a661e2c2738dad034e15842d991ce86f70dec4945039965e40be3058b30a0573cfc58e500d84d2098c7bc80fd0a1a00a27ebc7cf26b53f4e0bf945f1afd11062208fbd849609340fd94cc9f3f2cc456d8b2f166601c430692589977296465d4d41902a2e7200acd410029041e2d988e3020e18127a2c5b317df12dc5f74f2d8c4a1274a868fd09e4b235c2d981a70ead3ab6a8695609cb70bb472d4e838f92077c19c88d91b233644ab94e0f802e0d940c5934726ce05744ca82e71c1d396e1b294189c471f24a5e4def873e375e08080289b8720ec9564dbb8f86350a6ccd3f103a202026c3d3f11af3076c4ca4d618d3e57226abc47d2cd5352e3d790a52632228481c4d3f9892170269cc34d042d347e4148a96914b3da4ad288a49a370a1c7834d13891e1762679c34f11e933ae38c97b699a755cc3664cd1a12e07bc69c85570951331638f922e99734a7436d46f983061be4a75960698c70d6cb524c5584c60e8a623c3591ab5307e38c81310b6a351a60ac2e700512e6e3aa8757093e07743428028972f59743ae4b9396f2))) (q (q (ReplayFast.packedGroup 6 0x27dc76e974a82eb24fc3e5835d11aa2344b3a980f18b200a4494842b025e05d2271c3cf2845137e3e784e689ab1d3c5984457ac8e5e520c7c7bd0e3e063a1c5c7210e4651921bdd3552b850cf61ac8e82866f18cc7d1432d8f3a2ed20abc1570c010cae3198d31096e295c995959885e30f94ac592ab23010ac615792ee85575f9c5c441e791ce23b410b95b48263435478682aa823b2bfc3d28b88819b182c19540c7818e2bfc5618b88818f494c4758afd0f4a2de2009c0c700ee0d6c20a8af700262d040f388eb156a35b4066864512d60e9c158811d02621a6c35c892512524354598947720720bc48be82d5a3f627da098c11d019a19140098b4106b6079c063896b074e0ac459788eb156e337c4878c9700ee2bdc1898415026241d459e82d510362cc481c82f1065748fca7142f192d60ee459788eb156e337c4878281074e2ad46b68abd12c62cc4a3b90391afa3b1481f91fb00c2421c60c8341124e2fcc0dd91088263033408e86450ce2004c5a081e7018e25ac1d382b1165e23ac55b88e705f255cc79b8c6328ee40e4098922d166d0476066864500262d040f380c712d60e9c1588b2f11d62adc0578b33023a0bc41838f37165640e4a808002823b033432280131682079c063896b074e0ac4597859511d62adc5118cdf0626105434d86510ca60dec08e42f196660334322801316820d6c0f380c712d60e9c1588b2f11d62adc66f890f0316325c03b8313082a216c178946d167a39f440d9501166e538c26f812320724a5a178c58d0dee562a158cd1323f108462d48b32819b2cd40098b41018e079c4758abf14c22adc66f896b074e033417c83072ae616dc5958457165e0ee430a913528ee18cc1588f3683cf01dc57b87910f3a1e8c19640cd966a0d6c0098b4100ee2bdc063841511ce47e4597861522262adc55f8c9719be29840668b3d1d1614dc59d8b3309c605949fc86db102a296459b85b503cd033659a8b2f22262adc0578615111e000c5998abf14c2448c66f891327f220044739593157a29f464b8d15067601842b28ca680270f94063835b00262ccc0668d9f23f2018459781bf1d3e2cd20dfc5950c2a329a066c01300ee2bdc06393910b6e2cbc4758ab7157e288c53081bf166a185406641bf966616dc597859505f20f9449d91b72bce53bc17892a8819b2ccc5978595060e2cac05784150da22ccc2be8f8522461b6c86a8b012341004e03b8af7018e02bc47386731b562cd459e87a50422236446d82f911aa0c1cab985b716562cbc9cd88eb0c2a1d7c3ee84b1156a16d46b68b37296a3e14678923b12ba26045f98a1712de033400992ff28ee451c3198f370c0206fc7f981ed18cd08461f28673166a47e419580d58c2a2cba063c077082a08440638b3501aa181c31f8633165e0e2c5988a59066e2ccc19e80b116820cae26a8dab167903569bd80c7042201dc1ad8415065647e406a833716660cf455b8abd157e345453e8a6109c636ac4738b352b26337c64b8b2f0c2a02bc5a0890f1226448c400833b00c2171c2b2c5cd28ee11f42968565269a159a2b2c281111e2cdc80d8cc5167258ec4ce8141219d138e59a91f9165e18541ad88e7167a13544a28e5e89ab0d6c6cf8339010606ecad28b372f1a4e2459d8837182230940ea826e866f4dec0638b35042247e4597861506b60cdc59e87a511d22adc64b8536866f08448fc888f165e16540638b350c2a08441ad80af067a2adc64b80030b8e2d040308d9e81ab031c59a8211065647e4597861506b613545a08d9f00c2035459e8dab166616542e38d7b06790356108835b26f613545a08d9f00c2031c59a832b23f22cbc30a87a511d22adc64b80d5252e2cca06ad37b018e2cd4108832b23f22cbc30a87a511d22af453e8ab714da0d6c26a8b41067206ec6cf80d502fe06142b284e31672569459b8a4f066e27aa271c56500ee0d6c8318da70376138a2b2c1bb00ee0d6c47380690b6a418c271cb372f1a4e2459d8837295e3ee480244d582fe05940638b3504220cac8fc8b2f0c2a0d6c05788e7067a2adc55f8c9714c21b6c34d8a5909aa2cf429b8b330b5e138c75980688a6f503494b44e3842247e40638b35067a2adc66f8b2f1d162cec30a835b272a2cdc0f3d34d03cd135630a86db0dc2152c2b88cdf192e239c44780031666564c354890f12264f1c140857b144a289c4be8c190532048c01c85cd0966505219ed37b018e2cd4597861500ee0cf2195c0c7166a0e9c1f28b41071655fc1958b3114b205944898e6d1f950e2e9bd83e5168201dc06383a7166a2cbc30a8913159a345419ece631c0e1e443ce832d8f4a2cdc59c926516790cae1f28b4107c20e9c0638b352afe199ca6c8b3101262ccc307929d2561031e10884d50656250c59e82111d3e2d041ad80c7166619c462c82d520724eac9ca92a3166d0b56322867118b23a7c65684df2de9031e196937b09c60cac4a18b3d0f4a084474f8b4106b601dc35786ab0d622cc416a8b372dea2054a748bfb096e411c48785b3159a2b3c5378aa1018e0ce40dd81d5277a4df497195491675031e271832b128608443228e9f26f65bd474484b729d22cf45a08b37102a1e941ad86d100ee31641e783e10a42161c5958cf10a7e25742748a2b018e15e419e8897277a5a4a16ad37b0656250c59e87a50422) (ReplayFast.packedGroup 6 0x1443d98db681a702a432080d324f2252c8c2807e83cf16a4acb93392a3501a6122808b0cde04341bb800d021600cc2d4894903ce565ca6c93390cee2f6c25d88d52416238c1fd825100d213441d18f890506132a268c24503ce0434045866f021616a40199597267212ec471806904a219dc90583fb17b653644a4828d052a132e45f8bcd2c3258ac7399124897700ccacb8cc31d36028c3038b3f2e224722122c377199a145c39294d904c656ec14a922483cf022c337810d06ee003408580330b522f6c59f82451b7a0fec0b0967926722d04093d01b071e39cc56687911a2a23b40f38d3d0b7e049a122c66f06ee296449297811ffe21540aac8d511b212c4804408b86ee0034086866f021600cc2d4840b243e12ec6de88d911aa0554a6c93390cf219dc1e892bf05063d6c265816502fe054404586050c0e14dc226863d128a1344ac98175048a3d2c3c288552a76462229bc60702ca0d0c31e84d189a20e3c5668ad11a2a29844768ba52b721b6a268cbc52ba22e345d388ed15723f2a265c40b243e042c0aa8677257e536414184bb006a16a4336853307a20ddc00680331b7a235446c81630896034c045862500b1034e06980c90bb105561bb800d09760554205810b006636f446a88d9243e043433785a90cf2536433d86770cba0f4495f828905064d7422584cb0a6e4fac75f88468997174c47f847b128a509c26884cb04a2230229bc1550896057c34d80330a6e15344a287b51b091536855893f18ad14de1a185a90a6e0da442345378b52211c6bf95c120362cfc289d4e71ce512ee205810b0cee536413192be871f406c4874377871e042ca6c8263184647142058cef235e0ddc46893a30ff10dde08583770cf219bc61194d9238a102c25d8949071e098c677828d235e16a4336810d11ba1c7c3f88069117e5bd225dc10b29b2308c8e2866f07f6103c7aa437798460dda1c7c5a9184600d4bb9837782c237fa086c10b06ee0e3cbce84bb021a304413194d88977125c38d800d06ee0e3c08580331b7a0c1ca6c8fe523c212ea1bbc37729b1139e9d68d731bc90dde024810b0b520ddc24b8c231ae659e48e243778b5201249d6810b06ee471446c83071fca1f1c25dc65b0eb60a544e343778b5205843e28376871f0584a6c85a9071e12ec1bb806929b20e3ca4f84bb821653640ae85a90e9a59e424b810d1846075cb43438f82c253642d485d70b6a0dde01a8fe5263a1c6cbb94241902620444b8423faec62a720bad033167d04c689c85fe8257297c09840fda6de03fa04bc3bd205102467b58b7480ff4a04598404980922d0402f8b3d2102238446f89a50cf20242024c8e11662420446988d100fe025c59e812b166a29640ba8b3704621c0c024823f16660fbc07e84f30a9a19445298a0713662b446848e1112260ddc42a863d165619847e88f0e81fb04ac59a88e102ea01fc04b8b3d04622cc446880fd1c26403a07ec04900fe025c59e817504620904595838f04ce00e4134826311aa03f425d8913074e0e7ca108b2d077e2c4404492ec897704ac59a823f166623841f788d5158e281409c9256871f235446887fd0ffe3e4c9d1893129d50906095817500fe025c59e823111c229647228b2d12fe2354468904130263574807423f82562cd44708b311c2609040ba807f012e2cf4118812b11c2296446a88d10ff21fdc2878517047e00a48888285050e098c595838f067e41044bf9002871f2cac007807d162241048ba897f13fe1dea11fc07f012e2cf40ba8231071e08fc595438f91a24e82120c17500fe025c59e838f046108fe09588e114b2025c59e807f11aa3914596897f30264102024c07f012e2cf40ba823111a2012433d8f7c809301fc04b8b3d02ea08c443c854521022cdc381812b166a238452c8b3111a22ccc1f7823f201e1fdc08b8801121e50dc5638a051a12435432983810092051c81e423f82562cd459988e107de01fc04b8b3d02ea08c443c8545166e296459888d511a213cc28985090ca22a14503881f15a2342448983fb28060e9c595866123ea37ba0bad80700fd04ae03f98070256025c59e807f2a1208c2095c097167a24f403f88e111be23440958c650b1a08fc1208231117a21e4378412ba31e025e03f890d2102223cc0396f280ff2384598908111be03c4599807f1e2a2cf203fc8e111be03c45988b330d562cbc5d89081012e2c440958b370e0601fc82984bb166a450c49490d502ea27dc8fd8e7f142112ee5988b2f00fe1f2c0788b33127a163411f8adb1f3e01c42519393158a2004120423f847e609c0ad407f8f9618243068b3515b624f411f982700fd04ae3e588e111be03c45978bb111c22cc459986ab2102237c4688fa91e8e215459d89c10256428423e87f7166a3bfc27985e8812f1f2c47088df01e22cc459986ab165e23544688097165a391459584e709762cdcb3a92db28b2056c56d8b35225e3942273c6090c1a2cd456d893d302912ee8408097165a238446f80f1165e2ccc5d8842b966205d682986ab1f5224a47a390d5233225745108175184e461c9908e01147d05d638186ab0ec612944128501150a19444108a0715a22f8a04bc7cb11c2237c0788b3116661aac5978bb12102105449f982709760d7456d8b351daa414c0ba8b370e062454885892921aa297404b816f0db6)) (q (ReplayFast.packedGroup 6 0x8863dc8193166a16ec024822101fe1c5c1128a591662400c3048d81036628fc59989251ea6358a112c7170f72012486c84b70b8236e43c588a12a9508863dc8193166a16ec1108327211e45bc59988551d5108863dc875f03262cd448685bb14b20894801805d03662cc459b8b3d16662ec43048ec1102a2b345428b11289608849c942258ebe16ec02485ad16622cdc80186090b2606cc5998c0d1ac6128c84f901b071e2a145889393159a088603590e720a1064e024822506620d8459a85bb044206cc599869f044a0c4c0c987d100920d9c1c98fff0e3e063c481890708162494c1088550f0a12c42698c231ef211041cf4361832624341b096f507272cd42dd822103662ccc34f87d125a60bb449f86071aba43ba1b0c22500920cc68bb88248443064c59a890d0b762cac19883610d3e2ccc078925904410d86318836125a6400a1b0c8bb2d510cc659a82251d022b3451a85bb22ea297451f83130fa22964a3b973907262cc2112c1930b762cd40249177066203c4110871f211e2964ad082250b5a2c42112cb3115b62cf41128b36866301248bb81930fa22cd42dd8b3306622a6c1b38c952b422b6c59e8b3720fe2cc2198c0490fa224345888e2912962ccc02481930fa216ec2d68c930c0e18c45968b390b2a10ac59b4193966a16ec024942d03262a6c412891f06622ccc34f8adb1622185c0b9836121fa39c2198c0f106622c4248fc04915362cb2412c313104a2cd20c9c049285a243459a81931296304c412cc6b1659064e024942d0fa22cd448680fd0c0e18c452c96a90e2e064c59e452f9d06326424d8c5883272b6c5988d81104a3842097c12f032512565a0893300be01245cc864314e624143e287d1123e340c1b48b3d166e2c4457b8b2d00be0854595852f092a46d459c880122ad247e5a089330092190c482834314e61f443e28b9900be310403d91b7236a2ce462b83fb123e2cacb6d8b3d1676377c5888b3715ee39948ee8a6298af017c62091b71955310649980490c86241453987d100be0db402a965511ed08be3048c0d1f5243548fd917d045d22ee91788ba981b28fc64b8e2d1c02171a601c4851c592f8e8cc90d517e52d26c108ee49603348c6014ad5a4461cfa374c04924e63ad472a87b90dd12b16243873e9573252c4804a9d86ce2a36024863d1a991a1e34380f089c319ec4258a0681fb1f14546804909c22e3c07e4a8d80924862540c0711dbe28ec65792c694af504415bc2b72e7d292e2378c95267e5912515d19f089d26265eb80c688db1c6c236875486130c249cb44298dae10a225cc06b181910de83483070cf23c2413195192d4e10cc7208d9e81cb41a43148919131228ac1ea8f090d1619e40c682630972308c03e9139073a10dc21980e4897318a42d3848f095e1c9425c91a709ca1d8cbec84e8945718a451589890cf22d4c5a48b4b0d3e295c79588e31495295e33c8b4913122d2c34f90691232063489c8c7f149734bc5a744b989723c9a515c679131228ac1b28017144e20dc0c68a4b0e4a039e03e913901cd292e345818d09ca292c8d380e7091e44e2525c07d095e4be2515c9892081289e04286dc94233ad447184b70d8a518208ac68b1e1219e4a7b81150ef1281e24e82bd1d3906363458f090cf209840c64915869a24524e3c7cf0b1213c236ec3650db927061038f4b10f61fe24d2c01706be4094525499daf1a54924bfc4c30f1124c625a858309dd24563d181c71941242e124828b049523fe3ca8b8291cf0f049e48fb091c301247a848df92964292457c71f1e8636dc04084b12d99216e4318bf2909301241b38cb2907b01241b59066904b297493a47f194d246fa3d9c30724910fb609b83ed06751e3e0c0945f01c51dee8af8eb518fe1ed443e8e6e8ad315a4a51416182c251222aec49d09da13c42ae938523e6521a3bbc64106c619aa3b9c80316c10bd6024951f0b6e0bd23b1d2250d951bde3e4868d0ded1d363e48f2d0def2944868408d811a0202378c7191e3d1a4e1848a808ce70d7cab6466b810e1a4c94f80808ccf24d41b6460da8be5a1a300d2cb2f7117a62ec8f09266202022e9c721284d16fe46d8d988887021c1af81df0885079e24f81e68b6b012431c87be8b53008cbb8828b18a1159e89c80e28acb02242f197db0051153646b9503010114de0ef87c9232113463e091908997127438c8f41204112ee5918ea7164911e60af8dcc847f2e745748fdd1c9d083e3cc820f10ba5a84492420f9c36083c54590c6841f1e6411f8c8b029a26044dd885d2636243c5668acf14f634545508df311d622640cf820f03e908fe385885d1f9233ec152823f2e4d0dde42e8abd154233ec44c42458e361c7413741e7907a1d72093c1d1188d043657586131709034e57486131705022e7068b3680d3249c59c8b3b2f3631d2028c5a90066042c337810d06ee00341228051060e36f41fd816102ba59e4a6c866d267219e433b83d708f23f348a288dd0baa0a14024942f0bfa0d0c5a08127167d014633c824506ee0034086810b006601a4028869b02c236f446c804916765e047ff8925115e08043d98cbc80a300cc085824500d2079c024808b0cde04341bb800d006a16a433693390cf614cc23c8ee501a60144320819302c60fec49395d910aa46d43d98fe880a3296402497811ffe) (q (ReplayFast.packedGroup 6 0x252c0c8864109c10d1e425868e80030ae45a0864106d62bdc1b48b2d06c62c441a38b3d068a2cdc28287bf00021a148fe450586d20ae41a380490c822ae215cc6790a0a0d8c5888369165a0dac57b80490c82240402f8b370f8e2cf448c82b910aa217459c871f0f0e0adc3fc42b98092190448089190092191c599836316220da4596836b15ee017c59b87c7167a2cd44b287d9031a020438f82b88f8f2cf459d91b52abd141632087c7093a14123e3c641068e0dac3dfc0ff1a8e127415e434780be2d0402e8b2f0f7e2bdc3208b3300924f9c8338901165a0d0c1b1893d162215f41008acd158e277c50287c7068e071c59b4347837a06ec02f8b41165a420c59d97810e2e314408b8e45124a21b41a347c7877e30f42a38329119a0bf43298651124a046c2a983468f7f1f3441e4191921a017459787bf165a012431e89f115ee2cdc764834306c62c4410083bf000e071c1a28acd165630f459e8a6f13be290453d82f90f96064419480611fda1f1c59c88770e3e2aec694932714ad1f1e59a93c505fe23340e380af1a6a1e5c4f58ce91dc611f486085d9234e11648cb85ed16611efe0248f5123625bd23b1cb3917c2022c7cd8b3c8e8b297c5668f0d0db2243c4898a1d0a56538a394cd1511da4724366901c8ddb1c7cbca468f8c7e281a343c84b0435193e4cf82248c871654554462d8e8a5e5a304ca53159a3f122f4c1df1b22530a2dac2452add16b63e0849d0c6e16344ca84f103ba0062282ca51010a17a226dd19d069e2adc55f8fb11c22337c9bc8a61078a21bc436885922d627e2269c083048a3142262d0491ed112ae27c865088cf0d947df4431957e29847f1441d889622cc227440f8f2a4e0c94884d886c35df458343479bb62b1c5028929080243541df8be31302267c7338653044a08f417f80f48457042402e80490456235c46d8b2f1dca465c8008b2b30425e02115c05d165e0424596822b14b2376c5688a61166a2b6c7668b308457243408480490fa224044a5831308ce0d1c48680490fa224044a58467119e308c11583fb11e6103c1b08cc122650e460ee919086c300e436585ff294241bc2ec92b524110d1e4678c2300921f44480894b086232a411597ff11e6103c01c94eb05c6099c1a387d1009253348d782471182133c26d8dd90bb10d1eb6392090ec65c7c2ff422b8b4e1ca42ec884d0a7e1a540968c2e82b743544fb4109965a08ac0ad8109072108ae084822b0c722434b7a832780924b42084c22b064e0d1c0848b38868f1f1c64487191735042611585b5167a0efc11585b5064e012420e8b3b0e160c4c08488052ec22b345678ad315b6277c54589672996059c3378ffb1ffe402c59984fd09f6193c5f9943705fa254a193c22b0cde08ac2da8215165618e40248b330d021a144ca96a90d361aac5988e9b29022cf4a478856861746646f1897c845701745974205964601c457641b38d561c0c62f8d6d140a4654b1d8a2f25ca1944252915a83630b444ac4193801644e206bc6ab140a32045f1865301a3267c07a406986c228c202ec90d0b76064c024864301a22a8c3df80ff01fa01740348b3301e21a1c0d88717009221548da956701ae08ac6104069921a064c32180d101fa01243df85bb00ba03fc59e91770f8a19340d988cf00d25d0c4878e8b100237042628d7280d3064c024864301a21efc2dd80ff22ee243407e805d0366233c59e87c516222b344ef8205181e308c5678a8b146a16545968adb00e20d1c2e581bb08fa1d64827875d0e3220048da8bf900d1081649489270d36217492e8b3883672c4456d8b2d1bb62b3497a8b3081a3064c024921d121a16ec0c9864300ba2c4448685bb0326190c02e80d103665d0459580492cae27c456d8b3d05f601c483c8b61102a042456541b3921a16ec0c9864300ba03444a0898f2cae12aa068c1930b760dd40d980d1040a0c2c20a832689574b5c984432796662cf459b86f3102a243c563859506c10c2e48685bb0326190c068820500ba01241858b3d1df62b3451a8b1113e22cc48ef8ada8617064c2dd80d1040a06cc5998b3d16622cdc355830b15ed01760248cc900b90816024921c81a3064ca5c890d0b76064c06896f50fa2263c26986430092450425b80a1241a49742d88be920de1bb435f86c1184623747d9803926e23dcc90442038406081428282bf204d034648685bb0326134c2d696f50c8601243dc84b707360c9c64a85b121ba0db4a0f80d1095516b648685bb0326134c02483910f7212dc1cd871f192a34cc3c5836d1102411c9af44d38c86012466494b900b91316aa785b2885728142914393894652c21b0ca0512520d8449243678d3e281449490d519d2194c0a389f686c343543288653028e154c4fb433188fa501a112c03f023603d20c9c1930b7603c4486868e844301c40014201962206be6ed8b2c8327243411081932a3a22ea0c9c7b9032624342dd804914b206bc7ff805d0e3e596c0d98225096a12c4492982110aa1e1ca0882670401089638f8dfc835f089411087b903262cd42dd80490b5a609c82095a1165606cc5d881af213e0e3c5668a352e7106be25184b509620cc4400901b259e2aec43b82010e3e06bca084331a89618b2112c2210f72064c48685bb009203fc38b80fd0b5a547452c892510aa1e143c384c5216d) (ReplayFast.packedGroup 6 0x1574276836d0b4e12bc8d4957480ab014c000806d0032243424a805f07d631da029c06d165e01745a0805f01fe2cbc02e8b4100be2cf402880f116662ce40298f151661014e59b863100a22cbc02e8b4100be125459a80f11666014c20a819100da00047f0805116721c0c57b8b2f00ba2d0402f8b3d0f362b6c24a8b350c2e03c4599859516225ce40e38a8080a72cbc02e8b4100a203c424a8b351666165459c806d00020124596807b2e7228c4820836680a3014c028806d00021ee464a836d00aa017c27a8b4080ab0004029806d0f72014464a836d028a292a029c05100021ee4a8e912080a3014424a805d165e445c1cd814480a301440298b41014a223c52c8b3100da51dc02a8415011e2ccc0be806d00024104034973880ab2cbc59a800115b62cb4801805524222c42052c0531682296405280552a1e400a052cb4100da000468b86672149014e028888f14b201b4024805d02122cbc3dc8d17214a0d7421e84332cb622bc7ff405194b2014c0368b3d00be2d0427a805d165e4104595805116660fbc6a58b3d00be2d0427a805d165e014c09d875f04621f544709443158e0802029c05302ce2cbc02e8b41126a45040b38b2f00ba2d0402980a52a1e2c42052cb3102ce2cbc02e849514b2000456d8b350c2e014c5a0808f1666029459e806d15ee0d2c8ef8a371476325c6158caf14ba50ec2b8822b02b22cda115c0710f42071c9b28c2708fa0e4a0b3c053014a2cf4000806d00920e6c3dc91211a2e429459a8b3106ba10f42198b112cae22bc67a4053814a014c0a2c49500ba2cbc59e800100da006402486e91a2e2cc41b6888b0169014e052806d165a000400c8b3502122d040298b2f0dd2345c598822b06d9014e02980a502122d0459680a500921ee40a2871f1cd2220c37194af0ffe1fe40118c252771051659e806d15ee2cdc3d08b3500022b6c8da87c71bbe38c45888aa508de298452c8e5080a70294036805300da04245a0800100321eb431e90172ac1042602e8b2f121a237a052c06d0002017c5a0805d165e13d4470913080db000456d8049014a01b459a810914b22cc43088145167a017c1ca8a9b16822c4459683bf02e639c20a2c06d166a04245988a59014a1eec024888f028a2d045268167151a18f48ff823b0e3e063c01a82330962308c5a44233a12a08cc3c5423b80da04246c6416780da2cd405281451682293459681091662059c588822b80aa3fe20b3cb2f014a05145a08a4d165a0424598806d14b22cd4000921115b50516447805d165e24340368049151a1dfc47c4109814a042459e805f1682017459786271d5a017c5a0805d165e02946628230821301b405287bb111e1e04597805d168204245268b2c821301b405287bb111e1e04597805d168208ec000810908de2c42084c06d014a1eec4478781165e01745a0823b166e01b459a80a50f7608240008adb0c6212dc4cb8be92cca297c34d8e5080db02943dd8049092a01745978639120201b43738eb480db02943dd8049092a01745978cd90c7231cc588800115b62cb49428343222e2cf40848b3717fe2b4c4b381671662402c3598bf3092a029402e8b2f222e2cf431c8c7316221eec0248cd9165a042459b8bff028a46d499b800115b621543c284b128fa07ec04096cd20065b6c59886b3077e2b344ef94cb22aa01b42ee89b2828b19bc4b2406d892a02943dd804900ba2cbc66c8b2d0c7231cc58883bf00022b6c88b8b3d02122cdc5ff8acd13be532c8aa8a1b14162b1c5989285068628145678a8b148229bc40a8145083201b43a082fd09024434337801f1f9e3f045994145892a02943dd804900ba2cbc66c8b2d0c7231cc58883bf00022b6c88b8b3d02122cdc5ff8acd13be532c8aa89c920162cc45678a8b039207044a9859d13660be417d825524da2cec99b866f1666332c7724109814a125402e8b2f0c723ab2052c049028a029459a84950c720c9c48696f5171e4dd40848b10814b029415c830f028a189c5a08001009208aa187c00115b60ae45968173014a2d0436881450092296459886110db6297466f8eb9040108ae75c822b16210296368814500be029417aca592d510ae654e814580022b6c59780f100ba2ccc24a8595166a051459682b91c762c4215ccb2f01e22ccc02e8495028a2cd45a0805f032301548304145965e01744248b4080030bd458882b9165a46c4024819105ea2c4415c8b2d028a24fc00088fd0c82327c55396f485eb00040c88777061e1f2c17a96f48573051400088fd03222a340a2800111fa06440248aa715ee000459b82b916820d148c74001832219040248001120d0ae60a288fd00be2cf44998b3503223adc3ec8e48828b06443208049028a3a1c6bb8901165a2bdc58887cb21162cf459b87c7068a2d041ee81910c8201248458b371aee2c447438af7038e051459689010f962cf4169890506860ae20c8cb2f00ba2d0402f8b3d092a2cd40c880f1045f1f6459941919d6e0d0c1b18b1106d62bdc597805d1682017c24a8369032215f40ac8b37038e2ccc59e80af165a0b4c15c8b1115ee2cbc02e8b4100be056459b87c70b2a2cf424a8b3500921f64c10875f0e3e1ee46db822f096e2cc215ccb2d16222cac60796db1a4d0646597805d06d612541b189da80030da4024864112020ae45a080010cde))))) (q (q (q (ReplayFast.packedGroup 6 0x22260008cec813b000404e4857800256da426c0012c6921260009708907b0004ba7436f80020dba0cec001033920e60008d3c86e700041b9482580022c323ffc00117491fae0008b688fb700044a6464b8002192a3e8c00117790dc600083708f9b00045e047cb800225123e3c00112911f160008bc48f7f00045c547bb80022f223dcc00116f51eb60008b268f4300045784787800223923c2c001176d1e060008bae8eff00045e6465780022cfa0a4c6510cae0524a2a4777878605c4738476d966e1d2e7068b388e731f3caac47298f9e005c32293628dd30004a8b8b3e8dab3bacaf58ab7150e1f945848bab244e2c8a363c58709d50c3e3fc830f0fed19e603c96868ce718642e285c700de481212dc3d704b64512337c63f0ab9199e515845288f355cc79b84af08f231a2197c32f1071191eb3284792b3110ee5009245084e343c8cc89ca835306a4b5d4239847210ea12ad0fb04a91906bd4876e8c7b27348de463b96e23964754447395f6580c5b2415784c60e741d088d9184656ec608847302ad0fe609c83f8828b1c9c0a24639a69e520a0dec1bd12a518c67c580288c4f378c5f146219ec654922f2c2e9052d152636c85e50a9247a230ec72727c50d2e8f882ff069511663ca87030692538420781c905fe248c9c0895308b234ea30bc8e708431b6cb9793c7121d0e261fe93130842267c60c8275071118461d786d5125118162f1874b2ebd17a631285728bbb4cf45f9459f91921ccc96a459d896600e22bec0872c6514be1ee89190a1335541318f088a0b0bfc4ab44f58d5200ac49244e191c61e1226dcab719be25cc49244958ed21db438684a8890325c4403911a88df0aa44fb444da1aa01a21e4c5770c41048614089ef144a0f2400e8121197110661e78307067e0cec1ac81e487df2044739439b90260edc7d8439587ca3b4a1c9c5b304d2447208ac68d02290e467679018870b098c783436d88fa4b52079c14b029a03ca1b5cea500e61ce49634369a0460f048754363a5ee43da1aec7c907210d2e2cf8a2c860b2f9c55b8a6d0f262af453e8aa1150e1e648ec880326161f8c44c885f053a0c14901434585da36ea199c58d0f8222f2193ca7d06471e74435870b1a4242149528f46861f099c131900d007214249288dd6859324ec651932f089a062460a42b986b214ba158c087132a0f8433942a799e245c211dc7031a42406211ac077046718fc4d242318c76005c3de8a270d02242c014422f83be16d493d422b86be1f24b1e42018246493a0c8c7c92fd9046e1d482fb140227fc4ef89e906460e14b2182a7029200fc08d8d0c82cf2ad46b68abd154245f49c78f032385054e4768ab5190240fc60d40e186ca01e40704145861a5f5a095c8fb021312dc2d9860481ff2df45bd8de916b103ee3d787171a8e03fc77b957901f647f40a981450f5e1c5c6a3812b01f647f48d78829106620c424e80ff290e18f4abc8ef71b5a251408441458f5e1c5c6a380fb105203fc24e94270fd6059a084c12d026605140848c0f241635ca07dc49d0f5e1c5ca4f8d4701f651ea0b3c12b0f5e12746d684b102ce08b43c44109889e08d422840fb8256127464c87af0e2e03fca43863f0c7a55e477b8dad0376351c400883b109646bc07d88d5032204b41cf8b41167e54ec08441918f5e1c5c6a3884b01fe55e477b815387f6051633d905a81f71ebc38b8d470256212c07f94870c7a127464c883b014a18fc30395791dee527c400931f02a60514258805901f65364099819107f62cfc9e8953b11d90646363816282a704ac3d7849d1b5a1c5c6a397511fd6228c7d74145989253e2095c7af0e2e03fca43863f0c7a181cabc8ef7093a36b46a38801028a20ec425882902a607640d481ab025646bc8f2417da1ca06541d14159a9b240c2095d0412e1e04aa0a9c7af0e2e351c0a2861d107603fca43863f0c7a181c400849d21721f7459f8729159a2aca0a2c145093a527c78441458f5e1c5c07f94870c7e00640b3863d2af23bdc24e949f1b5a351c0a987dd03b2056478f8833128a02248d78133025a0cecb43817d028a0ac41b99373015505f6ab2952708a20dca0b3c0ff2af212743d787171a8e06dca13855b2f5d05663d7849d293e1c5ca3d8d4682a71ebc38b80ff290e18fc00c849d293e36b46a39093217229a400681ab28f605163d7871701fe521c31e9579093a351c60f81450f1212d4a08414591022374bd7877d09d503fe24e949f0f5e36b4469950d1112424ca3c885501fd04ae5aa8b1316ae2d445a38add09b62d2a084c0fd164e151c5aa40ff932a465c49240fdadba48da078c3590bd1029638e949c811f074c3d8944e80f721dc460406d802e091cade81fb007201f43c74069957e2984218912313ed017e68a84310255015638b8ef50886545a029c2ed10ee14c4366815519a50146176844d197e4d6c0a98c4880932adc5118cdf121e1f6c09f400180a200045a0805f167a125459a822f00022d0433c8052800301540288b3900922434b79921d00aa014c0288b39121a5bcc1188b3700da2bdc3cb800115b6012459a863d0f963d444838b2d05920db413e8d3502e62b9459583331662296430887030db639c452f8a5d078629ec66f8a2f24c601767858c1a80ab014c028806d0002015400c80490f8a2a9c31e849d01fa) (ReplayFast.packedGroup 6 0x200473987991879084e3e887cd0f7e228c1098e1a989f03ec61785370cde54ea620c53701f630bc33786070c6e2f7e5ef835d02b257225efc8a30f962004af491af051e2f7c47688b3068635ba451c7d111461f325efcab719be243cb3145378f92127429b8bdf11b2178ca6395e8987b03ec617866f176604345da936d11d919be3e480fb002e19ba61dd5e1073d30bea8686251c46029418687c9143a1c6cae196d50bfd28a6252894e8857255c51440ef81de10ac2e24c2b804e008c34b4c25801a1c8425e85b308f5308633a8028983f060c624434592860d1216fc6710cea47b44a18fbb118e5784a2d428385060b7ca924c1d8b1a3a5260ac7c312860bb40c18d4326b9304e32891a50db5304619d833f03be0dca5cac7170f562e543aa4c0d88fa3a825cccfa518461ebc35046e3984600e466786e317311f5e4d887d712492ffe70b8b2a97f3124406e80e1830a0382261c7b10e2e21fc0fe82e30f122304261875497bb16bc5ea87db2eba1f0c5e48bdd020a2a8c38d87550a7e295a5eec7c30cda19fc33e846d0a365f2c014855b17b70ba4bb846638cc6234467c466399f22364331839e97ab248433e94f697a75b5c3df4bcdabc21fc25e4c71d1de52f1612787b284ab0a9412a4bc18d3e03ecae44b8b8e2e1ec47d045218a422e2c87f46058f8618125dec3ff160118160ef8d690c0a1d725aac67f16a92ede19d83391763043c0d44baf8b4e189424e8fdf1fa20fac31180270d292e9638b87af11c63d142e084b725192e6e459822b15492e6655183a4971f16bc7d24b8b849e53dc1ce48a39146386a5bdc57b0db12dbe34f87448cc72a8c331871b11b910ae2158a3096d304b400481d516ab19f401441a9a28a48240d44b49a78a343c5f94b3f806606a45254b3390da339a593c9391ec11e5e5f98a1b0e0a30ec6fb800508c2323c3b7879726c1096e2d788e3060e1a4c46e867f0cfa1c840148aa3146e096c797877322b12c363da832a95e3238c2d788dd0e421a4c89c8f2f114219fc33e91ef2cfa00a23b9c6c50d8600e236bc9210cfa328a2dccb670ee62d922d6cb8710062e0a294cf5f16f10e0e5c687c50e9e2df20b5c52902d61b5c5f98651143616e20f9c4a91426285c4a981f312b909c615d8270868f0e0c3428346870716b41c148698c16257a3f1c7550eb61f2453442759cd635ac53c8a7b14da288c5438a9f0e7a1f8c626886921e6226427e910d033209d2565d83700712ae6a9d916702e92046a2f80388093166c55b804910223aaa553c595273d2a965ea8656839f0bec630407d913214ac44e406d96b61fac303891f2dba184c56f89951f6e12d400b858d29360ba40368293039e230403e878f18910e5e30387eb014212dc56f8be9241a186cb32815f16be434c14dc1fd072d09d614d827494871a8c52141cb8036072a54dc79715350526466814880a31edc02840b18d4602c2411c839104511e6312847880ab1ec402a41b5804606d2187c61d061d083e402820e949b293411a42f391aa0bca4b9c8e312e51b3e011948e8c9b193436746958c9a1a52365c64d0d951a5e32686968d23193434840098c9a0022088c64d02211476326851c8a33193428c41138c9a044a551d62f1665040e0818b328cbb197459946778cee2cca33dc67b166519fe33f8b328ccb1994599465f8cbe2cca082c1051665042e0858b328cc7198c599450b8a162cca33ec67d16651b163628b328d7b1af459946bb8d762cca35cc6b9166519d633a8b328ce319c459945158a2a2cca361c6c31665145e28b8b328a1f143c5994a9da66a2cca2d7c5af16651a8639088e3001a12f46db427584ea1a82521c85d14852a6e0028cd081d30d7c0744a8d8c664582028c35900a108fe11f8780888318fc707443d887a110241fc48b107d287e42c8a1e81b31ef406c4a118dd24f3245dd573117511e62db847880a71f3c02943b7876e5dd2423ca1121650cae050832a8b5716ac423434986924052541c619208906d609c81b495035dbc3dc4a73a42e1f12531d0b10cad19e62d9867894af1f0c7d544ab8b2a12aa26cc79509b1157607d855c949b19148464a4ba84633ba523c53b16dd1c8e391954a87cf24ec1f3491b86be246a065c7b5019507a63e481e8813f1ef404f40cf86b2033a51bc0271f9928aeb0a87be944f18fc51349318f6a24c2271c30709c528762d38ef6941700cc8a94a078c4a4bc24f8c8d3256527be38b930e93b746bc6d849cb8f5e39da4d2c93b1b7d265e46c9586931f21f499349738e3e31b24b2c7c92f1125661ac92fc836f1ebc0db494d8e3a542a2f4c3ff189d0b7601382dc861b169c2f4422f86be08ba069c0d30f0104561868114821b04343c2411d823a1efa4a5d0390cad20d641a8cea91f71c8c47d494991c6291a4a2cf3b0cad25069c387cc927f4bcc3dc493d8e2e5eaa49ad4050f5924ceb1887fe923f5f0c3f549079d961f12482d55d0ffd240ea7287c492033f743c048fd97a61ee247ccbdd0f592396819882491c312444f2466d8cda2cca46fc68f093a18fca868fd11095235e3cc8768919f44e460e4679a27219e2270c71f09c11d8e3b191c8917700a4ae6964f2b2a0792000c001150503fe00080fe916700045ed4175800205d2457c0011fcd228e00095b891430004b6c404d80020132445c00119ed)) (q (ReplayFast.packedGroup 6 0x2cbc30a80e7167a005c1a187c928d6057c03c8b3905ee1e6442e8be1058a2af4550889d0ae2021459886331afe13bc051859c810b195ca9d800b166a22cc0ba8a27165e039c59e8b1110ba1e6475494b30cfe2d0203cc6572a7622cc0ba8a2701ce2cf40058b35002e0d0c0508717011e2cc42b081b700f20384042945f1c2a00e459d9549034f14543fb415f8cae54ec0058b35116605d45138b2f0c2a039c59e8017068620040af82c50fda2ce404786572a76002c59a88b302ea289c597861501ce005c0508b3114b251dc2b081b700f2038404280930bce28fc33f95e282bf0d0c0ba88b32a76005c3e4946b167a115417b87cb014220c468540e78cae54ec0058175002e2c44459834305da1f3c72d824d034e057c11c884b0ea60614073841d08ce5ffc4589255013d039e32b953b001605d40af88df16220d0c4598239107620045598acd1482212c0c28b2f0f9e396c00b82ed049a069c07381351f5a3d6431980932bf22cc452c85e68473259411887cf1cb6005c176824d034e039c59a8b91118224e42b885830b122d0404f80292ffe0614225813507a63eb4595863314b246ea0afc8b302ea195ca9d82310686002c3e78e5b002e0bb412681a701ce2c4459b93b7299a3d6cac8815e8463396c3e782ed057e0bdc43e809e82bf057c72d801705da1f3c12681a7037649a42c1809f16725ffc11840e7966a005c32b86072dba18545978d4f01cd08c632b879516821364474901b156e35540cad175165505863e782ed006e160c90382f682bf396c00b82ed0f9e09340d3888f082a436c6c984551fae5ffc0bf8c48829f60ec565408580162cd432b8b1102ea0d0c7d68f590c0e18fc3198093165e2cc452c93e5096a28fc5a08c9719be0c6c712400b8cae002c2c0814f02c205d400b88b30c8a368c0c5834302be021405080a3167200e41708194810b057c32b814f02ea22cc1a181610016161c1648645002e062c0758da3010a08c4b7a87c911c209240e995c28463005c322818b01d61ef44859462810b05d400b8645068622cc0c593671662195c0a78b3d0016161c6d1809301d6128c266890b049200a40428b2f0c0625143cc81d3167212c47e9415f82ea22cc1a18657029e058400585870592160400b86451b46062c0af8039014608c411c8887040d08c60ba8017116619146d18657001616041a1818b029e05842c382c902be00e405180eb00c208c43de81fb09da3f4c23e848f09222cbc4a59477128a4b52118c175002e22cc3228da30cae002c2c083430316053c0b085870592057c01c80a3167a03ac0308b39040e5bd43cc80a513ca2cbc4a5947706d9057e00b803303fa07e49b396f502be44e2005d53b029e05840ba8017116619146d1818b068608c4005803305c207f40fc936708a62ce489c893b2de6057e25788e08017005c3228da30316002c0af90d326cd002e3228017031603ac00586ff026e24ec11c82072dea02949f042398c8a062c00b80a103f612c47e993668463191400b818b01d608e459c87bd121613c47838231026e14fc34b88528473191400b818b01d606541738f072de61f242b784ef049213c401481d308d601e20cac24b08a61f2449d96f282c319141a18175002e22cc0c580eb1b4605749b380a116720584005817511660d0c2c3858100720b84696824b04861f240ca96f3127608e2005c645002e13bc27481370bae1f240058db482c305d400b8645068622cc0c58da302ba4d9c0508b39095e12cc2fb9139007234b417095570496074c26696f312761bfa0a7d53b02ea22cc55c90751f6e058472d41438e0654ec598863302ea005c5888e630c2a2adc55e8abf14da325c53e8a610f2645cc69781430dc215c42a585770a3e01cc18e814f00424e044498a17090612a469d451f8b9a11f479441439cc62afc5308abd14fa2adc64b86152a760d0c0b2814301d601842e38597224607cc52744b58cae54ec59781750686164c25a879111d22adc55a8abf192e35b453085c7221e3f2c0308093257112d632b953b02ea22cc1a184b50ac20bb472d85830b121a9404f8ca3034e5ffc6c944b58a3e11f432b953b165e05d445983430c1e2cf400b84eb0946461c6138a4113b2018452f8abf1f9623a47298165128a2ce47ac84b53076023c0db88108c1f24e417693151082347465184668a3f195ca9d8b2f02ea22cc1a1966b1c5a4c843c88a31192e128c6b68a5d221e3f2c36c809302ca15c400b8f5909d6183c49c82ed0a3e4c52307c6572a7605d400b88b306862cf44a2879911a6023c59c4561965e15c459e860f1c4e297c68a8e5311d21e7c59b8b390ae205d4a9d801711660d0c0478bdf11a615825efc60f0bb61b440498a59221e290452f86d891a7005c24880e103d115863e4801730761c5c3688bdf11a63a84bd780350ac236725efc017011e1f2438b86d1285225942e980e11b9600a2451c59b0c1e3ea486a91fb268a45f4637453b8c4a55a425b8eb5003213a429d855f0b1d1e6e3cd879910490d36189834d11c914de7548b3484271bdc3e4950d1882521c07d8c2f04265434620857300c2029446c871b009e313c5ef899506ba0a2414a88010746228c29b8bc3164a3bbcb1c48a397be02d407d8c2f114631ec5c64bdf81f630bc29b82130cde5b745ef48a381f630bc109899506ba) (ReplayFast.packedGroup 6 0x1a4a046c51d011a104c1f58e490d061f6c0c685b7981e183a2becd970e85158646d856101010236046851d8b6e1a0c2be91eb07d65e34724860f022b0fec9ac8c0e811b04541f58f09011a147431285d9091e55cc2fb451d822a1a0c72486030bcd11067d489250d3e2e0208ac6830d4a39242eb8441022a160423dd27f0ef504566e785d71c92022434580290c4a169c18381151c8218041b7800f0f9e12bc50385830a3a00e423d8f9711a23a6a220c4410a774f0429b44418c4a169c25b853b24fe1ef4220475384be1de4525800881db166c2c786ab07f6194c0768e748d7f2e0434f88228d4b1a0c41c865723921a0c72485e70d06392436e8dcf0baa02343458f0900c20c1c08a8e4105061804007836f0f9e1a94103824700221afa36ec59916611afe41c8abf13322842352d49b08aa160c28e460f998e2cd22fbc33f03aa17da301c3eb0d163c2408a86028bef17dc19f4603860e30e42fbc1db1141179e607858e8b3b00348dc811100663e2452545998d563ffa2c7ccc719fa2e022c0cc0f198e5b222b4ca871e624d622b0c33f067607441b9455f9fda3fc419f418d90560634209891d1e120c1c8cd836f1c8222822a5ccc716bd147e56e92cd15c513b65b3938916c1044e089968689b32a945eb87ea862b29bc68a89b30e7a0c5447544cd829a4eba25fcb610b721cea25ac0350ad10e0646683810ca5119e25b862b11c621fc3da858d1292410c80989f109de233c00c4455891e174a229c00d1846404413483d323c9113e3e196ce88971c5c3d784b71b6d11064718e470bf510fe338885318b20bac41786f908a910f6ab99507001d107646c87270e4a4c5a1f4c50f0ff90db61878c00869f0f3c0d392cf2bc200e40858e74863b04140bf9011154505fe28b87250fed03ae0bf80ea8323064410941e98c7e289c05087bd002e062c0f493468637143cb4242f785c240b413a42e191b21c9455183a28593476c118427584c656ecaf08665257d093638b8e908497399c8d68956828b074c0fd814484931454367885284874b3c38f861d0fee145428b850f2bc200e4a7d8f808473219442d41a78e3e22040d3416183d61fda047c18b0c8a023a04fc09f006a0582118c93b2b360b9c78341f38fee19840f5c50f005107a69b3815d0d0200a4220843d24dd064e1188fd682bf249471786d881b30bb468e893901b1053e00b87cf276e0a4c12641438d7e12fc4b9966503f616ca09ac5951cc618546ee408f802e3eb46bf808f2b8612c447040eb814618cc6bf40e7802e1f249fe40d987d2119a042c7171b0501e635486a712462274b858cfb1e35017e34f805e8017195ca9d817511660d0c00b807901b22ce43de800b010a10fc7de400b8cae54ec005817501b22ce40508a5916625b743de8079074e039c59e8b3516220d3c459841512ca1c5c07d8b2f01c22d0444889251ce244544328863196903861f480dc81b301e432b80e7167a54ec00588b310ba036459b8fdb2a7605d4459863301c204d436e40d98ebe2cd432b872b0e065bd465183d52db603143458b2e818b21743cc86151ca6321c97f8d2f157a165c2c985990aaa1aa453e81f280f3195c0738b3d2a76002c59a8175002e22cc03c818501b202843198b390f3221740708b370e060314075847d02862cbc30a8c87094607ac274414381d611f406286572a7605d406c80a11672002c59a80e7167a22cc03c818510ba038459b87032dea1e6431980170b7603943458b3b1bbe39242c78e3504e903ae07386572a7605d406c80a100162cd459e88b300f2061459c885d01c25bd459b87990285031607386572a7605d406c80a100162cd459e88b300f2061459c80e1166e1e6431985db002e12cc0a784e90abe17f406291a701d5053e07386572a7605d406c80a100162cd459e88b300f2061459c885d01c25bd459b879908fa050e0a180e51676377c7ff8dfb186a1b4c70c41439166195ca9d8079030a002c59a80d902ea028459c80e7167a038459b87990bb603ae0a18b2e81c354ec3198175002e22cc4b287c903d22d7401440d99166195ca9d8079030a05fc0ba8017068603644b287c903d200a40a780e081b3195ca9d800b14b25b7403c816501ce2cf459a8b371a564d0a03cc65701ce2cf4a9d800b01b22ce442e8fdb01ce03640af96f500f2195ca9d8175002e22cc1a186331afe03ac0c98f0924de0fec11c4193a7c2064a11cc65701ce2cf4a9d88b301ca2fda0afc0d900f2195ca9d8175002e22cc1a187c903d251ac07086331afe504cab540e18cae039c59e8b392a76002c52c8d2e81b301e407386572a76002c59a8175002e22cc1a187bd01422cc4042896503d21c5c04780fb005260dc06e85610f96036422740858cae54ec00581750142296459896dd01ce2cf44598b3726862ad46b68085094632ec2f5863f1135021632b953b02ea02843de80e70016005c1a180850c7e4d9c01a9094810b195ca9d800b02ea0284b6e80e7167a2cd459b9343156a35b44a28b310f7a005c1a18b2f28ee1584070915080f3195c0738b3d2a76002c59a8175002e22cc1a18a27165e185403c8b37128a4d0c55a8d6d010a1ef40508b3128ee32ec2b0915109460386275809308fa2dfc7ac40858cae54ec0058b3501ce2cf4b7a87d90cfd01e632b953b00162cd44598175144e))) (q (q (ReplayFast.packedGroup 6 0x3bac5d68bb508e636bc4938f571a6a0824690840126c10a76000804f00ba07b41ba8b3d0cae0b4410493c10efe3bac2ed84d109d22d945d58bb3164622cca698e212b1a2adc55e81c114da2a8453e829d0e76293c42f8483095207d44df8a1689d34f043bf8eeb09d22d845d48b1f1166534c8e1892519162adc55e83771abe2a1c5508a7d13921f94b4e91bd0ed113a69e084e916c622cc58a830517ce165418a44e98da24f04493900b080222cc113d1c32616348c2428c0483db18ac1ba86d1096e0aec45782d10cae16e42948e372c9a40d455b8abd14da2774550896308e611d45d58b091032205c16981c724ce089c0f680110a3a21548bf857109d211f439f93650e121c1c25c451d9756238c3c4967b25c61cfc3b88205258d11d642c8803100e3f24805961f080222746918c0488e7277453688af17762eb4585880f0e0a071c7ab8fd50e7e481403992c685a322bc42b82d10fd61f443c08a1f10490b46b26903509a22adc55e8a6d13ba2a841688b6517562c8c58490ed0692489c0e391d10906232c38484b906490b465438a6d10b23c5c44c847305a2587c1eecf5702f90aee25b862b24ba23ec3de86c121a616c4906904318465c7c15d928b074901766ef8001009e01749e0877f167a195c59d8b371f920dae1ed830707f64d641278b3926362a245378d1518b62f9c0dd8bd080bb0f6c183805d1e220dac94d8339000e03248238e6113c65db42d9436b80ba3c441ed830703520a4c59f80290b0e15048e68fb300121ef40f243298e0a301a02ec3db060e473423a86e70a3a16cc5fd404f8da2000402780db00ba07362d68b8880bb013c00086d101b638dc45985290b720f7402e865724a62ad455e8aa1156e277464b860b175644ac404880725ba3b148058c1b17e625f491f910500e626d4512832905fa15e48bf81cc80bb195c9298ab713ba2ad42c9860b0f3e206440b836b1d8a402c02e43dd8cae494c55b8c970b26182c5dd8bad101e39ec89b40db86ea036c32b4315956e2af45368a871cf62a84442817c81b7036c5c38b89170644b458c879f07b9036e59e80db16b22d945b0891f162a164cb8384ed0e0a1e7c17e81c9062a2a2454f817c81b72cf459b879f0d1e1344305859329a22adc55e8c971542226444b92dd0596490c45980da83371e7c9c49707033605f2268c4d116ed1a3e7b891630be31e7ca688ab714da27741a48c971e1608e4923807300d63d3a0b3c3db060e059a027c04f239a4f046e2459996b63c545b145699f522e220b3d29b06720d7c00340db82ce3012027c3db060e15a48e68475290a3c1c37a851d009e1f443e68ea70f7d013e1ed83070002166445785f107f64d6467f8c372f1a043c02783390962036c2748b2f1aae2cc22f8d53519fa29922ccc3db060e00040ed929b06722cbc5e8806106be16544248ca68ad3195c000859922522d945b38b61123e17c43cf88e907f615a455b45999002166459e8b3b166e2bdc42c8c828b3b0f6c1838f07239a531c3a9859d04de001a2fbca250d1d166678883db060e00043638007253617dc0d481d1005249f459885991546150454e85d28d8f1ef4183835f2c66005c19c958103520a4c1378bc7096212343634385860e0f6c1c286208def238c38f830707b65e541d585b304d2321235fc5052499115e35e8038875b475444e43abaf2a115c2d988f304d254c208fc59517ca2b044b38ab7192e1afc1d683ab084a047c653468f8a721a3a35fc59520991a3e2bc9303113d058641b81608bbf09a47c0451d9e0e1a243a945078af245fa268cf5f16e62c5c38283dd916623ac7108ab7157a07240e08a87154205f210ac1e12a8905f670d8fc910b24e3c0a6851c811b2ddc5bc8ea716d9001ebd8810f237100061ee8683000220c482c87191d3a1f6a000c00707ba03ec3f587d100022f3c00383dd01f61e1434187ff011a275c3ed883b0a0e1a3c26888d902fa2f4a003c08d0d060f7410a8b150bbe2d0c37b80068bbf1a0c10a8b5f011a0f744eb87db1076208c5b18e9d0d1e134446c871902fa2d94b6b8b5a842b0f74341808d042a20ec35f868f0dee4104bf085de8d7f0f7410a883b011a1a0c4598e491d3a1a3c26888d90e3a05f4b6e88ed157e298437b86bf1a0e1fc20bec30d0d161d34534817c8a0b0bf428242159046023434183dd0fb641644eb8213278220e410a97e1124920e65928b2123c62c4a411c0fb07b9158e2b18518842f2d3456e82170f2a2be40508b4e87bb1a0c1ee85b71c91204634f8b348f0733145904743942a1192284c51708a91336494892507f6215428443dd8cae39243a1869f07ba1a2ca7b8cc7124a0fec42a852f0d165e047ff877b18fe4cb4390906f0f050f76724868307ba2cd21a5c2ad124635b4511859b1efe13346408981142a1fb49a2875f0eca576c73d834a8fdb118432843dd8d06023445996dd11da2ad42c78441055a248c6b68ab714462c4459b8b310b363dfc2668e7b190200c454c87ed0faa0f743ed888f102221d23f6d09d1676166c3f688a290231c0c1a547ed89fa19423a1c68316691a96392850d0fed0c7618e810b29d5147e28f8ade8c1f183c5f280d311d9183e5928aef28fe3782301cc9d2a6912ee25d8b188bcf33f459845d7a05a146228ec25518990236a89808c88270ff45a9418d91c6) (ReplayFast.packedGroup 6 0x35e5bc893f09a103461ba80090fb65b741f884750b2a035c8d588b311da329c55b8abf1446298422084bb0b1e11848a58923227e01cc200912317c6034429140d787e211d42ca80092dba0dd43ed800102ce138445988ed089244fc6538ab50b1e1184039840101ae073406d44e187b624820b3cf110a86059a23ac0090fb611d4262cbd508ef19fc528447580121f6c33f867d29ee24840b3c3f100125b74000880101b600a4149828929ee0004183833f26b24d2c0b3806107f60d0c4578ca71afa2994afb4461a2525b9a224d1632056249206dcb31298a036a1f8c00900021b921efc2630c41068e17d83a9034637c21c2d71d169e2c84a78892705425dda1a8c07129965fa450142d3838e165438288ef17da2adc17e82ff14da325c442873f030e4812148c3530f4d01f6305807c842f22144b841878b2a5b7a0abc8011a3a1cf439d81171811013e72c96e28013195c004804f239a055ca77882b126e4c8c38c8c7905a63c040c38f0682af2cb400481570522473402794ef105624dc0009323181e5b6c10b8b37165e11dc59c4217801627f455a8b2f2bd623ac7218247042e5ddc162929885a724dc68d835085772154199404f8522013c60796b48523013c0ab80092d32400c42a869b24d5091ea398b1e830f0a4481687fd089214620abc04f181e179c8e641438686002ca6184d881bf28ac5c1407d91fe2ce2027d3230013002432b4037802e159a004c04f006e002403e97cf0e3220c431585c10f5e12dc471904f11023da42d8814309361464b68407d809e00dc03e80092d8101f631587af096e1c5c471878b250e38fc7924009806e013c03e88310e32141c1c2851d2df64a2c26291cd106218ac0048f431e0e1a242d9951911aa055a004c71929ee0f7c24d88450012577203ec0370c56013c06f807d0016061c26c407d848e037c3688b3d165a4f0459c8be70f322af45508a7d1ffe2cec57b91b310d63f248bf82d30aaa100403e8c04848f2cb459e80df0412091c01b85db0da200045978b3917ce1e6455e8a7d1ffe2cec8d983f11f9215548058401130e4d842ca800508e9037e01b862b009e1ebc82785b10936308ca7b80de848f00dc2ed804f07b6473418380df165a4f0459e8b3917ce1e646458ab7157a541459d8c7508020ffc5438a7d0e1639ac12789810fd211848784187860e0f6c00087c9045e077c608810f19fe451490488f31a2227ec7a58039048e05742fe84c9129a46e43ae40df8f5e12dc38b88e30576061c06f44c58f921312236d24323a910ee3cc858683db2adc0f68928806f013c01b800b0dd208bc26c40378cae1384607804f08761c64418969910aa1fdc3fc91cd0c061ebc7b48f9908da4bdc01b85188a3b1c6476d8f0689c310ec28391cd09c216645b344e1a39a00045978b3d09c22cc2283c04f0e3220c41c287af1d423da424d849129ee13146118a690c4113862ca92530d5634bc55b8ab50e9e288c7628f0b201615e223ad00b16762c444c08505299d10ee36e91cc8827597c7504339a332378c8059360809f195c209804f087622cc1a186e917ae028489e83388877013c2098343167a002c3748aa501422ce442e8339ad320c1c1ed84750671013e0278b2c828716bc35c85fa823f12dc974404f89c2013c2098001167a303c80196990d362cdc645814311d6345459c88551a1e402c368829d17f616bc8cc8239165e2cac57b811f05a6186421d44e1809e104c8e68143167a1b442708b37000223ac55b8a6d201654148cc897d144a26044dd8abd14fa2a84b338b39165e1c0c69b85950a3a141c51644e1966e013c20986f7167a050c00088eb239a402c8cc8ab7162215f459741438c561e443bf88af096e1c7c0a18be9239d109e25b84e084f7109c13d84248a3b25f41e6801f0bed11d60ed8f068827195c23a84132d31141e294801d0a0d104e59b8b2d08ea2cc479a8f0b009e1f5400091cd0d5633f47228413168a218c11c8a1b0a3913a68828c9b24810eb603e83ac879b2fcc4be8c190a72121476b42cb87fe0b2c66a924500fa0f3223ac657000213a45b08b5b123e16b423a446f8b26249c8fd846e8b5b00045ac8b670f3e534455a8d6d0b260dd44318865239a0b5467e45878c1623b455e8a7d14662ad496e8ab7192e164c762900b17e6260428292ff0e1e45cc4a9457d93ba325c3cf91cd0b2a54145f989810afa45547ea806b0e66172a2bec595192e29b451685050906218439f4529834207d2274c4e91b8a4732274cb3d009e2174431886509d212a42948b830c16164c45991cd11da1aac55b874f144646642bcc95d0fda41ea294c79f10c61f548e691990472286c598851d8c16534455b8ab5192e288c6b68c031f8113a659b8b3d10ba12a402791cd060e1b4427483851e0e1c7ca8c8d07170913a64008837022e0f6c183886510c646644be84e906860d5419d808315b513a63cf859517ca2adc55e8c97154217dc242857d2d12172a254c001165d11d67d491cc88e716bc5fd429d896e410c869925c83db27744f4821d1c3901762418bf4809f23dc02785db0da2000402e81ed1dd61dfc9e0829d0cae16e42948e37116611cc59d88eb156e2af453e8aa110062494493847520162ea420082090ed234844c3898126c2165455480050a0911ce32b877f11d62af453e8ab72782)) (q (ReplayFast.packedGroup 6 0xdd44758ab7157a249c5368a8714fa0ffc44280310c7a1e5a12dc0bd032e1aa43538001165e5acc30a892716760ffc59c8115166e38341278ab7157a2a1c53e8796827318543a540bd817a2cb2084cb0d239102f659b82770b5e065c34d80d10012042409c84a91166444c55f8999161a02f210bce03042d02f61d580bc8273096cb4c410984ee16bc0cb86a90d4e1a6c0688001124604244598b2f1676248c35486a710de497c4e7870522262b044b38abf14c22adc5368615111e04e43d1827b02e60a1e5868ada82132cec06885af0212136437487b706550426437925f00022cbc42a91131582259c55f8a61156e29b438286150b5e063447180d1111e04e43c889492ae62bc408442778012296209cca251c0604e42bd836a8273203c948873c81a3195c06880090fb609dc62e813910aa0a1c5af8b151d5213145a184c12d050a1e00487db01a209dc09c8855166a3aa470e84c5165504e64188c7902721c643fc87f7050e3c3a13bc2d101a200243ed80010efe09dc5ac8b5f16ce2d8489e8b63264a073458a82db924a0b2e7318abd14fa34dc38186a90d4e249c06282a905f627da13bc2d10efe0024000839911660ce41de83f1165e09dc5d48b1f124a23ac35486a7156e325c4ee861505462b044b38abd1542249c69a82db05950a8e15196de85b715dc91e42cb98364c0cb8583bb085109de486800100120b441cc88b306721dfc1de83f1165e18544758abf14c22af45508d1521e609dc2ed82db11d6185455b84610d521a9c4758abd1542185470e8ab714da2b044b38a7d16425c94ac68a4f03960b2c4ae8a1706910fc619c877f11d62adc5608967157a29f45bc8bad176a2c9449283cd8e06185464389dd192e29b47ab89271a6a3e0c8a384592dbe413485143bd80020024168839911660ce43bf88eb156e468c8b28615077a21742308ba8877b0e6400482d122ca00048d180d111660ce43bf88eb156e2b044b387db175a2ed499280972e6e2d4c33f867d29ee3e3a04bc87310e2185435489231eae025c207906a86731dfc4758ab714da2af453e8b7117462e7c58d8b9d163a402c7ab87032b1a322c690892508761e4c2008987079a0ce4039847087330b443bf80d100121f6c00081cd032e0e648d18ea8873318547318abf14c2448c1cc42d181a200243ed82d10f5e1e32168c2d116590eae049915885a32cdc168819709522cf406880090fb63aa40e683aa85b724b416d930708020ffc2ba90e087571e7c73188b3156e18541d542778c2a034400487db0f3e398c7548d15039a22cc1de879f1cc62af455090f3157e298430a8277125a4c1c20083ff21c109de3cf8e6304ee2ada1dec6a70aea0b6a1ccce63156e288c0e693c51c2e1a7c09a83778a46193c5f142d1967a065c2548377156e0b4459b88e310aa065c30a80d10e3e0e6445983ab88c22c421ccc0d100121f6c1d58bff03990dde4a28e6285a32cf42548b37157e29844328863032e18541688819102e224c1b5cdf90dc10b4655b8a230012065c06887db166235c459582d10be22c42168c1cd07b603b213bc61508c23cfa0e6c67f0cfa523206bc4651859034632b80d7001203449e087db032e35842629698832f002459a40d781a2002400080d7032d067e5ac861516bd065e3bf979e81af0344775877f00124f040008ab7157a29b45438a7d01ae2d645af8b6516ce2d842dc8b63097e0b4430a95c9189a4d5c276837711ae0dd40cf827712a1035e06893c11c3a2cf4857800901a24f043bf8b3d039a176c0cb8e1d01ae3aa459d8615157a29f455b8e1b278a402c91d8bf312ba286c50b80db175239ac1a4c5e104163a9206dca8714da036c6fd40d781a21dfc9e0800116ee2dcc7af968f06d6035a0cbd3c11c3a2af453e8aa1156e2a1c536877f17422e743ba97032d3a065a0e6c0010012034459e877f157e298468a93c12dba0fc41a481cd170e2eac5d986a3260e290a0e6d3c11c3a2af453e8aa1156e2a1c5368eeb0efe2494b4e8e152b5e573c0e688d7032f065c0be4349adba387455e8aa1156e2a1c5d08b9d1b661dd4b4e819a85a32d7c8948b6516ce2d845a18615098e1e7c4748ab7150e31347c28cf1124e0dfc1298bf3228e5c1a0b3c0a115d1034606888f681b7480c7e740d180121f6c06880db0826248206dc0090fb603448d5800114a219fc06d816702d7185459a416782ce2d7c8948ea882cf165445988ed156e325c2e28abf14c2288c59e900b166a1a7c8918e1b0db605ac36c40f996463dbc58e40db96e23dc475440d181a20dd400487db0002059c27088b301ae036c3ba85b91c6e444c30a8d15227e0b445d68bab1012386c403900b278a48ec34f89771bf2306c4d183bd00e603e44bd42d18c2a16e48898ab708c22cf20b3c0d111c6002400088011e22036c1ed83070a861a4401485af298e063446e80070e4209ba06dc37505a2035c06d80a11111036e459837511da2cdc55e8aa1156e2a1c45980db02ce2d945b384ed0f3e07241ee4167956e2774536816706921e7c1cc84618f3e29b44ee8349192e402c9e2923b1eae2fcc83591472dbd0f7655e8aa1156e2a1c1ee4399957a2a8455b8a8707ba2e820b3cabf13322adc4ee8c9704122e8c050905515dd036e49a8399164a2c8c58a8b1d22c6363c3f2923b1f924f14b4e819904a9) (q (ReplayFast.packedGroup 6 0x223c004800100b6002c4768ab5165e46642ca8b350d3e510c70b816a810b195c076808b0012000409781c316b22d7c5a1819f0b2a02141ed8307238e2ada097c0d1008e03b41ba812e8387011c076871901a220ac0048001038622243dd8b2b0f8252a40cb8621106a1d5406e8269092204b433c41c381a2011c0768d6709b2022c3ea888f001200044768ab5165e46642ca8b350d3e05aca2140ed8116034402380090002070c0768f130a96085670b8b348387195c00587d5111e204402d81ab91da2ad45978b37166a16549928431288503b632b808b001203b46078cc7169503b618380d1008e20ac27083db0116002400080ed068613643748bd106760fb40e8869104de14d439286a50dd62704456941881db011c1ed808b0012000407686f702132cbc59b8b35264a2ce2076c7bb11da2adc5988a2301d9022e0688047011604240978009165641043e18f69034707745aa41399a3e130c97b412f8f822292084c67d008e0344415831d29ee52b454e812f0212344413382e12c150426a7b83a104c60422045c08b0cad04be415831d29ee2d5433682630a2e1bf2084c67f0051022e004800100b6011c3ea8009011604bc0848c0f165a22cc59a88ed156e27a44ee9699278a343c59c887317e62cac4e481a316210426596804701a204bc0008009011622cc4768ab713ba325c59a93c5165e04e459c83ff162233a44c08bf3166e0a8c3ca87031eae451c8358a2d0392042428241399056249c42a861d0cfe19f401481f329ee098c170412f8012022c45988ed1582259c55b89e901a2011c41587d5111e1d7c43b871f0ff2093c0978c0f165a5b6cb4c8139278a53c41508b2b2eee2c4209ccb4b196e2c72097c04701a220ac43b871f0cfe07ca045cb2d025e034402381ab1672022c55b900300120004068888f025e011c0d58b2f181e2cd459c8b2b2d3242f441586a31a6a2d240e1885502fe55cc35386a912ba285c4be89cf145a19f48f7867f00522cdc09c9147157a2b0453e896715362bdc0ed8bd104e608240ed827b0d9212146fc41c3919a0c0c1808b3712a61e542418ea4835720ac18e83db228a19fc33e97a4825f0344023882b001221dc38f81a7242605fc3fc850f2ae647bc33f865d0cca05840f98261050a0974206833f007209bcae1812f02c5011e023865682d71a7c66386272332267c08a8a5d156e1b6c20d88ec822b165464b8224808f0024000804700b705ac597404780b600242db805b008e021455b8c9700120004597811526022cd208ac59501a2070c023408581a220ec47691c9068622cc26c92290a7e113a02dc00900b605ac254405b967606ac10b81150e16011c06890030d362ce42d7883b0f563a3c5c788e3010a14cc02d41ab808e12a408a88c9035622cc4768ab7192e1c2c59c821501a1085e08a870109520344023883b001201fc3d58e8f08fa18d410b88ed239222cc48d84d8842f232475142159192070e41d8e8f08fa17120d5c30707b62f6433f867d194e0854014419791b23cf46114115965a00240cb8b35022a22cc47697810d521a9c5608967157a29f44b18ab713ba325c02384a900fe034441d8b1116720a8c4338d352d3226045ee896f15ee1e7484b906b0776070c1668a8e822b2cb40cb97810012065c59a84a9008e06ac0048197166a1a9c02380d10e56223c4868ab7150e2ce443390852d320fec2f48115060e1484548824f0cfe19f43f2802904e6209a0d5d113173647220cbc4a901a2011c41d8009224e1eac38b8e8f037611f40cb8217116623b455b8ab51ada096c2d78b8f11c602140d5853300b61a6c362877304ca400c6248c910cbe196a02dd12703561c5c41d866d0cfe19f402d8a571729096e59689dd192e22cc9e28a59124a43545988b1110da45448e08fd51dc5085e068883b1d1e11f43d5893d042e136474b8b30842f0bcc5c74047808e195a05eca6d042e221464b87051eae435c51682ff240a172418c95a8812f1c1440780bc808f2cb459d825b0002025c0238b2f032e18548898595124a24a48cc8e4510da106c5f186db133e297c52e8a35044b288c2e382250a45096e023809701a2223c0048001156e2afc5118a6121aa096c5ac8b5f16ca12ac30a86d908622c0212dc0470012025c4928ab71446325c00091991c8a096c5ce8b73175618542ca886d06ee171a12dcab5008e00248cc809701a2223c000825b16ee2e842ca93252885096e86a8925156e288c068888f08be21b451284a90956065c0e2cabf14c218545bd4047808e025cbc0410989064e02023cb2d166e12a40cb8097008d02f60e2873c808f185406880470b5e042402385af01a20a1c55f8a611ca1011e30a80d1111e000402393bb2226398c8e48af7068622cc3c88017255e560480183db060e22e433e8bc70675011e59d8615157e298455b8c97156a35b4382892521aa4f14598886d28ee4544516904d008e3b8c0b98b010dbd025e04b869f032d025e00081970d4e1aa405e8eeb012e2d645b28b6116c6185443387951c1a321c55b8abd150e29f4afd964105523e0c4fb879706fe094c8a38a2c812f02f40cb86a90d4e000412d88b304ee2cdc8898ac112ce2af453e8ab7012e2ce458887950799025e8898ac112ce2adca2396b117661e5404b427791662ddc5b98b751cb2013c58b958d0f2a) (ReplayFast.packedGroup 6 0x2b6c57b80711c7a2452049c0f7008a392434f86ab01262e0207bc0f7020e058408a8b3c82c300041ea8307039a19fc33e802904c654648a284332b59045602280f71112004445788e9157e298455b89dd14da2cd480e8b37165e2c4456d8af700e2071c72b891525b2018c9b288cb18864812083c04501ee1f541ba982112520fec0838001060e3004a8c810f0831041e08a8b2e81ef392459e8045000210dc00888af20fa2ad46b68375082a541449490d501265b7456d8b3101831ab44fb4093800210dc0e04011967a0304049804502d62224a0e8fff166a1a7c34d8b37156e004408380f714b1041e7ff86a70d3e594c59590df1676286c06d40f78b5e000447d91590cfe19f41bd895881832cf4060804514b2011404980c102d622249f78811157a29f4008820901ee2cd435386a90efe2cbc5958cf1130226ec59b8b3910ba1c0c9df852901890306022816b018103de0b0812b11061dca060c889165e507455b8ab5157e325c6b68a61166a0bdcb54864b0f7a25a45984093800200441ac83e5008a05ac1838d5b0452367c0e8810f180248241fd840b29420b44494869f0d361aac5d18b81020e322c5cf4011808a05ac444800b11da2adc55f8a87133203dc7ff8b35166e2c4434d869f165e2cf4049801114b1024e3cf8fff0d3e002c000841527823bac0498305167102fe55b8a6d100622141ee4093800210545d582cb176500462d7800b11121ef425b9159012641bc33684f32ac6004405f8fcf01822ba205fcaed040a02fa07bc16b008a222411c8b3501ee2cf45958cf11fb63e1491d885d1302285452c800b11da2ad46b68ab7192e2cbc5888adb166251dc8e090c3268903de022816b1112002c11c8287166a1f544768ab713ba325c17b869b0d521a9c597812b031e2cf46788b11043a25dc88389a322e603da10ec04500165b6c59a818f0efe1a9c35488ed156e000420a8cf1162200c44e6821d166e0b2c59c421d93d22774491885d043a0e345d483b11eae095a0c7c77f000210545a68b5316262d3c42e82ca825716bc47d871f11c604ac0c7906f28ca145c3364287adb622240058b350d3e0bdc1438b3c85ef5aa4492885505ed08e63ea816b008a0dd459782d1022b222400588ed156e2cd434f8431008e0454492899f04710bde3de8426845300041f283071ab62ec46cf416180020d641f2871f045205fc33f95732df20582178c16915b50b4600083d50cfe19f441b802904c60b9caeb82f682d705ac724804526fd0b36577861b174505ae022816b2dba08c4724804504f105ae0b58e4885930844284416b82d60b2436e800107ca0d6420e82c9008a11042c7885512465aa43de82290fee1a34345942912b2334c2ea949a8593000434582a38d9a0a1646a847882d705ac022800b2db62cf4143828526fd0a1e4768ab51ada11042c7885d12462cd459b89451662166c451870725fd0a16022823104f32044b5442318f7a1c7c423416b800205ac0208f0882d708c47248045001623b455a8ab702d611042c7844922960d2c598416b808a002c4768abd15422adc543800107aa0dd43128f0904e6008c2d58c2304f21dfc6b08ba1174605ac58e427998fe3ad483793f484633924022800107aa0704220858f10aa0fec297422591aa308c2588dec8383000483483d5008a18942d38f090d1a24642d584cd1846173c34f9519173e3ed45d1419ba2aa1cea0b5c8591d522e743ba9389038205f2022c04523ae00020b3d67711c9011600091b702ce1dfc0b58607000224ec341819b00162cf44758abd154208940c58b3b23b601120cdc2310d0605ac000893b03360892118c001059205ac3418225ad7a2cba0b3c001236e059c457816b0d0608c40058b3d044a5c541424225801623ac55e8aa10c0e000449d837507aa473459786190b2a08940c58b3b008b216470d8fc90d360fec37f84510ae20112112caed15d2089456c4231800224ec026819b86b6062c1784167800246dc0b5868304f22cf40cd800b04625b6c8e68b2f0c3216540b38be516762adc9888a2c850b2d345898b51109a2d143cf8be50b7a0892118c00106ea0f545978619239a16541188ae915b21e7c5f2822515d908c6118800084f30004164884884ef43a47ff4217814225020cdc001127636a2047c365011d061e17d86ab192e27744f48a2320ba3a340c390ad09561c4ca0b8c1920ee13ec3f090df071905ae00091d7042e2cdc341816b165e16548e6416b967a05ac0cd96db2e0e2cea0cdc16b167a002c476879f157a2a8455b8a8706ea066c1128b3a83371e7c59191631c6e4e2444c82790335089e35c847282d72cdc341816b239a2cf49a18ab7165e16548e68fff0d62089c1a182770e0a2cea13bcc9700020f946188a2c844f1b445958cf10f3e2cec6ef8859044d099647792a9156d019e5c486ab16f215a467e874f00ce0ab42ab814b1ba5096e58b8593163108964018314842f46dc00041c38b2a3e520b5c689000246dc49d859d09c104be64b811522e6417a076c0f50cb1034625c83250e5e167a048c0911459022e1838373176d021683795c3146e22e2023c69f0b2a2adc55a8abf0862325c511944314c245a42e2865121aa378c22d915a8013385c34f85952332331c86a892502d6106c6e985531825000632b8b2d010a011c04580d10faa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c4218b5481bb023406dc9a50001035e00083d5018b578422840bd800224e443b882b15250236008865680af18dc27840458e3e04ac3de84b711c61b14a304011818a036c59e804501ae410459580bd011a011406b904101ba015c0628011000210542628b551232016c0058b3b1c2a03843c887a50f3204740eb8197254e2c1a070c8ed1f92386c55e8a7d15ee296403485af10d62fbc59c40d780ae031406b801081bb004402b80dd018a011406b965a81bb20c40008b550cfa04d206bc00112ca2d52046ce4900af2cf407c80570022045405e405780ae035c0628011008a002c05e8d610d3e005c3e480a12dba23b404692bb1c362e1a02bc0110e3220c400080c506ca035c022800b01ca25943e4801717921d5407080dd17f212440c2945f2272015ca3596dd038600e4476902d156a483c13540e58016004438c883101ae0314022800116e225943e4801717921d545fc847d092244e474b8b8081af035c05e8bc10021035e06b80c50022011400088310e32039422088550ff229a407b40d78022035c10940f7893a4572062cb3d00220114062901d01ee22244768ab7157a325c5508a7d020e052c9bf8b3502de3ffc597923b0d5236840b593c11656594c6788af721be25f43d28adb16722cec84b82cf228e38cc240416f80020f948d58229060e10cc1cf810f186e2d520b5c5af11c60634225414b8002041c1f280450022052c5aa933303c24d241fb414b802200040838719106202f434f8cc7124a34bc1fd885506da22943d78b38820f01140838ffd14b202f402280f7018a041c7fe86a70d52052c9e08b2f1622222480e88ed157a29f455b8c9722e65ce459c8b3b15ee165c3cc90bf2bf5052e0a585af018a0114820801117322caa0a5c10701f3011407c8b34820f0314022904100020044418810716aa19f459581358e3209d428a86ce820f004407b80c5203a041c08ac69f124a215483987d8820f01144448ae7163a2dc40388595194d03de00883eb1c92041c07b80450a75041e07d801081ef004402288310e3203dc24e87e30ff221542208e4881ef004438c8831093a0c3434584cb1c921a343f193d30bad03160088001018a0f9419e40c5808a03146d08045018a5b740058011017a23b455b8a2305ea035c4188b8b16aa1c64418869f0882070c42a87f709e6194206bc71910623d02062c107162203143cc8b38818b035c05e81071ac200440d1804501ae02f407b88891ffe041c00588ed1ac22af45508ab713ba325c9e082090022000420a81152db62cbcb2980790aee1f2409a87570eba1c0423e80c50a7a173209ac001082a20045288899022e0a7c7c88f66822b00041ea84c50f9224645aa8bc905ce5e141038663086652aa083c0bd01ae4ddc00887b103461c5c23b875681f31a7c7fe40f78e9a004206bc0bd0022035c07b81dd0fb22d5207bc0110f923da206bc831049a2e2c29f80290cfe02fe90d8ea8817b011459a40939d522e82008cb3d166e004400080130f3e024c022800b17ca2adc4ee8b35017e3ffc34f8e49165e18545888b3b1656441c05e40bf808a024c0058be5156e1e7c4ee8b35017e2cac5888b2f220e33c47c2923b1eae41ac1d881c91dc102fe022809300222cd4000804501ca5b74724800b17ca2ad491d879f1ada5b6c34f90d51a5e2cac5988f850b363dfc4c0874325fd024e59e8b370126004400080bf00261e7c83e8ab714da03da05fc0110002004c3cf809306ea0044022800b17ca035c7248b2f167602fc58840d797ca2adc5368a87157a2a8455a80d701f2358434f8ea9198e386c05096dd06962e1a06bc79f1742452c3ba8b1d110a3134194819902f9024e59b80110002035c049879f06ea00440228001082a2cd408a8b11026a392433f8107165e2ce442e82da826b01145f28ab51ada000420a95050d3e331c86a89f702964f9459880e500b601a208ac00107aa52d484488372f1a1ecc271914507f657845b48cc705c240b2083c83700021c7c0d3867d04ea00a206dc0130001024e00080110126035e009800a81270114168800100220dd420a8be5156a35b4a828b350fb21a7c66390d513ee052c05093e51661004659b8b3d0126035c008901d008a2f9455b8fff166a48ec34f8b3b16563f2406d8a1b21bd035e59e8b37008a004445780932cb640745f28ab7156a2afc5368d6d14c22cac59a8adb19e23e1491d897d130228540838b2f022a296426a8b3128ee395c69793450a72035a08ad01d17ca2ad491d8f8519e2260450a8bf315b6186c57b8abd14fa2a8455b8c9714da22bc2ed81350d3e045459c885d191634dc54d90f30396451c7199086826b186c5118c97115e24a4b5481150b2a04d426b83810b8a01944db8956820f011459a8011203a2f9455a8093165648ec7c28cf117e625f456d861b157e298455b8a6d115e596c0838a59166239246b6816f0b364ac429c84d7012a4d04861819a820f432408341158b5e1c7c47188dd2ae60bcc28b84bd184a137432341078b4e5aa438f88e308f22372049cb3d020e024c008901d00022cdc59d8be5156e2a1c08a41618b2a483a08acfc910b20fec5e28c4c820f2cf400888af20fa2adc5368093166e03de59d97671621024e02280f70126041c4088160820f01140088093115e22244748ab7166a325c59b8b2f1622) (ReplayFast.packedGroup 6 0x1ed42c68056830b0fec7b6417d98fe519462440c58312031209fc13f11d9053e2c686b6811b023432b414d85521252068c221156d0236597808d01a20482099c925029a27d4203802f19f60eb2090c0012de9034600580d1166d03e64768abd15422adc64b8ab50b263b14236907101b10346588808d01a204840488e7d042e03e458541218002034404689071cfa0aaa068cb11011a02444a28132811b023432b409f829e027a046c00b165e2cdc046805b011a03440908091025723b4077cd1501dd03460468121030a016c447841511da2adc55f8c9719be2774530809121523e1c0be80d102561e545cf93f924c610c4891922b23a601c482b86e0825704ac476417d91da2adc66f8f872152325c46682fd05fe05f20c2c001011a04840c288890f7618540508ba701f22c0a0c2c08d024223b455b8c9719be27740c2809122ea42a4068818f032733141c740d191921c24068418f99be49345168b470b2a243c1c78801030f21dc12140d18e0e41340684185811a23b455b8cdf192e048446682fd05fe02448548f8702fb48142e2412180022ca458e8b1f27f2444c30a84312036208455b8abd157e337c53e8a611226448c09083c3082e40643c18b18824300045948abf14c218548918ab719be244c55e8a7d163e208480d8431111e02c458c8cc5048e2c849eb901912fa44ec090414f85da0d940a7416fa55a2004a1b408d811a195a0b5cc8f1be6421415491f0811b02345974157878e25aa0a5c1051f260c72046cb37011a041c588814b0122055c04688eb156e2af466f8f5714fa42a47c380f916725d14b368979137a07d477e84a31f6e2bda0abc8b3069a340483a412b956e3d5c095414b962202340058107012223ac55b8abd1a2a337c7ab8a7d21523e1c07c81330c322bac56b87032e8a59b44bc9277137a2b7c0fa8e091ee904ce4748ab71eae04ac46488cb245904ae4748ab719be42a45368ce1187e25c486b92ff05fe4814bbf938081b7036c47440bd8b2654a49388fc2811b195c597808d01ae252c05e40f98f46071c69c8ab714da337c4ee8f5721523e1c9318fd512e2481456a40d991da2ad46b691fb02a502f60488b11017a0234057800b111e23b40708d1501b203be93b8b2c817b023405e80e581ae252a070c8ed01b7000c55b40d7a08e1ed45868c4913e10236994808d0cad03161e980c4811b2cbc59b8b1101ae002c424809115b601c406d88ed156e337c7c389dd192e2cb4a3b808c81b7212400588ed156e325c94b80d9928621dc38f87b51dd2214a06bc849017b024400580bb91da025e55b809599be0e3a048c001168102361df83508023042c8e288528003036400091d70cae036404694ef0021023632b80e5011a000406c91b70cae038405e8af7166e03649918b3b01b20004048818b012a0d0c1f3409596222cbcb6d80d68123036405e816701222c145848af515fa2b5c38285950c3201c439b93230359024605e816701b24c8c0488bab16ee2c8c5a88aed0f4618640e382fb11de30cc726409181b24c8c05e816701222b8456c8ae915ba0bec06b409181b24c8c05e81670032024458f8b73169a165430c807105f6036c9948b830d56061c51f8f7f206e128c04a92e708fa17240778a3114762814bde8caf09561c448c58324812302f40b38019111e036400084150f46025c30388490c324ca458b8b452f162dd417d80910b46168407c8a6b14ea26bc4e28caf1cce42b419289d30176088a07cc2fb0e0a1cfc39e847d101a3c7424384a31412323c4a78a7f04a607bc4c24091968a0bec5ba8705012226c453c8a6b191e1cfc251847d1e39025e58887a311e22adc536809713ba1c140e382d30e7e1cf45a2880d05f637d48668f6481b3195c06c80e58002374400840d98cae039406c800119c60042072c00101b200441ca80e1111e02f40728af681ef004c44440e5966a2cec02d8b37165e1a7c3d185951cc63aa4538843110da497c51281c481b3036432b40dd8eaa58343ae40d9802200046e8801101b2038206dd4e704c9036602d8b35017a41040058001082a1a7c4768069a1aa01a466340d78b2a071c3d187050b860b4a05ec001011a02f441d87c312720bb46a29064817b023406d8657011a036400084152dba035c00580e5017a0dd46e88b2f166a2cc43559253089a33f205ec0d91662023406b800b0cae0364b6e80e5166e5b6c05e859b16761c145168ca481af000449c83e506b232fc0998d1d01b902f604680bd167200048db8001011a374441583950cae0bb449c80d92dba03940e180f70f9e35147dd86910266035a07bc00b2db6387c59b40e581c2023206ec00105da24e43e78d450326328c6b740d98002023449c80dd01b220ec3e1878d01ee064c072812a81ef370c00040dd800224e41f28d95197d0366000808d1ba20004046893901ba03640c940dd811a039406e80f90256210c07b8b548257000417687cf127235146518fd7242a094416095ec81ef023407c80dd1112039432b863b01ca037404680f7022b2cdc083c795167103de00585951dd600044778ab714da28b459b96db164e041c07b8b1c820f0bfc0ab40f980020bb43e789391a8a328c76940f7a64a2c82072c08d0f6e0004176893911f612dc6a285b31946039462488c5208648e2072cda522064562070c0011272)) (q (ReplayFast.packedGroup 6 0x3b3c3ca87031a425d1480c9087258906be10e81af03d2023210fc58d1eea38ac26f421d8122406c0f781f7803a2ce20f7c7951ce507a6a8492ac835f007404881ef1622048400e95eb156e02340f48cdf035d07a6af58ab729ce2af453e81f70e0634840f48cdf215204ec7c39018842f250ca7588bd117e161438a41f7928657ac55b917503ee2d3a103c30b1b1225c2102c94303ed03060608cfc83d353ac4a181e883e3233418191fb23e225745f98f7f1442254c281846883df024400e81ef20363bacaf59227156e5cac58441efa0360074a738b2116462bd4a2388eb2b1a249436a8ab703e207bc5368cdf150e536c5338911188a249c1bc895083ef2654340882f05d6073437c935d29d507a6a8481cd8b1a4a3a0c7c6370f6a16340c78995052a0a3c4628c4903064a520e5c2fb196d071604b88ea82fb1a7c2cd817d2af5069e40d8e72803b0074048813f9cfa2cda00ec01d167901b60d3975a803b01b400e8b11011a024409f816d2dba23b455b91751656007c0e2867b1f25071643b871f0cf607ca00fd6dd0175006e0008b6b16ae5ab417d83a91c3a3914687811b2eee4adc21282a10ab2273c16b801b003e4a4c484838880db01b459b40fd90020262036c00100da2c4407e88af17862d9c0c3c3bf12d503f6000806d011a00741088b11030e1f1c04881a301fa064c3bd8b0d159a1c0468a9227166a467456b41a39002406c38f88770f6a065e3fc8ee9117e0abc17741878122027c0d18e72813f200480d80998e3e21dc3fc87b50b1a053c46082b528ad01b659b806d003a2c440488b3d011a05b409f96dd11da2adc66f90a924c65b744768ab719be45d404c8911078e2afc4cc8209013e005452c8adb1252435466b89f281330264595416d8f6e1dec75a84b718fe0e2c14d8772827f02d4046406d80da2cda04cc801030e406a036c001003a2c443af808d0b7601b404c88af17865c8c5858ba311d6071c55b8abd14da337c4b1973b2152498c7c3925b177625c44ba8a95141a13d44be86a7124a215412188011e310266036808d003a084404c8091027e05b43d18b03161a186c56b416d823223aa09fc8ed02332adc66f8192813301b4820801d1622026407e96dd11da2adc66f90a9157a258c5368d15082a1d7c04685bb1002406c40f887704862d2cb878af91e1a1e8c4bc8975137a275450681968133000403696dd11da2ad46b68ab713ba410400e8b110ebe59bc5c695d1124a4354494809914e6232438291fb1902374a04cc00110aa2d5c20a880104862efc406886d0796233416a406d811a02d400ec01d166d00ae31281ca803b0264588808d012200ac47588ed0f22071400e96dd01420b34b6e8607072e331442380a111f63ad463f819303960efc46c838b0d3641bc56982c505c639143348c28803b2cf404c808d027e1b440e2802b11da181c4758791012202641048b11011a16ec2c6806d293607a40b6801d167621dca8481cc803b2ff45639199077e2b344ef8ad312ce28145678a8b0e0a06644d489cf02324f6c00e84f902ee31143f380b910de21b49fb92d905ae095494441e9812200ac4758791038a0264476806d0c0e0234a4d88012036202c43b81cda332179c000871f0ebe0fec60783ff044a0c3c6e28dd3073e1fdc2a28f730a31071601588eb0f2223b404c808d038a5b740e680a10599073630382ed039700042d38cc5108e3ad463f838b1e5e176462486cb0a7e160c34a91f71181071604681ad038a183c14e8d9b1d6907160e2808c835b250c1768f75255a215462491af124e060c761402b8002024404c8b11156e2ad455f8cdf14c206b459e87b700561f1c487838f100221dc45e8571032603b6b6e9401166900ae046813f22ea288c66f808d121e202c3db90a91f0e1d7c2c68637293600ac5fe8b5b00da0702015c75f2036207c4bc895b1532268c379892521aa400c5989821005621d42cd803b0aa603b20d6c09101322cf40d68ab719be064c17687b708825b742c78923166a072655f8a61156e337c487880102bd06b655b8cdf035a2cf20e2c36503d106b60d6890e838335b42cd86ab1f5232048fd90d51ba506b63db8801203621dca37417d8fda228a09fc7b70c6e1634a4d88fb02fa0a7206fcab50b361aac961944281332cdc588808d0b7604fc0488e730f2222bc3d181c10da2163431b81ad29362bec1df8bfd1f622b345638ad3148234545028967233202644d489cf02da4f6c08c801d02ee33cc99480de82db09cc4ca409995f646643af8991152a066441e8877198a2bfc2cd86ab1f5233f447a8e4521aa21d41fd8af90aae409c2f6803b013104664e78a4912e24f6c0b681190c3e166c3558652833346640cc41c19606243c7548acd10aa3454476919d2dba4cb456b41ad9286063c4ca91af05d63c8c42a8c491f52369463f8afe8337250c37790d2827f2c4404685bb027e02440cd81a38f462bda0cdc75f11d6345493b8821103e23ac55b8cdf1f0e25d4506897913aa26f455e896314da065c57d4199a4be3fd422f413f96221d7c04685bb082a04fc0488af7104223ac55b8cdf1f0e207c4bc89d512ea28344de8abd12c629b40cb413f8002200448188af0f461cb480d881f198a063cb6e8aff027e2c0a0cbc1c724b60b6410f81f7000a1c24562418f92861ed42c689a080af) (ReplayFast.packedGroup 6 0x2d6457e83bf0f3a25aa06acb35012201fc0279041165e18544768abd14fa2adc66f8d15082a0c2c395888f27f202c448983a7061e03545908af50e8a2c64191869b0d3e2c8c2d7831c81ab2adc66f8913074e0a0430a8c97157e29843958f8701aa2ce455b8c9719be244c18b84150652190c59d431f86462b5a187c61511da2adc66f891327f20a0455f8a61224610c464b8abd14fa258c8208af92d222c4c3ce83231f0e4c3429693c70b8a17344648071063e4b848d0404f809e195a0fbc5af02960c74a5686c30ee62704af0887b1555035644787d5261a14ac29686d90b8a1a6c2c885950639013e59a888f00fe07dc02780d5061e02440acc8ed157e298455b8cdf192e0c2c395888f27f210c44899123050205645908b15275234d4811897d261a262c29693c70b8a17340b997c682b32adc66f8913074e0a0455f8a61224610c464b8a8706ea376c9bc831716c602c45ad83391b82590438588671e92056219ccabf14c22adc64b888f0faa011c986814b0b5e14ac29694ad0db2173434d806100e219b456f8517184617ba187c0ff162d013e59a82090692013c4768ab719be0c3c2c08338809f1854027434984121f5406a88ed156e337c187832b008e0ce6ba1801a865708948ba8b4483ef07dc59a4237992e477c00141f780fe0cac3dd88ed03ee2cbc1ba82ed082a0c2c3e18339046e02c4046832916310ce63dd88ed156e2afc5308cdf111e1f5441480470122052c489815f074e1a6ca568a9d06390cae0fb807f165e2cd418587c30c2a23b40488abf14c22adc66f861506ea0bb420a808d121e16bc400891302be0e9c34d831d16220ca655b8cdf1226185455f8a61224610c464b8a87062e2ce459d870b10ce42140accaa902b227dc2cb8a19054a37da18ec14b0cda145c28a8c23187507de0fb8b34853702c458c41f780fe2c44595809121762cba03fc07f0cad05667c3916b063901fe03f830b02b25b744768ab719be0a6c58e81f7155a2d7a14dd6dd218a397411b829b1bd22c8214dcdc12dae37a458c4159861643142d3849d0f8218941868159297a3f4423f97830bfd029633d802880ff0c2c24e87c1091601fc8208415014a5b744768abd14fa0c9459c40a580fe410420a830b05360292193c8eb064e2af2192cb3b06462bda034c69f00d10a6e2d3849d0f8218941868159143a52f47e893ad13da23642598bcd107d02965a78af90f3a23ac55e8a7d064643145a8407f814a0c2c3e1849d091601fa11bc20b05363d1c13240a5814a095c11b830a861f5d0c12642378f8612743128f2d10960d748c88029138e08dc51c40a5814a2c4215ec39b07de3062052c0a5012105662d38629057a3f448a440a586160c3c19287c3093a122c05282ed06560ca446c871b107e2a8c0ee874902b224a449283fb10aa0e7c460858929f50caeb6e88ed011a453422043298f86351c33d884a864b0294a8688df0f86189450e8f2d061a388c38d884b08fe37641ae85ff096a00a4af0867709ce1b2a187c2ed061d0c767e38970861f3bbc18796dd063323b418ac195156d0c3ea8688df0f861894796830f10960ed41ae8b4b15ba00a430d919d011a19da187c57300c208f20b6c6610c6100ae015816c8617010c32b4001800230aa182c0010d290be6000869685ef00041c142e380025322170c001297d0b6e00083f881ff000407f42d7800213da16ac00113350b4e000969a85a3000468c42cf80022a02166c0012c450b2e000943c85830004bab42b58002472a154c00107e90a8600096e0853f0004a1a429d8002241a14dc0012ba10a3e0009636850f0004ae2427f80025ab213dc00123ed09d60008dc684cb00045df425980021f2a12bc0010f8d095600087c484a700045b5424d80022ca2123c00115e508960008b7c841700045dc41f780022e9a0fac001171907260008698838f000442841af80022c3a0a3c00116ad05064ba82a9142a125205cc4350172554a046c69f0391010e59b801d0242007459c8043035e00043ca88eb157a29f455b8cdf14da1c0c0468b29163a2c5410e93c504490236048808d0f2a055a046c79511d63454046927716bd02363ca88eb156e337c3818a6d043a2af453e823b278a2cb2021c09103ee010c5884063903e39ca021c79511d62adc8ba870314da337c10e8ab5157a29f451189dd035e02342dd97451a4259b459a8f87047625d44bc802112b625c43548141131a26ec50a89cd144224a47a38259028e071c2ed820b0086018c2d281f508c63bf2031c5a10a021952021c8cd122a018c021420b811a06bc3ca88eb003a2adc536870319be08748ba9745156a2af453e8d212cda2cd47c3823b0d52050449481c70bb60fec4ba8a151376105451682f906ce091c10485291dfa082ca6d901b049a5b6a123c2f9011a24a41fd96db048e09360a5867729ad091e80d922706c1071e55f8a61111e5b741be4063838e260c4f5806308ba253a11cc14b073e4824af087730a2a19b2111c7730cd906be00e8121012202340d781f7044602d2114c79511d62af453e93d7156e5d143818a6d19be087456089670452050420097a1182e09ea114c795044b362411d42238f2a23ac55e8a7d0e064f5c55b974514da337c10e820716590876410891104fe1cf20f4c79511d62af453e8ab703d20ee44b541e999be))) (q (q (ReplayFast.packedGroup 6 0x2c641268b17207e182c9298fb1156e2ad456097a1192e337c4b3802f27064c3208dcb1916260c2c0988b2302362b6430988f5156e2ad464b8cdf01f600be6b6824d07362c6458b825b207e00ba08dc139061500be76296e923f6054c8439090803703bc3af804f111e00bc10d823704a607d40a3827f00360ea47228e1d1e160bec687811b2eee10941638559262653c44d48177048e184c4768ab713ba3a347708c7d037905de0fa86d1015e02d40bb8225053a13a211bc21b009e03bc017830b2e8208dc18580fb10920c6211bc0af0f561b442c680fb027a20a404c807b05d2214a09ec23722ea27fc55b88ed123e5e3c1fe9777084a38744378d0f058a04f442a93692ab508de5a28b4705be2d0a10dc04f044e03ba017c02f012104e62c6894320ea1af433a885318921a1a017c227061604e410d8139044e0c2c098872b192e337c543917506563e1c5a895ef168e45ac7e3860b00420364507802f10de249c49282a50d3641d41698adc82631eac68f882909fe0d8a077c657162204c41ba80df009e0c2c11b80ef04920b741058b6316ea2e1416fc8a724a50b7616e8253044a07d4132925320a61c2c55e924d14fa0bf417f8d351e1605ac8f880310f3a1dbc4de852885bb0b7c18788a711da0c9c30382dd10910c3e5ad891f16ca40fc929870b10ce414c55b8abd156a493466f8a7d1ada0bf417f8f871f8e11bc4b88a290edd0b7e5ac88a711da0a44303884915fa0b762c687c105be3edc00b856b0ade19d45ed802884932ce4048830b009e037c09880ef165e092447588b70f3a2b6c31587c10b1a16bc35c867515ee3edc00b80e7096612bc2b78533005219b40ee810b154600e438e8a0a8493013c098823701de176c1ba86d1156e337c7c38ac112ce2af453e8a872f022cb41df8bfd1a6a4adc94189871676248c2a885550e163f1c12086410fd103be11b813101be013c18582dd01de2e141058b6316ea182c6f440ef809e0c2c098823705ba037c048824906720c3c077433996b2229c476829110920b7c57e40ef81de0c9e47592530f3a2bfa187c7c104920b7c42488ed156e345464b927716b62b7c84c91c085bf163439442dd9052052c38c86b90b5e19b433a88530a2e07cc1318c2310aa37ac1d242d3a382314c24487110fd10a6e4a1907503161aec35e885305ba00e2139cafd16ee1e741934135905219c409a885283db19d442582de826304c432b41bf91da2b044b38ab719be325cba08fb1032a2c5c5908b1516262c6412d96e91a6a0ff414d41318262037c027830b0b1a1f040df8273049a094c11281f5028e09fc92983a903d909ceba08273162e2c8458a8b131632096c1fe860b24a65e847d88ac112ce529c14dd38301b109ceba0830b165645d44ff8ab711da247c1fe8e1d0846215416286751f4d06fe1858273049a082c1698147053a03d4132870b2f7a2ad4477879d035e06fc95640f5928620a407a42738616086c64b8cdf032a2c5c5908b131632096c929860b2dd22ad46b691fb294e054c13988528437250c2c68ab711da212483a869b0cea214c492884b10aa086a098c091162208dcba0804f0bb61b441a48131053623ac1a59175069a27fc5d98b632e3a3724187429b956e2af410b8cdf22ea2b2453e8f87169e2be45a88d350f3a0862098c2372e82013c2ed80df0da20c2c18a83390c5616bc35c8b45053622dc468871b0e3a04c456e4349846e5d0444787d5062a23ac1a4834b22ea27fc1a68b63256e0e121a6c79d15ed0d2e5a18b4f05222be21a4c30b0e320a6c0274339981e2ce48ba89ff294e2cb4187d2b725050a6eb3a867514ad08de02780ff0615085e55b8abd22ea29f45a78af906462d4207fc0ff037f19d44254159a2ea329207fc94301eb3074175885281bf013c046c347061501ce4148216809f195c59a808d009e0c2c44780ff02b21a7c06f824d04a608948898615037e2adc55f843100e601ac5118a610a46385c89180f5133e2f8a06fc75f017e5b744768431156e057c66f8eab1bb6037c58c40ff8122013c0ac824311da08dc046830b05360c3c6f480ff065302c45ad431790ee065a14dc5af116908de027808d02b2024412188ed06161eac38b823705360c3e58b8b15082e2c6214dc243025508de55f8a61156e337c12188e31b064c7c01c813b121e244c8918281046e2c548118cc5164508de6f48b2c844708dc55b41b58482243a068c59511da0344653408d966a0234048413981f60c2a046c415009e1d7c185888f02b2023409c80bf0f7504e60af88ec811b0c2c027808d044604e40ac87ab0e2e06d412188ed082a0c3c14d8b16861f105412188ed062e10c4187431796ee02c45c3430fae36136a0dac8e31b061a84af086e300661b140da42438f7622242d78b0c84470234b2d415f957e298468a869f124a435421891231ba6136c3a241399a3e29a487a408d809e056418581f711da2afc53082ed082a1eac38b808d0272035459793f901622004261815f0d362cc40dacd830b5e578401c810b0cda06d429a81c8827321dc4148243027243d20fbc7bb111223ec7a24159861603ec02740d591da0c54588404f809e195a03fc5af029601fc1e994fb03e6143c43d822280ff16bc0fb831d05ca1dca027cb3500fe013c06a830f2082024430a815916550c3e58b822516ea) (ReplayFast.packedGroup 6 0xbe0358ab68003012c01e802f0036013c18587c1068e00cc590811b02720002019c09100662c4205ec52d07824c32019c04f06160d1c3e0804b007a00bc00d80dd077e02f40008b2f0b2a25ac7258124800318ac1a387c10d8200cc0c080a3246a17f400082db01c6292c2648a6909161d6438e826c817b0d1c3e08139017a2cba09cc62b0302028c00b800101c5037631586c116b216547258adf0302028c2fe800101c6005c2648afb01ba1e74097c8011ce5038e2b7946301c503161038bf30a5a149c4cf884e80972c44027830b0036012c06241258f3a2b5a08dc20b16ea2d8c57586191bd103ce2ca8e4a818b02e405ec5951c962b6a05cc347165d012e59c80910616013c00d803d009600bc05c834d11d502e61ba8ab7157a337c53e8ddb121e2bec40083231b821c640ca94eb2865012e1a387c10b1a08247db84a3096600e414c804b167202445978595165a376c59d8acd0e1629ec4d9876f05fa378c8cc9360809720a4a97403d805e006c027830b0096093459080b9007901ae64b8221252d012e0278943005e0dd400d830b0f820d1c025820b044a00dc0fa829d0d5601ac4148073255a0ccc09d81af10aa1e744778ab7157a29f484b8a33025d01ae185803703ea1aac1a3829d044a1654105828f04ca01ac0d7879d1d3223bc5e58abd156a129c2528a7d1ada4304079892e80d7250c1a292ad05da53ec425818908a20fec143403780e200da025c04f06160d1c017801b111e01ac038804b0173013c038840b061630540c187c112860dd40468327156e337c489890f074e2004228833305d609447a18f8103c612443ae408d868e250c20a8b6d04e61aac4148d5d066501ae1a3888f006e00f4025cb7501722e1201ec0370f8201cc1a38943082a0dd4597803d064e2adc55e8cdf14fa243c40082bb1f522e1c1918afe807b250c1a292ad05da3dd4a7d884b10aa061449340378f82250c01b804b00320cdc01e94fb087228e2025c62b068e1f042c6894309de15bc25982f900720b94062403d928641d40c58ff721a500de315834712860d141768f7505f20624c0c80c4805f195c01e824d1656023412983a905f609fc1058037006a006c027830b068e08942ca8169024a00bc12386c10c56108c2128181014601ac3ce81af002e10340718f5d02c500f6595808d009e5d0401e8b1507fa0c2c2c687c1122638745698855288e259c41492bd084500f6595808d006e04ec00d804f02b25d04368830b111e0d1c02580bd007a176c3558e45123d02f68ba89ff05f65d045ba8b632e3a0e145538e1d0fbe0c8201ec15905f6378c489823d159a00f4568408d806e006c02780bd049a2c84589808d162e046c58c80718306250c2c68070823740fc9298cfd20a62adc1db8cdc817b00dc027801b061602f41a3811b012104960fa858d05f605a467e8247033a191439c81ae823705640c189430b1a01c44a540bd8306250c4478147011a2d142c68071168e02e6305822324a501c63608ec6806f195c00d804f061616343e08347006e02e412681f500e201cc08d4071828e0bec0fa86ab053a0894105807104ca191438580bc8173006c027830b068e00dc39580b916422c4c58c8b170d5640fc67e8e970e9e100c20280efa0a612942ee40b9806e013c18583470f82163400d86d1017206fc595804b01dd02e61a387c100e601c409c907511da1a6c326978f0ada3dd47a3892906c206745a74037809e18ac18583470f82006c05c824d0416051c11282fb0b2a04f4129827f075200bc212842302d20594162824700d61e740d78fb7002e12cc257856f00720be409b803703f2074cace406b8b2a0bec4758125156e01ac82e90cb0e1e254c989413d868e08942ca82fb04161f04039826515522adc47588b70f3a04f412340b9809e0c2c1a3801b01722c845898b170b2a05bcba08b152e8625ac70e8acd0ec242d20b7c30b068e2c5c2ca8b130f8201cc591870b02ee1e7457a96db02dd05de4758e7312d62af41dc8a7d294e086205cc5db06160d1c3688b2b05f605641da8e810a8e08f44b58acd158e2b440dd89e702ee0654b9486b100961abc01e8b7517662d8cb8e8aa71c3a1f7c0e5403da94e00f44c0404b815e186405c403d948a264c1da82fb007a187c0258aa70e1e092a0cac7c11ac905de185834716720ed417d879d027a0bc4597413d866e0d9457b4139882a2adc10b8cdf1db24ab208dc27f19f903be18581bf032a2cacba0891f13fe04f41fe9289105253ac95e40719092070c07782fb02b2082c0fa8247044a0a3c13286ab00e21c2ca9481cf136624bc25383b30762294c255908681df2d1c2238fa8817345d44ff82fb16b22b841fe80b8805f280468a89b311d61d8470e401b8cae0c2c077804f0036046c017810b0d7a00d41858011044e163407d884911da2adc64b8cdf0ce219d442982b51226212c1d38779153a19b409c8019013206dc28d41398f560ba40ee807b0a661d72098c1fd2675046e008802f02161af401a87ab0b1a19144e586751846212c3388853015201ec28d866d03ae2a72054c28d050500be62487ab0e2e16342d488528023089c14d802f03061af4205810b0022058c0548c22805f250c3d58c490cea212c45e88bf0b1647b200dc0ef009e0c2c395888f00360934589822702362c54ba080fb07fa)) (q (ReplayFast.packedGroup 6 0x37489d9018814f0074b6e88ed1a2a11042c789230e8a2cd2035c01d17061aac5ce96dd11da34543a2404997021eec5b88db3014d00ce59b8b39012200cc59587950f522cb2019cb37167201243ca8a7711d62adcba28033167a07a405f81ee806729b4381879519be087464b8049082a00cc1708b4500d6030c05f8e72818700744898201252d02fe00086b92036250c315858d00e21bfc0348445087d01ae0008b450c32004c56e4049800200cc07b8b37167223b455e8a7d156e337c53687030f2a08740248b2a80d3200480d94eb118500ce048806929ce23ac01980bf016a01ac06140bf80d2539c4758033016a01ac1708071017d030ea738ab714da2af453e8b4f15f22d345a197452cda40ec10340bf882a2af453e868505c22d3c57c894306462d447c994eb039901a60348090811f35e400040698066023c0358068811f000410482e1169e2d3444782290f2a2d0c47582ed156e337c4ca8e73071e0f8440086f92c4101a605a8033812200cc59594e72bd62adc55e8a7d166e2ce466f8ecf009100ce104806900661ea40008235166e1e545cf8ae515d501a65958b2d00d201ae59b81e9167101a60008677054501260358b34808700745ce890116dd00ce1708b4f169a223c114401d8626000632b8b1101220074034894b000222cc095401d81aa00cc03480011166010c00e87a50092050457b401d80020074459818680f3402c0774069800222cc02180fb0067195c0008b2d01aa02445888b39077e0004459879912d500760008b2c802b402c596400b87a23e32000c6570122002c58880d50066005403c801d00d2000436880fb018e2adc66f910116622bdc4a58b2f0f4a338407c40159622023c03480790066007406a82090da2105407d884911da2adc55f8cdf1332440459780eb22da3e1c4d5801502f2030c56d408f80f200740478032814f5ba406c4069801600cc03c801d00d204e405380f3028e006457a8ac3156e540466f8b13017e238c31587af0b82112c2b785b12a9209a4a7d8c23149503ce053813900f203cc00e414780f20074019814191c6497425b86c128e903ce56d80f301f62cba09ec92b005901a603c801d00022c94053813900d22bba09cc00100f20074019811b8c5e411c2e08bef209e2e94aa4849b058209d205fc0012d29029e03c8227006501a607980fb16f100ce048800b006601e420a8b352dba23b400e80fb01c100ce0058069208201e40198b1300022c9457a87a5003a1c5c47187af0b8212dc42a878b124e0afc4b583fb074e4daa019c0bf00f2007438b80692082238c000825901f61ebc2e084b710aa1e2c4938925057e0fec34d837108960adc9f586671e66029c8ac85af074a00ca053c151014d02fe03c801d00d2000408d88eb120a2fbc05f85ae823701e400e8ab719be3b645d2406980162c4403c801d023601a447680fb03ed04ce91d8bf322da3062034c001156e337c8ba8079082a2cd456d861b00d201148a7411b814201e2077d505034e306a03cc09100162c4403c8b3881c7098c429407981aa2f9c071807919160dd436884150f32055c55b8cdf22022af455080eb10ba04ca075d10122da3e1c60c40e381c62c42073cac317ce2c1a071c0d516720c545f340df8c6e064206ec6b5191903463038191128101e603c8090817318940c84079966a2c4405c8079082a035482080dd167102e65888b3500f254ec20a80b906ea03444768ab719be3e1c06a91011672037c64540dd90ba38440b380dc81bf23b491d8abd14fa2a843cc885d1a5e0f2470886a9183227dc509814c80f3024403c841520822cd458880d516722174708817501bb00043cd8cdb10ba322c55b8abd157e249466f8aa114fa298435486a71f0e44041e480dd028245ea06ec6a70d521b4c9da89f680f3024420a80b906ea00040058043041203748b288f9163a2c845928e11124a23ac0688c8b16322adc55e8c9719be2a841e480790ae2039c4878de70c66064423e94e30246173458b40dd966a105400580d111da037406f80e1965e02c459840df81ba002c337804281bb002c06888ed156e337c7c38abf14c2010c05784150f92005c31980eb1bce10c41e280d522da45ec82b82990dc200e42b88d8a81ab000459e40d180860004303861503222cba05cc09100160354000800b0086181c0c8805a8003002c000406b99be44ec7c2823a809f1f04312830d093a04dc27885890609012e4258b9680932cb402d8de880672d140798adc80371a7402440018cae00041ba80df0066006c048804b1092013c6f48b10809f195c42481c3009e23b43558ab51ada32048fd815b19f9012e057888f129600be0708b2e8003037c01980010ebe006c447802f109201ac025825480d72124b6d81c311da013c55b8ab50d56070466f87d7121e0242017c01b0066037c057888f0cae02444a580e1005e2c5a027c1c30f7e2c645718e4b16d9012e59587ad0f42426c3dc4033861600043d5804f00661b0406b803d8b1a18ac25b925d2a7900ce69f830a805f0564476802f1689000632b8001007a006c027830b0e560d1c019824d16422c5458b8b190d5640fc67e8e970e9e0ffc20080ee80670d1c019820b04a607d411286ab19fa414c17b892507fe100425287650d7e2602019c88f068e00cc05c902f1bd100ce48f80d116b1) (q (ReplayFast.packedGroup 6 0x1ed4a0581818002021c2c687b50c6e526cab997f7132905fe146828b06dd05e63428f93013105de000800d016616343da8637293655cc0a7969910aa26540ed82e911820a24a63927f2856003a0bacc492a5a00e20b7c0010b1a1ed431b949b2ae605bc00789952fee531c03d416f80021c7cab981fb03a206e4130899482d300043da8717301e59d4610414f800200340598013007a250c0c7804d11da2adc66f814f1db200043da8717301e250c19988551b8a214a0a7c001001a02cc0098943031e01344768ab719be053c1c7416780023dd460f9620829f250c43b8ed9029d00f63da8071007a119c86940b38166605c0b380b3001a33140b4816b98e217020b4c00d1aa62b3468a88ed0486067c10a8b2a82cf02ccc0b800d016648c475a40b38002105405980f702ce23b4070c0e11669059e00080b3001a03dc4768ab719be1ed447184b7198a02ec38b85c105721e2c6db8ed90e4502ce000800d01f6050400996dd11da2afc55a8d6d16562cc456d8a61157a258c55b8cdf082a223c3af8b35166e29647678fdb24c644ec86a89f9183221b469285571372274459d85eb05b2014c0598af70f46429a0a0c00101f6238c3bd8cc50b4e189423d819308f21c0480d85d90a7e2b3423e964f14de06ec3a08b3682772de41558002817f00942ae40b98172050405f40e791d623b43c880252db9037e000849d010e18fc2b980810a9a46bc18440a781b62de202ccd41174500ce06d8ae080372bb400d8ae2801b0244000813b00b200340198167169e2ed4053950111da039c11780df02b1059e000813b00b20034019816702d20ebc1fe8c8b0f523f643ce8b0b045e25046f3416996a61e6464581a703620ffc103416796862d9ca808be682772ce40068c0f00662cac09d8001165a359ca99829115ed016602c8b3882b32dd430c8aea80b301640068c0f19162cf202ccb39001a303c09d80590f0e00340198c7102af0004414871902fe55cc46e8a9d03b2463202cc00d181e016409dd0851675016602c800d181e00cc38c88290bb61b44b4c90031a1e215443987f90fee261c28a813b0072097442940f392ee26b44734059801a016405380f30f3a055c57e8afb15f22c0c1d786151bcd055e0068c0f014e00cc84280011ace2cea079c00d0066016412b80a711d65a6442a8ab719be243c4008c0f210a1f040798b35165e1854bd18ef90e32065a079c001001a029c0198d6701e503fe3e0819681e723ac55b8cdf121e2af453e80f30f5205dc5b240f396862d4469a93a90431016605a800d00b2029e5a78b632e3a18445cf40598066003402c968d10ce43146254059806603cc3c88024801b024400080331656003402c80a7007623b44758013021a3f6442440a7814e19c405381570cea03fa0abc05902572cf459c820f167503fe019800d014e1e1c05a80010052078487c871900261244ab9964f11ba5ec454e40f58002077c95040a780b2003417a4059800200cc0068059014e03d44a18013109223b455b8cdf1b8a21544878801066503d61a38032814f105405340eb9a2a04aa02cc05901fe000202cc001001a2cac4758ab500b22cc44a18ab719be00cc1a380f500262cbc424913b207e3b14075812f057503ae493908707362cea02cc001001a2ce4b6e878700662cac3e0801302b21c64414875700b23a740ec8a9d01d50036006815716721e6459e415b865a2c2a0abc001001a03fe0198f9b00e503ae0008719105220d424596750eae12444cb81c903b25734081968680e72bdc3ce8b38804b000450e85e30619003659588eb001a009401dd50116790096000800d01d623ac55b8cdf00663e6c012803b0032243c039880112861f04315858d183a0ccc27782e5259101ce3e0807100e500ee000835b066d00960008d15082a03dc095400d800223ac55e8a7d15422adc66f8b2b0066003401296a916722cf4a53885d041e322c88f916d230644ec59d8c19210e1c646af85451a424e3c44e870d0e1e2004162894f2d0a145c287803b18b208344294025801a03fc019400d800203ac4758b2b0066055c07b816502ce1c640ad802307c600347398801292e145cab993ed00320092006c001001a0764b4b40258002009438c84e5004616bca4b85170a2a55ccae6810311ba593cb4385f50bf21d4484a4167956e337c59a82cd147a2cf20adc00123fa072424d8fdf02b50596009800082b7009c38c91fd0a1e525a0acc8eb294e2adc66f8b35227605620abcb39000203ac0198b2b01ee23ac0098f9b00322af453e94a7029a072408b8157166a05667c28ce917e60af459d41578002008c3e08f9b0b5e2afc5308ab7192e2af438c882909161d5cb68847d0922265c0dd81d91a92145401d95cd02065a1ca328af7007253ac59a8b2f301a0b941618431224617141278bf3119223342cb9147217e06920a6c7c10936162424584eb0946323c59d40eb806603cc0758147932a009c05fc001093a02fc18640eb81d609e20a0c0010a862eba075c001006603ac7cd81398032013a095cb3501f300745b740f381aa00ca075c00106b618a433540d5800212741868677017f04bc2b240338066024202eca2d1ada135c3ca870314fa28bc18191fb2796529c0b5805d03e100ce59b8b3900661c0c3ca88eb156e2af45368cdf14fa08746908b2b1662) (ReplayFast.packedGroup 6 0x40068b2f096e02440598343036e16cc17687b711c602b401a81b902ba51940a8838b1816506c06793552b0a08b4b7f403580020bb401a898f29be5284ab79595045a032a056c5b322b21a6c66284b70f6e406c08981b90d8a4e4c492806110aa02b48af41b998924bea089ccc5203616cc01a887d0b061b0c4a488c1272609ec0308112836f00040fd901e82ef03e45b8405d800200340bb8bd70dd2303c0db81b90456252c3b68b2b16722cc459b9477165e2adc55e8ab50e0601720dcc0010dd229345eb41b7800200343748bd7068606dc3e181df0b6a603c26982a9068106de00681b717ae1ba404881bd03721ba45eb80e980023edc3e780e8837b00043178d870b7e55a446a957308d63ce20dbc091036e06f4000800d0dd208ac5eb41bd80b606e61688b39166e1e54bd141b780020034374823317ad06c61a98afc835f2d6430c8ade833f2bec581841715f905de0bb8090832b07045c241938d76115a0bbc001001a05fc0bb800d0686063e4a18f75255a215449383fb13b505de000800d02fe00040bb96dd031d01de03b800082ef0004006817f000205dc0c7cb2b1f36004c0008763156e2af453e8b3519be44ec7c28b39166e33a41c8418b8f823cf20c3c58310f2230205bc8cd06060c0471e904d0b8a02dc241842b197105de000800d02ee05fe009901c82ef000407b800105da1f3c0b586cd0cee16242a188c110aa14da0b5c285000104fe000835927b900f606b803c8207169c58640478b2a185434f88ed2586011a078c943031d0036006809081bb00043d88c990886077c37884971116022406e40efa33203ba06ed5732495036615c8000818f164c06c40b380021eac38b80f080f7057c5b8403b821e2562006c00d016603ec03d803b01ba04fc08180c7156e337cb9e413f801a02cc01d816a81bb003405980fb00f600ec06e813f038605dc0638ab719be243c4008ea108fa064c48f89c3030d05de00080dd001a02cc07d813f038600ec64c822f08fa222c0c9413f8002003405987af01f61c5c01d88e3096e17043c588551106552409f87dd0896438ca5b872306e620048239237179e067a09fc001096e238c3d7871719322fa424896a281bb003405980fb00f600ec06e8c0f0206031c560896705a2298a081c00100760034059893d045e2004445817e81bb00043d78b8f008a0bca069d3f9166901160508044815707045c44099a8fe2054069403b8002003401d88010132004c44592368133000401d8801001a004c04c804d246d02660008099007601ec006896d03290266000809900f60034009804d11da2adc66f80dd001a089c0c54099800200ec400807b001a03ec4b6806a8077000403d800d02ca00ec09f804d11da2adc64b8cdf015602642ca838f181a171204cc099168902ae000813f0076059400681770e2e1ebc15c8ea10eae1f7424d849103c207640148a9d2b9a040cb4381af200e02ac01a85330cd906be471844a82ef0004006804d017504fe00680fb016701ec09f406b915e39ca01dc00102ca01ec006875f0faa1c7c0bb806b009a23b405981af000201ec00688e300761ebc3ab81d9089500ee55b8cdf007650c448741a59a2a03e45a59501174502ce000807b11da2adc66f8d15082a00343af82b9016606940d7c0672a022caa0d2c7bd096e23ec2d98ef080d705dc03d800d01f601ac0cac8af11d600ec595406b800205dc20a800d0f7a01ac0c888db11aa55cc4ca84b108aa3fa404783e105ce1fcc14b41918002053e34086cc80d7003407d807b0462053c59e879f00d505de0008165001a05dc026807b11da2adc66f818b044e03765958b3101ba2cf435982a683170004006804d00f623b455f8a61156e337c5958b35167a10c489182a6827f04fc59e418583b622ea0bcc001153a074498241778002003403d80fb059255cc33b86cd115e053e59e842d1ce502ce48780f900b10266a808b7880f700040a7807b100200340bb818500f6200400681770166035c0c5407b800200343da807b0fba05dc0a780b301320644026837311da2adc0ca81791d1e4d3423e92a70386064a0cac001029e00340bb8191009a01ec05980990f6a02ec0ce885283230034059814f00f602640bb87b501ae06540c8819d80021c5cc0741958166003406b814f00f602640bb81911d1e11f442981c31296064e4768ab7192e337c2e2948a8323406c0c5c94b246d061e7a68b4480f700040bb814f016600343da807b1002061c0c2818980021634322822f06be005c95784f10a82071a0c3c00100f620040bb814f016600347c997eb030b01340bfc2d11f6101ee0008177029e02cc006893d00f605d402688ed156e05e666f8d5282eb00042c687b50c8a0d7c00b8fb72b0224c4258817504de1e3a03dc00102ee053c059858d001a1ed4447875f0faa331403d82e902f201344768ab7156a337c42981c10fa505e600087b50b1a01ec174952f06be005cac0826b152d05de000814f0166163400687b501f618dca4d957302ee05e40bf818500320dcc02b84992f76071a0c2c001132a0a4c14a91ea82ff000400680b3029e05dc0bc80b501f6406c2c687b50c6e526cab98c0f030600641b98057209627bc25b817f11821df446e94f30ba215841d38fb10c26147a0bfc0010b1a1ed431b949b2ae605fc4ca41838b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x252c04f93a901c6017c49340e387fe10045988ec501e6031a04fc1651659017e42a86751096230416280a908460e9cc02404780021f0435c85af0cea2a344688a54805f000400681650012017c1178bd701be223c05780472dba00ba023c00901be2cbc000809f001a0594004805f045e2f5c06f888f008e016c91b4047800208bc4008047174a034e581879d173d027e00480df001a059402f888f015e05ac597405f8002095c117830700be20a438c814f0296062c07f8a9d04de1834a75405f8002095c3e0822f00461c6c38e8245154628dc45c8a47269d008e00087c12cea603c9a78029020a020c18488b880130024048401396ea466402f40098046002400980d302ca2f5c07180d7013e39cc487810312c1038e0b28bd729ce57ac55b8abd0a2629f459b816517ae25ac1408b2d23320f0c11d8b3881a700240b280130046034c000808700461634322800d060e1ed40c0949b132a1a04a638c391182231c0ea8c490df61b9c0c18f7928be0fec0b140d380022f5c00683072bd62adc66f89950d0a1a041c783d704c60e74a928a4b074623ccaea81110a31004e0118009002605945eb88ed156e337c069890f01fa0e3a069c00117ae23b455b8cdf001a539c06997a28027008c0048165001a004c07280e2820703a430594f481d32bf43d18b7281c700045eb800d2bd62adc66f891301a70e3c1d3814b01c64512011c16504ae00240698bd7004604243da805b246e200480d871f062d017e1e1823a804705945eb80230ebe040cb6e88ed156e2ad45118d6d166a05f4598402382ca2f5c057800d2bd62adc55a8abf19be35b453080232dba163c22082ad12462cd4598890f166e017c2cd89170a91008e00080872ad212641c7934f060a30e4011812d295a0792069c16504ae0024006801317ae005c0d18243246d005e5eb94e700b6005c074901b01a503a600680b7829e03aa056c19f15fd01f61948b5e802f23a455b8abd14fa337c5ac8afd16e602dc5b88b75278a34d413e806302aa08ea009c001010e084431f85d90cf619dc2478029187207545518a368013024400480e9020e00043e7858d0c8a005c278847d015a00341838d87002601f404d8c97156e1db2083c001001a0c1c6c3888f015e05444748ab700062cba004c0e900020594119888f02ea044c2ca8b370f2a041c0508b350d3e002480d8eab150a2cec51f84fd11462cc2004c88f0faa5b7434f81ab00122cb20bac00102ca08cc057811302d7016c06d40e981d20242098c0012336214a074c00102620d7c00b87cf255e214a03ec001015a00341838d87002603a403e4151800200341838d8701d2252a0a7c0010296053a075c001001a052c1838a9d01d605420aad72f0eed04c600087cf06be005c95781650466095c006830706ea016c08980f702aa0284098958104da54941d38913159a2b1c52c8a4116622cd449490d50b263b148fd841713ed05561c78acd1a2a1db207bc001001a052c0a78001001a052c1838a9d01ee05468a292091cea3444208866d02ba1fcc3fa85170fde032c0f9414f84d252b4393934f105a0fa2089c00102ca08cc59740f7800200349a78589001a052c416850f117a366c33640eb874e5e8a06ccc9719be030a067c0010b5e0f3c1838238806b016c4af401396ea1e545b9400d801a00d40098bd6816f06c45ac4013801a00d400986e881670b541aa82d68027000411780b7002602cc4a28035129602440098b3d166e2054168805c816f000452680b381420004009822f024102c63cc954080ef2bf41ab8ae0808b0a7c16582a10d4602c41714035806a00340b2901c806b00040098035008a01dc0488b3d009a036402ad395166d0116000800d008a02cc0488013167a00d402a8b37102a02dc4878acd1a2a55f49a140b7800205ac0a740b38562000202ece8511d100ee00085150cea19c401d866c808b000401a82b9008a5b74009841501222cd459b805d165e507405893951711017604880452dba00d40098415283a03ac6d08001059219dc6694045800200d400984150122017407b941d034a2adc022809480bb00043de84b717d218940b5884724fe5094366403580260484000833d18b2126c2a180f480270034009805d006a2f5c37480ad80021edcbf581751f26062201ac01300ba00345eb86e90142605a009c001001a05fc02e81ad000201740598035001a0d0c0098b35015a192c05b8877019d02de0068b3501222cbc59b96dd111e406c1c78acd15a228d45308b2b16762b6c38280b728722cc2067c00105da1edc2988c59019e044c258909f0f1208b4a17411380020bb43db853118b21c7c0db80b30226402455d84cf045a23041a095cd1f25044e0008c59030a50ba067c00105da1edc2988c590e3e02ccac48131255e24c488c8039005205ec65f80cf09621fe425088b109e1033e27788b1152d032e8bc8000815b00040db82ed0f6e25b402980ad18b21b34669851100a223542588155091e22ac3c584eb04e208b42f292eb068102b62c488c110aa3aa433b4035800200340bf805d007a00d2049c87d0afe230201ac001001a01dc048805d01662cdc1a181b70b660bb43db88e3096e331401580f7006a2364ab98d331b0622a442a8eed19ca45640a88c0b1ab2033c1d3848d1226174c56784f30a162a2c6228092806b) (ReplayFast.packedGroup 6 0x5ba400a80c680f30024035800d02ae03cc107894500f2016404280a10c1653442c9805d156e2ad464b8cdf1ada3b1491f916d23f6020c04f40a180aa2cc2042c035016a2cba03cc06b001a055c079820f00e710b402c406b80f201cc035816500b501e610d8079006a00340ab81f300aa002416582a102ca002403994d1156e337c8b6806b0c16017464b923f156a35b42c9938d1d8a47ec041d00b2c1101e601a800d02ae07cc039806b00aa05940048b6716f22ed45c482ab29a2017455b8abd074e0f041e18a7d043a3c2c11d8bac80d7015411c800902ca08f44c48bd700b2207402a8ab7192e337c0b280092d522cbc598860b2dd21ad42c9801502a501660048b3c80ab00d400480550236015400480590436017a02cc05902ca01ac02dcbd71ce5016602d805900a9016e004806b00b6017e058815a80b700340b2803500aa200402d808300d62f5c4b58b2f0502017c0b28b2d078601d68cc807880bf0154395805e80d7086c02a405b8c5e055c35c867110a6067c0fb81090c0206b4a9280c9041a097c2fe875b08d6076a02ac05500d602840424055810a00d4004800d1002377c96790d3208e2fec1c98038806b0594006815700b6039402a8717014e5b7403a8035246e1e440a1407581ca028c05381c32dba015402d8165001202bc40081d317ae262455b8cdf144604ec48988051036207403a8b2e814f016c02a871701ca0594004800d02ae029c01a890f0f222b340e381431a2a24148898b2e814f016c02a805990022e9202ac009128a002407280a300b25b740578055014d016602d8059014201aa02cc0a300b600244008ddf00b21c7c0508ea910aa1fe415b811e8147039402d8165001200340ab80a3171e08544878acd1a2a2624079820e842b003402d815701462e3cb6e800902ca039440081d30485028e02d80090146243c5668d1500d60284b6e941c80d705940048bd700d5028e004800d00b6016403682150b5e028c4f1421581ca0024b6e82cf283a059403e84171661039606f816501ca2f5c00488af11d62adc66f890f001a0594004805b01ca2f5c45788eb156e337c10a96dd02ae20046ef92cf2f460e9c4ce8224842b238c2d38215071d091633b867b035a0424014406d900201b46ef412382ae084446e4075815e329c091802112ea28844c6894700e9090e5eb82431311016e11e823902ca2f5c02d8073847a01ca02dc8eb00b6090e55b8cdf02ca00245968b35167a10c49ce900b275204ca11ec21b010908e606f808580120482000c0850001022e0458000800f001c00041a98352000211bc605000108d61a780008467157c000423186da0002117c41d000106360c68000845b10f4000422b98220002113c767000108968f5800084470cbc00042219ace000210ed6ab0001086e117800080a7014c000421788320002028c051000108563768000841f4f740004127824e0002106c2450001082e93f8000840f1a4c00042018f660002066c3090001007600e80cc83fb188c00041f7a45200020fac895000107ce6c3800083e3311c00041efa3ce00020f4c4e30001079641a800083c7178c00041e1870e00020efc9ef000107763788000801f003c00041db84de00020ecc9a700010136026800083af451400041d592da00020e9c93d000107464458000839f1b340004041808200020e6c5f30001072e31c8000838f488400041bfad8600020dec01d249d06e68cd8000836f22e400041b1abe600020d6cc39000106ae1b78000834b3fbc00041a3803a538a0cfd34f000106269a88000830b2ac400041839dce00020c0ce75000105fe64c800082fb356c000417b9ab20002044c089000105d6600800082d70cfc0004163867600020abc307000101d600e807482ab0f5c000415187b20002089c3cf0001044619a800082130784000410783aa0002081c1df000103fe0e8800081fb0d6400040f386be0002072c00102ca08ca071c78700450026004809081af00042d78257060e1c640a5923301fe18843b987f30cd9021e00083070e32080cb618766810700040439569132a127c7bd402380460002017cb85005e164c8fd402f970a2dd45d9859319020da2011c14f153a3ac2004c001001a0594004802f0c8a163401180010f8208bc38b819d139659d49a7802901060c2408080d710ee22e206bc0010e2e59d49a787c1033a031445c4023845e01cc01140c5800220a438c9233106a581201fc01d0b2a00341ba8ab71a2a325c66f8a23121e244c9d49199050200fa054cafd0f3a2dd2011c00100460024117816517ae037c44780af11d62adc0548b2f1296000a054c00102ca00241178bd7004600bc06f872b111e035c597805f803a23ac55b8a2319be325c68a8165015e00341ba8595121e244c1408b2d23324ea4023803f9a1e408c98686090a5a149c2e59261007e41b2023c8eb156e337c9d49199121e244c1408595192e288c006837507fe2ce46f180c4804700040068009005e011c0b487870b1a1b44117816517ae1f0406f80af060e017c07288ed156e2ad45608b2f19be259c96f93a901c6249c42a81570cea008c425871b0e3a230455180a905de0acc15783a481cb0034004802f008e037c4a5405f80020034004802f008e1634368822f02ca2f5c3e080df015e0c1c4758ab7156a2b0466f8967165e)) (q (ReplayFast.packedGroup 6 0x2adc55a8cdf015610b44874043816a0014006804302ae00ec05340438e3e055c40082350cee19ec0cf83df005100d601a804300a7406c0504035911e00143af80090faa00d402688e9156a014c01081c1198a2db2029c009000a00d4026800d008602da01ac00d000a010c01a8041008b1c7c43b86611329010612b871f001a00243da831706e6010201ac043002a00340ab80050076223c0049617166e05bc55f8a6100121ba459680ed0b1e46640318bbc802b003400a8034808700140048045009a23a455b8cdf071e00240028045009a23a455a888f0ebe00343ea871f10ee198402a804310a600840e08b6c80870154004805300321f540028045082a0034021864b0296016e0ba89312bc10156662800480a71f540048005008a013459780210161011600280f100a60154b6e804480ab001400b811911d1014600681130012055c3db81cf05da075404980512bc2250c039839e80a7003400280090e3e21dc029901d025e1984118861d2bc2085c044816c80771c7c47185a7040e089a00bc1412db9004e0048b930042250440a806a80170024006837500ee09cc5ba40058016406c0028009203a39ca005c1210faa0014004800b0026212400b81c311d2008455b8ab515c22dcc5ba8afd16da5d140d94017801a052c0348017001a053c54e814b02260152009c00b0faa0014004805b0c5a57ac55b8abd14fa0194289896b050200ec0108b5900262dca01dc005001218b44b58513050257ac55b8abd14fa06bc1e1806b007601c6004815880d70024bee4065801a052c032806990a6055413181d680cb016c00bc00b000a005a02dc00500b6002480e95ea80b7003408980050faa002c20a80cf0086066c4a180af0012055c55b8cdf121e01c42c6862b29d600e403486ff08a6398422281cc8087002444488e9004234540bb4041905a072a01dd199047500d60ab86770296067c01a81d68017002c002800906e618b400681570a2625ac40083a7045e3d8ca928035af1a06aa016c6770296067c0eb82630149002e0048005001a4074057811302ae00b43c38fed006653ac01c851310021874040800f0466061410b978d00161fec2ad95e48067044c0f4840b0bbd00b60028009001a4074af58d15082a0dd4067851312d620041028043103e068c08b8305004e14d429f935303f900862ca800d06ea23a405197a31d4a2adc1e183c1192e337c5119297121e14b4010895b1442268c930845b02790016002901b00760282002c1210076002401a804110921f54104800d111e016c05b8009109223a455b8abd14fa288c66f8c97156a00341ba806b03864a5c489809f00664ea41e085c5121e019429683f3261a00844ad8005196248b451089a3005a155404b40418242176c3ea803b006a0824004888f00821ba4b0b8ab7157a325c66f8a2314fa016c2ca8913121e0a04059800301464a5c04d93a900ca14b4986867312ea48b4398848303422854292876b167102ce02d8009035e1864574822915d5016e0048ae116b22dcc02d8b74812f14040a44041801a00ec01a80090262053c44480ea807700d40048041109200ec022c09711d100ee00680af001200d40208849165e03f420a815711d2028c0bc80b1008a064c429803b2bc2002a051c8e9156e337c051890e8163003400480fd022605e40a58055863a4fcc0ba404180820484775901b006a002459b8b39121e2b345378a7b1a2a1cec474847d0c0e087c4444041801a00d459780fd0226055c02a80410b2a243c5638121241e063c59a40af8812099c1004055806a2cbc20a800910020104051861900aa4fea051c595001a0dd447497a31d4a2adc140852d01b101569568888808300340678120806b028c006804100aa00d44ca80a7adba257a02ac12100aa028e01a80a1801202163748e7280ab00d400681f1037601547758b371baa1cf201ac035111e048203cc041042d00d601a8b3c80b70d541144035a036002401a805b00f21ba2035c00915be2d6c30988e9157a2ad453e8d6d0109016e00480550dd100d601a901b0faa08244758abd156a29f46b6806b00f2027c02d8084813f00240868194810b0024006837515be2d845ad8b631bc64f5c30980c080f3406c00681b9024e07c410b8787044501ce799817a80d7406c02a8b3904122cb402dc229166d016630d80f880ab169c00681b902ae044c07e8127039e085c117822d09261434ad34035a0360824004800d002a2ed45d68035016608a45b3403582ae19dc0e74015801a06e433b80a4801302440b28009001a055c02a806b00b21e4401a801500b61c5c0e38bf11311005601a80590f220054035805502ca0024057800d02ae200402d8717038e050c3aa8989023a11f455b813b0f4a3a5c57e405b80b200244a2403580b200d4004800d02ae07cc06f88ae80b3016402d80a110d22cba02dc059006a0594006815703e6016a02cc059103a200400a806b00aa0594004808500f20284355807303a62f5c4c48925156e219466f93a901dd021602c8815002a01ac02a80350012003436e871f166e2cc47d488551d76265203cc0591036005402a8165001a0dd45ad891f16b25e8c35588910039005603c801500b2020e3d28af6802b059403c8bd71ce605940048055006a02d403c8bd713120164597881d156e325c66f80a10c16) (q (ReplayFast.packedGroup 6 0xbc0058005003a03ec002800d02ae2e3c4758ab5156e337c5968b3b1b922cc47858b2f27523b14034402f801600340028157171e105400e800911d6074455e8aa1156e337c64b837500b200bc59e8b2f22da2cc4b748b3b1eee21649cc81bc805f002c00281690016001402c800d02ae2e3c20a80e111d5009e01681a2803b0014005802f0faa00240e8875f11d6003401d8027009200740338d1f0f56088443b82b7091625fc062401d91d62adc66f8c97001a0dd40d3804716b22d6c489801d121d011e6c4804680930014475800b0076009c00481d1165a36248628b3d008f4e7403a4027805e00240e8800d008e01b403b8373004e214c55f8a61156e337c64b8b3d00fa402c9ce8049278a10840b8813280fb01f45ac407782ae040c0e981b123f901b6006800902ae01b41b9802700ee01e60a88089045501de33b802880db037440081d2808f1c5c3d582211052008412b831680770014005800d001223ac0e88ab719be325c1ba8415006200ec59e81a700b2011c5974059801603ec002403b801a04bc11a403182ae04fc38b8d1f0f5620a443b82b7091608d43fb87891f322fac2b1402f801a00240ab92a700763e940a281a5037e09a40ff837303d200e40898d51295a04a4066400b801604ac0058005001a055c01787871d5e1d1c01840479226243c14080c28063055c54e81bf04d2080c0fc80310306067ca92402f8faa002c4758ab7000a1cac017806d00b201dc5968b391916011c597407799be325c0048b6716f225049d480739226243c05e809a80db00bc00588eb156e337c004800d06ea105402c8b2f1226243c02e916d034600b456d405d801225040294059800a00bc0058147017100be0058005001a16bcb54869b167a016401783fb0959016638c850f10660c6c9a9866d1d262a8a01ac0092d7900c638c883307d100be0cf815703020e7408297a48017002c018803500b20024b3888eb156e16ec55a8d6d19be2cb40178b3b11d6372455b8cdf27522af453e870b210a3484200806880b300c400480352ce2002c4758ab719be325c002800d02ae1e1c011891300b24a5a01ac031001623ac002803500b901a64be82411ce501764758ab719be2cb49d48b3b1b922ce455e8a7d00d101661d38061045500fe2dd8009035e014a01ac5bb111e2adc66f8c970e56002400681570442080c0df85b3006a244c1d3822b00c2043c94b839f0c3206bc1fd803e806b20a438c92330442052c01080d70ee619b429a819e80632cbc002805d006a002c01883470012397422080591e0a4532018c00500ba00d4005834711d62b044b38d152dba3974039803117662e7cae78b331b920fbc9e281731e1a239c60d403191d601cc55f96dd001a2b044b38a61157a29f455b8a8719be0dd469a806d17022e848a68f0b20a61c2c6f98a331d5600c44ae8813139a2884bd3407380120c44575405d80160014004800d165e01ac02e8373004e26540394027804e04240c4407380120034002806b027101b669a81730c2d01ae08187c3046e079c4258089035901a610c8bf080b32bac5768f4915cd00d600588eb157a29f400480050442006438c8829001a0dcc8628b750f8205340c581e5033e07d4014400b91d6002c59c8005001a060c20a8abd14fa0dd4192400b8016003420a888f000a00d402980cf01c5014e4758ab719be325c00683750b2a244c06d8e7301362a0c027c52d0345002e002800d03061054475805300b2002c027806500c60d1c59a40658f0e048c0f18244809f1054002800d03060164005800900322784027805c80c7345407c405d81aa001202cc8eb000a014c006818306ea01740318b7500b201945b8808d0269019620a8d15001a03e40714059800a003420a88eb1a2a033c02c803716e1018e862800480bb014c0048ae100ba2784573405d8e3220a40068183082a345407c807f0f0e021a029c009001a060c00c84150c0e00d400587c1017d010e55e8a7d001200341ba8aeb063e2bb201ac009001a43144448849006e04d2016c59515050086429815502ae052c62a8852800b00140484013805a0032002c009000a010c02688e9156e0254009803500120014021804d0faa014c010807716e639f45bc405380120014021804d11d22adc66f890f0026014c004803506e618b4002800d02ae200403692cf021625ac1d395251f2e52b41318a9d02c619b409b81ea80a700340048005008601344748ab719be014a009c009000a010c02688e9156e337c1c780630012001401a8043009a1ba43ea806500262cf4596805d1b1201a2032c0050086002402688e9156e337c487800d000a019454e8063001200d402186e902ae200403692cf021625ac1d395251f2e0e7c131866d02ba214c287851701960722032c71f02ae03fc0fd97d680c700240028043009a23a455b8cdf082a2cbc051838f00ab0034029ced90469010e0298043006a1b7401a804304ee0012029c0430012014c80e81c480a70014021800d00a608440ab811301fa049c0e78079045a142c22a40018422003400488e3031a048c63f86770e42067c0004043808600d459e8b370012407473e4043808600340ab800500761f54004805500c601940424069878201d2032c1570321018e01a80050ebe002404c88e9156a10b40554055806a00143af96dd11d2) (ReplayFast.packedGroup 5 0xcc407a4023803a006c017872b000a002444780250c5a4b7c011802d006623b46f38ab70786325c66f804880670014054800900e21864092402d800a1e44004800d0e32079441496750316067c014837303e9008e00e802500360024316802f001a008c016808b001a19c40cf402d801a0014054802f0012055c069888922262adc64b8cdf1226243c1d38801006600e40028791001200340ab8061021e17340d4847d03dd008e00680050f22055c38c81e51052052c0a78021004659d40c59233153a095c905802905de065c0658fbb12a90096012802f02060074004800d02ae00b4374816b00c200dc2ca8035194d00de00d8b2e804b00bc00d8025001a0884081801d000a1e4400481570b1a00b40b5810f241206044798853111a2f6a016c0050f2200340aa815100950096004801b111200bc081801d000a1e44006815723922adc64b8cdf165e244c1d3816b066207ba00ec00900360014017800d0306017c016803b006e21240548595004a007420a837511da329c55b804300de325c66f809b007f244c027890e8077003408980050f2207b2016c02f00360094002800d030602a402f801d082a00241ba888911da2adc64b8cdf1226243c1408801006600b404d852d018500b6006811302ae00b401cc0cd02d62a8c08481b6805b0034089800902ae043c01681a902f900ce38d818a805b00143c8800d02ae018408885cd08fa20fa012c005005e00340c1805f02261e4438c80af03ca080c4149675037e062c01481f50066040401c8175085e061a00dc02f000a00b401d801b0426017a00dc02d007600bc002879100120034035862d25be00941a380d301ce00fc122869f1c72006a01fc08903c6212c0ec403b805e00143c88009001a055c03c81dc805b00bc00287910012003420a818300be0d1c01280d32dba019480e806301cd000e4768ab719be325c002800d0faa0084001809b1226243c016852d0e6a0a04986402f822a0012008c6250b4e00143c8800d02ae00440cf8029025a3f449048181091e10440ae80ca802318942d384990b121764503800e800b0014048400b80220032002c00b000a009e00e80090dd10076006800903064072005c0050012002c0e8801d005e016401d8047004d00ee02c803b005e007400488eb000a002c0e88ab719be325c395888f007e3624024c04900e62dda01fc03f16b1011e6c488eb156e337c0238bbb009306640da403b805e007420a80590076009e02488eb156e337c7458026809301745bc402791d62adc66f8009001a0dd45dd8aed16ee069c4898027121d00ee02c800b000a1054017800903a2223c0298b2e805f)))) (q (q (ReplayFast.packedGroup 4 0x25140024001801a00040c1801b03a6200400481d117e24722000c001002a008400480230035008601080150036000466287d5111e006c3af8009009a472455a81c10dd22cb45978ae31e0a000c59a402180420054004801b0002008e02686e90175008600a80050f220034010825701ed0056006801b00022cbc0898415001201340b380150b2a223c006815706ea007459a81610d3e28c45638a5b0db645a494b8913083e243a00ec01b0ebe23b40af8b34802b03f400080b1001a044c004815702fa058c08781a880232adc66f805500350006000801d003600143c88009001a055c37480150176181c008858d2936008c4ca808f02d6082c00781fb2ed1008e0068681033d004600d801d000a1e4400496dd005619241748010802b00740048015165a3c1456d4015803605bc59a4001803a006c004801500021ba405d80b52db90076028801b812200bc002801b003a008c02f88fd0206009c0128595025600143c88009001a3e74a8b854f0359009600d8023004e00bc002805f020623f400e8009001a009401986710cea067c0d6800700c203d48e4847d1ae900ce01780050f2207944294027800a017c017800900e21e640684025805e0014011805f0206006c47e8009001a055c4998889004e23b46f393f9156e0e9c4008c9702d6) (ReplayFast.packedGroup 3 0x6c3c8800d02ae001c1b981df0ef6004431b858d00ae526c24c819f0312058c0078107132900460008009000e18b4001801e800f000c0008005115e002400d80f1203a005c05d40038002001404e88af003600246628007009a03a4008862d000623b40568abf00fa1e8c53095af047d00460008005000e03a4004801b009a22bc04e8415203a000c476801d0021001e0008005115e006c662809d00120034009901d008a5b7400e84150081000600a8021001a040c00d81d302fe15040d680090002067c24880230582001a011c00d0206006c0e9817f0a8206b40ab820f000a1e440a281e0804303ec00d40158002)) (q (ReplayFast.packedGroup 2 0xfc2e240118012000480e888f000e006c00181d10ebe48dc4768801156e01ec7478c97155d002e00287910006006c0ce87172cea00a40038009000200640068157171e002c082864b00b5003e001800100360034018802c800f0084001c001000e002400d804d0006407405d40078002001445780090032) (q (ReplayFast.packedGroup 1 0x4004808a801700143c880030036067438b96750052045c20a800b002200f400381c30012000480e801b00060744006837511da2adc64b8cdf165e) (ReplayFast.packedGroup 0 0x32b8091000200140418b3d0016003c001801b0e2e59d4006819f000e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h58 h59 h61 h63 h64 h91 h100 h110 h122 h125 h127 h191
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z945 u67 67) u91 91),Z3616,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u63 Z1544 63),Z2220⟩,⟨⟨Z457,Z2844,Z457,Z457⟩,⟨(R u6 Z1077 6),Z3793,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1699,(R u110 Z2366 110)⟩,⟨⟨Z612,(R Z3099 u122 122),Z612,Z612⟩,⟨(R u57 Z1234 57),Z4039,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),Z2488⟩,⟨⟨Z772,Z3385,Z772,Z772⟩,⟨Z1440,Z4124,Z1440,Z1440⟩,(R u100 Z2042 100),Z2639⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2771,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z974,Z3670,Z974,Z974⟩,Z1601,(R Z2247 u36 36)⟩,⟨⟨Z504,Z2887,Z504,Z504⟩,⟨(R u7 Z1120 7),Z3829,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1744 u66 66),Z2386⟩,⟨⟨(R u6 Z647 6),(R (R Z3206 u122 122) u125 125),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1291 u58 58),Z4057,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R u121 Z2528 121)⟩,⟨⟨(R u1 Z806 1),Z3445,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1478 u125 125),Z4142,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2081 57),Z2660⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2793,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z994,Z3719,Z994,Z994⟩,Z1628,Z2265⟩,⟨⟨Z552,Z2908,Z552,Z552⟩,⟨(R u71 Z1156 71),Z3864,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1798 u67 67),Z2415⟩,⟨⟨(R u7 Z694 7),Z3309,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1321 u122 122),(R (R Z4075 u27 27) u91 91),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),(R Z2566 u58 58)⟩,⟨⟨Z854,Z3510,Z854,Z854⟩,⟨Z1496,Z4162,Z1496,Z1496⟩,Z2126,(R u100 Z2685 100)⟩⟩,⟨⟨⟨Z421,Z2813,Z421,Z421⟩,⟨Z1037,Z3762,Z1037,Z1037⟩,(R u1 Z1653 1),(R u110 Z2307 110)⟩,⟨⟨Z574,(R u121 Z3028 121),Z574,Z574⟩,⟨Z1194,Z4021,Z1194,Z1194⟩,(R u100 Z1842 100),(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3333,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1416,Z4095,Z1416,Z1416⟩,(R u71 Z1994 71),Z2595⟩,⟨⟨Z889,Z3568,Z889,Z889⟩,Z1518,Z2181,Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3632,Z951,Z951⟩,Z1562,Z2224⟩,⟨⟨Z466,(R Z2856 u127 127),Z466,Z466⟩,⟨(R u70 Z1093 70),Z3805,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1716 u2 2) u36 36),(R u110 Z2371 110)⟩,⟨⟨Z619,Z3103,Z619,Z619⟩,⟨(R u121 Z1251 121),Z4043,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1881,(R u57 Z2497 57)⟩,⟨⟨Z781,Z3408,Z781,Z781⟩,⟨(R Z1452 u61 61),Z4128,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u100 Z2049 100),Z2643⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2780,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z978,Z3691,Z978,Z978⟩,(R Z1613 u64 64),Z2253⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z2892,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u7 Z1127 7),Z3835,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1768 u3 3) u36 36),(R u63 Z2392 63)⟩,⟨⟨(R u70 Z664 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1295 u58 58),Z4061,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),Z2537⟩,⟨⟨(R u65 Z824 65),Z3469,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1482,Z4147,Z1482,Z1482⟩,(R u121 Z2096 121),(R Z2672 u36 36)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2800,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1001,Z3725,Z1001,Z1001⟩,Z1633,(R u100 Z2269 100)⟩,⟨⟨Z556,(R u57 Z2926 57),Z556,Z556⟩,⟨Z1170,Z3874,Z1170,Z1170⟩,(R u100 Z1829 100),(R Z2431 u127 127)⟩,⟨⟨(R u7 Z701 7),(R Z3313 u127 127),(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1388,Z4081,Z1388,Z1388⟩,(R u7 Z1965 7),Z2574⟩,⟨⟨Z863,Z3519,Z863,Z863⟩,Z1502,(R Z2141 u58 58),(R u100 Z2689 100)⟩⟩,⟨⟨⟨Z428,Z2818,Z428,Z428⟩,⟨Z1048,Z3769,Z1048,Z1048⟩,Z1661,Z2315⟩,⟨⟨Z578,(R (R (R Z3073 u58 58) u59 59) u64 64),Z578,Z578⟩,⟨Z1202,Z4025,Z1202,Z1202⟩,(R u100 Z1847 100),Z2466⟩,⟨⟨Z746,Z3341,Z746,Z746⟩,⟨Z1420,Z4099,Z1420,Z1420⟩,(R u71 Z2002 71),(R Z2616 u59 59)⟩,⟨⟨(R Z896 u66 66),Z3591,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1523,(R Z2194 u59 59),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2761,Z141,Z141⟩,⟨Z962,Z3642,Z962,Z962⟩,(R (R Z1585 u91 91) u127 127),Z2230⟩,⟨⟨(R Z473 u66 66),Z2860,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1100 70),Z3816,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1722 100),(R u110 Z2377 110)⟩,⟨⟨(R Z628 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1263 u91 91),(R (R Z4048 u27 27) u91 91),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1889,(R u57 Z2505 57)⟩,⟨⟨(R Z789 u72 72),Z3422,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1456,Z4133,Z1456,Z1456⟩,Z2064,Z2647⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2784,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z982,Z3707,Z982,Z982⟩,Z1619,(R u100 Z2257 100)⟩,⟨⟨Z528,Z2899,Z528,Z528⟩,⟨(R u71 Z1142 71),Z3841,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1775 100),(R u63 Z2398 63)⟩,⟨⟨(R u70 Z673 70),Z3301,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1306,(R (R Z4067 u27 27) u91 91),Z1306,Z1306⟩,(R u70 Z1935 70),Z2547⟩,⟨⟨(R u65 Z832 65),Z3483,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1486,Z4151,Z1486,Z1486⟩,(R u121 Z2104 121),Z2677⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2804,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1009,Z3735,Z1009,Z1009⟩,Z1637,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z561,(R u121 Z2936 121),Z561,Z561⟩,⟨Z1178,Z3878,Z1178,Z1178⟩,(R u100 Z1833 100),Z2435⟩,⟨⟨(R u71 Z717 71),Z3318,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1392,Z4085,Z1392,Z1392⟩,(R u7 Z1973 7),Z2583⟩,⟨⟨Z873,Z3546,Z873,Z873⟩,Z1509,Z2152,(R u100 Z2693 100)⟩⟩,⟨⟨⟨Z437,(R u63 Z2823 63),Z437,Z437⟩,⟨(R Z1056 u69 69),Z3780,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),(R u110 Z2357 110)⟩,⟨⟨Z596,(R (R Z3078 u58 58) u64 64),Z596,Z596⟩,⟨(R Z1212 u72 72),Z4029,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u100 Z1851 100),Z2471⟩,⟨⟨Z755,Z3372,Z755,Z755⟩,⟨(R Z1425 u91 91),Z4115,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2011,Z2623⟩,⟨⟨Z905,Z3602,Z905,Z905⟩,Z1529,Z2201,Z2738⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2766,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z967,Z3661,Z967,Z967⟩,Z1590,Z2239⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R Z2881 u64 64),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1110,Z3824,Z1110,Z1110⟩,(R u100 Z1730 100),(R u110 Z2381 110)⟩,⟨⟨(R u6 Z635 6),(R u110 Z3198 110),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1277,Z4053,Z1277,Z1277⟩,(R Z1900 u69 69),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z798 1),Z3437,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1468,Z4137,Z1468,Z1468⟩,(R u57 Z2074 57),Z2652⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2788,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z990,Z3713,Z990,Z990⟩,Z1624,Z2261⟩,⟨⟨Z540,Z2904,Z540,Z540⟩,⟨(R u71 Z1150 71),Z3860,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1783,Z2409⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3305,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨(R Z1317 u122 122),(R (R Z4071 u27 27) u91 91),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1944 70),Z2560⟩,⟨⟨Z840,Z3500,Z840,Z840⟩,⟨Z1491,Z4156,Z1491,Z1491⟩,Z2112,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u63 Z2808 63),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1028 u5 5),Z3757,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1644 1),(R Z2302 u61 61)⟩,⟨⟨Z566,(R u121 Z2943 121),Z566,Z566⟩,⟨(R Z1187 u8 8),Z4016,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u100 Z1837 100),(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3323,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1412,Z4091,Z1412,Z1412⟩,(R u7 Z1978 7),(R Z2591 u122 122)⟩,⟨⟨Z880,Z3555,Z880,Z880⟩,Z1513,(R Z2167 u122 122),Z2703⟩⟩,⟨⟨⟨Z448,Z2835,Z448,Z448⟩,⟨(R u6 Z1069 6),Z3786,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1685 65),(R u110 Z2361 110)⟩,⟨⟨(R Z606 u5 5),Z3087,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1216,Z4034,Z1216,Z1216⟩,Z1860,(R u110 Z2476 110)⟩,⟨⟨(R Z763 u8 8),Z3378,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1430,Z4119,Z1430,Z1430⟩,(R (R Z2033 u8 8) u36 36),Z2629⟩,⟨⟨Z925,Z3611,Z925,Z925⟩,Z1533,Z2216,(R Z2748 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z948 u67 67) u91 91),Z3619,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u63 Z1549 63),Z2221⟩,⟨⟨Z459,Z2845,Z459,Z459⟩,⟨(R u70 Z1086 70),Z3799,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R u110 Z2367 110)⟩,⟨⟨Z613,(R Z3100 u122 122),Z613,Z613⟩,⟨(R u57 Z1235 57),Z4040,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1876 u5 5),(R u57 Z2490 57)⟩,⟨⟨Z775,Z3386,Z775,Z775⟩,⟨Z1442,Z4125,Z1442,Z1442⟩,(R u100 Z2043 100),Z2640⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2776,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3675,Z975,Z975⟩,(R Z1609 u64 64),(R Z2248 u36 36)⟩,⟨⟨Z507,Z2888,Z507,Z507⟩,⟨(R u7 Z1122 7),Z3830,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R u63 Z2388 63)⟩,⟨⟨(R u6 Z650 6),(R u63 Z3231 63),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1292 u58 58),Z4058,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z811 1),Z3446,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1479 u125 125),Z4143,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u57 Z2083 57),Z2662⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2794,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z998,Z3721,Z998,Z998⟩,Z1629,(R u100 Z2266 100)⟩,⟨⟨Z553,Z2909,Z553,Z553⟩,⟨Z1158,Z3866,Z1158,Z1158⟩,(R u100 Z1826 100),Z2419⟩,⟨⟨(R u7 Z695 7),Z3310,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1375,Z4077,Z1375,Z1375⟩,(R u110 (R u70 Z1951 70) 110),(R Z2567 u58 58)⟩,⟨⟨Z856,Z3512,Z856,Z856⟩,⟨Z1497,Z4163,Z1497,Z1497⟩,Z2132,Z2686⟩⟩,⟨⟨⟨Z424,(R u63 Z2814 63),Z424,Z424⟩,⟨Z1039,Z3763,Z1039,Z1039⟩,(R u1 Z1655 1),(R u110 Z2309 110)⟩,⟨⟨Z575,(R u121 Z3039 121),Z575,Z575⟩,⟨Z1196,Z4022,Z1196,Z1196⟩,(R u100 Z1844 100),(R u110 Z2462 110)⟩,⟨⟨Z735,Z3335,Z735,Z735⟩,⟨Z1417,Z4096,Z1417,Z1417⟩,(R u71 Z1997 71),Z2600⟩,⟨⟨(R Z892 u66 66),Z3569,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1519,Z2188,(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z3633,Z952,Z952⟩,Z1563,Z2226⟩,⟨⟨(R Z468 u66 66),(R Z2857 u127 127),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1095 70),Z3806,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1717 u2 2) u36 36),(R u110 Z2372 110)⟩,⟨⟨Z622,(R Z3104 u122 122),Z622,Z622⟩,⟨(R u121 Z1252 121),Z4044,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,(R u57 Z2499 57)⟩,⟨⟨Z784,Z3412,Z784,Z784⟩,⟨(R Z1453 u61 61),Z4129,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2051,Z2644⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2781,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,Z3696,Z979,Z979⟩,Z1614,(R u100 Z2254 100)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z2893,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u7 Z1129 7),Z3837,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1769 u3 3) u36 36),(R u63 Z2394 63)⟩,⟨⟨(R u70 Z667 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1300,(R (R Z4063 u27 27) u91 91),Z1300,Z1300⟩,(R u6 Z1921 6),Z2541⟩,⟨⟨(R u65 Z826 65),Z3470,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1483,Z4148,Z1483,Z1483⟩,(R u121 Z2098 121),Z2674⟩⟩,⟨⟨⟨Z391,Z2801,Z391,Z391⟩,⟨Z1002,Z3727,Z1002,Z1002⟩,Z1634,Z2272⟩,⟨⟨Z557,(R u57 Z2927 57),Z557,Z557⟩,⟨Z1172,Z3875,Z1172,Z1172⟩,(R u100 Z1830 100),(R Z2432 u127 127)⟩,⟨⟨(R u7 Z703 7),(R Z3314 u127 127),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,Z4082,Z1389,Z1389⟩,(R u7 Z1967 7),Z2577⟩,⟨⟨(R Z866 u2 2),Z3522,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1505,(R (R Z2142 u46 46) u58 58),(R u100 Z2690 100)⟩⟩,⟨⟨⟨Z431,Z2819,Z431,Z431⟩,⟨(R Z1051 u69 69),Z3775,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2320⟩,⟨⟨Z579,(R (R (R Z3074 u58 58) u59 59) u64 64),Z579,Z579⟩,⟨Z1204,Z4026,Z1204,Z1204⟩,(R u100 Z1848 100),Z2468⟩,⟨⟨Z749,Z3351,Z749,Z749⟩,⟨Z1421,Z4100,Z1421,Z1421⟩,(R u71 Z2003 71),(R Z2618 u59 59)⟩,⟨⟨(R Z897 u66 66),Z3593,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1525,(R Z2195 u59 59),Z2729⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2762,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z963,Z3644,Z963,Z963⟩,(R (R Z1586 u91 91) u127 127),Z2233⟩,⟨⟨Z474,Z2862,Z474,Z474⟩,⟨(R u70 Z1102 70),Z3817,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,(R u110 Z2378 110)⟩,⟨⟨(R Z630 u69 69),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1269,Z4049,Z1269,Z1269⟩,Z1890,(R u57 Z2506 57)⟩,⟨⟨(R Z791 u72 72),Z3425,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1457,Z4134,Z1457,Z1457⟩,(R u57 Z2067 57),Z2648⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2785,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z985,Z3708,Z985,Z985⟩,Z1620,(R u100 Z2258 100)⟩,⟨⟨Z532,Z2900,Z532,Z532⟩,⟨(R u71 Z1144 71),Z3854,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1777 100),(R u63 Z2399 63)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3302,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1307,(R (R Z4068 u27 27) u91 91),Z1307,Z1307⟩,(R u70 Z1938 70),Z2551⟩,⟨⟨(R u65 Z834 65),Z3486,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1487,Z4153,Z1487,Z1487⟩,(R u121 Z2106 121),Z2678⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2805,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1022,Z3737,Z1022,Z1022⟩,Z1638,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z563,(R u121 Z2937 121),Z563,Z563⟩,⟨Z1181,Z3879,Z1181,Z1181⟩,(R u100 Z1834 100),Z2440⟩,⟨⟨(R u71 Z720 71),Z3319,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1393,Z4086,Z1393,Z1393⟩,(R u7 Z1974 7),Z2586⟩,⟨⟨Z875,Z3547,Z875,Z875⟩,Z1510,(R u110 Z2154 110),Z2695⟩⟩,⟨⟨⟨Z440,(R u63 Z2824 63),Z440,Z440⟩,⟨Z1057,Z3782,Z1057,Z1057⟩,(R u65 Z1679 65),(R u110 Z2358 110)⟩,⟨⟨Z599,Z3083,Z599,Z599⟩,⟨(R Z1213 u72 72),Z4030,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1852,(R u110 Z2472 110)⟩,⟨⟨Z758,Z3373,Z758,Z758⟩,⟨(R Z1426 u91 91),Z4116,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2013,Z2625⟩,⟨⟨Z911,Z3606,Z911,Z911⟩,Z1530,Z2203,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2767,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z969,Z3663,Z969,Z969⟩,Z1593,Z2242⟩,⟨⟨(R Z496 u3 3),(R Z2883 u64 64),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1113 7),Z3826,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1731 100),Z2382⟩,⟨⟨(R u6 Z638 6),Z3199,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1281,Z4054,Z1281,Z1281⟩,(R Z1901 u69 69),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z800 1),Z3439,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1471,Z4138,Z1471,Z1471⟩,(R u57 Z2076 57),Z2654⟩⟩,⟨⟨⟨Z368,Z2790,Z368,Z368⟩,⟨Z991,Z3715,Z991,Z991⟩,Z1625,Z2262⟩,⟨⟨Z542,Z2905,Z542,Z542⟩,⟨(R u71 Z1152 71),Z3861,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1784,Z2410⟩,⟨⟨Z686,Z3306,Z686,Z686⟩,⟨(R Z1318 u122 122),(R (R Z4072 u27 27) u91 91),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u110 (R u70 Z1946 70) 110),(R Z2562 u58 58)⟩,⟨⟨Z845,Z3501,Z845,Z845⟩,⟨Z1492,Z4158,Z1492,Z1492⟩,Z2117,Z2682⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2809,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1032,Z3758,Z1032,Z1032⟩,(R u1 Z1647 1),(R u110 Z2303 110)⟩,⟨⟨Z567,(R u121 Z2944 121),Z567,Z567⟩,⟨Z1190,(R (R Z4017 u27 27) u91 91),Z1190,Z1190⟩,(R u100 Z1838 100),(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3327,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1413,Z4092,Z1413,Z1413⟩,(R u71 Z1988 71),(R Z2592 u122 122)⟩,⟨⟨Z882,Z3563,Z882,Z882⟩,Z1514,Z2170,Z2706⟩⟩,⟨⟨⟨Z450,Z2836,Z450,Z450⟩,⟨(R u6 Z1071 6),Z3787,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1687,(R u110 Z2362 110)⟩,⟨⟨Z607,Z3088,Z607,Z607⟩,⟨(R u57 Z1223 57),Z4035,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1866,(R u110 Z2477 110)⟩,⟨⟨Z768,Z3380,Z768,Z768⟩,⟨Z1431,Z4120,Z1431,Z1431⟩,(R (R Z2034 u8 8) u36 36),Z2636⟩,⟨⟨Z928,Z3613,Z928,Z928⟩,Z1534,Z2217,(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2755,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z949 u67 67) u91 91),Z3620,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u63 Z1550 63),Z2222⟩,⟨⟨Z460,(R Z2853 u127 127),Z460,Z460⟩,⟨(R u70 Z1089 70),Z3801,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u110 Z2368 110)⟩,⟨⟨Z616,(R Z3101 u122 122),Z616,Z616⟩,⟨(R Z1237 u27 27),Z4041,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1879,(R u57 Z2493 57)⟩,⟨⟨Z777,Z3388,Z777,Z777⟩,⟨(R Z1450 u61 61),Z4126,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2045,Z2641⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2777,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3689,Z976,Z976⟩,(R Z1610 u64 64),(R u100 Z2251 100)⟩,⟨⟨Z513,Z2889,Z513,Z513⟩,⟨(R u7 Z1124 7),Z3831,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,Z2389⟩,⟨⟨(R Z656 u46 46),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R Z1293 u58 58),Z4059,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),(R u121 Z2531 121)⟩,⟨⟨Z814,Z3454,Z814,Z814⟩,⟨(R Z1480 u125 125),Z4144,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2086,Z2665⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2796,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z999,Z3722,Z999,Z999⟩,Z1630,(R u100 Z2267 100)⟩,⟨⟨Z554,Z2910,Z554,Z554⟩,⟨Z1163,Z3868,Z1163,Z1163⟩,(R u100 Z1827 100),Z2421⟩,⟨⟨(R u7 Z697 7),(R Z3311 u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1386,Z4079,Z1386,Z1386⟩,Z1958,Z2568⟩,⟨⟨Z858,Z3515,Z858,Z858⟩,⟨Z1499,Z4165,Z1499,Z1499⟩,(R (R Z2138 u46 46) u58 58),(R u100 Z2687 100)⟩⟩,⟨⟨⟨Z425,(R u63 Z2815 63),Z425,Z425⟩,⟨Z1041,Z3764,Z1041,Z1041⟩,(R u1 Z1656 1),(R u110 Z2311 110)⟩,⟨⟨Z576,(R (R Z3050 u91 91) u127 127),Z576,Z576⟩,⟨Z1198,Z4023,Z1198,Z1198⟩,(R u100 Z1845 100),(R u110 Z2463 110)⟩,⟨⟨Z739,Z3337,Z739,Z739⟩,⟨Z1418,Z4097,Z1418,Z1418⟩,(R u71 Z1999 71),Z2606⟩,⟨⟨(R Z894 u66 66),Z3570,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1520,(R Z2191 u59 59),(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z953,Z3635,Z953,Z953⟩,(R (R Z1582 u91 91) u127 127),Z2227⟩,⟨⟨(R Z469 u66 66),(R Z2858 u127 127),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1097 70),Z3810,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1720 100),(R u110 Z2374 110)⟩,⟨⟨Z625,Z3158,Z625,Z625⟩,⟨(R u121 Z1260 121),Z4045,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1884,(R u57 Z2502 57)⟩,⟨⟨(R Z786 u72 72),Z3415,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R Z1454 u61 61),Z4130,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u100 Z2054 100),Z2645⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2782,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z980,Z3697,Z980,Z980⟩,Z1617,Z2255⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z2894,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u7 Z1130 7),Z3839,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1773 100),Z2395⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1301,(R (R Z4064 u27 27) u91 91),Z1301,Z1301⟩,(R u6 Z1924 6),Z2542⟩,⟨⟨(R u65 Z828 65),Z3472,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1484,Z4149,Z1484,Z1484⟩,(R u121 Z2100 121),Z2675⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2802,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1003,Z3729,Z1003,Z1003⟩,Z1635,Z2276⟩,⟨⟨Z559,(R u57 Z2928 57),Z559,Z559⟩,⟨Z1174,Z3876,Z1174,Z1174⟩,(R u100 Z1831 100),(R Z2433 u127 127)⟩,⟨⟨(R u7 Z706 7),(R Z3315 u127 127),(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4083,Z1390,Z1390⟩,(R u7 Z1968 7),Z2579⟩,⟨⟨(R Z868 u2 2),Z3524,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1506,(R (R Z2143 u46 46) u58 58),Z2691⟩⟩,⟨⟨⟨Z433,(R u63 Z2820 63),Z433,Z433⟩,⟨(R Z1053 u69 69),Z3776,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),(R Z2328 u125 125)⟩,⟨⟨Z580,(R (R (R Z3075 u58 58) u59 59) u64 64),Z580,Z580⟩,⟨Z1207,Z4027,Z1207,Z1207⟩,(R u100 Z1849 100),Z2469⟩,⟨⟨Z751,Z3352,Z751,Z751⟩,⟨(R Z1422 u91 91),Z4113,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z2004 71),(R Z2619 u59 59)⟩,⟨⟨Z898,Z3596,Z898,Z898⟩,Z1526,(R Z2196 u59 59),Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2764,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z964,Z3645,Z964,Z964⟩,Z1587,Z2235⟩,⟨⟨Z478,Z2865,Z478,Z478⟩,⟨(R u70 Z1103 70),Z3818,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,(R u110 Z2379 110)⟩,⟨⟨(R Z631 u69 69),(R (R (R Z3183 u46 46) u58 58) u61 61),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1271,Z4050,Z1271,Z1271⟩,Z1892,Z2511⟩,⟨⟨Z792,Z3427,Z792,Z792⟩,⟨Z1465,Z4135,Z1465,Z1465⟩,(R u57 Z2070 57),Z2649⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2786,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z988,Z3710,Z988,Z988⟩,Z1622,Z2259⟩,⟨⟨Z538,Z2901,Z538,Z538⟩,⟨(R u71 Z1146 71),Z3858,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1778 100),(R u63 Z2401 63)⟩,⟨⟨(R u70 Z676 70),Z3303,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1309,(R (R Z4069 u27 27) u91 91),Z1309,Z1309⟩,(R u110 (R u70 Z1940 70) 110),Z2553⟩,⟨⟨(R u65 Z835 65),Z3489,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1488,Z4154,Z1488,Z1488⟩,(R u121 Z2107 121),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2806,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1025 u5 5),Z3739,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z564,(R u121 Z2938 121),Z564,Z564⟩,⟨(R Z1184 u8 8),Z3881,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u100 Z1835 100),Z2442⟩,⟨⟨(R u71 Z721 71),Z3320,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1394,Z4087,Z1394,Z1394⟩,(R u7 Z1976 7),(R Z2588 u122 122)⟩,⟨⟨Z876,Z3550,Z876,Z876⟩,Z1511,(R u110 Z2156 110),Z2700⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2829,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1060 6),Z3783,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1681 65),(R u110 Z2359 110)⟩,⟨⟨(R Z601 u5 5),Z3084,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1214 u72 72),Z4032,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1857,(R u110 Z2473 110)⟩,⟨⟨(R Z760 u8 8),Z3375,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1428,Z4117,Z1428,Z1428⟩,Z2019,Z2626⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3608,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1531,Z2206,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2768,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3666,Z972,Z972⟩,Z1595,(R Z2244 u36 36)⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z2884 u64 64),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1116 7),Z3827,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1733 100),Z2383⟩,⟨⟨(R u6 Z641 6),(R u110 Z3200 110),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1283,Z4055,Z1283,Z1283⟩,(R Z1902 u69 69),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z802 1),Z3441,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1476 u125 125),Z4140,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u57 Z2078 57),Z2656⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2791,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z992,Z3716,Z992,Z992⟩,Z1626,(R u100 Z2263 100)⟩,⟨⟨Z550,Z2906,Z550,Z550⟩,⟨(R u71 Z1153 71),Z3862,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1786,Z2412⟩,⟨⟨(R u7 Z688 7),Z3307,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1319 u122 122),(R (R Z4073 u27 27) u91 91),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1947 70),(R Z2563 u58 58)⟩,⟨⟨Z847,Z3505,Z847,Z847⟩,⟨Z1493,Z4159,Z1493,Z1493⟩,Z2119,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u63 Z2811 63),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1034,Z3759,Z1034,Z1034⟩,(R u1 Z1649 1),(R u110 Z2304 110)⟩,⟨⟨Z569,(R (R (R u121 Z2945 121) u122 122) u125 125),Z569,Z569⟩,⟨Z1191,Z4018,Z1191,Z1191⟩,(R u100 Z1839 100),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3328,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1414,Z4093,Z1414,Z1414⟩,(R u71 Z1991 71),(R Z2593 u122 122)⟩,⟨⟨Z884,Z3564,Z884,Z884⟩,Z1516,Z2171,Z2712⟩⟩,⟨⟨⟨Z451,Z2838,Z451,Z451⟩,⟨(R u6 Z1073 6),Z3789,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,(R u110 Z2363 110)⟩,⟨⟨Z609,Z3096,Z609,Z609⟩,⟨(R u57 Z1225 57),Z4037,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,Z2481⟩,⟨⟨Z769,Z3382,Z769,Z769⟩,⟨Z1434,Z4121,Z1434,Z1434⟩,(R u100 Z2038 100),Z2637⟩,⟨⟨Z931,Z3614,Z931,Z931⟩,(R u63 Z1538 63),Z2218,(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2756,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z950 u67 67) u91 91),Z3627,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1555 u27 27),Z2223⟩,⟨⟨Z463,(R Z2854 u127 127),Z463,Z463⟩,⟨(R u70 Z1091 70),Z3803,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1715 u2 2) u36 36),(R u110 Z2369 110)⟩,⟨⟨Z618,(R Z3102 u122 122),Z618,Z618⟩,⟨(R u121 Z1249 121),Z4042,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨Z778,Z3390,Z778,Z778⟩,⟨(R Z1451 u61 61),Z4127,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u100 Z2048 100),Z2642⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2779,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3690,Z977,Z977⟩,(R Z1612 u64 64),Z2252⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z2890,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u7 Z1126 7),Z3833,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,(R u63 Z2390 63)⟩,⟨⟨(R u70 Z661 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1294 u58 58),Z4060,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z821 65),Z3456,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4145,Z1481,Z1481⟩,(R u121 Z2093 121),(R Z2668 u36 36)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2797,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1000,Z3724,Z1000,Z1000⟩,Z1631,Z2268⟩,⟨⟨Z555,Z2911,Z555,Z555⟩,⟨Z1168,Z3873,Z1168,Z1168⟩,(R u100 Z1828 100),(R Z2429 u127 127)⟩,⟨⟨(R u7 Z700 7),(R Z3312 u127 127),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1387,Z4080,Z1387,Z1387⟩,(R u7 Z1962 7),Z2570⟩,⟨⟨Z860,Z3517,Z860,Z860⟩,Z1500,(R (R Z2140 u46 46) u58 58),Z2688⟩⟩,⟨⟨⟨Z427,(R u63 Z2817 63),Z427,Z427⟩,⟨Z1045,Z3767,Z1045,Z1045⟩,(R u1 Z1659 1),Z2313⟩,⟨⟨Z577,Z3052,Z577,Z577⟩,⟨Z1200,Z4024,Z1200,Z1200⟩,(R u100 Z1846 100),(R u110 Z2464 110)⟩,⟨⟨Z745,Z3339,Z745,Z745⟩,⟨Z1419,Z4098,Z1419,Z1419⟩,(R u71 Z2000 71),(R Z2615 u59 59)⟩,⟨⟨(R Z895 u66 66),Z3589,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1522,(R Z2193 u59 59),(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2760,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z956,Z3641,Z956,Z956⟩,(R (R Z1583 u91 91) u127 127),Z2229⟩,⟨⟨(R Z472 u66 66),Z2859,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1099 70),Z3811,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1721 100),(R u110 Z2376 110)⟩,⟨⟨(R Z627 u69 69),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1261 121),Z4046,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1886,(R u57 Z2503 57)⟩,⟨⟨(R Z787 u72 72),Z3417,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1455,Z4132,Z1455,Z1455⟩,(R Z2061 u72 72),Z2646⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2783,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z3703,Z981,Z981⟩,Z1618,Z2256⟩,⟨⟨Z527,Z2896,Z527,Z527⟩,⟨(R u71 Z1139 71),Z3840,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1774 100),(R u63 Z2396 63)⟩,⟨⟨(R u70 Z670 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1303,(R (R Z4066 u27 27) u91 91),Z1303,Z1303⟩,(R Z1926 u46 46),Z2545⟩,⟨⟨(R u65 Z830 65),Z3477,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1485,Z4150,Z1485,Z1485⟩,(R u121 Z2102 121),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2803,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1004,Z3733,Z1004,Z1004⟩,Z1636,Z2287⟩,⟨⟨Z560,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z560,Z560⟩,⟨Z1176,Z3877,Z1176,Z1176⟩,(R u100 Z1832 100),(R Z2434 u127 127)⟩,⟨⟨(R u71 Z714 71),Z3317,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1391,Z4084,Z1391,Z1391⟩,(R u7 Z1971 7),Z2580⟩,⟨⟨Z872,Z3545,Z872,Z872⟩,Z1508,(R u110 Z2150 110),(R u100 Z2692 100)⟩⟩,⟨⟨⟨Z434,(R u63 Z2821 63),Z434,Z434⟩,⟨(R Z1055 u69 69),Z3778,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1675 65),(R u110 Z2356 110)⟩,⟨⟨Z590,(R (R Z3076 u58 58) u59 59),Z590,Z590⟩,⟨(R Z1210 u72 72),Z4028,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u100 Z1850 100),Z2470⟩,⟨⟨Z752,Z3353,Z752,Z752⟩,⟨(R Z1423 u91 91),Z4114,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2005,(R Z2620 u59 59)⟩,⟨⟨Z902,Z3598,Z902,Z902⟩,Z1528,Z2198,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2765,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z966,Z3651,Z966,Z966⟩,Z1588,Z2236⟩,⟨⟨Z481,(R Z2880 u64 64),Z481,Z481⟩,⟨Z1105,Z3823,Z1105,Z1105⟩,Z1727,(R u110 Z2380 110)⟩,⟨⟨Z633,(R (R (R Z3184 u46 46) u58 58) u64 64),Z633,Z633⟩,⟨Z1275,Z4052,Z1275,Z1275⟩,Z1895,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z795 1),Z3434,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1466,Z4136,Z1466,Z1466⟩,(R u57 Z2072 57),Z2651⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2787,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z989,Z3712,Z989,Z989⟩,Z1623,(R u100 Z2260 100)⟩,⟨⟨Z539,Z2903,Z539,Z539⟩,⟨(R u71 Z1148 71),Z3859,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1780 100),Z2404⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3304,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1312,(R (R Z4070 u27 27) u91 91),Z1312,Z1312⟩,(R u70 Z1941 70),Z2557⟩,⟨⟨(R u65 Z837 65),Z3491,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1490,Z4155,Z1490,Z1490⟩,(R u121 Z2109 121),Z2680⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2807,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1027 u5 5),Z3756,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z565,(R u121 Z2942 121),Z565,Z565⟩,⟨(R Z1186 u8 8),Z4015,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u100 Z1836 100),Z2444⟩,⟨⟨(R u71 Z723 71),Z3321,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1395,Z4088,Z1395,Z1395⟩,(R u7 Z1977 7),(R Z2589 u122 122)⟩,⟨⟨Z878,Z3553,Z878,Z878⟩,Z1512,(R u110 Z2161 110),Z2701⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2833,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1063 6),Z3784,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1682 65),(R u110 Z2360 110)⟩,⟨⟨(R Z602 u5 5),Z3085,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1215 u72 72),(R (R Z4033 u27 27) u91 91),(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1858,(R u110 Z2475 110)⟩,⟨⟨(R Z761 u8 8),Z3376,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1429,Z4118,Z1429,Z1429⟩,Z2025,Z2627⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3610,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1532,Z2214,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2770,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z973,Z3668,Z973,Z973⟩,Z1599,(R Z2245 u36 36)⟩,⟨⟨Z501,(R Z2885 u64 64),Z501,Z501⟩,⟨(R u7 Z1118 7),Z3828,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,(R u63 Z2385 63)⟩,⟨⟨(R u6 Z644 6),(R u110 Z3204 110),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1286,Z4056,Z1286,Z1286⟩,(R Z1903 u69 69),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z804 1),Z3443,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1477 u125 125),Z4141,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u57 Z2080 57),Z2658⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2792,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z993,Z3718,Z993,Z993⟩,Z1627,(R u100 Z2264 100)⟩,⟨⟨Z551,Z2907,Z551,Z551⟩,⟨(R u71 Z1155 71),Z3863,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1789,Z2413⟩,⟨⟨(R u7 Z691 7),Z3308,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1320 u122 122),(R (R Z4074 u27 27) u91 91),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u110 (R u70 Z1949 70) 110),(R Z2565 u58 58)⟩,⟨⟨Z849,Z3506,Z849,Z849⟩,⟨Z1494,Z4160,Z1494,Z1494⟩,Z2121,Z2684⟩⟩,⟨⟨⟨Z417,Z2812,Z417,Z417⟩,⟨Z1035,Z3760,Z1035,Z1035⟩,(R u1 Z1650 1),(R u110 Z2306 110)⟩,⟨⟨Z570,(R u121 Z3027 121),Z570,Z570⟩,⟨Z1193,Z4019,Z1193,Z1193⟩,(R u100 Z1841 100),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3331,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1415,Z4094,Z1415,Z1415⟩,(R u71 Z1993 71),Z2594⟩,⟨⟨Z886,Z3566,Z886,Z886⟩,Z1517,Z2175,Z2713⟩⟩,⟨⟨⟨Z453,Z2839,Z453,Z453⟩,⟨(R u6 Z1074 6),Z3792,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,(R u110 Z2365 110)⟩,⟨⟨Z610,Z3097,Z610,Z610⟩,⟨(R u57 Z1226 57),Z4038,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1874 u5 5),Z2486⟩,⟨⟨Z771,Z3384,Z771,Z771⟩,⟨Z1439,Z4123,Z1439,Z1439⟩,Z2040,Z2638⟩,⟨⟨Z937,Z3615,Z937,Z937⟩,(R u63 Z1543 63),Z2219,(R Z2752 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
