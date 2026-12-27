import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471392 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358904033) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 139650057355316) (lf 26940786663461) (lf 26940786663461)) (lf 14295867589) (lf 9371954918371161129118)) (node (node (lf 810733705035423890) (lf 3522851) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 7315529805) (lf 130857454854310)) (node (node (lf 837756402579759250) (lf 3424597) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947542) (lf 186923151433796) (lf 16980484301)) (node (node (lf 6644080675) (lf 3424633) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 53332555767885) (lf 1007715))) (node (node (node (lf 147339658756124) (lf 3293443) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521160359) (lf 119859250413626) (lf 128105521160359) (lf 128105521160359)) (lf 127007486173379) (lf 141302345375905)) (node (node (lf 100615582834835) (lf 3309873) (lf 100615582834835) (lf 100615582834835)) (lf 62125695688745) (lf 5436465227) (lf 132506789404901)) (node (node (lf 10537361557) (lf 3342685) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 14564384967) (lf 69826438291535)) (node (node (lf 29140078370853) (lf 3359103) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 123709890928845) (lf 140754200232120))) (node (node (node (lf 3422724115) (lf 3260685) (lf 3422724115) (lf 3422724115)) (node (lf 12550774955) (lf 2064508) (lf 12550774955) (lf 12550774955)) (lf 14027366537) (lf 59930162520133)) (node (node (lf 84122774184073) (lf 3440955) (lf 84122774184073) (lf 84122774184073)) (lf 3691405331) (lf 14966972619) (lf 16712081641)) (node (node (lf 4228112411) (lf 3391845) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 136903762026649) (lf 16040911023)) (node (node (lf 810742502202319010) (lf 125354526933016) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551833775) (lf 69825498701915) (lf 14020088513050138345532))) (node (node (node (lf 46732801122323) (lf 3211543) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 136353804124246) (lf 11611234469) (lf 11611234469)) (lf 1486230763086635074) (lf 129757741613220)) (node (node (lf 32437673615379) (lf 3342661) (lf 32437673615379) (lf 32437673615379)) (lf 11363464596172608667668) (lf 15101206733) (lf 62129722662989)) (node (node (lf 1318945) (lf 3342703) (lf 1318945) (lf 1318945)) (lf 94905178124558541550600218) (lf 14832853147) (lf 13577312604388730732592)) (node (node (lf 96218610196643) (lf 131952670539816) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 123710025195727) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 141303956250849) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 117659958689846) (lf 57727649128485) (lf 57727649128485)) (lf 1026937276964839618) (lf 53332690051153)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 14027432139) (lf 130857387475110)) (node (node (lf 1286173) (lf 3359063) (lf 1286173) (lf 1286173)) (lf 105015777091751) (lf 14564368533) (lf 132507057823917)) (node (node (lf 6644129827) (lf 3539321) (lf 6644129827) (lf 6644129827)) (lf 11658900734477227884572) (lf 68725987057693) (lf 2039929))) (node (node (node (lf 13691617436) (lf 3449251) (lf 13691617436) (lf 13691617436)) (node (lf 128105521225897) (lf 131953878499386) (lf 128105521225897) (lf 128105521225897)) (lf 14027382981) (lf 9445746397716005126304)) (node (node (lf 118209782161559) (lf 3473717) (lf 118209782161559) (lf 118209782161559)) (lf 132503030849705) (lf 5302214727) (lf 136905372803303)) (node (node (lf 12684894365) (lf 3318163) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 999917878962077846) (lf 13503584176538181550126)) (node (node (lf 10773132750418941878306) (lf 3473791) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216705591) (lf 139103322218653) (lf 8523849851))) (node (node (node (lf 10109040946669330530323) (lf 3211535) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 12550758563) (lf 123159530176596) (lf 12550758563) (lf 12550758563)) (lf 15638143185) (lf 57731139018789)) (node (node (lf 101715631349909) (lf 3309885) (lf 101715631349909) (lf 101715631349909)) (lf 33538930286643) (lf 16040845519) (lf 9150666052579048063144)) (node (node (lf 6375858207) (lf 3539301) (lf 6375858207) (lf 6375858207)) (lf 1116994424628641944) (lf 16711884953) (lf 140203773452463)) (node (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (lf 1144019321196298398) (lf 53332690001951) (lf 141304224653501))) (node (node (node (lf 46732801187861) (lf 3490073) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 125358956118106) (lf 12685025453) (lf 12685025453)) (lf 14698520779) (lf 61029942616135)) (node (node (lf 10404368998033204142098) (lf 3342663) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 1761493) (lf 68726792429645)) (node (node (lf 88521357631641) (lf 3457393) (lf 88521357631641) (lf 88521357631641)) (lf 105016045559963) (lf 14698504347) (lf 141303419363561)) (node (node (lf 127005338443943) (lf 100067638165556) (lf 127005338443943) (lf 127005338443943)) (lf 1663171) (lf 140202833862871) (lf 141304358756543)))) (node (node (node (node (lf 1122313) (lf 1157564758855909600) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 126456051843126) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1468220762757849154) (lf 1585320401457250336)) (node (node (lf 47832447000599) (lf 3424553) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 14027432133) (lf 57731273498665)) (node (node (lf 6241361947) (lf 3490135) (lf 6241361947) (lf 6241361947)) (lf 104465954168982) (lf 990910679573102740) (lf 139104127590573)) (node (node (lf 11476983971) (lf 3342715) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 105181121531399715726917660) (lf 206716307046456))) (node (node (node (lf 148439304618014) (lf 3383707) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118005452542083208) (lf 1736788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14564335815) (lf 6778806339)) (node (node (lf 963857191877664914) (lf 3408183) (lf 963857191877664914) (lf 963857191877664914)) (lf 131953275027628) (lf 7449731143) (lf 136904835915945)) (node (node (lf 14832607389) (lf 3440993) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 16711885015) (lf 16175194287)) (node (node (lf 125905424130211) (lf 98966247473176) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672799) (lf 8265136760400524181660) (lf 8523833403))) (node (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 136353669906516) (lf 7315234859) (lf 7315234859)) (lf 972891882010476680) (lf 13134568226422339960868)) (node (node (lf 7969714099905612644488) (lf 3309887) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834773) (lf 62128917192781) (lf 16040681643)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 52233044189211) (lf 62129856946257)) (node (node (lf 56628003282983) (lf 102265856147496) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 69825364451415) (lf 140754468831420))) (node (node (node (lf 99516071190675) (lf 3244315) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 138553095848026) (lf 15906349229) (lf 15906349229)) (lf 981897982156300482) (lf 13208364209916567371846)) (node (node (lf 120407194837147) (lf 3260747) (lf 120407194837147) (lf 120407194837147)) (lf 103366241058964) (lf 1794263) (lf 13429788191944442740780)) (node (node (lf 88521290514584) (lf 3391859) (lf 88521290514584) (lf 88521290514584)) (lf 855787295844155546) (lf 53332555817037) (lf 141303419347121)) (node (node (lf 127005875298467) (lf 117659824472116) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 140202699612375) (lf 140754602934462)))) (node (node (node (node (lf 11275534473) (lf 3195139) (lf 11275534473) (lf 11275534473)) (node (lf 97318121824421) (lf 139650191573046) (lf 97318121824421) (lf 97318121824421)) (lf 15503777987) (lf 141302345490641)) (node (node (lf 47832447049751) (lf 3244331) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 15906480325) (lf 66528037642341)) (node (node (lf 6241361941) (lf 3440987) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 188022797295638) (lf 62129856897103)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 851282596235411612) (lf 123709890977949) (lf 141303956054201))) (node (node (node (lf 13825851550) (lf 3326217) (lf 13825851550) (lf 13825851550)) (node (lf 1342097980676988962) (lf 1867876) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14564253833) (lf 13060754226330580041762)) (node (node (lf 18143619768341) (lf 3522871) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 14027448519) (lf 132506789388457)) (node (node (lf 2214846487) (lf 3195235) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 136904298930389) (lf 140203907735759)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 9298167940976408625308) (lf 68726792364093))) (node (node (node (lf 29138736029715) (lf 3195157) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 123159664394326) (lf 4094009381) (lf 4094009381)) (lf 1044953874766004360) (lf 130307497435301)) (node (node (lf 7969822190145161560200) (lf 3490115) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782372) (lf 123709085573325) (lf 15839346858)) (node (node (lf 12819095703) (lf 3342701) (lf 12819095703) (lf 12819095703)) (lf 67624193450027) (lf 12765696388745191309338) (lf 13577312605488510992464)) (node (node (lf 56628540203047) (lf 119858042454056) (lf 56628540203047) (lf 56628540203047)) (lf 6644359235) (lf 69825364418639) (lf 69826438225983))) (node (node (node (lf 99516339658901) (lf 3178785) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 131956428636256) (lf 3288719399) (lf 3288719399)) (lf 6241755211) (lf 131407277777063)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (lf 34638307680295) (lf 1794195) (lf 16175177901)) (node (node (lf 1335331) (lf 3539315) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 68725718605909) (lf 8892402629997261095088)) (node (node (lf 1035927981128999074) (lf 126455917625396) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14295802051) (lf 140202699579551) (lf 141304359002353))))) (node (node (node (node (node (lf 548883) (lf 141304224751857) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 102266795671606) (lf 31338833174565) (lf 31338833174565)) (lf 15369609413) (lf 9371954918370892693662)) (node (node (lf 954848893111279762) (lf 3227941) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243495) (lf 131956697071716) (lf 4228243495) (lf 4228243495)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 3473749) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437233557518980268054) (lf 186923151433748) (lf 16980484269)) (node (node (lf 2886000675) (lf 3449251) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 68725987057749) (lf 1007667))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 101716168319113) (lf 123157785346106) (lf 101716168319113) (lf 101716168319113)) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 118207768879251) (lf 3375413) (lf 118207768879251) (lf 118207768879251)) (lf 62125695672361) (lf 5436465223) (lf 136904835916005)) (node (node (lf 12684861595) (lf 3162463) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 14564384919) (lf 69826438291503)) (node (node (lf 55528357437477) (lf 3383707) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 139103322218709) (lf 136904768684216))) (node (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 2080894) (lf 102816082649251) (lf 102816082649251)) (lf 15638143173) (lf 59930162520101)) (node (node (lf 101715094462613) (lf 3522875) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 16040714443) (lf 136905372803241)) (node (node (lf 6375596059) (lf 3424613) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 16711950553) (lf 17114718415)) (node (node (lf 1026915284316102818) (lf 126454038577176) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551833759) (lf 53332690034719) (lf 14020088513050138345532))) (node (node (node (lf 29139004497941) (lf 3227927) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 138552827412566) (lf 12684992683) (lf 12684992683)) (lf 1486237360290627659) (lf 1062977070777794724)) (node (node (lf 50031738740763) (lf 3162439) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 16174948557) (lf 62129722662957)) (node (node (lf 53328528793625) (lf 3375473) (lf 53328528793625) (lf 53328528793625)) (lf 94905178115550791936065562) (lf 121510733373595) (lf 132507192107241)) (node (node (lf 100616656707747) (lf 136350717116456) (lf 100616656707747) (lf 100616656707747)) (lf 1614019) (lf 140202833862875) (lf 14093884496544365527102)))) (node (node (node (node (lf 1597587) (lf 1157564759124410608) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 119858981978166) (lf 57728185999397) (lf 57728185999397)) (lf 1630279) (lf 1585320401457348688)) (node (node (lf 47830433718291) (lf 3309863) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 131956831289446) (lf 11879702695) (lf 11879702695)) (lf 13758980293) (lf 1908841)) (node (node (lf 2214830107) (lf 3408215) (lf 2214830107) (lf 2214830107)) (lf 105015777091735) (lf 14832804037) (lf 139104396091597)) (node (node (lf 87650737709102135901454371) (lf 3187075) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 68725718556749) (lf 25233924200))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 136351925076026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564253893) (lf 9445746397715736690848)) (node (node (lf 100615985488019) (lf 3506485) (lf 100615985488019) (lf 100615985488019)) (lf 132503030833321) (lf 6375989323) (lf 16175145191)) (node (node (lf 14832378013) (lf 3342687) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 15101272279) (lf 16175194343)) (node (node (lf 10773348923201055662114) (lf 3506559) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705583) (lf 139103053717709) (lf 8389615707))) (node (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 125358553464916) (lf 837765199746654370) (lf 837765199746654370)) (lf 14564335753) (lf 13134568226422340206660)) (node (node (lf 101715094446217) (lf 3162431) (lf 101715094446217) (lf 101715094446217)) (lf 31339638579237) (lf 8781650092566125297862) (lf 16040960203)) (node (node (lf 10805829787) (lf 3359079) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 9150593986187843240088) (lf 9372026984762097385646)) (node (node (lf 30239321546787) (lf 139648178307096) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196232862) (lf 69825498701903) (lf 141304224522429))) (node (node (node (lf 10182836931263069331474) (lf 3522841) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906250925) (lf 126458467762266) (lf 15906250925) (lf 15906250925)) (lf 13893198019) (lf 61029808365639)) (node (node (lf 10404369013426501156891) (lf 3162443) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103366442524836) (lf 1794261) (lf 68726792429613)) (node (node (lf 123705863954589) (lf 3482023) (lf 123705863954589) (lf 123705863954589)) (lf 105015911211163) (lf 999920078253801626) (lf 141303419363537)) (node (node (lf 127005875314855) (lf 102266661453876) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 123710025162911) (lf 140203773386943)))) (node (node (node (node (lf 17716936713) (lf 1157563659344281824) (lf 17716936713) (lf 17716936713)) (node (lf 89464347826474012186542088) (lf 131953610063926) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1468229558850871362) (lf 1585320401323032608)) (node (node (lf 30238650327059) (lf 3457321) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226795) (lf 136355548954736) (lf 12819226795) (lf 12819226795)) (lf 14832771277) (lf 66528037642343)) (node (node (lf 2214830101) (lf 3539287) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 1761367) (lf 9298240007367613317292)) (node (node (lf 93469629776035) (lf 3375485) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 123709890978005) (lf 206716307046456))) (node (node (node (lf 1433759) (lf 3178761) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 1753174) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15638077639) (lf 6778806307)) (node (node (lf 963870386017198226) (lf 3424567) (lf 963870386017198226) (lf 963870386017198226)) (lf 131953275027624) (lf 7449862223) (lf 15638257833)) (node (node (lf 8117414157133615939732) (lf 3490145) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 14564384921) (lf 140203907735783)) (node (node (lf 99517413499043) (lf 100065759117336) (lf 99517413499043) (lf 99517413499043)) (lf 11732412989545260630046) (lf 9298167940976811344028) (lf 8255135803))) (node (node (node (lf 1237139) (lf 3391763) (lf 1237139) (lf 1237139)) (node (lf 3288703013) (lf 138552693194836) (lf 3288703013) (lf 3288703013)) (lf 1044949476048404616) (lf 130307766132933)) (node (node (lf 7969822190145161576596) (lf 3350935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 1513262256791076940) (lf 15973843146)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 12765696389844770185290) (lf 62129856946225)) (node (node (lf 56628540153895) (lf 1376296) (lf 56628540153895) (lf 56628540153895)) (lf 5033730115) (lf 52232909938719) (lf 140754468700348))) (node (node (node (lf 117108257235091) (lf 3277083) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 139652607492186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1679437) (lf 13208364209916567371814)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 1761475) (lf 16175177957)) (node (node (lf 123156108132508) (lf 3424627) (lf 123156108132508) (lf 123156108132508)) (lf 103366643761306) (lf 68725987057755) (lf 141303419314385)) (node (node (lf 127005875364007) (lf 119858847760436) (lf 127005875364007) (lf 127005875364007)) (lf 1459212463857246274) (lf 140202699612367) (lf 1153061708313116862)))) (node (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 1523770) (lf 101716168335525) (lf 101716168335525)) (lf 14430101703) (lf 141302345490593)) (node (node (lf 10256632915856673923090) (lf 3309867) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16040583343) (lf 139654620758136) (lf 16040583343) (lf 16040583343)) (lf 15906611405) (lf 62129454227497)) (node (node (lf 6241624093) (lf 3490139) (lf 6241624093) (lf 6241624093)) (lf 31339772813353) (lf 188022327394326) (lf 62129856897071)) (node (node (lf 29140078338083) (lf 3473789) (lf 29140078338083) (lf 29140078338083)) (lf 1135011022429913260) (lf 139103053766869) (lf 136904835801273))) (node (node (node (lf 1204243) (lf 3178765) (lf 1204243) (lf 1204243)) (node (lf 11745468587) (lf 1884262) (lf 11745468587) (lf 11745468587)) (lf 15637995657) (lf 1876069)) (node (node (lf 13745439023113) (lf 3227961) (lf 13745439023113) (lf 13745439023113)) (lf 3557187603) (lf 14966989007) (lf 16712016101)) (node (node (lf 4228128799) (lf 3228003) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 123709622493337) (lf 140203907735727)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 1826911) (lf 1711436586065690716))) (node (node (node (lf 46730922074131) (lf 3227925) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 125358687682646) (lf 7315234853) (lf 7315234853)) (lf 1663051) (lf 129757943210180)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (lf 11363464596172608782356) (lf 15101206735) (lf 15973564586)) (node (node (lf 14966579351) (lf 3162479) (lf 14966579351) (lf 14966579351)) (lf 94902964506261946789871642) (lf 12765696389844702937114) (lf 13577312605488510992432)) (node (node (lf 10846928735012546469922) (lf 123156577386536) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 6644392003) (lf 69825364418591) (lf 1720444884832075870))) (node (node (node (lf 117108525703317) (lf 3211553) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (lf 7315497035) (lf 128108608413863)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680279) (lf 981902380739608722) (lf 16980484325)) (node (node (lf 2617548835) (lf 3252619) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 51133398294557) (lf 9445818464107209818288)) (node (node (lf 1035927981531660455) (lf 131953475846196) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 15369543875) (lf 9371954918371161194702) (lf 141304359002337))))) (node (node (node (node (node (lf 548899) (lf 141304224751841) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 1490998) (lf 22542605918217) (lf 22542605918217)) (lf 15369674949) (lf 9371950412022486253726)) (node (node (lf 954862087250813074) (lf 3309861) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 7315497029) (lf 127558852591782)) (node (node (lf 981886983818403986) (lf 3490133) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437260579666835849238) (lf 186922681532436) (lf 139104396091621)) (node (node (lf 3422871587) (lf 3473785) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 53332555767837) (lf 811059))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 125356808634426) (lf 128105521160357) (lf 128105521160357)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 100615985504407) (lf 3391797) (lf 100615985504407) (lf 100615985504407)) (lf 1369121227842879528) (lf 6376005711) (lf 15638257893)) (node (node (lf 14832345243) (lf 3211615) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 14967038103) (lf 13503521126143398363182)) (node (node (lf 55528894308389) (lf 3408255) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148527) (lf 123709890928797) (lf 1153058409375531192))) (node (node (node (lf 3422740499) (lf 3326221) (lf 3422740499) (lf 3422740499)) (node (lf 11745452195) (lf 117661971955796) (lf 11745452195) (lf 11745452195)) (lf 14564237449) (lf 55531981545509)) (node (node (lf 101715631349911) (lf 3178813) (lf 101715631349911) (lf 101715631349911)) (lf 3959840787) (lf 14966972615) (lf 16175145129)) (node (node (lf 4228112407) (lf 3457381) (lf 4228112407) (lf 4228112407)) (lf 833265998702641304) (lf 15101272217) (lf 17114718383)) (node (node (lf 1026919682631049378) (lf 131951596797976) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 860289795624386718) (lf 53332690001999) (lf 1711436585126035516))) (node (node (node (lf 46731190542357) (lf 3277079) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 139652339056726) (lf 15906218155) (lf 15906218155)) (lf 13893214411) (lf 1892455)) (node (node (lf 50031738707987) (lf 3211591) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 16175079633) (lf 68727060930637)) (node (node (lf 53328528777241) (lf 3408241) (lf 53328528777241) (lf 53328528777241)) (lf 94905178124557991190806554) (lf 14967070923) (lf 141303419363565)) (node (node (lf 127004935774371) (lf 138549740404776) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 123710025195679) (lf 141304358887647)))) (node (node (node (node (lf 1597603) (lf 1157564759124410592) (lf 1597603) (lf 1597603)) (node (lf 57728186064937) (lf 123157516910646) (lf 57728186064937) (lf 57728186064937)) (lf 56630687883331) (lf 1585320401457348640)) (node (node (lf 30238650343447) (lf 3375401) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (lf 14832738507) (lf 62129454243941)) (node (node (lf 1946378261) (lf 3424599) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 14832803989) (lf 139104396091565)) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 68725718556701) (lf 206716307046456))) (node (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 138550948364346) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15637995717) (lf 9445746396616225063072)) (node (node (lf 118209782145171) (lf 3522869) (lf 118209782145171) (lf 118209782145171)) (lf 97318457409704) (lf 7449731147) (lf 132506789404841)) (node (node (lf 12684861589) (lf 3375457) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 136904298930391) (lf 17114734831)) (node (node (lf 95119098552483) (lf 3539327) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 139103053717661) (lf 8389615675))) (node (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (lf 15638077577) (lf 13134568226422340206628)) (node (node (lf 101715631349897) (lf 3211583) (lf 101715631349897) (lf 101715631349897)) (lf 31339638579221) (lf 1712209) (lf 16040960171)) (node (node (lf 10805829783) (lf 3408231) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 1794139) (lf 1974385)) (node (node (lf 56627600613411) (lf 98967321215016) (lf 56627600613411) (lf 56627600613411)) (lf 1144019320927797406) (lf 69825498701855) (lf 139104127525053))) (node (node (node (lf 10182981046451145187346) (lf 3162395) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12684992677) (lf 131956025983066) (lf 12684992677) (lf 12684992677)) (lf 14698537163) (lf 56631493189671)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (lf 103366442524820) (lf 1745091) (lf 13429734148748914294828)) (node (node (lf 123705863954585) (lf 3506545) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 1810525) (lf 141303419347177)) (node (node (lf 100617059360931) (lf 1474612) (lf 100617059360931) (lf 100617059360931)) (lf 46734412128323) (lf 140202833862863) (lf 140754603065566)))) (node (node (node (node (lf 17717067785) (lf 3162371) (lf 17717067785) (lf 17717067785)) (node (lf 89464347826477860678582280) (lf 136351656640566) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1468229559387799623) (lf 141302345490653)) (node (node (lf 47830836371475) (lf 3162411) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (lf 15906513101) (lf 62129454243881)) (node (node (lf 4093911069) (lf 3359067) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 52232641372183) (lf 1957999)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 123709890977997) (lf 141303956185305))) (node (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 1785946) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027382921) (lf 6913024067)) (node (node (lf 963870386419851410) (lf 3473719) (lf 963870386419851410) (lf 963870386419851410)) (lf 3691421747) (lf 100949364644900102929465414) (lf 136905372803301)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 136903762043033) (lf 132507192058063)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719070832476190) (lf 9298167940976811278492) (lf 13946306041455445753914))) (node (node (node (lf 1269907) (lf 3522835) (lf 1269907) (lf 1269907)) (node (lf 4094042157) (lf 139652204838996) (lf 4094042157) (lf 4094042157)) (lf 1044953874094915720) (lf 130307766132901)) (node (node (lf 7969822186296669536392) (lf 3547567) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638464533) (lf 1513271052884099148) (lf 15973843114)) (node (node (lf 12819095707) (lf 3178861) (lf 12819095707) (lf 12819095707)) (lf 33539064487963) (lf 12765570287955624935450) (lf 62129722695761)) (node (node (lf 56628003266595) (lf 116559507521576) (lf 56628003266595) (lf 56628003266595)) (lf 6644342851) (lf 69825364451407) (lf 139104060407996))) (node (node (node (lf 99516339626131) (lf 3326235) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 5436448843) (lf 13208337187768711561254)) (node (node (lf 120407060603027) (lf 3457359) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 1761427) (lf 16980517101)) (node (node (lf 123156108132504) (lf 3473779) (lf 123156108132504) (lf 123156108132504)) (lf 104466155389082) (lf 53332555816989) (lf 9445818464107210014928)) (node (node (lf 819750800968704162) (lf 123157382692916) (lf 819750800968704162) (lf 819750800968704162)) (lf 1459221259950268482) (lf 140202699612319) (lf 140203706269886)))) (node (node (node (node (lf 630813) (lf 3227907) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 116560715481146) (lf 92919941079177) (lf 92919941079177)) (lf 15503843527) (lf 123709890961617)) (node (node (lf 10256777031044749778962) (lf 3178801) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8707854109071898132676) (lf 66527500738601)) (node (node (lf 85837127663781805736280084) (lf 3539291) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772813337) (lf 1540282755446259734) (lf 69826572574799)) (node (node (lf 55528357404707) (lf 3506557) (lf 55528357404707) (lf 55528357404707)) (lf 1135011022429913244) (lf 139103053766861) (lf 140754200363224))) (node (node (node (lf 1543675923) (lf 3195149) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 1966192) (lf 102815948431523) (lf 102815948431523)) (lf 14564335813) (lf 57731139264581)) (node (node (lf 10330428896601853558792) (lf 3359035) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3959873587) (lf 16040730831) (lf 136904835899561)) (node (node (lf 6375612447) (lf 3309923) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 16711885013) (lf 17114718439)) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 53332690034775) (lf 1711436586065690684))) (node (node (node (lf 29139004465171) (lf 3277077) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315365933) (lf 126458199326806) (lf 7315365933) (lf 7315365933)) (lf 50032947060803) (lf 129757943210148)) (node (node (lf 32437539397651) (lf 3195205) (lf 32437539397651) (lf 32437539397651)) (lf 11363446580124630417428) (lf 16174948559) (lf 1941613)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665770) (lf 122610379350219) (lf 13577312605488510795824)) (node (node (lf 10847144907794660253730) (lf 125355600674856) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 11880144576919061954627) (lf 105784551419033653416149022) (lf 1720444884832075838))) (node (node (node (lf 117110136316053) (lf 3277089) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 131407143297191)) (node (node (lf 120409073901723) (lf 3375445) (lf 120409073901723) (lf 120409073901723)) (lf 30239992635415) (lf 1744981) (lf 15906676941)) (node (node (lf 2885984291) (lf 3375481) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 68725718605901) (lf 9445818464106941382832)) (node (node (lf 1035927981531652258) (lf 136351522422836) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 125907840311491) (lf 8265145767599913156766) (lf 141304358969585))))) (node (node (node (node (node (lf 141841429446674) (lf 141304224686305) (lf 141841429446674) (lf 141841429446674)) (node (lf 31339370061861) (lf 116560447045686) (lf 31339370061861) (lf 31339370061861)) (lf 125908377247941) (lf 1843297)) (node (node (lf 954862087519248530) (lf 3211559) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 981886983952621714) (lf 3539285) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437260579116744491030) (lf 1531274456545656852) (lf 132507057823949)) (node (node (lf 6644097059) (lf 3506553) (lf 6644097059) (lf 6644097059)) (lf 11658617006051033448476) (lf 68725987057741) (lf 203417839222834))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 126456320278586) (lf 101716705222793) (lf 101716705222793)) (lf 1035945575865442498) (lf 9445746397716005191840)) (node (node (lf 118208171548823) (lf 3424565) (lf 118208171548823) (lf 118208171548823)) (lf 1369155862660497452) (lf 7449747535) (lf 128108608659625)) (node (node (lf 10805813397) (lf 3277151) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 122609976533143) (lf 13503584177088541343790)) (node (node (lf 55528894341157) (lf 3441023) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148511) (lf 139103322218701) (lf 1153058409375531192))) (node (node (node (lf 3422773267) (lf 3162383) (lf 3422773267) (lf 3422773267)) (node (lf 12550791339) (lf 119860995244116) (lf 12550791339) (lf 12550791339)) (lf 15637979273) (lf 59930430971973)) (node (node (lf 88520954912905) (lf 3277117) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 16040714439) (lf 16712016041)) (node (node (lf 6375596055) (lf 3506533) (lf 6375596055) (lf 6375596055)) (lf 1116994424628740264) (lf 136904298930329) (lf 140203773452495)) (node (node (lf 1026919682631073957) (lf 136349643374616) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019321196298414) (lf 69825498701911) (lf 141304224653533))) (node (node (node (lf 46732801155093) (lf 3326231) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 123159932829786) (lf 11879686309) (lf 11879686309)) (lf 13758980291) (lf 57731273482311)) (node (node (lf 10404224882845128286226) (lf 3227975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973625493) (lf 1080987069898670284) (lf 68727060930605)) (node (node (lf 1297054836638056472) (lf 3441009) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 105016045559979) (lf 14967070875) (lf 132507192107217)) (node (node (lf 100617059377319) (lf 139649252048936) (lf 100617059377319) (lf 100617059377319)) (lf 1630403) (lf 123710025162959) (lf 141304358887615)))) (node (node (node (node (lf 13020446866) (lf 1157564759124345056) (lf 13020446866) (lf 13020446866)) (node (lf 89462576903014139050622984) (lf 125356540198966) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687948871) (lf 12986944728738600452128)) (node (node (lf 47830836387863) (lf 3408169) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 15906480331) (lf 66527500755045)) (node (node (lf 4093878299) (lf 3473751) (lf 4093878299) (lf 4093878299)) (lf 104465954168998) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 11476967587) (lf 3309947) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 105180088500219139439820828) (lf 25233924152))) (node (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 139650460008506) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277897) (lf 6913040483)) (node (node (lf 118209782210711) (lf 3359031) (lf 118209782210711) (lf 118209782210711)) (lf 1080961229026328744) (lf 6375989319) (lf 16712016103)) (node (node (lf 14832345237) (lf 3408225) (lf 14832345237) (lf 14832345237)) (lf 11511308765289750265880) (lf 123709622509721) (lf 16175194319)) (node (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672815) (lf 9298167940976811344076) (lf 8523833435))) (node (node (node (lf 1220755) (lf 3293455) (lf 1220755) (lf 1220755)) (node (lf 3020251173) (lf 131955623329876) (lf 3020251173) (lf 3020251173)) (lf 1044953874766020804) (lf 13134550210374361710628)) (node (node (lf 6789122479188201341064) (lf 3277119) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 62128917192783) (lf 15906463915)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (lf 34638710399027) (lf 52233044189259) (lf 62129856946281)) (node (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (lf 1597507) (lf 52232909938767) (lf 140754468831452))) (node (node (node (lf 86321931657363) (lf 3195163) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 136354072559706) (lf 15906218149) (lf 15906218149)) (lf 14698504387) (lf 61029808136231)) (node (node (lf 102815008792731) (lf 3244363) (lf 102815008792731) (lf 102815008792731)) (lf 101167217803412) (lf 1745043) (lf 13429788193594314162220)) (node (node (lf 123705863938201) (lf 3359091) (lf 123705863938201) (lf 123705863938201)) (lf 104466222637210) (lf 53332555817045) (lf 132507057856721)) (node (node (lf 127005338427555) (lf 116560312827956) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 140202833862815) (lf 140754603065534)))) (node (node (node (node (lf 11342651529) (lf 3187075) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678565896) (lf 138550679928886) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13893165251) (lf 123710025179297)) (node (node (lf 47832446984211) (lf 3195179) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 139654083887216) (lf 12819226791) (lf 12819226791)) (lf 14832738501) (lf 66527500754985)) (node (node (lf 4093878293) (lf 3391835) (lf 4093878293) (lf 4093878293)) (lf 104465886920854) (lf 188022797295686) (lf 69826572574823)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 139103322218715) (lf 141303956185273))) (node (node (node (lf 1695919) (lf 3227913) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 1835104) (lf 1400875) (lf 1400875)) (lf 15638143175) (lf 6913024035)) (node (node (lf 1253401) (lf 3506487) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 14027448523) (lf 16175145189)) (node (node (lf 2214846491) (lf 3162467) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 15101272277) (lf 132507192058031)) (node (node (lf 125906229436579) (lf 1245208) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309487) (lf 9298154428528259072156) (lf 2072701))) (node (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 119861129461846) (lf 7315267629) (lf 7315267629)) (lf 1044953874766020744) (lf 128108474179749)) (node (node (lf 7969822190145161576584) (lf 3391811) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 14027448525) (lf 130857723052202)) (node (node (lf 14966579355) (lf 3309933) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 12765696389844770185242) (lf 62129722499121)) (node (node (lf 56628540137507) (lf 117659019165736) (lf 56628540137507) (lf 56628540137507)) (lf 5033746499) (lf 69825364451359) (lf 2089087))) (node (node (node (lf 117110136283283) (lf 3490077) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (lf 34638441930775) (lf 1794243) (lf 16175177933)) (node (node (lf 123156108116120) (lf 3506547) (lf 123156108116120) (lf 123156108116120)) (lf 1548349) (lf 51133398294605) (lf 9445818464107210014896)) (node (node (lf 1035923583082487970) (lf 125356405981236) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 13758931139) (lf 140202699579599) (lf 141304359002361)))) (node (node (node (node (lf 630829) (lf 3260675) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 117660227125306) (lf 128104447402149) (lf 128104447402149)) (lf 15503909063) (lf 141302345474257)) (node (node (lf 87421443301523) (lf 3211569) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 1695823) (lf 66528037642281)) (node (node (lf 10805813403) (lf 3277149) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 1540282755446259734) (lf 69826572574767)) (node (node (lf 55528894275619) (lf 3539325) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 139103053766813) (lf 140754200363192))) (node (node (node (lf 1812111379) (lf 3244301) (lf 1812111379) (lf 1812111379)) (node (lf 11611234467) (lf 2031736) (lf 11611234467) (lf 11611234467)) (lf 15638077637) (lf 57731139264549)) (node (node (lf 88520954929301) (lf 3391803) (lf 88520954929301) (lf 88520954929301)) (lf 3691405347) (lf 13893198023) (lf 15638241449)) (node (node (lf 2080595991) (lf 3375461) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 14564368537) (lf 16040911055)) (node (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 53332690034767) (lf 1711436586065559612))) (node (node (node (lf 46731190509587) (lf 3162391) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 131955757547606) (lf 11879686315) (lf 11879686315)) (lf 50033081278531) (lf 127558718357668)) (node (node (lf 50031738724379) (lf 3227973) (lf 50031738724379) (lf 50031738724379)) (lf 11363464594523139899412) (lf 132506252353743) (lf 68727060930661)) (node (node (lf 8191210140627843104918) (lf 3309935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124558541550665754) (lf 14832853195) (lf 13577312605488242360368)) (node (node (lf 10847144912193109418018) (lf 126455112319016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 13356277955) (lf 105785658228184424664121374) (lf 1720444884831944766))) (node (node (node (lf 117110136348821) (lf 3391779) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 139653010145376) (lf 4228243499) (lf 4228243499)) (lf 6241787981) (lf 130857454854342)) (node (node (lf 120409073868947) (lf 3391829) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835947558) (lf 51132995510293) (lf 15906676909)) (node (node (lf 3422855203) (lf 3408249) (lf 3422855203) (lf 3422855203)) (lf 68723570860077) (lf 68725718605853) (lf 9445818463007429755056)) (node (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 9371954918371161194654) (lf 141304358969569))))))
set_option maxRecDepth 524288 in
private def p2471392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf43f74c9d980a25f264dc0910a31326647e8091106320c44848518992b325416d4c9786ee0b6264acc051145324e27c81009923102c2294c8f8e2a1fb2646c3390625322e19f879e9913058c3084c3d987a1932643cb110c992ae63c38ab90f2132160f88688990707c43424c818b2e1f4a63fc7f90fa131f63fc87ce98f7171c3ed4abb9576250a63cc33505d531de347878a98eb201c3e74c738dba1f52638c6a910061e7a57ac37705d520664c688189037206c1f78af495b72b6c0184c6f8816146a636c0910a3531ae03182da98d3019c2824c67839219ca632c6b30cfd20ee41d802098c70cac3c74abd957a2602630c0670a05205e15d8815902e205262fc78b00ce316e62d898698bb267462dcb710a05316603382da8e4b00c4392884f1252257a1cec3e1091610221cdc39d00460e6a62bc7d30fa216b45dc49a18f521efc4c9883113422b1262ac1eb0465314e24a84910cb5314627884e90b6d313e58b8470989b1a1439b81f49897125c2044c4994b61a3452e4ae98b3e2ba2623c5450c55311620e867e988701ec2d2851098831cac33f4c3f8d561a0261ecb110f1530ee3bf828f0ee930e64bf878a986f078c1894c35934e30ce414878a9863005c06a4c2f8bce106c2944c2d8dba196a615c1c90d1130a62de860c984f102c3444c25880a1442611c3a9179d30865b5897e905b24143c6882d130d307e1368028983b07243404c1b8b3e2b1a60cc3410f41305e3dd8c1596be264a609c5350f4530462a487a2981f15243d04c0d8e5a2c62605c9a3127d30265a08516980f260c4864afb95f6145a602c9a312112bc657887da98072cb449f4c0180620ecc467c84d12ba233a5ffc6f50f9d2ff60de86b917f71bcc32e485f90be262c43c4bbb894a2eea491c98b124521464958825806220944284bf986fa0d7a5fbc5bd0aad2fd62988bf386321e825f8c2b505b92fbe19a87a297db0e3c3ea4beb81fe0dd25f4c70700512f9e39087da9123260c4484be582ba0a5c1e54be397be1efa5f0c4050cb52ee63858bb897bf2aec4534bdd957624025edc71717b318bc3384bd78c5e19d25eac62f0e2e1a343394bd383d61a025e8c3bb06dd2f3e2e387de979b17dc3a387ec9797107c33f4bc996be24b25e3c4a108c12f1614b803895e32bc44d04bc38d521e725e0c40b0ce12efe19a87a0977b172c3088bbb894e1f6a452c997114925064cb894097731c340144869926a21a25b1cab10e2e2d8a5dbc6c10f3920a6414898090db262c4364bb58fbe12cc3ee4849806203a4424886f931a21ba5d9c6df0d1a2ca25d8c72d0fdd2ebe28b84b10fb52eb638e87da97570e3c1b74ba9866a150c3d04ba78bda2e8a5d2c1bd0d7e19725d1c7430fd92e864c289510ce52e7e203802891270cd4188482b9056224a5cec7871146268c4b74b9b8e2200a25ccc7330fdd2e5e3c88b958f7e2e4e4bf8b91932e26525c7c6a30f452e36298879c97171b1c5b44827904e25325c4c6c716cd2e1e3ff8b858d8e1e725c1c5c10fbd2d265a4821297032df416c4b7f8e5a1fb2456c6c70f3d20be41788ac91ff2dec47f4b7d914a2dee4138b7992fe1e3a5bbcb610f1d2dd63c8897f132e229416e4b7386620c4a5b8c82d120925164a2896b12052dbe16e890516db24d44554b6b932e23fa5b4c5310f452d9e19f87a296cb2c0c4544b638fba2d864be8b5f934626825aec67116b72cb44be4b5996221e425abc9811306259a5aac5730f7d22264bd888896a71cac3404b5186ba22f641888bc969f20c44be879096932d244494b4d8d6e101422c4b4b8d461e725a4c82b130a1e425a3c6fb0fa12d1629e879c9687103c28b84b30ce12d064868983134d2cfe20f8684967b212c473c97b11cd2ce60188b3910912cee2e7840f0a2d2ce640d889704712cde3c88b0f961e229259ac33506252cce404879c9663107c3578684965f0adc1be82d8965b268c4a54b2b892e00a2594c62f0c992c9e09885b5091a126c36c4b258ffe151c3d04b17891a2c5a591c65f0cba126438480289643131c58d4b1f84921b6a58ec1e50d621a1258dc29b00712c663fe87ec911b252c4d1888c962f123c3e74b158e722c4e3fc87ec96232504587c99712fd2c3604c809715852c2e4df806713e925464b589509613015c2814b07832a1982582c3ef0c952c0e4158944960302441804aff83a60bfa57ec09100ce14642818afb95e2242257cc5f50be600e257bc827114a0b6a57ac819000d2bce030850295e320c447e4aef9062242428b4ad3800e069c5694aed89f22bae27b800e95d316740144ae787262b1a572c393072200a2571c6d50db609c4247802895c303dc5634adf8e8a2b763a1803895b7212456cc021107b206c41e4815902a001a56bc46f0db12b560038ad3804220544c5883a95a30bfc567c97d159b268c4574acb8d321932564c847131623da563c7030e0200a2562c3a90fb92b0e0eb81d91583001c0188819131a212255fc84900612af63dd8abb9052266255cc96f134625f255bc69314792ad619b80d6956707943424ab18d261e32557c1eb0d092ab634c878c955728f4554c6930f152a965518aa514092a9e5268693149d2a965528323037a274a552c31905d62a8e5028aa1863e27b254fca9f150a2a343468a92953f2a7c540869315052a7e34786991515) (q (ReplayFast.packedGroup 6 0x20de4bd88368c73263431c48ed931a23b244bc98d112d21664c6885890ef262c43b48cb9316232a44ac98b1129235e4c188d6922f265c6a643dd932e0f720c5c997031501264cb8048922b265c48b48bf932e22fa440c9a3110123564d18914909b2354426484591aa2112461c8d5118521ae46a886a909f24d4427411d926a047248dc9351235244649a8910896b25ac25a47b593221ed247ac98f0f691e1e4bc878691b325dc3c348d792e61e1a440c96f0f0d21fe4ba87868c7324e431c4877926e18e242ac93b0c71214e49e8638896b23d425a43dd91ae0f72427c8d907b9062e43f818a909b22040c5411d90ee0472024c8530091211642a80488063213c0184841909a00c2010c845004120fe41f80209047210401040079046001a410c821000d207e40f8006903b20740034df3880a197a343c3250d0d334e3468cd2876b1c5c1da4c038c5e300a6f8c78f14f5308e3d88c228f4b0d0c3d24def8d4a0f226c7c3431b1d32f63488cbc958b1ec45624d998f521f72484c6bb16d122be1308d988d0f02443c7897d134622bc4848305039231bc3434ded84be0ac26f5c027074137a600b80d69bcf10943444de588da1b4a6f1c46d0e7e1b4a4c0c9a71306260463b4de1802e115a6efc46d0995377618e8b00932b26543c74ddb802e03626ecc6cd0cb9375e5bb8d30914f260c4534dd5930626043c74dd38ba2291a6e8c6fd1b9f100c3314dcd8dfa1b4c245865a932b26544bf4dcb824a0dba6e4c15706dd371e37b86f90051371656387d09b8709041b64847908e00c26e0c4650da536fe2f187f09b7b17a43f8466f8cde0bfa6ddc5891b730e143df4db7850e0a1417f4db5876236ce2e687de9b63018c1c282da9b5f046416d4843804224a44214dad8ba2145a6d5c573148d36a615a8091063a0c0c651851c9b4f2e444854da58d7a1e8a6d1c7a90f7936863178a4a9b3f107c63248199032001a41ec2a5004220f444f4971932e25c4317878691bf25ec46f4d9d84f609e417f4d9b848e0db246ec98d11b91e9636385490f4936660c781c49b2f005c06744a7894e1d82689c4cd1a2536560c8836c9b271c54205867e9b231c543404d8f802e152406b4d8d8f5615cc3dd4d8b9682326a4cac997132a1ef26c4c73d0fe9233e0eb86370ce50ed638c871b0062233c1da4d8789aa2b265648030998f17046634d8584920db26c1c3fb0cb536062f887f4853f0a7c0e4822a96b72d6c3c54d7f8d7a1e7a4b1c7a90dbe1ef24a5c963129535f636387a29af7105c1fd84549af32e444b24d778806196a6bac37506da048c5714be98df61b52384c70917d1238e4c588e29ae71cf45264d718c9a194431883f29adf07ac1874d6d857a0ea41af4d6b958a28126b4c1f1062d359e58b80288793107434243c7879200cc1e34d1d933224c42c48d1d0f7d35961d885db0fbd34663c187851a321f726b1c3b916412e063c18b809ac32c3c16c4d5f8b5a16ac0144d5d8b4e16a40144223844a088c22c4d5b8b8a18446acc4a30a2d355e01280270731355619d80a91aae035c21d8d550f41355e0938173029e0c426aac52906220c4c3f48be49aa705741e54d5185de0bac09680829a9f1b0c6454d4d92e21e1a6a5c1b10cb935263fe8d429a8f1cec1de87ee9a8b0aa439d877c9a8714c45db4d418d6a198a69fc3c30fe134f615b82b5140534ee1e185f90fe12d960d28b651979211e4c5884696cb2d9416c4c038ce2300c3254ca18f0e328428b4d3990261fb24adc98b12b52196018809b109a25744324d37856e0b624a2c501128a193a69ac7f70fd934ce3fe879c9a631ea463d4d2f8dba34b63d487ba9a571a343254d2985ce197a693c06718b924064c189010a0134965ee85009a47260c4804d218f021eea68fc7f719d5250e4c189429a3334644d44cd38f521b7c5ed8cd30f75347608a860c9a3722cc18048b991aa22e268cc9510ce1345e38a86d49a2b1fe439987ec998f1ebc6634d138816115a688c5170ce225444874b4f969e252a687cb610fb5343636f87bb1332260c4c08d0b8d321e2a684cc331331243648689989a0f1cac3bc4d0583ca1a02681cb930f1934061d1830e99ff1a8c340490d9306243428b4cfd8816145a67dc9a90ebe25a64b5896899f31e2c67bcc210a0133d635b8be096db06f4353865e920b24145b682da99e7328c18044fb8012003427d4cf18d4e196a677c301161a0bfa425c84b00612d765ae878a99db11dc23048eb931623ac2304ceb8e7a1fb2674c70518fd339e3fc8b7e99cb00c4426895d10fa059a5e4cbc90c1924ce49a893299c72e4c3e24ce184920dd266fc72d10253376044851c99b71eb41be87be99b30eec3f74cd78d161e2a5bdcb7b1329335655686df1579334e596899292c7268c4b14cd180fa0362667cc150f7d33363dd8c150fb5332e55e878c99931c5c3498cc7986a1f6a662c60d0f7e330e5c8892e99830cec06b4cbf8dba1f421a3c34700fa0d2265ec1a51651302e60588ae997714d460c4cb984021d6a65bc6dd0c9532d62088b3d967a00c2659c41f0d5e14c422b4cb180ce0b72657c1d30ce5209e0e987870ce6209c4b84af195e2140a656c2ff1957269c459c983116532a64d3894f9306253a653c6af0f3932964d58b710a0123fe47f85029947244449a88b69943242c4cb8970993f) (ReplayFast.packedGroup 6 0x23f448d85010aa60f4423e88eb87ea23ac46d4e558ade182c25183d91c8623f446a85570aa6039423a8e459c8a18dc4774e458e7a2a02721c3d90946140c280806108fa39ba709ce13146135ce3178d729c270e8c7098a6313ae295c4f88a591a6a069415b856f1cb222c471c88fd110218bc7214e398a06019c4dd85490f421e7418c833b0d5e282457f8a5c9c2728d41d18a3713da15bc15b8e4113ca34d4717891711b23284458892f16e2182c2518e129c5f18bc39e89de9c27140c280806707de26bc2a487a10f3a0c6419d86af139e33bc4ef4df18c5e3912510ce29144239cc72a8e130fbe269c4d28d23180e20a46f88e391cb639c428b85191cee27547178a509cef24542b785030aa6140401e83d708ee39da738ca611c5e275a72dca851c5e277272bc2b7122d38e64ec8a6f1c5f38e43c74df193b629ec71c8df0944338a45118a1d145e28944f58a21143e15bc71787df1cf6269c5b58915180e140428185570aa60fbc03480611d0539565188e731c52395452d8a6513ae27c452c87df034a39644d24e559ce6395c5398a6714d227644f987df034a269472a8e529caf395c53a89f7151215bc15b87df134e26946918c0711ae245428085030a2e0f642a9847700c239c272bce57140227d43ef856f134e26946918c07122a140428185170a32154c1f883ef007a39da72bce570fbe29fc72089e69caf0adc4d389a51a46301c46b89150a2e395c2b785530952396a72bca7d13b6069472b4e5f8fe238a472f8a23143a28bc51289eb1442287c2b78e2f1cf62dac48a85010a06155c2a983ef00d201847418911180a26ac49687df0fb6183409d84ad050e38ee71d80e69d07145c28c8e75027e245c0738e81857239fe40e88709cf728745118a211c5e15bc485892f134a145c28c860b0c1a1f7c3ed84a302720a1c412884111d223ec4398e7d0aae246469185011cf60fc438b84d49cfb04e4021810b01cd39ee50e8a21144615bc28083ef082539e619d879e9cbf39cc72f89ec9cef12a473a8917058623ba73ac62f0c663972739c7b10f6629ca72fca311cbe28e2738c4a91cdf0fd446d88e3102a39b631b84129cd70eac71e4e698756219272fca351cbe274a733cdfb1ccb245c4d24e5f9c5228cc7208a369caf0adc5b588a5122e18bc318863314ee397c18c8e569cbf0adc16e8d3700d201841bb8379103a1f4c41f856d1c9d390615b856f1cbe242c49785170a32182c30684a30272390418d832710be155c48c8d231cb6235a42fc13901be03940b3885f0135390625181a51cca18c43198e5b11fa241c46a882f0aae154c69b80df01ca11d47204e5b8c6618c4317850300c2396a732c1a5056e235c46c878712322dc441785570aa6140c69b80df08ea019c1bc8e6382ce3986411887c9cbf15bc15b8b6b122a245c28085030aae154c31786310c660fc4034806700c2038c72e8517180a24b4305860d094223c60b3846111e221f272ec4a91cb7104c00388e89cb30adc48b8e530c5e0c6452e8e578d5e1e7a72ac319064e303c4de4e53856e2dac452891705ba34dc318863300d201841bc8815107639462c08e4f87e21402477c461103a23ba726c9f51c9727cc2de89f09c93292452385bd1489391e3178e430b7a391639e8a769c871cf452e4e139c522a6c5448a7f13ce28bc7098a5514e628040d2878b0f6615bc19482b712fe33e45b588a5122a245c1f883ef0a060b642ab8633007e0434720c37915a938fe43c81669c7b15bc305860d1776210443e81670216044c2ab85031a46246271dc86f157d38e619489ef13ea27dc4f9869d0ade1e2c663897f12fa261c5b58915180a2d7c49985570fbe038c1d589ef13ea27cc4f8856f0a2e140c30685570a3212c4089803f01722afc42c806a9c6f23b42304bbd8c1a2ef42c08ada9c6b274c19489ec9c6738cc191832913d138ce4e6831f139d38c66fe8e2f8f621ebc5104e2d8f6237f2714ce291c56299c2e88a589c5717042e38a569c5329fc53285bd14e5389e15e82fe9c4b08ec36b4e238bee38862fc80389c3f12ec26284569c3b274c34d8a3c9c3709246ba4e1989a2133c56d4e17887a110c3bc451d8122147270ace15139e0cb44d94e15864a0c8c4d74e1395121a744f34e11880e1982707c2950532064a706c1ef0d11382e1248dc70da938266e386d29c0f00dc26086db1276092a702c6ab0cfd380e4da8dfb1365380626284269bfb37f450d4dff875228126feca051bf70ea43ef4df989921d2c2ffc0330c0517ee2ff80350bf537de3b4876d0da537d63d687a9145d37b60ad80b09a9b1e0c28c8bdb99460c0a5b2c40108a1268e34d869f1509265e53a857314d126464de80911415263e3d587ad1441263612f86d492eb00244ba498b86fa1eb436f897917be1ef24c1c6d312761c4a49cc18f127125ee34f878c92f3069459749778d1a277a4bac07712e70bbc176826d038525be29e896b8d5e1e8a4aec53d127b1aec3d1493b8da6099436d493984c2070249bc1a3165124d63488b6492531a345ed48d3851237b2010c8d30041001e469800690cf234c433483991a620e243ac8d310e900c64948030904324a4410484192ba2102411c95d1045207e4ae881e91e32574478485592f6215240ec97b103922ee4bd88ba910725ec441486392f6218a42dc97b10b5))) (q (ReplayFast.packedGroup 6 0x3904534878f12fe25f44c38b6b114a2d7c4998ed5157e211c43c8eb91db23184280850300d22b6423e8ec89db316142c08ad89d730ca4749c2b71d2538c64e9832914621e3c4be898716be24cc3ed8e311c8229a475c8a709c831e247204e318fbe0eac1d68eb31c792fd65208e7317ea3b2c7184ed78e2e2b1276ac3ab1d721f7275bc6bb0f3938c651a8a3f1ce61f6c38a87df056e0d34518856f1c623acc76a85351d6e2702759c56f056e0c9c0338c6111fa241c46a882f0aae0d4416d4e31834a14c43d0831916de3a247184b6f80ce2dbc6304bf5935624cc4d28915134e348c15b834d17ea2944537856f0b82235c63085570aa6037c07280e308b62f1c5428eb70df61f443e786d90262098c14a85b10496125c0c78660978f0f6c3198819000e21ec47981670c1e11d45e34bf59d962fd25c6c6bb17192fd651a89a71a462fd4759856f18c214c476ac79d1d123b4e65f8eab14093ace7598a4a997f28e43518a3a97eb2fd465f4ed18a621e8265fc1a5134e229c69b83771da232fc3458b8c9da314c431789a51ca6329c5264cbf934e250c65f864c9d9f1f443e985ad158d3b36377802112b13b2e2e08a349d93059c3094ec783a207345604d0f9a1e1e32762c6f319e93b0e71a878e9d83197c32d8ebf84de070275ec78b147d3aee05483109d270de40d082d891c7238c46d4e6b89d212821ffc6fb07fe39166af87ce87ff1c443e8826d04c6198436a86d907fe130c6274d739d3e1f6a250c4a11d2635cc5204e13934e26ac6918c071c26235a6b9c63b1c5239cc7598d73153629fc4f38a6514aa29cc7228a009ae73acc7148e731ae6291453089d714ae27c452c856f06521e3c4bf897d130e2dac48a8b5f1266140c2ab87df00ce038c7354d739d6638a47398d731d612bbe577897c9ae71a2c6b989f513fa27cc75c8cc69ae71a2c75e8d731d7629ea75ec68b14de3aee3c5897d16be3aea6b9c2b70d1618ec75d89a71356348c603882911ae24cc28b878b14a215bc6b94ebb8fb63ae638a8eb78df61b4c75ac7cf0fa22c5c7574eb38d763ac637d87cf0fa2196c24b8eaf826216c2756cb410fb53a9e033856f0a053a4e2508e931d4e2902755cdfb07520c6c754c1d31d493a9e35d86fb0cba1f3c3e8826d1abd3a966558e269d470ea41804ea1934a1f6a74fca3b1d3b1c5c51e4e998d4619fa749c4a113da290c5198e9313a53a5e29f844e9d2738a474c8e93134e20a474b4e939ce63a4c48a88a50c7628fc51a84fd146e215619487df07560eb43ed878f12fa261c60289330a2e14641ec866b0962397c425819710a93a6615b8e731d32278c6508917081625fc4d2878b0fb61a2c33487150cfe277a74cc2b71ce63a62749c97f1d2d12862508a389cb30a843af44a18bf60d342508e5914663a4c4f64e9b875a0eac56d4e99910225f474bce95147d3a4615b8917134a1f7c46c891b12222204451892d1d22328274ac3290f1d3a4e51b8e291ce6290c51a89d309fa069451f83290f1e25fc4be8987114a24546028b5f1266145c28c8e5f0fbd3a4672f85189cb338a472c8a329d1f02e43064e599cb228d2746c6a90f3d3a2e15e8e649d131e8419d89b69cb3396451b4e8788ea1182741c5411cf70cec3d04e599cb227b273bc0e515a939664e98e731cb239dc15b8e831cf63a1631986310c5e269c4d28c07122a145c2ab855301ca397273bc2b71cee3a0e48b89a51cf71f7c5214e778ada290452186330c62069415b8bcf134e26944538c07117e14643e9837705be34dc1af803d06360c9c07188191ce3218404d4e59834a0adc27e8e731cb2220446c8917194224b445189111236269428c8a431cbf05141d587db09622104423885d10fa39c42ab860d01be397a738c2b70aea15c441d837905be34dc01e832700d9396652086330c62069415b84fd1ce6396445289151ce2155c06f80e506a20b7c69b832700da205442b4e718ada06943e983771a6e0c6419387a10a8226da72fc35102ce0c9c69b4e5b8086156a72cc6310c5e39cc48589a50a2e14640a28a211485393629e8ca694430eac3ed84b1167a104a250ce5f074628842508a1a9c8f24542ab8e830aa538e61e180389c5f0cec6074df18c5e1cf451344a1894239247238e39139a39346f88e4114cd37c66f885bd14c238bc4eb4e39939a38e2723ca7514b616f45344e399c9a0adc1d18e5b14c6275c52b8a591a6a06942b78e471cb2220445888fd1c71396e51b8e558b7a28d2250c4a1139b1ecc51a44a1894227345258a8513ba29d44fb8a5b14d2391619482b70ade1e3c4bf897d130e2dac48b8c051c2724cc28b8d739c86182a4e6c9cd13aa27bc52882b706521e3c4bf89171ae61fb24e6c9cd14c2275c4f88e2f14b127366f88e13139a27f44f9869d0f1625fc4be8b6b180a145c73b85189c27384c720c9d914de38be0d283290f1e394c4bf4e13856e15bc72089e31c26220446c892d12fa244448d860d0f1e318c28c8557063e217a709ce411c5e1fb26f8c9db14f627d419482b70f1e25fc48b8df10fd912867098a4b150e29d44fb8a5b14d234d42b782b71caa2dac48a89170a0614042a983db00c211dc72d8517180a24b430584a11c8939be1fa800711c1396e2b7850108ee140c03083db0952391272ac2b70ade242c49785170c16128c72a888111b2) (q (ReplayFast.packedGroup 6 0x36c44bc8e931a6e0eac1d68cdb0f7a161c7aa883b1086211c4ab85cb1ed60d8c46189ad0fb61c743764f6b914e36c42c3883b112a3da60cb82389ecf172c7838bbb0b0e3d9673186109ec713c45224f6193323d627afc4050cc53d767838f5b9dd22afa7a8cf551ea13d664608cdb0b0e36ec1d583ad056e0df469b8e931eaa065c7a8c8431ea20d8a7abc0430a313d5615b8e9305b6208c01f887301d13d4e5be8eb89cf339e45214f49827618326adc1671ab539e6250834d1bea39e47a48a369ea3226c11c4f4f856e26644c988a711ae22f41af835d031208e400d81a101d23d3603082de9e730adc1be8f4b176a269c4d288a7172222fc7788e9319b60d7c2c58f3910da20ea7a5c2b706fa210442388731e96336c3de858b0b1a20ec5a8ce9304a22d444514f4b856e26644c988a7117a3ce41af4f498b06336c4c98b5f0fbe172c2e687dd06fa0adc45e835d05020d7c4cc8d230a9a2bcc420887301d23d1e03485029e8b01a416f4f39856e3bc416d806101d139e61a684a11bea3ce473c8a36975f17645d74f438962145a7a0c5d918122f9a73cc9d30b06336c4ce893313262d7c4cc88a707560eb415b837d1e6e0c9c6ff89b71cf2069416f80611e0e3cfe79f8abe9cf32ef473c8a331e0a34c279fcf2b11ad3ce64e983ab075a153479c8a7b06523cf63c78329056e0df44bf8b91114a22fc66d87bd1d7234dc77882db090e065c030883b10da22540748f3b84720d8a79ccedd1e6f160c66d899d1266264c5af8999114e348c1d583ad056e0df469b8ef11d260b6c0cb806107da3c1e2e58f0687db211c1f68abe894312844f64f3593f61c5c4fc4f118ada3c42799c7d30fa21c445744f31908e2afc76c88ff0a020fc41f7883b00be2062797c6ab17953cb64238abf1db223fc032805b07db20ec1f6881890373cac440864f0586206a795c6330c622062794c63303bd3c9e2e385188943128451b4f258a06120c28244a189422902789c3eb0cbd3a960e98ea50fb93b560c8824a9cd30eb47344bf58f622f3c5fa89a491571e3c4bf88a51d263bc44c3893312fa2d7c3d881971e2a3c4c1d683ab0fb209f2250ced509423bbc4554f2380d2018441d883f102a20dc790c1cd0026084a455c8ab14853c7e37d865c9e17152475b4905920a140a60dc881127e19325dec5351cf522ae4558c1b177a38d44f14bbd983622ac76e427d9e16059c5de420f856e1e3c4bf88a505ba019c0308e931de2261c499897d16be261441588bf0fba1f7c2e685cb04fa3c044238abf106621e444e883b10de3b640b380e90c260d94268818300260a9c107427d84fa0a04142820f06ca03a44388f1d906e004a78dc2370da93c6613e82850421214e48b850507aa214a780c78f12fe2dac7804f158f1e25f45af87df0b9617343ee897f114a3bc445f8b6b032e0adc78a88bf16d606840cb81a5056e160476c8843157e245c391828110a60f541ae82d70a093c5677d8f150a023c5e1ea89169e2b207c40e8873109603a414083649e271e3c4bf88a51de225f45af8b6b0fb61f742e685cb07563c06423884b157e20ec76c83ed1df6207260dc8ab13a63c0c60d4efb80c223fa1f6c3ed0a01306e77d82b70fbe0eb41d58a3f0f1e25fc4c388a512663bc47498bbd1e16059c0338f0118360b6a788c3770fa53c2e43c887b108e3b64783cbbb0c153bee4d38ed390521e3c51f48ab93a622ac18d83271da528861ec8a209da73c2c50248ab9df63c0c4e98ed311562b1c2cf8f071e1f1bec51c4f078fa60ddc69b88a3180a274c78389a70fbe0eb436e82b7126a28ec7868a330a2e22043188a209e1b14c46534f07914e34dc60dc37718361f4a455c715069a1f443e783770ada167c69b8399114622ac126826916be24cc6fe87df075a0eac7838f0b936e15247444f078c1a182c0b284cd1c321dec51e4ed39da6069478385c71e161bec2788a5a9e1706940ca8f0994723c1432e4f07856e0d346fe8a391e0a1e7c19d89b70df63c063e887cf06ee15b47804f05947232fc35a8e9c9e03019c16d88ab16e23182769cf03034a28e437d81a51472065415b8f011da6197277dcefb1e07171c77ec4f114653bee4e987db134e229c7498efd1df60eb43ed81a514721bec4d288bf134e22cc15b87d11e020ddc502835f027e0c0277ec9d31dfa0eac3ed89a7114e3bc415b8dff1e063bee69b83771df53c0e4d48969034a28e478086dd0e0a28f470c82098eb208243ae4f01934e229c3e887cf06ee15b416d8e1300ce28cc4db85351d113bf62a687db134e269445f88a71de20adc77d837705b60d7c030806701d221cc436887902ce3bf277fc6fb0f9d3bf64d58933104616043064efb8fa63be660d87d09def15246534ef5847e1b52779c091135d3bc615b837b00d20b6a777c7b114853bb616d810d06bd3bae2748a629d7f197c32d818d1d7d3ba6437889704720d8c773c03f01d13b9644b8abe9dc31bcc7704ee38dfe1982770c6a10cb93b7e37084d10eb13b761948a3e966f069434e8b371a6d3b6e0d286509dab39cc2504ec9952a1c5c5474e7389d628c2424c2811091394e729835e894312844f64e6b8aee393a250c4a1146d394e46189ac894312845214e4186ee2d1a718c6fb0cc12fd60d28e52894339ac2508e7313a62fd41948e310b8217342e58a4714e2) (ReplayFast.packedGroup 6 0x28ea742ca3d135225a44d389431f723a4436e8e849f5725c451c4e918eb2133422c83eb080a3eaa742ca350b820c9c4d388a709fa1ec45f08a39034a34dc1bb87d509d215b45198e851d213ec64018fb114793ee651e869b147210147dbc4590cb6115424a8fb58972139a7d9cfb51f6637fa7dac7b11d961f7a7d9c8030f6228d451e85c10fb63ec638a8717147625bc3cb86811f5f07c47d6c4ed09de003a7d5cedb14713ea61a2896f14753db615b83791ed93e9e379865a9f4b160c7be4fa38cc224e436c4f9f927219727cac5851e8d33b66768c6090f7269c60389a50a2e384c48b8ed907b221ea6adc5751f2921ee43d88e5082626ac49989a7180e00b46ad4e618c1a182c09c816709a23982107c20f1f3e28fa7d0c3a916013e7e4e989a71f3b20a474a420f841e28da7cdc23706b93e6639f8f978e8200e27cac0df0aad11e62ab84790ab524761ec8412841f083c51f487d923a21f278ac1f1001d2886230855a90fb1ec43ef87db0e3a3d4447688591bf60adc43e8a21003e0de40d082df00da000c0728f6f08c2242c734c9150ab5247615b81090aea0dec06f8ac70aae1b5448e823711860d8a43ec3ad0756210443e8f510f623c5456c8931125e15c460389150aae14640728e68984f0724613420f841e274a7c9c60d1e0e33927c8c61108fe18327c7c46f001d3e060f986889cbf0ddc7c44855811202f2107c3290f623e043ef820f09fa0adc2758e6d146a1e3c4bf897d130e245c4528915180a24cc42a85170a32069472f4f8d83da0c3a7c5c121009a02027c2c4eb14692b3e34b81d30f1a2b3c7134f819e5a083a7bbcac70fa93da62e38e6c9b5f0adc6d74f2d89d613a47144e6d89d228ca71ecf6906c5083e1078a3699db15b47c449278d4a2f2a424c2b705b60d7c1ae806102862122455cf511f0211fc56c485387560ea41d68b6b0f6239a41f6884b1082001447389270bba146c7368916841f083c76589d3115628c43d887df1d663e1453785850b02214a13ec8ed1c7a24c44978d2311ae2454280855307aa33b2107cf77041e274c13e8f2d14613e2637d87d49e5b16142c08a3f10a7019c19387b10fbe0eac1d682b718c63d4c4bf8b6b114a0b740d281971e5a210c5f3885284fb09f45184daf86f636ba78ac1671c32184213ec58504fa28fa510c7b10fb61c5c3ef83ad114630144408a210a2d09f63d887df07560eb47a9827c841f171c10784f113ad083e78a820e9f031f647a88759090e2b62107c5c71ec6153451f85cb1ea63b647a8820e9eef3ddc7c089d314623e163d887df07560eb47c28a3e9f0f065c16e4f858f62318c796898712663c1a7c0c9d31e2b3c545184c6b856e0dec6354f158a9a3e0451f8067064e1ec415b8c6312fe229478a82dc9f030eac2e585cd147e3cb60338327056e318c7a9897f16d6229416e81971e593dde4e98f03115728c44558a3e9e373c6c1b148ab8f621f7c1d583ad1ea63ddc13ece95130e24cc13e420f86521ec4455820e9eef0ca43c78b0f1de13d4e1948f529ee308e41b24f6186fe1ef4128835c9cb31c7c72c4f51875a0eac55f4f3f8dd624da751c2bd1d45128625089ec9cf31f7c1d583ad0f7e1eec3058f0706fe120456d4b7d8d2e074c568cad10f1923c64cc899311aa155c2a980e506ae12b479f44a18942290a22ec45d0aa512864e98b7d1cf20d342508df506360ca419388f11ee2299c5068a7b137e3a0c7a88a490fbe15e47b04f71869a37d47c18a0b14de26f47bb8f511b563e027b0cc1519b523c651b8b7d064e39e425088f11ee23d827bbca0b1d0626f27b0cedd16f923c61a68df51b56336c4cc8993133a23545af8933146a17043ed8a310b82348c1d682b711ae154c2ab84ad07b6037c280860d0c1611f44784f51977a38a26d5c5831b552df64e98b7d146d3cde45f8f7696fb39e41a684a11bea2df47c18a3496fb2df4417899f19b63b4e2b98a3496fb3cdc5be83ab075a0adc1be8e9305b63b4c2b985c119b6264c4ce88d516be24cc7c28cdb133a24cc4c98b5f1c7f3c1c3068847022638fa769c3a914163d847418f5113792df65be857319b63b4c4cc4f859b623d662e08f070c162afc56c84750aa52df65378b7b16fa37547ac4f37856e0df479b8f83148e160c66d8993117a2d7c1ae87dd0fbe2ed414085cd1e953e0e2b985c11f03336c60a87de9e6f3cdc5184f7f949a1c5c5274043827e010c0744f7d96f6336a7bdc62f0d22193a7bcc1411ea93dde01f836316a309fc11c491f856e0df466d87bd090e2d442c7811102320d7c16d88a71181163e2c78823123d3dd62a087a09ddb3dd415b837d1dd93dd615b837d19b61ef42c38b511eea1f7c4d389a5114e22fc69b835f06ba20ec0cb8f55112a00ac11c4eed9b7626644c988a7117a3bb26d8cdbb17be36c27bac5cb0b9a0adc1be8cdb0f7a161c5a88ad910862afc4ab8f750fba269c4d288a7117e3d541af4f75856e0df4140871f06ba1bb446088a712f12d4615b8b50849f05f412782389ee71adc32e4f719bfe14f47444f6f807a14627b3cad91ece2afa7adc8411eb62174000806c9cf339e47394f6d83420b7a7b5c6d5052200e27aec0a500713d461be82b7114e0b6c6d88d37032e3a4c1d583ad1ed6264c4ce88bd16be24cc7a883ab075a0adc1be85871eb93dae1be82b7114e)))) (q (q (ReplayFast.packedGroup 6 0x28144d3831b114e34dc1bb8fb39b8a16a43e94f9f947a3adc51c81a5100a1ec415b83271f3e269c4538d3705ba0ddc0338ecf14613e7e40287db0e2e3dc66538a3a9d6f201475b4187830e274a7a2c8f709a5179e2f585e700713ca60d282b71d263bc416e8ad900c2214c7958b0310fd3c963d883ab17371c7c3ee42d78e1e2e6a0c3c2d71f62290476e8f25030e28f2792ca3f1dba1ec451e869f12f625fc4be8941114a2d7c75c87df0fb61c5438b871d14763e7c51c8b3706ee0dec7678e9b10a628c278ec5a30fa5397e41980129c83134c67ec02111f531ce2ad855301ca037c2bb8ad498b3133431648ab856e0dec7a2485387e21b8476d48379c82316216bcfb1106e202c51e8edd030f061c41789891155061e51e82d710a616ec3d8818718e61c5438b88ab12fa2b344db8a3b1466151420f86890a5207240548fb2830f28f416b88530f62061c639c7dd134e20a445541878ba217642ed8a3d05ae214c3d8871f146a13ac0c388ab92f628fa0c3c97f130a25f45b588bf105628fc7ed8a3110963c740c348538b760e8c3ec8dff147e26dc194869f0f1a15144bf8985114a254475c8853146602a418b85290392102c20f86771475214e3c6897d180a26144b4897f0c0e174442988499ce628d216bca3d064e0b5c42488ab18d71e3451f48ab864e1ec415b897f12fa25044528b5f176a1f7438a87170e3e22ac2eb8c6b14722afc7ec8cfc98d73e7c51d48ab864e0adc4558a3509d628c403382dd034a28e2455c2b71156165c2758c6b1cbe3162635cf9f149922ae7cf8a6a90931a7c51f42d7864e1ec415b87d9147e1a7c3c6897f130a25f45b588a512d22d7c75c8c6b05ae28cc2748a3118b20ddc42488ab18bd21262ea8bbb146a1d642cb8c7285af31ac2ec85d1115628d46308e72830f2afc44b886f1d720ca415b8ef11092220456c8f25056e0b5c030821301d2061c7b848538ba217644528b6b056e3bc44558af310a520de3d888370fbe269c4148a3f06523ca27edc69f147920de41b89a7105228fc71a8f2992f628f241bc3ab07520eb43d882b70fb61c545208a3f1c6a28f434f87170e3a1e3451d8f51109625fc4c28f9f106e22244a088a5105628e475c81a5166e0dec74d8fd90dc2004c3268f2904253f660d286e105ba193402c8f2a9faf1aa43d14cfb8e3e0a8467d4fd59fa23f4c41d85870dca1eea7e9c58907021efa7e8c37f1f9f1b9c3de4fcd980e348c28c80b90a0532e65ea86df19722ca27e5c9a713563f266918c071266140c74785189f8f096c3de4cfb99f61f727e2c6a30cb93f0e0e98e269f8318dc0e686729f3f1bec3528f9f0da93efe46e8ad9034635c27d8cfb113d93ef6499860e9be71aec6f94fbb906e20fa7dcc4d1090a1d627d8c20f14853eae13d8214841f083c51b4f83831208e27bcc3ad0756211c47b858b0b1a3a6c37382a309a61d727b6c1a51e9a3caa7acc54912791286421889b06fa0adc2504e3f86fa1ec4451882f16be267c3ed8cdb0f7a1c742c5858d0dce3a6a13ec6e50eb1083e4e9827d06fa1ec415b820f1c7e3e0c518858319b6264c45e8b5f06be1f7c5da87dd02863d3e15b8993117a0d7414080311082226c4398f4e9ddb1aec32e4bdf97be336a71fc37d0f620adc1d683ab1462160c66d89991326267469188a716be24cc62c85031c7e17042e38e3d9dfa28d262cc32718b136c61ea85009ab72f7c16d44a1965e3de471e420f84fa1edc10784a1101e3da43d88d5b1b623e0c7c24db19bfe26dc2a0833b0d821e8a6adc7b1064e356c7c187df134a2e447764d5b8f620adc1938db1075a0eac2758a350ae6356c66d4f23800200fc7b682389d67081c3af4eab85461b9c3ad4e918d161e8a661ccdb1986182a6adc9991326267445388d516be24cc7498f5899db1c7c11c884311352fd64ab86ec978f006c15b8113021638f416f427d84fa274a43ec0d501ae049c0b9427d841e128443e827d14812cc6044851890f71abc5e5427d900621ec51e87b1056e28c451a85c10ade09f44d389a51356348c46b8915126631846ad85530aae116c07280e3178e28e437d86bb1f3e1b6213ec56f0b821ec415b87df0fb60eb41d58eb30e3a09f455f487b99da3eac51e8a311e0626dc4d287b1056e3ec443d83191d2125ae2a4896a90f7269c4598fb9134e229c7788e93135225a44a788b31122250c3d882b71e46281475582ff147607245988a3317ea21ea7dccfb9136d3306054853519813ee638b8a3b0a921abc6c887a303920cec7d9ce2714093ec64db87b1056e37fc19d8e918a923a443d14f23936e0cec2a487a30d161aec3578a39147606943178edf12520b7432783d11e453eae7d58a3c99db0adc51e8fab134e28c40338327114e348c16e81a514720b6c1bb8cec9f571ec47d58bcf1df93eae3d88dff1e061f6c38a871714761abc340867f03e21064742c4f9001d21f6275887d148133f61938c6b1d262b6243ec20f1d0a21f44d388b30f620adc51a89b70b823eac6ff8a0506360bfc75581c9147617044d38c070d5e13a45198cfd0d093eae2a0833b0f4625bc35d8a3b1f5328e431788d690fb12841078803147a3a1427e87b1146a17043ed871509d221f45194e858942083c40180b71f6628f400c8e850e2e3ec47d44e85934a1ec415b853d1d0a3a4635786bb1f56) (q (ReplayFast.packedGroup 6 0xd7c79287dd176a050c38b8f4f157e154446b81891b6218e2104c1830632081c1be87b1056e181c66d8fd11d66162c2c6882300422b6441d887311f638f42ed85d9157e1c7c1508f25134e26944d488d7117e25a41ae835f041603a400188770d2a080a103c37d0f620adc3038209134a3c943ee8bb5040e069434d86df0f7a26644c98943114e22f432682df06ba0d7c0c48631028600fc560420986fa1ec415b8b91117e336c3de8fd11d660d7c37281110b1d081e78287a28307060c1be87b1056e081c1048183042a228c106421599b615e4754420d8306336c2c687b11316162c1be87bd0dba15e415b8b2f032a394c3d8814306be230c4d68f090fb9081e3d8802d005e175479c418386fa1ec415b86070306081c104c9991326229c45e8b5f165e3a4c1ae835f1e4a065c0a18b38840f1ec4759891e83071ec42ea8bb5182a247a08ec05d147a060c1be82151332229c4c98b5f117a266c4b4899d04120eac3d88607041a1b94373820707b217547a88e9b112e01a45e380df02390f663038209042a26644cd8969132622f45af820d0dce1b9445387d91c7a17641ec88aa840f1f643038579040e3de2106cd230fb20eac1d687b1041a2eec7bc884711ee134c23e850087b30eb41d582b706fa1f647bc8f511a461ec446b83d907560eb41f6c8471e890f6600f875c84131f641d5837d0f620adc10a89991336264c4538969117a2d7c7788b2f05b63a4c0cb806107b20fb410486e51d36175425043ed9a460eac1d687b117760fb21ecc8a71d263bc42bc8eb6842b336c7cf8579040f176471e418380ba28c42758a350ba239b202ec54300b902ee435891280bb0df43d882b70c0e28f402e87df134e26944d488a7172222fc4b48cdb0f7a3f441ae835f0dba1b9436f81111046210c56c883b017621cc44d88f9030615e4103820b047200ac46b80e9000621dc34a84d319f5082e0c488d6840f00b40178f2301d1060e088883b129e1ec415b86070306163c34a87171f82081a05dc8a7165e065c0ca81110c0e210c56c889b11f208e4017871f054202ec345820389a61d7a05dc65d1471017651e820300ba1ec44c98b5f0fb61c7415b837d1332229c4a183ab075a2afc05d81a50d361b7c7b6864c8177080c3d8899316be1f6c38b8183017501763d8899316be1f6c38e871701760c9c1d583ad06fa060c36f899912861a6c0d2864d0c623b6c45382b705be264c46a88bd157e017442c88ed11e23a242418a2080bb250c34d81a50c9a18c476d88a7056e0b7c55f88dd1e5601747ad801f07e5080e05d831907560df43d882b719b61ef47e886e50dbe080c2bf8f29108620ec38e889b0fb63a440c189a7134a253c45f8fc104720d8c103c0e5102a18d446b42038f620df43de86df0dca3f4466d80bb07560eb4105858d1ee238fc411884310e6226c3d8871d0fb626a44b489a5117e269c4a78319056e3a440c18fc104720d8c074806105be080c103867709461d7a105c3190f620adc303858f0232044474881830e2e1f6c4d389a5114e253c45f82df1f820d8c1058b3883070c640c1420b840e080c10583190f621c743ed89a71352253c4b4875f094619dc0c1ccbf0f4502ee1d583ad06fa1ec415b80bb1332264c45388bd11aa2d7c59782db1d261f6c0cb871d157e225c11c8363021a00fc56c8ee9103215f422e40bb8f620df43de86e519b63f441d483ab056e060c74d8823107e210c38e885d1112226c3ed89a7134a26a444888a7180e22fc59782db0942065c79b8579103a01b422f88d707b218d425a81df0eaa1d5c10a80bb0a3639b4518418387560eb43d882b71b5e044445488a3105622f45af83630fb61c743a9874f1672065c0c182109527061c5498e949d67175c2ea837d0f620adc66d8fd10aa215f42bf835f15b2230c55f89ad1e49394e1be87b1056e3ce47aa8e531e493aa61be87b1056e22f45af835f1e4a2ed40a18f4a91573a6c455820b1d651d7643782b7003a11f428380611dd203a40c48362841b1d64106875c99db1b7c3ac4a93952628fc1be87b1056e0ca44bd897f12fa2e4445288bf16be336c3de8fd105b23c946d786e5032e3aa41ae8ced0fb93aa66d782b706fa1ec441d84a1112a154479d4e959d52061a549c37d0f622a4c1948b371d2a3d4c4bf8b91114a336c3de8daf090e2fd64218bf49d531ec476e8a3d1d5228fc4bd897d16be1f7c3ed871d1d260df43d8897b12fe2e4466d87bd1b5e1b9474d4f9f8f62336c7e88f718b1a162c74d4f298afa15fc74d4f1b932623542a94eb78b161282754c37d0f620adc451882f117a2d7c4cf87df0fb6336c3de8fd10e2a1c7436e86e51d36044478d4e8981ca037c0364187830e274a68dcb7111b120de40285a30a2218b421f879c830f061c7d88f9f1482150c41b4bf39fbe28ca41bca3d100a16ec3d882b7069a3f745f9883711463adc51c88810c5e3dc241bcfdf100a28d42ea85d7106e39b451882b70f6228e40d2869b1e520b744308abf1ea2019c030809d1e4a3a244d38d1b140920de4028e6d14622d2c3d88a3b0e2e20dc7448dff140a3aa46b54837856e20da7efc5d114693f762cb86270f9e1f4c0948271073133ee3d88abf1ea233ea7eccfd9157d214642885dc9fb33cac4404f9f830e3ec45208543100a1ec41a68eb7147206947cf8e891bfa) (ReplayFast.packedGroup 6 0x15462528550a0c70bb4178833f038541862e3860a9d8f1fec3e7489187e20fbc44841998c5e41840cc90631d8d419628d84af0a310666594893703313b1e7638abf0422095c56c506383a23c643395061834606660cc8ad4a0bf1bd43ba505d8a86329a82dcc210a0941660578310a0af1b0c5994bdf97be2cba82ac7411e95414e3fc87eea0a321dc1c18b80a09f054c058504d8ece18a2825c5bd0a2d41260448316a08f175c3ef5045815e0c5a031c38500c60b82821c5d917cd41066038f26a07f1334229503d8ba2146281dc7af0ba21f7a81cc7f90fe140de2de8518a06b160c28044a18d621282819c69d0f1540c631a902f8c6e2072816c7430be61fd209ec13b027a1f7a815c28d0561403e0fb8299201d40a63fa87690fe1409e14b81f6a04b0b0448b50238c26129426a50218b2e2ffa80fc38f05e140762bc87ab0f7d406e2bc8502a03320245e1501780c2211280ac58319b5404e44181aaa02312bc338500f85221b52806c2470db5402e14d83cca013091c1de8374a00f026418050058d621e8a801c3ef103940063ef8bb510a13ffe12383749ffb16f464d4ffb8f421e7435e8344993331842e88c98966f074c59b4ff99ab61ef27fbc1f50d113fd65dd84d29fe70ec418081470fbd3fc601f80e69f9f0e0c7e74fef8f1e3fb664e851a8c9323643c3891716e220bc4bf850505ba19243c84feb8b821ebc3ef8fe98aae0e8c7f3c0db06dd231e1c48823118d3f963178ca09fc7162c3dd4fe1863e3e927a4c5c91e913f7604c85189fab208c46383869f7f1eb47ea4fb5910225f25d0c1d306462e844bd42af851e0aba7cfc6b317a536ce3d883ad1b65081e19582069f3b1fec3f64f7d88fa11fc2804f798236045c2814f6d8e3a172c3ed4f5b87de2b027aac7150fc13d4e1be89949e9f0ebc6db87dc9e97091c36a4641972219043dd4f3d89fe0b72797c72b1e5d19065b589170c82140279dc69d034a321e643878c9e7318c431988149e6f08c411a828b056102ee05d80bc9e4718a43ca86249e13150c3ce4eeb8d0a1d040fa4c9580ce325464d4ee981b203540a681729d6f1bd43694eb388aa3ed422c4ea980d23a561f883ef15a93a4644089929d131d143f7461782ee05c430b814f0fe1303e1a08c0e9ca71bfc37e80289c7f074c31a8303012e20726d8c34119f701f41764cd386ee0bc265cc6c108b1307e1f384b9084d300e206840f15812f1e1ca839700512cae3e887cf072a0e5c5954bb78fa21f3c32e8131183d2d361c88393169922e645c8786969b357c01484990f9d2ce61ef8426966f25343394af795ee22c2569c36f04c60dd2549c2b50d1a18bc65e81d3127e2cb4566867306060bfc0a283b494431d645ab878c935b06f432e496589a63efc47c494b9286229c48fc64d11e31e1416c48378b461f3c3e98271106e00a424a88bd8c4618b40a88170906f04a4096883691570eec1b648a98dfe1bf417582ef114704b401448978c660ae446b4891833e2b4a43bc3830dd61ef23aec6330572245a3abc7a90dbe18bc34687170eba1f6c3ab86711806334c4a6894f090625045c8896716521ef43ac881b823609640108bbb0c1223ec26947578e2e1ea43ae87dd0eae1f6c346862f0dbe206c4b3896512862e44594864b0f761ef4241811b04b218e2435c335061d206e3d487170eba1f6c25787dd0eae0524346862f0dbe1d64423882511ee23a440d864b1606266c3dd847f0c12134a40dc4af07a211f420885c709a51d7638b868d0c5e1ea436f89a7134a26a44a1894f172225a4594864b17aa32e43dd87bd0eb609642418279023620f231ccad90c711d5e38b868d0dbe0a0c13d8bd512961d6a3aac37d0af2241231cc4af0aa3052455f44b586020a0c18144a183d60ce4118447980b2117615d82da86a31afc00b8454841717545f340c1818228fc194820b07560eb41a885791ef90d4619487b11e7903067d880c10a6e28c2060c20b06fa0e8c1048fb11dba37fc51f8a31166e28e422e89b70d6e0d4420280c10ada169466d87091332198c4538195165d0306202851101960304188445d86fa2cdc51c845d1461082e1048fb1041608562a1820d90122eda105c2091f62082c51f820d14820ca41bb8b371472201c1a68705042a165c098839904c609b477186d90daa130c1f08c4e842b1c1463a420d8652085459b820d1481085652087b10e9a0ea41d58379041a0ca415b81a50d3a1e344bf898512fa2504452882b05ba018440d8917110e227c319862f0429083651c88070e0a1f42105ca3f04123ec41058a310652083459b847909d629c42e88eea841b0ddc106420b84123ec41058a3106522cdc1048fb108f2290222ec0b708b911e640385a30f9e1c1451c445d80320d462728b4c84173e743d889a70fb624641a8837906f6082c1ec845c8417082c518420d841a290222ec4791d350f66256855a84170ddc105421583be0a9c108420d900e3b3a105c20b09d629c440387d28417168c2c98a70841301744e9420780ce318c0c4cb0f05b5061e34c89dc830706040d5411d8a3232743c7405d830e3ec4549805d147a04742a181830632081c1be87b1056e06240d2869b0dbe1ef44cc89931286229c45e8b5f0c9a0d7c7928bb502863db455f418983060c64103837d0f620adc10489991326348c45e8b5f06ba))) (q (ReplayFast.packedGroup 6 0x3712845d08b0f9d46f61c78dc50fa604bc17651bb8e0a46e66bb8bb6908b09bc01440dd897e0f94238405f95b2206402f80dd10892cfe3598b3e815b02b418b51b78362383a8dac00b016146ce3a487f4a1271a3c663856f0e2e424a8d8c29b05261b528d7c5791a5946b607b8372a3571a3c4fc51678d8a459a8d4c3c3234f0f0401c51a5802e152a7f8c5590aa6050c7f851a38bda442639c87ec99fb160c2e387a9134e26944d58d23180e2e4449985010a06145c69687bf20c20fc408b840f0dd633f2113d109044e00628d0c3431bb5467e4d28ac499e70ea415e8cf2a33b0ea415e8306813f027c0074ccd8f5233328cdc75713f5466612f82aca32f011c07351959f9a18328c9c1e5046146460f98680a31f245c4d287e2a31b09b41b6518b96be23543ef87db0aa60a1c2568724a3131abc340518793d60af44f451858b7a182a8c1ca3b146e28f451c8a31230318bc2c186df22ff3a443dd517d944a06944e8517b82b20f128bcc0230b7145de51486df144945d63d68a1a9a5718bc6954dab9b5629242bc8a66896f12dc24484e6a2e7079c1874c3182e605d40938c30a2e30ce41ba819103ed3a261e08e88a2df17dc5d14af795ee2c028b6c45508ae1244204516b851a08ca8b4c1591641459e00b8232a2cb0a6401c50df9b561eea639c7b318e530ae15e8c2a81830b1c060405d83fe0172104c7d70411083e163820e992b13a486f45b3856a32522d7c5af004a16ca7b3c7a91ecd232e1c288ca818307fc060405d8fae01725d0c69717411d5615b875484130b1c1044f618f5a3d82107c7d7041d3cee1948f3a992b0c7464a4e2d869a38b26b5c7b11ad53f4e3d68fd290a71a6c4294fd18f5a3f4249bc691126d39761eb8e5c9ceb0f6c73a4e078992381a899c7ad22653cfe3488f3e84171ebc1054dfb8f6237ea6b6c7b11ad9458e39e86889f0709447c14ed585223b52834c18f20d1458626086da8973115425c8458988b311401c515f8e7a1b52827c051209d45764f181eb1519456e0e08660a2b30cec7ac51578752389a8aac05705d9454e00481b71aa145462e085730c15453e5b58500a29b016416e514b92720db28a4c3e908e1451e1dd830ea28b0e3c7c4514381520ccc1894081801202028a0cd5121ba0024858513f92721b5289ec58316f634b27e4c9991f92267289dcad90aa13d4e3d68f52a2731eb41be8ff8a2631af489851378b962f9a89ac07d067a0bba899c37d0f7944c62a0912f86861e8a896c25904aa0842895c6a50d0144a60c781c297832f04228512784921b52892c7810c95448e03e82f0a243078c187511f8012021a48fc941114a247a549c6df152544763638458a2370f9c213511983b619d288bc009031a354288ac2b5060505ee319817b0c9925864b08728987f1ccc61f51138e4636641419104a22312144634ddd856a3772887cca90fc1443666787dca217160c6964da78b8e160c28b8da71a59442665c8b3908ad441e1f88cf8a20b18bc3395103867602c2880c18d038543fe371883a838b08d4119818d0389328e2e38b0119461472583c6dd160d43f62bf857d15b143ee3ef81450a3143e63d488fd16d6348c5af897f13321f6c3c5874f1a5943de2c687bea1eb0cec3d150f38aa61eec878c45b0dba1b4a877c6a30f3d43b632083f4a1d71aa462050e9879a06441ba4f438e3e0ebc6cc492b904a24ac2ef44b389663d0a5d7cc0516be2eba873c1b705e143963918d98a1c7269c4d28d23172230b428050e197ba406a86fc4f501060bc2252c4a509661d62557c6a7155d4376177804b1aa1436e0b1860ca1b31fec3e950d7862e088418850d58f162c443274c758dea31d2869cfc11029434607f8372a19f044c67eccfd09a9433636f864b1606266c3dd50cb922e22c45804e659cca40ea864c05711fd431e2058c409f0f0ae47c350c5875e1c7c3f050c387d6196a860c1c90d0942fe06c80d7009602d2616c3eb185a1eea85ec6dd0ef142ee0108ad911f62afc09e84d50c2142e622b8b3908b1421e3539086a16f1b0c85ac3390f3d42ce1c7836ca1630c4c8138310a15f002c04150ad84921b62852c2ef05d604b485250ab85d642a61c5838d0051429e17782eb0cba197c0968499214b09c401450a387f6003a4b0c82512c142862e387db0a2e12c4209509f848e0db414d86d4a13b09ec5cd509b8d622d9a84cc7bb0f7e1b941c0883aa12f0cfc1a08018a12b126c0988028908324543d785530aae1f7c2568141007e0434143884110962afc439881d1e56039c1618916a1271ebc2e0878b12fe25f44c38cc719f224545af893307e2155c3ef8f070c1605041438d86a12342342d48d5d1772423e1c887d09c77156c2a98141022238ea846c7d30f9e0e4c5dc508b958e0e5c3e9508983d21a02465c37d07060ecc465883aa10f1ab43894f158d0219fc20c8f1498570ea456282ff0e2a30aa6f6c0531bd93f9615a8fe4a10b13442c09060a1070c3c18981590161307e22c8c1f08a942060278084a0ff41fc17f830103a602444e1507f94ba3f0c50f507d85de013c6a85051834e414283dc3d10a2d41e60cd8ad8a0ef04c4092837095270c6c54950758f5e17443ed5073891611c2838c269056141be0918100a0db098c36c506b90522aa2834c2610495419e09281029ac30c7c15a8d610f19) (q (ReplayFast.packedGroup 6 0x1aec35b92bd236200e4946815d236200e40ac8529138e1d2c36a8191078e05641d1831310220c643e792a525924a544d3882918d54b266fa87b114594a563ef87dd25561c5c95649c7a36200e40a78159074646a40fd8193047e1b4401487ed10261f545e38377025a27b4068929516d622949648a5118d2271a964cd3d1c6a0b6c51d92c900ce281c5be89d4a59326bc5be89b2a58f28ac50e820713694b1602e89fca58738cc3c652c1a5460e7495f803905361b4a95ed2bd257f05740aa856aa57b00e45e2829303254aee95d8fb114594aee7d88a2f144a289c3ab8a28a57304840804bf9856e2fe2951c46d2545416e82d878aa56f035406b8127010d4ad652789fb18d22712951d2a3006a00dc1e585f3085a10fc3a184caa5334a6452552b38be615aa3c9ce350f2529ee3ef89a71a4620a43c58a51206a29ea952ca9b153a29549528a7ea4370cfc90d52b1867e0baa957ca9d14c6171c53e529ba536296a956ca770b8e2972549c9e715122a445008a9314314aae54b8a5f0b8e29e2954c1fb03254a9e53f903514a94a962c18cf8a54711b485652a194c2171c53d4c35986a1f7a94fc8110f9d4a760f18192a537171c53a52998b0629d294bc2eb05e20cf40415295916225fc3c58a15138e3774530529394624a462c18a36a51f0e4c014528d8bca053c312528b805211a470452898daa1bdc6e391ada15246b2943c15902a60dd2942ca8f0af229aa5a7c68f169e44121d3c3a5074e2afa941c3950e1a1f423bdc59b1dfd097e3bd87750512097c35c82aca32706bc8c94c4789ca311a940c6b923ad49fe1628880a4fb19fc34486a703e949ee39e8bcaa1e72e4448a90f2a1e343c42a94e778d4e1a0206fc0df1ced49e614b81f4a4ef0e742294c578ff2315a378c9590de149d61e185ef0fe93886052834a8a4f49d4056c5f724ee1fa43f28e2103e60c5c05685271c1949de93a85f70bf21cf48d3d1a70fdd49d627a92750fea108c6b49272a4eb0f041e1925b24e713cc007527190da039a829c73b20a549be0f38314a4db17b47ce526b878602ac18b51e58e8e4792921c0a506291d560338a1b0eaa2902211c0af248502b682280ad2486108c007504587864112211c4230d1149a60578f98963713240ae8b1aa4cf1cd439bc73700711df63be877504d60ab2441c883107d49966b4926389e6498627a800ea4bf11bc8e3525d866235ba92dc1f100721d1c6f35235866248d292cc69f13bd495e40987f0a4ab08cc11882670561494e3a187f4a4a33544041924f8046070a926cb911b19492e34081f3188949260db82eea48f07cc922c3c1061d490e3a38749007149061dd87f4a47f0aa43bc523d95fa32c42d985830b0a16040d388c69fdb3fb43c5523b9a8e1fbc39c8038a47301e41765237871e2fb41768079177148d60f58312a46715e42ac523180f600a2917c6db12763b52916c33b067200626e1c3911b8543662d190d8a4571b1c29e83390f4548a619890a4a44f26dc1928a04a42f420c0f1800e98af315c90b9222a44b14f43608d32a4471f443e785ab178d0d861b2836105860b141c0837f15a948860d8865ea43f1bf43518e990d0203740c886daa43b122c36c521b835e0baa90cc7d30f9e485e3858bc6a1fb06dc3304f298f6625fc4be8b9116be3c9487e8f290e3a17543ed4f29875a3f443d98f29108e426287ec97d16be3c944bf8b911fa21ecc3ef8bb50bae211c55f90fd2131485600c8450a427091401c521183660e54178520f8e921fba708d20f072a0e5c708520f85e2482c28682d70fa948361b981550205482e03f82f0a4131a94622450b8cc2101c285920795ca1f52902c7d30f9e0e4c16b4e1180520b5c7085203963e1b545738271091e1c4a8ffc7f923fe315c1c88d5ea403092400751ff8ff242321a3c2eb068e0bc2848c807212147f61248192a3f71f745da8724a3f3040c0148155072208f41b651f786320bbc71951f58e5e1cc401c4b558a9a263c5aa51f3a3e6277434b8a80a3e71a3c34e89dea3e32a1c34e89e4a3df09747ea51ed86e60db4833c15520cd47ae7da878ea3d31a3c0d38b2904ba0b628f3c6ab0e6a479620e8682a3c718bc347864aa3c31bd436b51df825233ea8eec3750246040a8edc26f05e147662fa8038a3af06f44d6865f093242926dec5e91b7a1fb414d83c522f6053c29484330c5547564048d42a3a72ddc81d51d184da04c41cf51cf8f16261c499897d16be25fc5c885c70b0634c43d48dbb0c1a317c78387df027a0a1c67251cd8d5e114c22785490031472e56386d4a3930e4c1c8836900522ba4234856aa09b1d94826516986261a148b486809af335e43ac51c5877a0db414a87f49b9305746e445a18b42169401451bd8fc232a4882510f8e2e443c5ea4a6d95da27364e68a9d0f5629ca4e6c7a90f5e29c23e6d08b2382471436e86fb0dea1f345638703024a04bc4e691bd06de0dcc17883190d9a0a4c12481950386418c198833d043608948e48a39239a472c54b87af14d9473653787af1535472e3c08c878d32321a8e4c3a30dea1bec36e83bf007247243408a9ea3931e048b791c90c9a28e28e4cb03130a24fc56687830f2228545308b01138d27364e68a1aa38f1b643698295049547164e687d1071e286a8e1c2930495273684589cd238316742cf91bf978e) (ReplayFast.packedGroup 6 0x19cc5a181d900610ace15986f09dcf297464d89c29ce300e49a6800e8de303ec32b85b9205a1bc436985650fe91bc697c8038856703ec1598ec709f231f42dc85f5001e1fd46c484f10e2a00cc27587d50f6e195c31d85b907d61a2c35f8403178e4d5c36c81930ad207ec51f82f5026a3b9c05b80a502be05a45198029049a28dc51e879312fa30144c289691462416c67c86f11db214647b78e709dcf1e4c4bf8b6b06960c440448ee514661e4c4be8c05130a25a44bf8b6b256a14645188cf90de2182412bc75f04ae1d62378d35119f2160430480210de21d62772ca4913ea31a44df42b381f6195c2dc83eb0d1615349aa8033026a17d49988d8909e213e43f887f5001e1c540bc88130c0e110c21f86bf08061894159935702d605340c98029039207ec126827306220ddc18c8a41147e28cc50d878b130a25444bf88bf17221eb44ca87bf090e3b9c51d86730cee1e14207836306be2d4413f8ee496a30d8c5a8835e9dcf04442c7883b20b621b477353578da208fc2b580f100514cf63d6933ca66317d499853558b7240b401c874526a74ce4576534d83da0c5a97cce0f15d94b1e81a8a36951b29642c18a4490371d1401c40fb951a206c98f84eb09f21f3c204843f073a0094221934d224a03ec4084f6ba58e27aa07dd34d103613ac1ce86d909f2003c11b86d3263e10fc2048025088644940bc84730faa0ddc2168a8d0b720fac34585f51ed615ac3648d5701b603ec0ff82c7147e1e2c4bf894125f24d543c282bd140e284c507935126a54be63c5897f128228945118a1d145237c497c858526a54d563c5897f117e25041b1878114624d4451e8a3926a7435432586e30353220c0d45351a0b6046467c534d89d610240138025073a13e440d931f0da61b6408091c6a687025c601418983121e3296bca3f25ae25f463552d796be301496b8e2d14ca286464d89caa5af4b5c501534184c6472a952c2bd1409206e54685b907d613ac27c8c4b081210fc1ce8025004e11cc22186d30db24d3c8e381910202206c892c5e52681206e01a881b0e9617d492b4a7b8b0629da40dc71509e213ac345873d0d664d0c40d932f01f615aa40dd2a52592206c5158a99254228541d48a7a90374b243c5897f130a25f44a08b9112d22d7c3ed934d0fba4aac99286df224a1d64328881b0f7904060809213099215aa6fbca4b1bee294a9a7c6d3052a1b629a6ca25158a283a9a5d34b0e2e284c6fd8a28a697289c6fd8a10a6934b246874e258e8a38920d6c1ad03254d1e019874aa24b1b7c8928d0ca68b1b7c8994f6b9b12378c64f85f50fca3dac8b15343a5ba3ec49628a2513a245f44f58a2922ee19441948b1112f54d062b5862502960402967c03903ce0c3c18b8337259d4cfe507875714254cd651d933394722904982c757147937de527875714992a363628a8d263e31f45ff87d50ed2201c99a8401178e4bca546c3eb0d1613ac27c8c4b08120e7401386ab0d8a1b4c36c8df7238e1cb4397818f24262a342f29322951b1c5499992a5004a4a8c178930505d6015c18c8a8d1456416c50e4a8d9ad637fc54689a6a67b0df41b1533b8096003a99cd2130da94cde11f86d881f7054c07d83170322003a99ac39d0da531ee5218a33146e4b2463d53339f6228ac51289d122fa289c71a878d16223dea998c5b920514ae695c82f0a30f34f48c3532f862e0c3c1998deca65b0c3c00781ed00714cae1d48a06a65306944e75327881a145a654cca90fc54c9651683a9142d4c8e221843f0c454c860d289fea63f166c62545938b26312a98ec3b9076e00e298dca0f063e27da98cc2410db14c5e3d48a40a62b03fc0074ddd94c627fc50b8ddd1391377e2f987431bbd4c4e39686d4a62346c4120930b8daa1b6497dc46d0e954bb6856800e938f056401c45b9938e16e42af90ad15d916e697686bb0b724bb432b89c7092e0fac34584eb0abe1b6435f86b715da08fc01485990ada4bec9818811261516e697686571dda271c24b84f70b72166401484f90abe4c3e36c823f001d16e697684050b712e565ca878a8b734bb432b89c7092e15b434586bf0b72157c369874323520fac5188cf7258628fa2dcc55f26061b4c36c85b900521f9c1318b46a61b0c8c5be530ba38216e2984c59900514c1e50e8a55041227ba982c2f105d60ccc0415303825e04c4178530186620bba97fca1f012226d297ec29b0fd94bee9628fb125f333e450e52f786660bba976c9c709d64bb297ad1b107954bce7d88a1aa5e30df44f652ef8f5a18bc86652ed89ee312a7e1ce35147d2a3645988290f1a28ac4f18a8d1f862852975c1eb0d1148767c4839107260d9c90e8028a5d342a417852e7947a4b9636f8a3895272a4c54b52e38d821abc3a549c7938e2bb2970ca0f064a2702962ca2b15364b144f152dba5b628b296fca270e2e28a296eca2d153a4b6e4f2805d13fd4b6650f820913e14b5e50f8c9b13694b5601b83c4a5a7192c507517da2fa27aa968ca19063e280203bc077001d4b3e02880b09d7b261475e52cd867a0bb27fbc6b11fed4b065518a3ea573013495c52a3804a009c1cf49c789d64a8c4e392c10cae4a3496582490daa1a9435b874aa5970a5c95ec24303254a361de83bf007131ae913878c938f4a8c21f842d088e110c1f5868b2582195c35286bf0806))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c4c289512772261c4998b91039a29242e585cd157e211c56c88f70b1213543df81150c2507364bf89411e7e1a2c51b898512a24ee4317897f16d6171c2e585cd12ae07344254efd8d161e2c97d8efd14814ee60e8872322094ebe243864a9dfb28c44bf932312fa2d7c345898512a2444c4a08f3f0f522e445b586070a9a4c2c5da8f871df94d8e1208028a6932b5c00753239722250437491e3090634b2985c62f12fe250440b897d16be26144a8911317222dac3ec81490ce212bc3d48f8710a14bee3048a3898eb165c63a52d988d2127287bc38521ed073647381cc996f1a2c1f58cb701f54b0e130912891a314648f58145008a145c17d80311806234416183b29f0f176c55f8ad912ab16344aa49578b9a3cc24aacf790f7d073600281cd082219d240bc3f10dd2192a377c3290dde25544ab884300d23e1c40b82dca453052c08f81709ee348a4951935a8c1318245214769a5864b62304c6530c121bec33084f70ed232d60d88e848ed3194c30486fb0cc21da465a8f70a5b306fc5748f889ee31bec7b8936b258709b437d81b7178e11a48e34ff595d21f527b8c7d51e66165c4084cb58c121bec9d747698c12194c38293af0ed219840df81b715d2471c7c48469178d1da630486530e0a19843b487cf1e6609b457446098c12290a460c58d0b1620ea304ca3f196a23049dc86b70d1618243c54f35a5f61b52764c0a1001d18269648a411d3e25f45af86530d161f743ed83ab075a28f430486dd13a12b260db8e848c1325fc5c8898512d225f45af8d2d0eb2129423f860915923fd265ad3b9143522a632a88a893a319840db8aec919718d433848c1a7721adc34586bf25ba232c27584f1260e4b749b292c926c64b644bf897d11822e441d583ad175e3f444238f712131232e34592c90d7e4d943298a2713a227ac38b832926921e344be8b5f0fba05244654ba1a01e4efc0f6930a91974d94513871713a227ac194878d12fa2d7c3ee898512d225fc5c88ba105ea13c496c904309d64c1c65a86dd1b4634b43ad858b0542232a65ac66112721b5436c846d0e9609d46004ba1a6ca461c71992c3130a25f44a88b5f159a2e841048f3526452e8651389d114061c5c5d081d31e863fcc3ed8635060619dc28a84af1969345e89989ec918325f45af87dd11820adc79a4b07914a2e448998b07165d23064be8b5f0fba3cd4764897f172220a41be91330dba23044d3835d0fba08dc68b53bf8322403a9dec37d056e0d7271fc6371c7d3eae0e88faa8ca7194c07d53b98d164ebc36e86fd1ca603dc9de86bf27720ddc51f8793148625fc5c88da314814ef607b93bba1524ee627c84f724020dca9dbc56b0d9e0dca9dad3171ae54ece2f99108a63309b498893191f111da635c8769227d4ec65f681bf15d14ebe35b84f709f24bb4236856915da092467086d523621d2a9d6d0ad0492064c23686d505321d2a60bcc170fb94eae98493a98c5211243134f4b8e623d2a984c595261146368c681c0a74f11b439786d2913b211c44e82a6a2f3009c8bc53a584da0e829d1c9a517224b943dd53a19bfe290a9cfc56115a54e768549376a73727540e98a06a6334c642b18ad2a73328e49cbc7bb272b1b7c51e53938bc2179401c5391941a160c50352b9949e297c50985b3138944ee84e8255227541be83792b881f713dc07d538f83ce0a729c6ca0527170c8c4e953898ffa351a9c3c1e3061e08940c95383898a1324344538183de00e2990d32113c916e69c18a4e81f713e400780fb0b7242b42b48ce0a57b415401c528b81fa17942b54c4ba57a00e24a2c72d25150406369934f0e9503ee9c38c4b263e1f5407d8d5709d6102207dcc4b270e4c7c07d87d5072e2f1c2458395128a0402977cf2714b94aee76a86d4a2fb4d7c05845ff806e17fa892c1f3061d312e2759387128a03ec36086c70d5e45f462592ba82034d3c36991c70db213e497180350201312e9c384430812009c012839d087e312c8925293934e37f2892c6d3238e1b6427c9125020145f607d93870d8e0e749c08408928b03ec8be86af128945f607d87f709d61f3c3e88c4b15d23bb61368eec928b13ac2dc80fb07d61a2c9c38409073a1b04363929327024bbc512917d144e28743178944a5df4e245258a53149a4bbc5275389a7122a1c54789e513fe18bc0d28944a7131eb4692cd2526f54e0601384f92702070c0c786d8a70f1aec07d4a7b94f62932949cdbf25254e165468a62a5274a4c5205383952a160c53c4a7b94f62a3a9c0c02525464dde17882eb0682020a6dfc7ff1b7d0ace6fa87be81f728fc15980fb0ada0fac345840526ed4dfe6fa937aa6fb45d49bdc7bf26f34bc450d537799f228c29bac7810f5a27445138a291742280a9b9c97d26df2d7c97ccd6b14350ace07d82b325f24dbc3ea53718f6235ca9b7c6bf08061adc5e3936d94864dae50d9369841227b29b3c30f01860c5a9b2ca29041227ea028c051001d4d8e3c592c4a6c328b4511858314394d7e0ad935ea5434a8454d535f82a615aa97cc0fb0d6e4be2991c20926454d762f2856b029618a2991cac513d14be607d840507d61a2c97c82b310164c8c2f285e10aca4d3c01c535b86620baa9acc6090ebd4d566fe8a42a6630a943af52f9947e1e2c4bf8b6b258f28c49638a40a56b0d740a080e88de3) (q (ReplayFast.packedGroup 6 0x23ec36982491f1f13e47c753338e5a00a497dc4690da519264a280fb1ec600a4024872d1dea09041c58648928b01244a2929f8ff24702051c0a3001d44661a491a9205143462a58450928b1b143da894500912b3e5028a1b159e274a4a2d1790e5a251409781310daa44a41784945a2f22512631c071001d1ed6024872d0bc620043f640938c5e1e2c4bf8985131230f44a0896912a2067c0d391e303460fc41f782bb15b2008448b8887113e23943da8957054a1d6c3b087191c32038480b80950126104488c495792a225a438d910504f21d6a325ce610a31192675093488c13018444840499486012497d41a38c5e068a23ccac70b3e0a7e57387d283472ca4448864a809328fc51d868b0c12068c364933312ae434436e81ff0a9a2b1c08489ed053e31dc38b897f130a4a7c4a0896912a22ca48f1875b0eb23ee44948bd5033e069c13c84cf0042210c41f83d11c322384474888b103a17341f9841103b60184024429f83464ccc4ab829f21a21b744f6862f0d162714631897f1282478c27586dd138a30f40d38c6312fe22941958ac702121edc527864907e222441a6884308f223241c4529f8e2e25fc4c2894112d2254459491e30eb224a40d3847d09463902868c1a32666255c14f80fb21a24dcc9ec929ea6e713ac3ea837715ca26dc4f68a1b056e4dca324c9fb138a293c514832b00ce1ec415b8648a1a30a7c4ab93330d161e2c4bf859b0ada26dc86889eca6e7081c51850d194622dac6304ef9896e139c25e86d29d43090486840eb8b3a2b943e8404987e20ad43178e5712822ca40d388911046025c02488731e4e03ac6038141134e1f8272bc7b11d4232de3d88e56853f0a7c51f4bc18b3a1f3a14fd333196e4f745e086dd15ce28ec30481a30d921a2c9ed8c770e2e005c345898512d225443ad8bd526e60a7a5e0c1a31782204477c87cf26654dce38b868b26e52f069ee8bc10c12068c2a293dd196e3be4364801712ae4ccc34580fb27b22b9451d871727be0e640b7812d01b24dce18c833726e61e329efc78b0e2e09a4136898512fa25445af8bd5039208ac19b92f8a7bb068c51e4cb79df24ccc0d18cb710221f4a9edc19514764f563178c3c996f3be499981a3147a1f545e0c6dd147618240d185450d92005c345878b0e2e1a2c4bf8985128225a44a88759099a1a2c3178717196e2f0277cd3330c12068c364868b15d24f5477c839104d24f6c18c83370f1a25f45af8e9f25f14f6e00b822b147a28ec0e48b5b17a93be60d193330b2e204477c53d583464ccc2cb881115d2167c1368dc4a5af13c490b4957947e4ccc0d193d50c121a2c27881a30d924ccc9ee878b12fe25042cb93db004a234436e895725ae06545948a3aa5af0e5c345935b25ae16ec110c4f7004a23441cb82eb05e2088403a81212727003c2b586cf0325255e2cb802511a20e5c01180f712ae23ec9db829327254f766ed93db8b2e2b1c07d93db0fa9376e2a2833d00f205bc6ed53db8b2e422c5e387c927b3138496c53d78faa4b3403c8ac6a7ab20448e0d1c121154f4e58482f2a78f2e443de87bb04b216347ea93c710754cce9998a42a66300c470c88a1266124863ab8a788b2300844908590a42f13dc27c92168b0f1b942c38d2ca66728ec0d1860926654f46093812905d94f3e527875714a54f3652f875714c549fe93f8814a7971bdc55d53c98386063c49b53c787de245c16282c31029068e0d18a42a78b0a4c1b753c3856e2202649cc930ad54f063d88a1aa77f0b4c82d530b94460adc4fa4c338d1630ca947c5870dd234b292fd10505061f728d6c6eb06fe368a0d1c6c50345433e3dd913326c142ee43b883a99134e9c6444f7b801a497a644c0390e624ce263ac0f726124edc0948628957711a4856493791f611a436c48fba35a00a226ac02115b223ec26a48638e42103c33844d5957e135464441a3834628fa0e6cf3f0dd62aec88541a389d6068a039c073001d068e51d81cd0c12218c0d18a388ddf3ec451241a393a631d437a80fb126e1a2c0d18a31146e1e0c31786f50e9a1e2c4bf8985130e25045b588a512a224cc72886ef0ada3dec30587211f0f128c33846ef8f6e1d34468862f1c6a27b48f481a51e761bbc86a4f7b8ada2ba4281860d0c16093486741a3946224dc3c5897d16be1f6c391878b12fe261c4a088a51266068a49bc6f508d2138c2ce849c83472f9c31786f50e9a28dc7b3856d0b02161446890bb126e068c12e8f7b09fe38d417089ec9ecf1834305813d108e23dc26a83f10902192a7b1c46919af138c24e495792ae370c94748d1978e1f52431c6091472218c4e946ef87de1bba431c1cd11a20c8c196862f0d16335c4bf898512fa25445af8c05277229043d48be70fbe13c45198519028a245c425804510c6026a468c1cd262e1a2c3c6898512a24ee4317897d180a2d7c5f387df09e223445194f03a152255e1b7836d01ee4d8a0e6c1cd18ea255a0e6c1cd14753bf678c8d9904f60a0c10841cd93a61a2c3c58efd25f61d3434581cd065a3d8c78184f1255d3c0e4c28951277225fc4a08f3f1e053d8e52485c71ec53c0e4bf93230f52261c499897d16be2e445b5854d1e064c2c2788bb51f0e2962781c7a90b9617342c188471ece1efc47b811509aa184a4abcf03146d07363a68a4112fe250479f93230f52) (ReplayFast.packedGroup 6 0x300c47a9024a42f13c419893d9242d44a63458049074a024c3a1874509d613c490a84f909ee10240ff8a1b24ae4b0401c800f25521f548948ac6a55304d48c3878b12fe229438a83771aae4d5c954891721a223c40ca8193039228e45a78a3aa5531e2c4bf88a512fa30144c2895112d225043c08a3d147228ec5028a31146e27b4519910523d207647788b432661495e3a19257158e1b2c2b580f102464b3c3f387d2a4af1d143a187cf0faa1f9c6ab8039001e4d5c9c3521589f213dc574855f0e064c3a7cdca39192718bc51d476f940e27a463089b2812701241d284eb08121a2c27b84f90fea1b440498655158e003c0d782208cab4bec46840938da21e2c4bf88bf074607fc3db87d70a9a48548c392c10ede195404987d50daa0ddc7cd476f8da213c43db876f0dba324c563476f8f1625fc3c088a5230e25f46028acd130a25445b5894107461f5436a91b10ede098c8e1813502f228e451d8a05146228dc4f68a3323d20bfc5a181d91e6148ee24193aea42b1b440ff87b70fae15341e083c30ede024e36e8ac70212024a868c9f70c5e27e2649c1090fae1534049ca3d147228ec5188a37012627b23b7c7d50daa3794909826304951b46574855f127519565128a270c5e47aa1d2c0490caa1d141d286d12476324c2758653007213dc27c800f1a7a19840db876e9a7b394c36585991a791dbe27b84f9001e1d143458661032a41a40da818d0db24c242348569005205ac9d587e71c6a1e4c1cd897f0266229402b908126ce461c16e89ec8cab01241d286d1247619543b78a408cab194c019908f0caa394c2cc80f109ee15ac27c86cf24ea4aa4007476f80920e94368923b1926194c34587f521a224ac5e286dd0caa166427b876f09f241bc9c9476f8ede1e4a649c74308da29ec9848c929bcb1d0c6f251298d9634f6078856a96fb05bc3124b078a9648521d2cd3d0e2a2c1c54786d10d7e2794345878b130a25447e0897d159a01243a18745007204d4516840909e2298c92b8a17057a0c8c0e98b7d060619dc1d29342960f13ac36886bf1a7a01243a287430e2a194c204868b0f1625fc5c8803924ae4dd49b9866120d22b5c27c800f036e38cc9bd9361160e44a292bc3c324ad4dce36e8e530d961eec078856d0ad548ee35f86d09a7b102469c804894f711b449d492b9ca643423b6c1bb1dc51b4602487d70d161534368876d0c0e29ec5478a870c5e1fb438a84f10f16298c4c2897d12a230145a191050ce21d0c206923b142e076458685190e8a00e409a892a94f7012420486d10d1629ec3a1878b09d648ec69e8a3a8edb1b4420480490d161db454a8a8f150e28b453e862f09d6294c3c5898512fa26244b48951180a1fb438a8edf220a19c43a1923b142e0af446781d909e2298c207840d161a14642e49333a6e62afa91dc7f1053638e253dc6d10fda01224c1c46d13051db6368840900921a2c3f887ed053613ac3c587431c7225fc5c88d3d14f51b465208a3b00924ccc275923b08121b24345876d0fce1b443c553d98072029486b46d1930a254469e86d114714f1e83285de8da31d1438a868b220a072427b8039061e435c9358225001e064c368823f26124d7a9decae304c60e7a69eca3912fe45d45c889410c5e34f49cb476d809213ac91d84090d161db43c5537d829e056406b476d8fea25fc8ba8a391722250431793970eda00e41e08d3d9436360436f8bb323c644cc24193c714611db65c893970c5e0f0c48b8d3d254a2e444a08a2922ee2ecc3de876d23c54dce02f86e3187a094c3ad4a7b95162a045138a7b0dbe1eb43dd4d819b02284a9a4c1171fa94cce20488129927136c01a84cb2566324c21b811f0c4948ee024846d0e86102401a923b13064a7e012849b192548ee23680490e861b4a204c6b7081147de0a58038a3c31cb437990d0a25327bc2c189f4a2331eb49de50d1a362423e36a90690cc11c36574870d211d1fae3f59029852647842ae8bfe9ec71cec3f74ef59b8e4e9a204c409147d360615e891699130e8c3f94acf865225e23b6c48304b2046c7ea4649877648ea17ec67505fa2202204c0490c921db42048d470e5a2be43f647b5877a1dce70d800e8813192437a86dd08121a2c3c58a410edf25fc5c88d171435192627586c5009219243b78ae918f91dbe204876f1c6a0124396877327661fb43f785f5074600e41e08ace8ee71a2c02484090ede1e4c4bf8b910c923dec45f872d100213e40078c890bea1b54814823707460f0c520918726fa4d8497887ad06b91dbe3248049266603dc0248aed19120efc670464980921cb477a440989d61b143458049253e1ed439686490eda25143c5897f17221bdc37c8dc70ede1b743b98d81001a10245208f8f06ee3d8c00c854b08a238043f64f6380f23d8c1784f8f8f8a1ef43d693609ec744a436d85650fd93606742846f0db6470c3f749458be21fb23b9c6f70df2371c1c680f711f62f4489490a505e201e41a446498d8a012439686d5274e19244a280231ef603ec3da91291b021dcc0048c890bea44646a847738032008c8e187729b03251401180490e5a1b54894864900f22bb464485f525ee47dc81483a3159d1dce02490290fde3604700877321a12516024872d01f625147b180291deb3bd47c786d2959f2b3c51d464980921cb432480250046))) (q (ReplayFast.packedGroup 6 0x2cc008815f02ee04ac2b586cb0cb60fac51b8583206a2f749bd51758fce1b6c36a855f1ca6267e099814f02e9230e3d688c3133e37c6948937a9adb31844db4cb986863d62480c09300221e7c3f887ed1e160a6c51883c5029e0554480833f03f613e427b800f036e37c432e49018f5a0e6c1a284f909ee420400781b10cba197c729937307d604cc4cc856d1201024e52080931471311e45982bd1ada235c1ae80431f0607648ce4593866a1e7a049c093147503363ff879c8127024c2a180cd0b261ffc96c459380221e72113c40b099a113a066c09310120044066852d0f390336049917523060044113880909ca311c31180cd1972115c1ef8592844f004440484e50c56188c095930902e200d411386f90efd460e2a18092a2eb024c00888090f3d223618e89b681272904049888d22ea0cd49558a1aa2eb28e451b80110f46152451d8a1b00222da40498a310b061eb49cb89991a46250c4469175057a140c02b82ef032a2ecc94b8a12a2eb024c3d69182911b28dc51d9175012622343c29182911b024c518858326f626646918943111a4e1c5148a2513d62ecc1698502911b160c4464093981a024c490ca3b266e290240bca7d14ea29dc4908a7e812713c4049874d102d024e51b8a3b01262902771ccb71349024e0498a310b0628e43178ee31435024e51d809300222da2049c74d00221e8c2a48093252f13e427b908323ee3542026c04d0242020a584cb0905d93bfe83486d89dc7290c96489ed056e2904446ce9126f5205e40b833506724bca40bca3b146e024e50d8a311482290c6fa8dff14662f3c67e8a38802313ac40b8093259e004444687f71dfd22360498011259e205c3fb8f330ca63b8a008c093102e4b3c3fb93e30022165c6408ec704e20e6409182128023024c36393e3102e024c9678d350fee1fc414d93e5230e0f140aa82130ada00444f685491472281451889d3136e069418d8b6e8023205c04992cf0fee4f943f88d3505360f140aa801104271fdc69a87cf0d9615aa008c093102e4b3c3fb87a106324f8c94b93e51a6a13c43f883a50e2a1a2c2ce84f709ce109c98f8451002227b451d8a39140a274c31781d3034a084c4468caea7cb4b3c40b80931a6a1fdc9f253e78f3611429f2c7f115bb0f0c14d8adca7c74b3c40b809327bf1fdc8e052cf8126205c96793df27c320142cb8efea7bf205c04989d1259d3b8e574826d1dc5274635e92f30ca61bec4e853a99e662f045e352cf8126205c96793df100a165c64087cf04e20e6409493a8a7bf024c36392cf25e54f7668d8500a59f024c36392cf14754d76402859719021f3c5e3848f092a4d7494f53db900a47025d4c80517514b3e049881727b213c48e08797100a4b3c50d8a370d1646f65218a39146628144e98e9f1bfe171c0e991bca59f47049ec84f909ee4b3c0078701158e1f2485282ed031a01e484153d990064a0c5749218902f205c51d53cf86360c9c4d953af8fe21fb474483c315b9205e04986bb102d4e4e65e89d2902f205c94b9392a7570f047c65393948228e451e8a1b0dbe345c3d689990c5e235c9c3c2b713d94dd618d898aa6cb4d9454b535795061c5c54452d5a5aa2a5a9a3c035268d4cde51e9331a5aa28e2995c49b0e25205e2758816a61f06fc77152fb982a442a40bc0930d76205a59bc653066a22a44e84817948228e404986c7102e4a5c049868b0a864bec6df87ff177e1fb438a8745078a053c9d4862b0ada133450d862f0f5a2cdc36f8d799af21eea97dd29725b328f496ac75714854b3e5d08b3510d6056497a4817902e290259bc9e11426360459b481781261b1c50d8a39252e205c955c7ad254a460a40bc093252e1a2c19a8a3109ee13e43d68817146e160c9cb89991286348c5d992a90a05205e31787ad13c216e453c800f272e05e44cc89931286348c79f8817206a140c1f7805724fe0bbc176883b03664a8c0848028a553065402b82eea2531f5c4079215225228e290ac335181e4852894c7d7279a4f3c3ab8a79255644a450952978d82024a92bc5471cf5236648888d89833151c60c5217977e0cd42a3921589f213dc8a0908323ef0634007512999fa37ea812c9991b453dee9958a1c905b20b42814bc18e1e2f02798c31b13f937c63668192996b2ba42af8703266d182603486088127024c51f4ad78e2206d433048f5946227b465889b68edb0b5c3ea866104da0e62378c1bd26010e9601a92d481270e94204804901261b2437d86f10b2e3b1a378c3a50812024c36486fb0092194c330876912721b6423486d50e8a2b5c71a81951bca1a2c25b84eb09e215a42af84271f121f3c3c98b0706ee09b43f3897f0052229401c812902be02948c3835b85b227b2049c3a50126194c37d876d0cc23dec65a4093874a012404987fb0b2e4ea47ce87430e8a47dc2b582218d963b1a049c04901261d143a1871508120e943db868b0a9a13dc27584f109f21e2c4bf898512fa25446029215225247043f392170de200e409a800f02f206bc1108ac7252e03ec4688377072a41c423492d90ad61b64266844d01b608dc76a822b146e0c64952878b12fa30144c2895112d225fc45f8b6b06c60d6c3c08a31147a1d7c12b827b147228ec5198b431e611bc638a87d7144a289c6f88039143e003c50191050ce204d40bc81d90de2) (q (ReplayFast.packedGroup 6 0x26646918c071c86145a7b1c5f50be618bc7b150538c5e28e27b1c03914724fe445a47538ea628ea45ac7fd1ec51d4e50d90530ea622d29f1c549002e1b1c70f860302b605446c74ee39dc64dc245aca43147a1c5c9f14753a66e414c9f785f30bea4fec5208a3d00721fdc7858a390d1a152471787a50f4228144e98319034a074c3a287ef0746389c45888b5128220ac4a88cbd04221d4c88253fba66e4fbc2fa85f3146216ec5208a330fee26dc01c8f111d122812788c5b31e222bf285ac6c72169414e8298a1aa7f31bcc8d85053a7de414c1638a411f62200c1175053a66e4fbc3fe85f50be6290401c873b205340a482949a990061ad44d4879c845f1b0c85b822ea7ef1b042a48d32a7eb2bcc0d153f3892a139a9f8c03923524d329f7ca1b1462184c51b4ca1881a32829f5c54502da189a6f0c54509ca378294bce51252a2b6476c8f46a52b1b8c0d38b28a1333f4484c521d8fae4a528fcc6fb243946ee00491f89ccb1ebc7324837900a20da80bc4f1252d083e303820e979b1adc8dd477b8576405a1ffc77b07fd251639e8945193e2f343f685f927d54a0e40392831aba48629f6c73d0ffe1fb42f185ed0fde05749f5cbc50d1200e414986db2362123c06e41998d22066291ec31d2479462e3d7918a86c31eb41b04dbd8a5636f284cc7ad213131ee3eb8c7a9aab15246aa4c75804631d28fcd1f9020903063eb80c0906f14e441b4f41881e3d024abc68d12ad480e1249202a2271a3c889405d858e01720eac63703a934f62f28d3ca7731a449dc4b838f5e2e0a919c7ab246546162b79184a2730adc89c4eb187fe3ac23dac7450f694cf615b933c97f31eb45fc53e98d1e1e429f2c5131cd94ebe2f18f9ca5930b1c9604ded8fae4b22292c5251bd941ce1f09072a12b09c484a539795b220ec55f81d51029184e15b85830f5a3a4466d416798c2182c30985c902cd4c9e41d8f01102a1724993534b9f720fd299bc093147d4c7e03485851209075638d81d50ce5213e38c8abe88c7244442785170b8a118a7dac62f1f6a31da967c6f3274d4ab601f8b509a831fd4188873b0e723d72109d1eb147d024e04980111a8213c41094d41900a3c22109c011259e4cdc96793af0426350451e931f14361ec49d092f3252a4ab450889a7180e3b9a979ca330e2e35ac4d38c07136e4d2c50252cfa75e084c0498d4100224f949798ef98df6196c2018ef914363a7c37d865b08062edc32e83fb07d64b3c27c91f7210648b419c87991272115c5f484c716714b3e5188d6b134e28cc6918c07259e31a44db52f3a72e4bca9f2d3af1a8228ec51e8a3914361c5c31789ed27c728dc51985c71cad4f3e37d87690cb94ebe1098a42a72f0d0c608503f881640fa9a5c0911e4e28da6e7c7c91b9e2f1a967c9f5136227a40488f269a83084c049801110064f645ff8597045e42dc979422f900608bc2a4879c845f200c5ff86f50fa22ba49ec82690eee1cc43bf826d0f3e1e741a2844b045e32d40fe49a990063ccc38287cf15d209b413482a11a81084e04987f72382024c3fb93af012600443fb879d0a6234d43f8829b07460f140aa82130b3e37141bb8549230e28cc5188a0513da26a44db409389e2024a8d0c1bd26b53e3e0db90a69dff160c5b58b91122e140c7df86350c6e016c40a4af79a4e336a4d4c067063a2bda4d0c5830b8e438c9a58d30918715248d042a1887a1dfa049c0931481080e2a38f8e8127230c00889a101260cd462392968127286c0088093118626849cb8eff1bea181c51d8a3d146228cc5028a431d3e0af456289a7135222cc4a788d712d218d431b8dff13a61a540e9919d0cee026404b840f1806206487182a111f2162c1014dff8a862e224d0c9a114350b860338d23114e31a478982e093434f3c00888c313424b3c4f68a4304120ce42a187a2988f151c87a49a1a59e4f3c50d8df50a9a4bc451d8a3d146228144f68a431d3e37fc6b589a1134e26942c6858b172222fc7e79133107621b444a8c46a79f230c9cbc011269f1ffc78452cf91863bfe0088efe9f1f0d0c3d34eff90123c22461c8c3148124069a78efe9187024c00888c31bea3e3c51892cf14464d845178901143e171c9c3d0e31bf94b3e0088f8f259e4cde2a483410f454b3e7c792cf263f0cd494b52d98b0628cc5028a4321c6308a967c0110126230c7c78a311bea460c52192911bfe438c94a51838de62b2632d865d07f62b227c7c8c314363ec47c7880f0f4a28c44db8a370b064dfc4cc8d2318c227b27c7c8c301260044692ca31146e37d42c186f30cb60fac6924bdf86823d62461ca1b181a024c00887ad118624049788a3122b213e427b8bdf23ee420c91693af0f32307c20186591df23794213845697bf197c32e83eb0dba34947c785831332348c7724901866a3d6494b48c38f5a303404980111462230c49e83191202460c84b89ed25222f7c6928f13832a3c4a480cc5309ce12f4480518388ae116459c84c712030e943fa48c3812628c448085490f32230c27c84f722a6003a461c01109f213dc05988c3074626dc3fa902d0e8a00e400791830cba394c36580f10ad604ac0af5183a30e06540d889ed146e160c5b79175a79e274a461c7ad25e2420427c88c3230e0e6c1ae835f046e036c8ba87f5205a1d1401c918711861eb4978835f01b6) (ReplayFast.packedGroup 6 0x25244e981a510a624c44b389a7210a1f6c3f0878304f61b8c0e880690b0a3e543068907022a44a20e8c1a50b8e18bc688840d081e2b64421883b11920e244878abf2772074413f894d12a621344528f4d1029243e0a281411e4e243c48989510ef6434a13dc68d197a1d643ad893f128e09ec1518c0516e23c9c7ca81451c31214e34685c70c5e3444206840f1286348c603894f252a214c94b8f951e4e4ee47e0883f157e025440e4949946628ec61d8a3d0d1a28c451b904114863a7c2e3862f1a2210342078df70f6e1e2410c834d03fe42f44988967134e42143ed87e10f063d8c4db8067225e25243ad86e3108623241c485b322e3281419c92d6929309ec4a4883ca25f16140b2c1650c19252634681a7252a09544a49129905e0b7a85ecc07129e3c9c5ea8089161a07246468a04a0a725045b59296a08337dc3c482190fee11e623c80eb81d61f3a6fbcc3b0f1208646fb89f913ee27fc4fd8757204228026fbcc3b0f1208641a690291bee2902814c789043240867129009a51a3d9c7c6c0391e1f3c3c07f90089ecf03f46708aec9ec715247a4c6c7225d3c3e3a282470f6a11bc36d4e2588da1d0c58f8aec9bef205c5218df7147228ec3ab8e2527993a4615a8e909dff45e49954c3b8f12086461d870d90061c348464c3b93da29045198c3b148628c451c874d0f1208641a68a37147638962c187a91c4a33f45e78f49028a41044984ef9862245c418b4e258f52160c7a08cfd179e34c41438e251801399e3ef87db07461c5470d4e25979e171c7a0862f056a3f9446b88810cd20ebc498893f1ecd30463608c109b03182416c4c3b8f1208649c487fd276647646064c2d88de480259bd3cd14b5268699f8a16916b286c4f688b5166e268451d4b37900a4ea24d0cb37134230ec0498c2d146228cc2f18a41274216ec9b889a5117e2e444d38c0711661e147b086370c6a281451e8d81012e205440e90990b16163441f4d818a3e19b48ce49a193420cd45ed49a1812616ec4d08c2c9877024c2f086b51012150c27287a7212e42e2616c0930bc6290a59bc335166e311c80b4bdb8a8624f245aca3b13da4f6c5199053116927463d687b1153922d604985e30bc217942dd89d117b630b49b889a7180e22d2598d305147122d619a8039116a0a5c5988b34985b024c2f18a9d25aa2a225edcc3b1486236450b8757141d274604985e30b7620244e890b7242d274652189a1940a23663d882bd1ccd230e2c18b6b172230b481a4219843228fa3f5c6fb0ed24f3c145c6530cc107f611a8231051607f23a9c55d15d21f1c71245ff83a60c840488bda843328ec50d82190c5e1d4c2ff87eb13da230c4e88a38918718bc3c0880f146228cc51c88c3146e290c52086bb1341230e59b85928fd717fc4f693df012617d42f985bb14661e143c090531462230c51b8a41147a28145ef89b719363bfc48545ff8c5e024c3f585ff1aa627b49ec8a3114721ad446c833510d63e3c8eb81f691b318bc51c86b50f0228dc96c8a408fd73d8c04942199476286c3a98a3111b228cc10c87eb012617fc6a989ed112602242dd8519180e269c9b88a4291b328dc3a98a310fd627b446c8d8113a327449e74d819b021d4c0498a3104321fac2dd8a3918761a348de4d818ea6024c51882190fd616ec61d93e325e6290a61dca970f6235cc6c089a491b308643f580930b76203c4f688d906824f8c2a48a430f4e1aec8948a408fd71fac3fb8c3a915b0cfc4564c3ba38227b23f5c0930b7608643f580930bea17cc4f688c3866a00e41e088b59f1a2bb23f5ca4113da28cc3f583411eb24aaa3f5ca050f5a22d44db421981261fac10c93d913d908662ff8d530b7627b4461889302b600e425d84c91482224c43583351466022436087a30a92146486e890b031a2e440fb8ee3043242f2461c5bb14821eb45218e2d1186269a46cca410f5a26dc5198a05116b0af446c8c9a8fd7024c2f985f50ffa30ec01c87eb116930ee04986c1148217cc2fa8ef90ffa30ec45a803898772c6c1e2828d18761b743bb4ef980723bbe1e088b4987730ec771c7ad25221eea61dc7ad1332230e95288d68ea708bc51f461b866e49ba30ac73b0ff240a2117d337045e230c50d86150b2e20143e78a3b0c5e3c3a30aca3b0c5e16ec2f18a31058e0e6c3c285e10bca1d4c52193710412269c4d286c7114e2e4461d861b0c2a414c52082c706fa345c36e865b0cba100c1fd8195037606c416f8029001e015c07a813298771b1c2a187a70f4a0c6451c8a4106fa0b844db4753a0a61bcc3a98038918728ec50d9337045e178c2dd8c3b100a165c3e787d304e20ddc1638399025204b477188050dba3bbc2a182b71102245c49f89a511861e7435d93931471230e46190b514864e8495c87170fc53b8e402902098774cdc11785e30bc217942dd82b7058e29043d688811326345c01c86dd0ea63b8c521475390121b042728c3a845f4cdc3a98a3b143608bc5194d258df63c7c377d0690da908be9fd82c7045e3ec431786ef27c60b1c7d88a4314721af477c46ef946218bc2dd93ef148108be9fd862f058e34944d48803045e1bba692c2c71f621b0c1638a391a4a29029fdc5f50be64fec3fb862f007228e437d874523621fba9fdca310b76286c5198a410c5e4fbe51b8cc38f020b1c2c1937b1986)))) (q (q (ReplayFast.packedGroup 6 0x8c75092d487431654234928b20160f3414986da86d32aec13d86ff261223ec12386cf25160f3213dd1b1262224dc1e6930909f230b494540ff84f6028407f92f3071e248207fc0a115763c0a05fc27b0142059c2a18ad301fe4c7426d81670bc20cd427b846d09f2405c57692ed04920da4175837305da06342b08b35017e189207fc1670a860cd43d1893d061e0c4497990a907161654270910121ba0bbc05f8f230bc203fc01c427b814237fc0b340a182ce02841d08df9174209ec1a68479152537e685f827b874202840b3827b1482290c1d187a91bf246c436e8e5301ee3cd48ec4df98f520e8c1e680350bca03f43a58df90dba1bfc98493b71e6b0ddc8be8da29bf34c4498492b89743150c00b834326fa0f3401b8ba08743059c88183a11242059c2a18d7d01420edc1dc86bb09ee13e479a86ff261200e42f0846d1bf13cd632e92ed12723cd2881c16722b2495c402892092934c1451d40a19292028485fc16707422482738c9a717d7301c98c4ba18a861b1c00b8203068642e431090be96632cc452140a1814225241a6816708f22e84549ca4116622a4a5d0c1670a863d22050c167014203fe0198037048e13dc1ba80ff1ce10e862a188050b2e1f4c1c98ae509c222f2050c5431afa028423c8ad30072178426d84f901623be418b80f7245207dc6ca83a1273e1892050c5431afa495c19d8805061e0c4456981f71b2a028488180f71e9a2e824a4c1670d7609ec8db8beb00662522995c4db0c4946de8db8beaa63328cc5028c9b136d46de57691b71c352fae98c8166929300dc1238c4b053225245f5932a929325246c2532ba1463b02625c2471ae925264a48c4a84f7165c13d53199ece00e42f0846d1bf216649559308929324e44a493a4a62f1c5c6564369a1520da484a848f0ad54bce1b7836d01ee03fc9619376a5b30ddc96bc7a90fbe30546d152d584de4e7295cc4f9251630b436a510d8f524432958c091136d4aae1208e530db111e6402847884f7201413d87d2966f2cdc52e52a5938627143ab89c09bf313dc27c92ed1bf215aa8bec99316be3a7c3ee510386ea090c0c88ef922060c3a598cb31147539c69968e710676413a640c65f04de196a4d0ca1913422842569c0fd00660ee477c837515a613e40529309185a45f2075c8050b2e3204075839315ca125458b86290c464a2c2a38170a52f2a5c36f8a88a33727e450089ff233627da948c06705bd4a2601280230e2548f614c86daa4370c7465852178552079c1195215995637f2900c6c3225147669e28372851f1dfc3ba828f055946f615482328923115c22a849109cd443e7bd8a4b2736443a8c1c341182545ce0968f88a2e31b1c894c3431825434e7168a1a9afb0ce46be4d7f867235fa85ec3b722e541063ea849d15c9059e2788166a05309b40e3500384de071a7fac28f04653d3613883a0986f02a461b4f338a622e12656ccad0fb9356e6ad87be9a37346c6304f05856a326c48588a524792aee55d8aec9bf303dc7294abb8dfa2aea6fbc1bd2561059e0b38a329aa3348c46b850105820afc8014c678ffa353a4a9c3bb2241059e3c4821902ce254c576824918ce4a24397803901fa0dcc9e590a89a234c5c3ed4c678e62091c94449538f12086481089530f1208640b38aed00120924633880f1a22064c6a8921503f60a5c14c8d749aa30cfc3d28d509a231e2410c816712a62bb4633880f102e09240ca81af036648549e488fb0dba4cac2478b1f0e2a37e42b580fd201636141bb82e30f3e1a2c5208d111b461f142c18a549a2326644c9894316be34c45488b291511319e1248009071e42cc90d837301ee2b1c9bb931127911c1e3838d7692a740a44a94c3b836e47f25e0c023037e2c8a4a9c16712a61ad48c1495382ce1e2410c895315d92dc61a0896c93531af419f91d692db42a485582ed037e01e40144953836e09249d686ff0dfa23ea4a3c6fb276203ee33080fb0cb9059e51981671475213615c8e6e83a341ec2094167946e1e2410c81d102ce21345188a4113da408438a863b1486171c39187a91d3e3c1437992cf12263d2c36986d5118600e41f5890b026a30b481a8517007623f43358c03057222020b3c1d10f1208640b389a7146e21345208d312042290a43cd02d1ece00e2426c9a90df6213435d8f1f0cb6100c98c8ae51fe9059e51881d10f12086469188b3180e253c0b3887913a61a5451e89a9128e4b1a43cc9ed197228dc4db8c610b0629044268a430b8e326c8b84167946e27b431d88cb02ce290c2e38f270a2e102c43c89d31f82254c4db9159140a0ad418d809903a6025c17f83af1805254e6308c690116254a43cc6bb011228dc31d8879136e2f042a489a906a20fac96348798112232c6308c690122022c2c08a051cde323431b8c6682cf232c51b89ed109a2904963858318c22bcc4db8cb913a64fdc7e08a3d102a21e446d8af311963e5431d8b71269613444b6893302cd2f061a180170a92363c1a884571862100c01a84e6919710344654217906620ec00981a1042d2dc631d8e6f1f82233c8ac89ce92a71604737494981ee0dd24a3c3eb12271ad47d3490f877e1fc2483c3eb1f4d214e15a88d6909b1fdc799827b97822b920e8c9ed147228c461d90411bee1edc3c48219069a28ec5198a43146e28f474f868d0b8e) (q (ReplayFast.packedGroup 6 0x4244e9875b05462b62204c6a30ac10676554869312fe26144be898719f22dac4a88c05126641ec9d485030a32145c64d8f6f0c1a0264207811319ca06740ea8e6e833b025c207840d01322b0c554898512a225fc5b586930c5e39440ce871b2209062e57c818b081213ac049874503e64622204c5f11466102427585bb0be617d4787818b012639cc50d87ad0cca28dc5028583057a185420585171216190465f88c31471185635785608813062c27580930812327c3fb8a40881313ac04985f50be63a821acc58312fe25f44c3882916d630144998d1d0a06145c28c860b0c1a128c9e6419b955225f46028517081a26144a88693168614640ce8858831713ac2f88f0f04ea16ec9ed82190316066c2048e73146e28cc50d8a411476185463b835913da330c3094615943629043d68a370b0628cc4bf897d130e20a49e58b6b180a24cc68e840f27b2140a1acc78b18ee1e3c34b82a986320aa20cdc27510263a2451d8a31156e1e2c4bf897d27962e446028a330a32103c2068a371436281452082bd1fc2160c7e987ad0c8221620c5c61527b61d142fa85f303162a7c0cbc6fb26a5062e7398f0f0be213ac9ed821904ea16ec3c5897f12fa2294602818b05ea0f049ef8359146e28cc51d89ed0a2e146420782b701124d343a98655032e2afc4328c0318be32c40cd8ed8832f1e2c4be8c050a3202244bf8b6b1f2a145c20789871266261441588a504ea04e40478f91136e186c4e98eb915b24c9c41a81971e411d4e18c926f1c69195601d8aea85171bec1458f1e86b33c3c50d418b89d616ec78785f104321e2c4c3893312fa3014566898512a225fc5b5874504ea286c9f18a37146628f45028a3b0a320af464d80970132103c2068c03161a18dc440818b23821fac3a98a390caa394456381090339062e31b8abf140a0af45b58aa313da33bc7ca835919ca062c7c89078a7c713ac2dd85f11e1e08649e5878aa7bf0f042f8932f09f213dc0f6800ea7b728fc3a293db0f161a2c34081ef15d94f6e2f88a3312fa30143a285bb0a2e102c7068aeca7b314649e6860c855328e44e982a9037a08d4116801703ce4c129e6c139017233929e5c97d180a145c519524797ba40d270ece1d1471237619a924690b31e2c4c3893312fa301464d8099012e2afc42c88dd00d6416c9d483f4833b103404c8097272e300c371819d18793c8e01980371e454f268f9878ca3cb07ac8f2534d87824d329e2c337002e485a9c7c2a9271d4ede3478a38a767005c85c53b193ca1b7c4f053ad8dbe29028edd09523b534e63a28d38a4431afc91040c789b612fc31280c708a132063528c8082c7058c70c53a9890611f430553a58d924e7e00c84528ddf1bcc377865c9f7f211c7df4ca18c6a32829cec33306214dd615581b904694d2e16b80290faa09b432e4b1198ee2c448f1533f855608d41378778a66f0cf48eb4b4d969a1f4a988ca8713fe3cec4f25305a44e1e3a979ca950d322a1a976c7491a714b564e9937513d94ae6974838b04c20dca746c7fd1d194a963998b18a41f0f04907529b9316274a59ccb3909214a2e8278316a4af0f043fa525192862eca914c69b2199480e1d2902c9feb00e48b28ff4a2d70e941e28bc522d5472629e8b88a36f286c89c89ec970b14f45c24b458d762d12844c7412111260e39f8982a2fb07ac19c91691add440e402879ca1d349444b950bf8e821b6a5d0c09304862e842fa83bf1b113e361a0896a9ecf0cfc49b4ba184862e842f98f8c9743090c0498f6717422bb27cbd3d102e53d9e1de91b29e6b124c2734f23964246cc01c4f03a7da024a667c7a9199e1f6a6ffd2c306e52e865d0803892c71eec5204567898a132433f42438e1a024c4b18aed0ace37fc01c824306ea3a863578b209bff05746704df98f52290a616c291052a1a024b1c70d01264e0c01b803515da159c0f890e88e1b024c616870d0126258c6f5c8090d523c22549c2410df21b524b1c0930d5e024c38680eb15da2a4c1248b2101fa0dcc1bb8deb0e2a37e41d18a411472290c3d487dd134a28f45c889629bf3024c5498b21029e34f42a190ad0cba196c2af818d0c4a10a43424deb84922a4c59080fd06e6053c58f867f0d02480c2af818d0cbe150c55dc4290c492a4e7b38aba8ee700946f5470d95da2a4c38680930ee60e8c39582491c161b5407b86dd06e60ddc2788dbf9486290496b8a370b8e28ca549ca93012630b65768ba188da1cfc58f4ae1898612fc642423d847a0dca549c0930d5e1dcc5768ae101262c8407e931d04920dcc54992bf212a1b62549c377101e1e742788469215215245494b218ac22f14590868095c31dcc57691c9196a09243ea8ae106e52b4e1f2800e8ee72b4c3b98092964b27dc15a8a0e8ee713e439f84f70ee52b4e27c80931ece13dc0078abb9f2e386a549ca31146628dc52189ed140a26dc2e385b2926f1e8c21c823291f71c0c3ea48b5867235ba367ca5b15124a6c28b45618d0a459433f44798e7e31121d0c4c3097e19fa1b4c40315c902861a08b248127059c05085e3012636fc3ff87ed04f71d0c946422f81fe00e2106d04f0621080e40486c3040503fe19c90bc814313c405040bf817e290a050c1670f12028411788b4817f4a944e440a182ce150c10680a1017e03fc0b3847906d209ec1d090a90e26) (ReplayFast.packedGroup 6 0x9de15e87ad0f163af44bf897d12d22e4445f8c050d0e3f442ef87bd10da256c1c08ad9113e19b43ad82a504f209dc183466d857a12cc3948281050a0c1e1b28043060d084e51982bd0f5a084c3c7897f12fa2e4456686871c4e1b440e4809722563ce451c43a78cda0e9c183418b831600e253dd22727d1260e1dd87f09183274c19689b68bbf1b947f14147828e177a368cfef184e0c122fac1b701f5065e01885e3275e0a6c3f8418b8bea34fa018c4eb031600c40cb80930e7a230474c898303961b424c1c4eb083a024a368c4eb032e024c39e88c10d461a043688ba10062260c0fa8191031a1b5432f86dd07d628c451b8a41143640d45ee8ee2930713ac0cb80930e7a230427b86a30d02079474248c189d6065c5d080310316024c6c4873d0da24a943f583c509ee1abc34088c1257e3a1423484f903ca06440c686d50e26008c1389377174228f45208a1b140a4b5451c48c1a2f23bfc95d47eb9b12072c1e1846d1bc64a7c4c1477b8d62322a3a4d30326ed1b4627581970126062c68f419789e2065a329ca53149e3434525435b8d4219fa0cbc197147d073e5b588a51b0214020cbd02109d600c40c58197039e1d0c23687ed0ca6204c27c922f1bca0d6c36e87710da21e3c4bf8b9114821bbe5188ee314351b4618c8e3522ce420a1adc46d0e8600d436d8ef520d213e4981835a8ca7073c8109202839f062c0188653039d1a1e7e888c12131073e0e784eb032e40840c58a310d0e004451d84370746290451b8a1b0f5a281415e8fe1261a27b44e989ad11861bcc4bf8aaa8d0f40840cb81cf0062062c39e87ed10261a8437741cf831600c40e78653832e38e421bc7f519be1fc20e7c1972042073c21b45c58e361d2221bca3b1482281451c8a1b0f5a0af47da41cf89d6065c81080310316362439e80390fda0e8c27b917b029e204c5188a330d561a040e481cf146e29045028a391436160c3d682bd0d0e19044db88b105fe0c649c581e518c6365a0e7d18715461e3c4be8acd05fe28120d1c19103e9065e0cb81a30df637920d1c18b2042065c67384eb039e2a7c5188a330f1626144bf8b6b128226240c58031086e1d0c3fa83a5146e216451d8a3913da414c7ca846d0e86127c53d8de515d21b7495989570346036c55f80950ef510de2368743006a29ec36d84f915d241a41add06f2565073e0cb87430316408423687f5074a29ec36d91c3083a32120cbca330316339c8108031032e072c00881cf06b61bec78f84f90cb60fec2018bb70fce28ec21b86930d2e003c0d889e0886f13ac0e587eb00223c7c51886fb0cb6100c27c83fb23ee0fac67c856d1f124d2c01c80f102523a140af830f036238821adc197006238e40c58ce70062065c0e58a9f0f1626144a89021039e00441ad84f7084e10dc51c871519ce13ac88281c924d60c5c00780a50a96171425b839d089d171665a935e886f00c401c435b831600c40e58a3a839f062c0188e390fe9072e71c8d88832f062c81084eb032e1cf400881cb0df61fac78f865b230e2a8c0ca83eb0f1e25fc5b588a5146214042b68f8906ee0d6a0e5c18b19ce065c39e8a9f204239cc38a8a050f1625fc5b5897d180a26144a88969131228dc0cd8a1b057a28f451d8a390552233c465910503b22c343178e512665065e810803103162be427b81cb0022109c6928a0509d6062c6739021002200c41e28b13074628ec50d82bd261a065c4e941cba04200c40e586fb1a4a194c84741cb9ce62be40189021078a2c4c234814f22f60e8c50281350316339c51b8a3d1472286c34c878b12fe25f45b58acd180a073c71381cb1839073e551922727162f1c36893d683970af471383011602072404b89b70d12102c21b843b0a2e1acc06885c513a6015c0e581cf1eb61412589c6d1257d2be60c587f490f30eec43c4753863e1d4a28ac83f1076207428a809709692ade0748362934706f43314859947a40e458a8e38906b06f419e82ea8553103c1544753856a47aa3a4c1d9220919560f58e768c2b02949ce45c9858649fa28ac847102a025c83242a98b8a145a13ac9171871061e4d1818713c500c60c584eb0062024c3578f22806313c40188a32832f0e7425b85f3234a113a018c4eb0a26065c0188f0f043100c60cb84eb0062062c78780110a2a28c413a873b24ae28ec5208a370b9218ec3c5878f0d2e2a8c154878e8b9325fc5b58907206914560cb818b1e1e00c473982750e76495c51d8a41276e1e2c4bf8a370b0628e450d8a050f5a0af4320446398ee28e213ac031031634e20cecb23037600a20cdc5c91fb9065e018818b25da46cc14b8c3e8063065c0c58655147a13ac28980311ce63c3c10c818b0caa2a7c3c5897d180a25fc5b58acd130a25444c3801104ea00cc2a6874524ae28ec50d8a37147228143178e51057a2d0c3a482c70fea0e8c98689d30336172441288f3033a0c0418c8615244d06762e4862f0a2a025c33a84631585066e0cd858503391d2650282bd13da2a8c8298abf074e401a32ac73b1625065e01980370e8a065a30ac01722d5118e1f784628be712dc93b45f18e8a495a018c27503161f5c33291b30e92345414b82931ce644ac51c8a37147e28f434c878b12fe26144be8b6b12d2301472891630816145c2e485c500622afc4af87291e461b548e586b30dba))) (q (ReplayFast.packedGroup 6 0x301c863851c8ed70d6c19f83350fae2ee46c08f6906b60cd450287d706b60cd46f68d81067e2ee429e87a9212e0d0418c8d3f0d52344c3df83771c4a269c459872b0d0207243b589ad06091dae29e8bc306b6425c35484ef0d021dac20c91f705e201fc5694e258fbe1f6c6fe83a30e2a388670d8fac9a2726644ce8c07126626dc51990611a2614726f6c35b067e0cd43eb84e91771377e7fe89c09987264c5af8dfc86b737ac746835b146e330c7658a42998713c47468deb06b628dc6ef8a3286b70d6c51985311fad0d6e7c6835a98e3453c4854ad398821cac7058ad31c110d6e6f58a3706b637ac69f8e8d18e225bc6618a41058e26dc51c8a05148628c43d48ded0c1a44bc7e68999134e34b43df8e791bff1ba48f74df3a3ce00e26f6c92d16be24bc5c887a90f7e2f3c1bb83a305d635bc4358893031a012a661ca4105ea144c1638a3714864c646618a350f52301c5d092929bbf171c5214cc3948226dc5028cc3193534fe6ef84eb1a7e0cd46388deb1bd328d451b8de58ae629026efcf8d1bd634fc19a8c71202e309a025c973009643a26d8d391142d34fe6f58d3f067e31c451b8a410b0647245184d3f8ada36c45208d3f1bbe337c2b98f848ed719fc3b5845699bf1aa466f4de3934e22cc7514ddf8a7a34fa6d8c803243134fe2b68deb177200c43fe8bff184d2ee65dc86a9083e31025dccbb919473e344db4bb999462e841ad8bb91bd638a416380b71b0229045028a43146a4c64661cc07134e330a5dcc803211a0e3c3e88bb9260604946ff4ca39bd61aa47c68d3f18e20c6451b89b7135a286c5028a4314660af4620840b194534fe7c68d3f1b0337ac51b4d3f935a28cc5218ded0b8e39c45e74d398b8e30245e74d258dba368a690c37306da05548054a6d87460db44d6d3a114350c1671392ff06091cde5218737009a26b42dd856b1c5526b67388d108e6f4ba451892f9134a2e448858a4086b70d6c0db8ee086b71aa439b800b06b61cac78a435b8e6e3484354835b135a29b2690c3df1225347e5208d158af228c2626d3a11c4d1cde35489a90e6e164c536879d0856244a536cc4d06b51cde3548bc10e6e1c246bb80288e6f43ac40488030d52003c27784f90b5e49843fe8a6d00aa013c68a87370cfa3e340ba8133071a309c7148c4503e628c4521938714813456205880910061aa400784ef09f2309c93087fd1c5229b4029804f135200cc68a81f517de0cd4449842b05da0e8c49183770dba290c3ef89a7134a301c5c885170f82298a68ac6a916a51cde34083c90e6d339e97c89a71166467450d49ad9a9e1d944d64cdf8f3a202451b4b4d8b462d32661c99912321ea46fd85730aae154c65ac7a91a5a1efc23d810f23dd32c615a8a04991706c478f4c3fa3b20f3259fc9cd11ad1b8637090fe96531f4c3818d5c8aeb06fc014425383d62cfa0b2c57502c90806594875b02f6094c10081a8987b292c534856f14e930e627991f705d5309e6d58a7114fa15bc5294c1d8fa21f3c1c88d5c8ddb3ce43764bdda12a488a5dbc6b10f3d2e8e6d8807d0f962f1c200851096ff1ac48be4b438ade140259bd2a90a092c8e76a923c9627056c2fe4ae9904a23a428c851710ca000c209460387f6114a1fbc3f70072105c57445fd8bfa00c43014af9893616c2024c03100912b26564850295d3135c22948798b7a21e2564cdab0ade29c2551cb3714c902d600580b48ac31cfc2b0498986560aec8a649238d4a196a43cc97f12fa261c5b58c0512661404825860b07d640fa422c7cf092a18b23f5c4bd099218aa37cc041022e2b52368cd211879178e6f985c9836e3eb206cc07f068215048ef80d885430a8432d43a7900a1f443e783078b4e2f1a13bc3432009088617690ab00fe2112109cdfd182a4dfa0cbc7e50fce057a0c5ce530cc206fc0db91c7091a00a209dd0d91d8e04b416b405f9ef20b6a021c13b02720c02018c4eb00623c0c51f80310bc6010c5d1804300be00c42f18b7f1479051e37c898d0eed017e021805e81c306fc32e405f89d600c42f18ceb20120384278805f1d12062a070c0310bc6065c3f880390062165c9d78221257d010e0188801147a010c712803109e2127c27587fb1002181c3eb854d04ee28cc50d8a3101c228ec3498aa912fe25f45c88c050d0e248c26d8ddf08163fb40a3851681c300dc71280350062178c3a1902d078a48243f540438062200451e80e109e200c42f185f10ff6084c0e5801109d629045198a1b146228ec01c87ad0d2649d4554871512fe26144be8b9112a21a1c46580430f0a1722021c4eb14622aa44be8c0512fe2e4401892750f5a178c30387d70a9a245c3178a3926e62b2497889ed21ee2e447e887ad00861a1a0e5cd890782072a109cf0f10f103860188801042628f427580310ff64024278805f9482017c50240439246225443688bf122e18d431b881516a2010c7ab80e1278d017e5198a1b146228ec3d682bd0d262aa44bf897d13122e4448b8acd180a3f4434385df0c6a18dc40a80971fda017c83283a6842700c44008a3d09e2084a13bc0310ff62902109ca0509d600c43fd90090bc636241d18a410e7a19943eb854d1466286c518821306322a8c913938b06460c1c3c5897d159a09dc36e86df147219b635389ac860f36243458f23164245ec0a785451bd1) (q (ReplayFast.packedGroup 6 0x9241b9516d8e460eac3ee516b8ae63c6c6c651678c6a245a8a7c80123453fd692a80331fe913be27784ed001e1014910514d88320fe4227429d807207bc90987410539383e0f78e0f0d012e7e729865d0cb606fc5cf51459aba422a897c03903ea4e0a88ec26f03851a9e35391d6a0431cf48109162a22309bc38950ff931e1ef2192d0ff0f1e342c5098325138943fe970878e932330145af903b1322146a876c1eb0d5a2d4a537ca510af229ba875c41d1c0943a60188a56a1331e8c9168e1ea11f292c34c8a4ea11b2ddc6fd5083943e0af4504507986663aea837c1c9195941b651d90678d2e274a77fc545002e3bfa0b8c1710c45419603f88bc968340ec5a0903c98131744604903aa0c31ec43d9903f948640e60188a34a05b20641e88504a04b0f041e191e50071408676a86daa0131afc99b5007863226dc8eb832b13d93fae0188feb0daa1b4c8e1802701b93fae01886fd0dfe03748e186da9fc31f6c14387de9fbb1afc5f04ba7974e00e260ecc1d05ae16a41c987d29eab17447124d298d7625742028b45212e116430f8d290a213716691899920392e7637d91b89423284c507868d14212bc61638a39034a2e7447a4975874a1fbc26487f08e93357c286921087fb041c132c1750265020e01b83cc80e3020c27a80711465090e19a82ec80e3099440287f7048638a40418071071e290c51a8055009e0dbc17683a3066a39c481d424384ca1fdc2758242810709944ba914504ca1fdc038838f0f8e37148f680830482357a041c749031e09840078083025e0ff417687971b05020e041802905da418c24b87970cb509961c787d315e209940188dc58b36090a578c38f0fa63eac0048dc507fb008c097906284cb0e3c3e887d309363eac8f682651abe00a43a4812f031e418a038c38f068233ec17582ed174201e40388f5504c200a41fe87d109361f4a1fec38f06820bb403882eb19f62e8403c8f55031e003c1308029100a1fdc61c8fdd1c522b1c23386d30e2a0ff43ed87af14690ff64d38d23071e0d04176807919f62e840388f5505d6063c13087f707fa3f840198ac7001e00a45f68497006a200c23386d30e963fac3ca865b0ada20147ee8e291872015c5784feba00a2e3c9614fe1820647641e6836e9fbb0d04176807124e53d561c7900898731fdc52143fd8fee290c1c7834105da01e41758cfb174201c47aa82610052063c00788050fee30e47148fdd07fa4b0c56393d708ce1b4c38a8fe106de0e8c3f04fe1a0ce18540814f55871e42cc1b983b902050ff61c7834105da01c403c8cfb17420bac4b68df7036e0b5c0078bed07fa123432d86a321620294081836f07463d543694fdd97be269c6918341071e33ec5d0880505da01c461c87f71c52015c7ee8af19fc21ebc5784fe18a06291a7eec38f06820bb403c856d158e2fb261cc3411872450a578c9a5122a0e3c1a082ed00f20bac2ab80db06e64b0c13093d70052125c2498549002e44724bac8030fee20141c78a37148625d41a08cfb05da2e845188057146a15bc2e087af1f1a3a7c57849758fee290c4028a37071e26dc7ee8feb146a17043d78fe10ada2fb48038975066a28145638025004601fc97481c309d2399c6c58a3292eb0e3c17582ed12ea4b0c03f9009a41a42ca803c38f067e1c041104feb871e201451b87f7148613ac7ee4fe1871e201451b87f7148626dc7ee85c10f5e3fac73689a7180e14f47f08d7d1ffa28127f5c7f714861f7c1d18e6717560154276800e9fc31ebc2e089a7134a301c48a8ffd207a155c502808901b60cd459a889306e625bc0c890269fbb2e845188a350ade17047ee860b099a3f8447e8fe396be23547f54fe18a02140c1f5805705da425c3cb879908b13f762b7892f125a3f5e48a8b5f1fd53eae1c78b469f471b7c6c64cc1a30614d466080a9087614a27cbc2dd05b2045c12e88c69f231e043c18b810c9a435416e811704ba44427b4d3a90a013d6e5f38721095e19da790c7fb1d8e0c1c3e84f158df63e8a787c7fb1651397e4be8acd03a60c8c4c289510d2e19cc3c2830305fe051431a86771f8220ac04880971806205472f8faa96532ca460e4f038ab211ec3dd4b6f8ade2dba77fc4e50d8a115a77ac9111dd7261c63b4b2995ce2ca2770c2411ab93ab681e85d11d5918665ed86bb0c321e725fdc6b517f53b6640385a317fd18663cb861908ad2d962708b6498fb1c1463e4ebd8d6e3e9a75cc0230482472a746ce8d0f413a8619f835a9d1b1e8c361880e9d0b14ac469c41f0a5122be09885b6845722bc469822a9cf3107c1f1916c9c7329542c18a9c9c5738dc4724ded83e2012a420c7af10821f6a5dcc35b066a2ee2660c34119823aec0a78f969bd73bac74c4d81837a196469fc01908b1143e24b82f12606143c2d84d138c4618ac0b8c12b02e1328e671878a97870ce46d24959a12a04c4330849707c241b401446ed97222dac3d5901d0f76140412e8117090a20ec411802110ba23844ac8bc300d60b4437689169787000c02090ec89571eac001803f2466155c255846095a7171c2de8a190062282a4a5c94b20491dae6f58a3715a616ec952876b14852b4e3b58a4315a61ff46a18a3295a7328c3b5835b066a34fc3548a43140a00c43fe873301222b4c51a90370c16242c2668b910eea1b746c64ad39262) (ReplayFast.packedGroup 6 0x287c1d48ce386fa4b5a577caef0f1d03c627c80f095770e6c09940f195d603c455d4c7589d6024a078c43d1ca603c427580930d4615a463a873f245e0f2255dc6ff2612394c27580930d46338c2b5846d0d9633fc74c8b810a86063401c865f02d62aea671c5e50bc2159463ac039242642fa5c0c1ef22552a862758ba0887b10f472980f70aca2bb46708b1b163d1c361d192d888931bec520443da6f6394c07b80310df61b74275870d15da33848bc83a306ee04c42b584f108da4c7421e8aa1148110f672980f715da45e409880310df61bcc275870d101604a41bb937b0dba31d4313843d0892488432f8fc31482065467187a915362e045004ce3932a28fa550caa115364b4453f878f1c72338a550c7a925ae4a845698aa113294dee72980f70dfa4eea67bccf70f1d37162bc88ff20360b246e2447988f200e2617c52b185d408649d902086b325f41ac8b5f1fc14dde08a811b0c194dce38784070b5612729afc07d25ed4d4e2a087a2913b1a440e9888f116225344d282111fe64ee47ad889c9c8b3b3c1c88ae71c894cce1cb82ec82e70c4406b80d526fa01ec0b94c1b856a069460d512f8e7a327c9f68ceb1c961cec1de912f0bfa130458f4be397c60b62837c6af083e2f2c342871520dd4c9e0ae8b20a5ff107c6419262a5e301f477452ed8a7a3b4a446c88d14092b4e5068ad3141109de2a08276a5c30ce480252d5825a09b41748398a57f0a5c0fd4d338d6a34ca95dc5e90fd93d9e0418f66a56f082451352b3853649ca0b8c7eb097a05c2954c755253f26dc4f6832713a544262fb9108a527263c9bd527f9a46309c6b65277939231845294d6d9ada28c23aaca31136e27b43aa8a34a4e7498c9098f66a28b46a42128c84991713cc6454f7b86722e2a446c88d13d93cde19f8b8a9e67065478f4c3998723cca645c6bd09ea322c0074eed938629ac53b8ea713f13abe20f8b1d24c537c65208df51be228c2725cc9f0e7a33ac0ae85fd12ea381c2628c849a9f1f446ab8eae963317445194af19ef62952401c26315c50a3e36086f5051d1dfe4f689d314360adc578473b8fde05743f6461d807217f439d8b18886305743f740ab8156003a147c8030f9e1f44098879d051e00a4134877f0c3a14f42188eaf1882059a147c8030262009c2d385ab09260a3c3d28d4f07312be66118bcb13ad1c1e35b87068a1f1744664428b8df638c4145850e8fa717c4931932e82c718340b1860a874f1f4c57c87d084e30e9c8a282711f6534ee8b78e891a7600e2679c9f11c96171c0188a00962f02441908cf3193509ae58b8eec846b0cfc0de866d046a09ac79b526f8a5a033279bc1bd1e6d32ce29886bb1966107c49384bd092149861cb82d69d5f1f3c75787d0a4af0ab43bc4395a4ae0e541cb82d72485495e3fd8710a47b01e491e52439aba3b1a91ec33305d9143e28787d4a44700c43fd85b09f5701d4178418b9f561bec8458b47165604c40c547118fa21f4c3888d5ca43701d400752118bda484290cc4c90bf915d62ba82ea933f486403a80f3133e0dba90cc34124713bb637d8b470f9e04c47768028962f1c043e78b17092e3c52908c5ef00714836262815b0071480e19b9242a3db14e459951e5a0e6130c36a510d8492196c7ff9073215941366c28f8782463382769c7a30f421b044074cc1801a00248fb86790cb92f9619d8ebb22862f946604e27920219820a6c14f029a0c5a6d5cf1b0f7532f635983390f3e1e8c60ac543101d302e34687191f0e1d623e2c62f0c660772041c03501051d8e18d82b5197a302c57f47318e5a1cac37a8dc70de61b2c398872f00721d8c3e281550d9a0dcc1e348b9857a22e471347c58f8a26061dc8a1a8f8b290452183b91bea1c5436e83a30f8a1f7460a8d168f8b0ee46fa814f02ba055438a86dd0746305c2b68133257e413403f8daa8ec7053c0ae87650ec61c5436e83a306ee425495f904d139a1f141dc839b0b263b4c3de8a9d15322a1c54789810fb93b4e4cc899310522d7c3ee8a89153631dc54847c586ee1f141c683c6967f0ad48bf47c5874628dc5208ed3221a1f145448a01152228644cc862f056a2cfa7ffc6d509861b626f3c73f1bcd3d9e27984f11d971b5436d848f08e1363e1db8ffe986300d401b83ca91df152400b86c7256e363c0058c31006a109c248435b86b63e34363923524ba07ac86e815903720f2c815829b1ece1a0a0c2c62f07de0fc44a787af17aa1c5c49488d70fb606144d289150aae154c02384a911dd080634692950dc60802183d08b060e3eca3d2cba10b5e01c43d289ec85a70b4c28347a5946e2e8451a8ba10ada16bc3d2880323ca28c48f687f714863b2c3d78d6d11fa2d7c3ed8d730e2a21ea8f6d17123cb2e842d787a50fee200c038856d1ec6290c4f68a311c5228d451991e5134e479e6918d6ca3cb41d481d83a323ca0bd478851e5940a22d474f43cd86e60db40aa83cca38f1c5c83a4f11946627b45028afd136d1e963d290b514091e963d28f331462471c5d085af00e23c444db51df92822dac9fa4f1194663c444f651c78b76471c3f6827b84f61fc28e3ca43174228d48e0c5c1146d46e615a8d1aa3670ad490d51a58b9a3efa05dc0bb0a31468e19a8f8f037a45ec8588bef0a4602c2870d0e1235d45ee19a90b1006605640fb886aa2f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be42d78c270fda267c00783e307ce307c2298799099a0bb402b8a3714ae39545914a5794c6295c5228c5d1b192c8e51b860b17d624c258bc1b71876386c96581fa95f31bf48548dc90d7603d472986fb24c63eb42fe85af098a12ec4cf90a308a52bde3a287430d9a00e41df836c95e31ffc54e83bf077a2e9a3e9c6bb0fa52bae0db8192953b1ffc3f887ef14471d1490847d380ea4d3c4d48bdf003210f403a80f51ca61bf437d86f30dba22a43e983a5153a14c429e84fb1462309c51186592236114a54ec0190dba42e422c84e907d6309c4f58a2b8a0228c24f5cc271a4626645208967931e1eea3e9c6f30dfa01d421e87d3115226a45ef801901ea394c37d86dd12ce28ac3cc8e1f13d528ae3ce8b450fde14c451885af184e486427d815702a2288c17182e70265288e32f83eb07f614040078d231f5626641bb90ff148127ae3cc87e5217217e4939496793522f7c00c843d00ea1fc492987f50f321d1436690b91b0207ec0c992628fa726a45ef8019087a01d437e86f3214a3e3c3cf865924c61ffc454845307ce109c70087d29153139c25d87d3874a494a21ec07513521bfc37e8335115242947c7917b2162014c8d1800f16e20fa421e83c116461f4a21ec24b00721d0c36d40759ca61bf421e90a916e2259c19a8c7911520bb403a91a292cf10f437e8b71215203d437d86f30bc6498c5218a351632259a4edc6250f3218a24b3c9cd1ce235ca39bca4314761c5c3ee89a51722290451a91af1461047e08f816b187d178e12481b71b0a4b2c1e6443d8bc610f227cc80f168913de81d8a32887b1bec07a86f30dba26a421e88a9135210f43cf847f97b6203a21ec9cd06320cd44d68a431482086421e847f0af228d223fd39b15e110f69428a4c84333a7c60b4167953a28b450b8a6313ca2c5c4e440f588fe03d40b383c901ea13ac27c86a309e200c437d86f308fe394c37e86dd101e3c2c3ce859309ee003c0db93030cbe10ac74c87150d961cdc51b40f5879203d410c84f909ee003c0db81f103261b34895421988fe13c437d8031087a27443798219152a2a7454c92af19922a3a10cc04908fe0f2427880310df61bcc21e89d10dba08644b3897f17221eec27593611dc628c24b3c78f0f160c6451e869f23ae1a4c4ef40f589e203d40248449079200c437d86f308fe10f44e886dd043213ac57681b71f1e197c18c83eb0f1e25fc4be8b6b17222d7c95387bb243a4d841d48db0843313ac10c40f5889228fc0188a43087a286c1e480310df61bcc23f843d13a2259c18c89eb064628f41e480310df611fc21e89d114461e2c3458f8f01ea264c5af8ac50e2a475c57c89da81eb0f2401886fb087a274472986dd0f7a1eec1bb856d15d603d403a93d10265288e1d4897f12fa2e445af8f251bf62ed48d28a3693d7284c5068a2312fe25f45c88b5f13d5288e3c5868b0d3e475c4e7496780621bec379847f087a27443c7897f12fa2e445af8967142628344f5cf6d1e4a36cc7df49678dba00c437d86f308fe10f44e8878f12fe2e443dd897d159a2d7c15e83a9211a2b147f98bb51b6e13ac2dc91a5149212864238686879313ac1e48a3f00621bec379843d09424b7436e86fb006210f423f8a2b13a2259c9b08a1d13d626d469387ba92cf00c423f8fb109431bcc37d803108fe259c5a5843d0dba28ac2508cbd0a62288c5c081c915ed2d2e4078b4a9703274454e92af264a1f7c6558ddc95ef2e045178e3914aa272c57b8a00970327445c08583270a171c6714b818f7626644598b8119e6171c5698a1f13760ea418e830497031eec4ce893313262d7c4cc8ce31f8646547014a2392ce1a8c342842b24422bb2250ca2313ea29f498589bf149244cc1be8067133244e44538319064e0c749488b8f13b628340ca8aaf08721282515c3c912ce1bec379847f087a28ac0188b811def203c77b4b8180624b12515c3c912ce1bec5c08a2b1ec62a62515c03114563d8c54d4a2b8dba1bec21e803113a211fc37990cf13262d7c37e86ff210e07fc3328f631456005c7fa8dfb142a0cdc8ae908924a93fd601884f125413d4e844847897033d8c4fe43c993da1bec520843d14361b7437d803108fe259c37f86fd1f62421c1e490071ea50f264b380310df611fc7d886fd0dfe421c36e86f31ea60c6418f8a0517a607ac00b83c91fe9259e01886fb0de610f45c08a3d147629044e886dd26f2259c3de416789d6059a5c0c4eb08fe10f4278821888ff13ac3798a3d01e228fc2788b810df610f47298a3b0062274423f8f458062290a23fc6930c0e1b7438b896708fe28b45298a630f163d04664897f130a25f42ed8b6b12d22d7c3ac8f251e89259e835899888ff1c5c34981090dba1ef423f8a1d0f16177c4c2897d199225a45af87590eb644ec3ee447f8dba1eec38b86931fa24c5c23f875920d6259a98bc7170d26042436e8ad9155226144be896916be1d6479293098fb615443ee52139f1e486c1764f45908e3df47a249d193a237d45164af1943a293c52a8af1140e29344e882bd262d2e06576921308da1b2c5c092130d962bb437f93091ca605ac2f2912b031a1a9432f867f25b310a42158624a4272bb437f843d24264b6436d8ed522554b6639f8d3d0071484e12290be97032e0401c4ce3943a27bc52a8af119c53f0e4f88a651412) (q (ReplayFast.packedGroup 6 0x2f748454e3f87462a7271cc3391d1906162e0856f238e269c69181850a0138462de85791f923e8a6a2c6c51a89381e7d9924304c61b52401c72d17fe16a46ae88031f6537d63c0923b220d017e3c1806900bd3776602819a9b6307ac18b44558a622e2400c86af083e11542748e78805b1eac2ab85530956039c0168460837706ec6ae45c98b9238426cac5eb014e3a126bcc58d1a4f019447f4cfd8f1e25fc5c8858b19ee12146964cf3a646444c56d413d8b9a04f43064ce78b9a436a376cb6b0dda406a671c2bb00c20b7265ec7fb13523a2490887f099470fd428342018fee1fba00fc01f04011dfe94f877e842737d41094c5d8d1a414a1add22b06b52b2627e8ac8989b0bd46734c438eae33f261fc7851c7d302e3178c0a8f131e240604c258b06328a610c2f51899305e39e902097c70af47d04bb98f6245b25d3c68d25292e3e3958e088277168c09d45c59d422ee2082c68d0b8903ae075935c81f313ac80b40f38e7a1b4a007c0f3001d03b6076800e810f03e4007406f80de003a02ac055001d013e027800e80a7014c007403b8076003a005c00b010d040e00581028167002c0594009801204125c0c0090205041e0048106816300240584b45937226f480e89c890b315e44ea44f59a3e28d21fec41b0a6614a20b8d26302e20c4c0c8831123520ff47298ffe87fb05c418883c309ea00c41dd831324c64d3471191a909e647dc0c884e9168a0bac617841b0a5214cc84083fd10b216ba5a2c1710626498c18891a9077613d427991f7032204b4177839b10b31edc291c4491ffd05c693184f5006202bc0b883bb228e06448ee8d9482e32d1493184e90152454c05784f50152149429184f302e21fd43a1932c82e3498c27483c12352496c4db8a3113da00c419588590eaa1fec0b88f9c90b30cac0188a3514761d5451b88591d4e30845544b458a4624f451f4af998624acc1e5422d83621afc11645f98a5217e42fb9272956b2ac43c6869713c115de0db926288fb15dc23e8cf88be300dc01985fd0be1169603d85a5184914b600b8ab4827f03d437d86f30dba2aec2968075148228f45218a3b0e2e28d45198d1f0ba2333203ac6dd0de61bec07a8075010a2aec296813f0d7a03343ff8af10a8e35fc538c88d0ea904fe09f8963946a1eac520413f9462309c09f85510f7626646918cb90a062c2c6798c61137633cc63085bd137915465388a7d0b7a298a09fcc2712c6309c4cc8d23027e27fc65c9276827f26646918a3d184e1544281813f13ea019c65c89be827f0bd44ce89330c16133c4cc8d230a02267449993a90c1a140c4c988d5180e28d45198dab0aae40dc7b7907b1f9a118409f809b133f219c47945519332301c65c93188a5b1bec52080850d7a44a436e86fb01ea01d455d852d13da28d451b8d8d24fe2662296c0850d7a2aec07a8e530df61bcc36e926f0a5a27345e18a4324c6290457c8249133e154257cc9cd135a154255dc4ef010908664db8ffd1465021610c808509d22be2454c7db26e24b7a042c6fb148201d44f68085043228c407a86dd115127ae7898506915345644db8a3500ce43823dac057203502160428a428e6f3bb452645519d3e28d468f8c1684331bcc04286fb00ea03d472986dd0f6a08641f58a3d0e6e29044f689cd148628ec38b8a351462274c5028d1f235e1a541d782b503a60c6c666917f1af2266431b86350aa2348c45988190a0e00f488a47378de61bec03a80851ca61ed451e80f5139a1b7439b42198de628f437986fb00ea021472986dd01ea1ed410c86bb1d82197c0c788a9133f0e8c7c38a6c91531b7437d80f5139a1cda10cc21926c91ed6202895d168a14f41a28c43101d08665218a4126f226b44e693070f7a086494289930e2e4dba042c0850f6a2aec35d80750f46267c37d89ed14824de436e80f51152309c18c8a3113d6461c4c78be3032a197c1f58500969700dc019874524e52ce60a781328f6b1aec55d88a9133e01d407a86fb0dba1ed432f83eb146a28c451b8a41248e36323dac0f50dfe394c3798659038213ec3da874308362c7c25b844e8f6b002400687b500724a3458b4b239c46243e4878038957722a429886bb0df603d44cf8c2700ea1b7427d8ec107d628c42808d23146a28dc4cc8d8d1481021637d80f5133e22a42d780751ca602148ac86bb0a6213ec76083fb001e420402a805321621e6474481f7062e49ac1dd8175157502168ac80848f83015c04480d4810b006407a88a9010a13ec3e086bb133e01d437f86f31d822ce401b87431c0e092c3fa86db1fd612dc22b47c18d760214454899f00ea03d437983bb09f63b0459c909924a50216454899f00ea03d472986fb0de6498c8ac86bb010a0eec826408589ea021400c85af0dba0e6c1fe803527e611641f58c2714821f044cc8d23145522a62748af911512c5e0778ce095f3456435d853d080a006460f48a9933e01d407a8e530dfa1bcc35d895d0a7a10141a28ec10cbe13a4276807b031e144484a812522f222a422780dd084e131c36d47c1931e4de43e04af780a602ca52bc07b0a8203424cfc7ff153a267c4d4ce8907862e9a4cfc7ff1e1601d43ff85431ff51f4e2a186bb019910f64db89d30642281203ac07501ea394c37e86fb0dba26a421e8bdf00321f4c8548af115ee1aec58b92631f5a) (ReplayFast.packedGroup 6 0x13d44d68d2d1322264a173c2e72436394c32e45e3803214742f1416794860ddc17188af0cbe197421486dd1ca604a44ed85bb25ae059a2f1c2f1037e24040148d810c3e1884099411f8d7610bc00c85430a3a0f142c9810114862e8485485e31bd6498c2058419009e015408f451d89c2100c22c411f939a42a495c8c4f23b20dbc01481f50746047c89581330e2a1b342b6892307d61f744d38c071a4614742808dd3148914762808a451372147450345938b2630545f74101810a1aec32e865b037e06dc080840300520fec0418b71215234f6007836e96e310bc21e83c5012627345218b7114350406049907302012dc64d689d3140a28ec74f8ea4885f1aec2178f8d010a024c32e865b08060fec5b88ca712021586834803720e510be1e286bb1ece3bdc21784db0ace0e8420e873f099510be7b39159078a158435d842f19fe3afc521936b174213ec839900d03e910be7b386bb22b20f142b08ef7081210642a48741007205b49b68ba109f6013c760809f085e0342204cdeb0d0a3a642048cc11a7a13ea2b0c6bb171a203c43d841f1b2a15827b3c6bb1d1f02140498e739d1e19721e2c6bb1ce60f1478ecf1f0df63a3e49c865b23ca1b62113c50107d6182c1138516909b26ac49989a7180e348c280908520f62bcc4268e12878b39cc9f083c49ce71aec03893cf00e238fe35d8e259e3e1bec703c9010cb641cc20183fb006e41a46534de59f4649444cc4dbda22e012a6d2c6dd0f85364619a8b352145344e0aa8b8099bf3eb41248ae322f1329e36a86d9098611c2638c4ed1f5a42b41248fff08e21dcc6234c6d842a02d262ad3571501313e1b68d21079a0a5c3404c47a63a0db2560c33f1b49023e047808b158122d681288b4970f409492e4b4d98e2145a59bcd35264e0802599c33b26a513162628d3496531fdc3ce4af1a4c619fc340842527012a8647e8c052079211629c88050f42168c5a68f1d106e14444228ae4953b25045b58b370c9d291e6f28a3481b30d042a080d925e1288e0548ebb2162092498e83fd163645824e3c6a30cb526be39586d4927f0e0c7e388f0921f1acc62a48b98b7a171c81f48b780da0004956484f8f5e1c742ea8d0e8a8f2d9c4d38a331486151c51a85d10f5e41d481d8dfd0e2a0e8c6c88e1b1aea30b40fa45479466290c2a385c719be03aa2a3c9a71c5a286c0388ba114821ea471240eb9466290c51e85bb0b8e17642ed8a3701d629045508a1b0a8e26644d38f25108e1a1c73945478b8e28dc2a38335188e03e22a3cc071166171c51b8aa11436281442787a30a8e26dc6368091081643048ce484f86320d045f189b6903730b48cc87788fff16f474790368fd71b8c56547d3804e1c3c8ad471b8fda1fbc1de8e22889b484448743c59f622e8450d4271a4c609247b38e1a819b201459440c58242014205ad36d00171f4c00540a18e36213a005c0a11446028454e829b016a150c3ff80cd0f422e1c06290af15e22ccc1e28345029e4fac31585a90b461134068800b223e013a062caf10ffe150c3d08319170e329c51c8b331172290205ac0a1018a02d20acc29b138d031605085430ffe00d426d87eb1a2603143d040b59036056454e40a1953a1ffc86d8543016a2efc06687a1067e1abc51c8319117202841388a1681431ffc86d8543016a2efc06687a1067e1abc51c8319117202841388a8e814318bc3ff90db14360af42a18bbf019a1e8419f86af014224fc18c88b90fda0e8c2dd89af20fe22dc488827114c6326c4e449af8ffe150c3d0833f0632028401889d9135e275c85b90ca927f1ffc86d8dbc917300c450d8e3f131e274c51d8a0503a618bc45c40b58ffe150c3d08b87148e24fc100873b24da00e41a287ed0bd20a4c06680311f66381c563909502de04b4316844d01a202d462786da927f2e1c2a180cd0d821ffc3d0831921f64fb486d8a39006228f44f690ff13be27949d8862f131e24fa87fc7ff21b6286c9d68a4106fa24d451d493f910224fc9c950fb8ffe436c5239186a1b71fbc3f683bd2421433e936873b234d21160648844a16f1ecc5788a1aa15f1ffc13850a392e641f4027924f215d291e3ff8b3284d7062c13549bd937a019c5234b878a862e1a5e9c6b117a5426682a8fad215a0924570931d00724a1c6b445d38ba6023c28c50878af21bb233ac675050a19c2835c33319f52c8e3fe938922122c8a829c2b5209b069448b889c80e701cc06a502185f2245a80cc5bd0ae625fc4be89871722301449987bf04ba245428c93770c1a245c2ab8139008a20ec1aa92709b7315fc6dc4fe79002351c90887ec96c30ddc7f347758f1e2d8483a47338d521ff49078733254a2e643ba83c3097600e280bccab18452ace5599262a023176c87d47f3a4221fca028c05102a62e02028c05102a6040a803c83b0dc2069c3284ffb826e039a390cbe70e4240427fad169061d3fae3c58b9321ed3f0e18f82b51fe53efe29d85109f5718bc4a08b91122e2ecc16787bc9e7b191479e4ea98a0614045798ea89f43134c3b04f9d867625aa7c3cf0718013c4e4078ca69c9725147254f0b8a724062776c1c916a52cd619a81f1061e2cd4771c159016107060c681c0975b17645d64caf8d2a2bfc3c28cae9d1b1aec5f04b3393522a7235ac6b5166539e69f98be09cab1ff485b4bdd9d9e))) (q (ReplayFast.packedGroup 6 0x7fc1948fb11b5e181c2c7411182fa299c5c891330dbe1eb41be87bf1f9e22fc088417d869a0b1c5c887a704fe1d3489986dd0dbe00045428fdd258900065c887a7000209fc3a68a510d0e225443687ad21ee2a6c4bc837d226622fc45282b700ba228c16f80610056245c4e4835e800325e45c8827f0e9a44cc36f87ad1f9e0df43df88bf14ce000452a805d0223228c088933d049e05f4809889891472e4489987ad06fa228c3df400194ce2e4489986df0f5a0df43df84871f9e22fc45282b721ee1a1c421886d112a2214127802b05b60ca40d5800102fa4ad2015cb910f5a43dc89988bf056e018448b80e9028200aa533cb910f5a0df413f87bf2266121c7e788bf114a0adc1638d3705be0c6419581191c6a208c421883f10e6217444d88b700c2245c01583a313924b446b79031152127261d583ad1f062ada015d11917f200ac7c1497997221eb41be87a704fe1d343df9133090e3f3c45f88a5056e153480e857f14de2954411884310ba226c02e89791a6e0b7c19588b692f32e443d6837d0f7e15fc89988a3890e0adc529427f97221eb41be87b700621efc27a89c9114628f2127c7ad06fa0adc1af933d04fe093a451c37d114a2e4401889791392276c53387ad22662cbc15b82db0dbe015c0ca88a31471299e3d6837d0f7e44cc36e87b7058e38d451e84f50dbe3f7451c4a539106245a4edc7a7147d274652786df149527265c887ad06fa44cc36e8979100222fc15b872d0daa08dc4e48c8906b927261be87ad12f22e4489986dd0e5a1efc01887b709ea17b42f793391f5926463178a5a92f300c45c887ad06fa1edc4bc8a67148e1efa4bccb9106fa0d345aa8a369107096c44181828d871b0c8f648af92f2080c5c8837d115e29cc80e8a54915f25e45c887b7001622ba4bcc0310406290a2b3c567264d238e11b81911a020d723d3c20317221eb41be87b714863d143df800b1bd1080e3d3820311c625e44868a3892f3238c1018f0b14761eb415b8970921b14e435a48e3946e2e441be834d16aa28d42758202863b0c746f18dfa8f4f2e443d39345147900ae01580e88f4f2e4489986dd04063a3451c420391c6024c3eb88a517220df43db82b7058e0d346f88a31121a4d1451e86a91012150c3d3831905b625e403389d3040626da486c0930cca22945c8837d147232fc89986dd0cba065469b831917b5238e5c887b709ea336a457cc2719b5080e1018a3d0dbe345a0c1c6430305228e20285370a2215b46d286608c4315fc5cb461f87aa154c28b84771cea12a41fa88e3082518668a190271d7517d63c5897f16d62bcc67c8f951d29178e27680768b7f2dfc04944cf899e16fc3054593a1ce498a0b2c16501164e5a2b4cb6b1f29151e3c58b570ec103d607a80fa8a3f104c47183f28a3b18cc161888089ff1afc5ce445d8b0a13fc22e8890853f0a7c3e7447fa24a3d74188442f801a329a1cdc26d114503ae0768a430736203c0758f0d266903ae0768a4301d610bc2c940eb81da290c075842f8d5e4cd2075c0ed14864cd40758a3c8857152411340eb81d60e6c7148c27023e03b45218a4103de29047148c27023e290c27d842b0e2a4e8c688442b8cfe1a0420c805503ea4764123838d15c507be661939881d70e6c40780ed01262e843578f8d1e1a164c1e380eb0e2a2bb43408af7032207bc91786d508f211a42b485650e26057c011817687370e6c0768f8d08aa0064357859320ba150c21787150d0210ac5d08aed078e2bdc0f7922f08f20e742b4856508b218840af442b94860e6c0768f8d08aa1abc2c985430856151a217c39b01da3e3422a86af0b26047c52180eb078a269c215cc07081328cc7ef9318878b2fcc3ed40eb94862e8497c89a7180e03aa1cdc0ed12410b8688b8af910d506d63ab86df250a34b20b5cd2d1b56264c46a85570dbe34b44c98b5f1332348c3ed87df1fc21c740a08abf11da05ac23b83ef08c105ae9148507007e3caa0b3c86b1b7a224a08fc9cd17422742080c6bb01e3021473940ed8d7610bc07680f112120d1497f8e8e81e303c4076842f078a1aec080809317420f241cd80fb124642045768939036a24042018c830daa00a42b4855f08561d040998f1302d611e2080c0ed14864dac1e289cd01e20bd421780ed0d76290c27d8e731d821b7409f8e5307d60fec007803b00a6363c23c813507720dd41b786cd06ee04a474c815f081616ec94f8167020227fc4f889f30af22d32080c1010fb63f8408f416794a6291448687bc823f047c3de8999180e0b844dd89c50a3e1c74432411f94c6272457d8c688203269c4d28b910f7a2d141708a5281e303b421783c50d76290c4f683450412286c5d08e73027e11fc87740eb812603ac98c40ed8d760f142c9842f0032290c08080ed101e32cc3ce879f023e16bc0788a1b09f637ac20c842b05ce015432d865f1ca60b8c8ec836f0266053c23c40f1948203c4518411f81ea17d457640f18f52309c71490e31c5903b635d83c50b26040421780191486150c08f80ed036e383c23c803501e21a1474c84090c3214a40e487150112313450240f18d7606dc32e80f1083e13ea076c6bb078a164c08f89ad085e00642a1851d02022f6c7848a4315da37ac2058419083e107406e816705ce0bc42f181bf005203b401c8741185a1b5436e8a331482) (q (ReplayFast.packedGroup 6 0x3eb261fc7fb17b930de88e82f0985b06bc9804c1587764a2c5e84bf980fa0ccc9248fac966b2cd47d64bdb8e7e1b6a534ca691bbe283a5e9c5fd00724bf43f849778a22357c56b8fac8e1716ac385840119ad1a6e5e9869b12ed2f4e4f0869115152dc64768abe96af032c00c40a3814603425a8c33123ad2d2603f8e52968b43f47d64b378d6e3d7a597c4051fba3c5204ac847012a2052595c53f0a2106860d083831ac12c2e8f98cca960f0ad49944a6786260c440e48a6695f706cc0dc83331d9242c250ace3313c63cc450a43238f0a25f456683231cbe30fc6db884a85fb0bf428d4af99266089a55bca351936301c51d8a37156e2a12567c091206e301c5424ab7856a02447fe8ab71d5a242c3178717172224543bd496b926225aa55bce65122e235c1d8890b125e26947fe896a91df290c7148d73134e301c51985190112235c47780ed1f3523be1a188ee95670a3c3db8a8b0c5e29ca135ceb10d7a09aa550cda1149926464c88a5c94cf0e8c5334a9b82d62a02542c9191332269c2ab85531bf632d2539ca83051e2a1a537c62f1cc929ae57f89d28eaf277c3ab89dc94cf32a48824a53946e22e45194a0ba15a123421749f38a8a4e7a1e1c31307860c3a4edc3131dc60c3a4d4c72d1d1226a43f943c3878602c24ecd1a9061d272636d84c11d9526f63598f52933f1a5c5454115a47200a2036c01d022a01b24c7cc6305d925e64c787be92d73f8468e8f92928f275434f8a4e91c73de48f748bb8ade23fa1acc7a906b122de8aa901a82d715e43d486df02d50bde81e82f72075228e37e846712012266812830e912b3304342487ba4ce492a438c6b31073107c55948218fde1fb48d88e22903f0cdc61b4663837a2cac331477b8f5615cc6c687bf0aa6155c12e847b021e2fd2343c6a5083e1a1432f818d24c5152e1e98e3685f7301428c809716be2ebc3ef8fe105f63f62154c3351b22012c8584013877e0db4120836f01de00a42398d85010e0f3c3b4815301b637246c48031026a2b1c36987d10e2a1cb43fb87fb103e20842b68d5f0926125c3bd926307ce1e2c4bf897d130e24546028933002629dc5458a6b14ba133c2de904b082638ac2aa401394621dec6c292630f1625f4602898512a225fc48a8b6b06da09041b780db0a02140c02b82a9203e0bb4009854b0d0e0c5c198900e8d0f088c1a4401380ae0bb418c819524c61dec05b8687259a070c31d83f511b6238441c8013146e21c47e08b49102a074c01e8a09206e282a438c9cf13ae21c44ec42a98f1625fc5b5850312fa30144c28951122a21ec05b8a37146a28cc15488710b7a40dc2aa8f6f0136267c230487b8f1625fc5b5850312fa30144c28951122a152c5858b07089e435c3b7887b10e226f44f9487b93e2317c4dd48718b7a0aa42ab8f6f158621763c08672904303bc7bb481f877e0dbc0778ac70fa21fdc51f477b8d16196c54f47698492090404380ef08ce00a2343c31706220cdc807466f95e6025c55044f5a5ca34b221cc3c517424be211ac235068625aa11ac6b10e7a13145208031146a1cf45e98a05136e1ac439e868109ea072433f840b001628dc5198ffd0cde242c4f68b9121363a8451e8fa3147210e411a466f8b7a36a2262c67f098a2cda2c7c0271da913d639e887a889b1b7c53a437d8b16393a1b1cfbb00290d7e3ef87e10f0619ba197c80710050c9e4008fe71a8e1ce422642df837a0baa13fc00116f109460078028849f43740d7926283070cc435f91d682fb44d40d78fac82231bcc4d740e99e3e38944a387688183098c6ae406da046183202ec65d00b306c47d6402b8b8a203c3bd400197221eb400081ff00ba43dc015400193b62e443d6837d0f7e22941638e350002016202ecb910f5a0df43df81ff005615fc42440599b5e00ae3d682b700562e441be87bf2266121c529400180562e44899825b0f5a0df43df84870002229456783291b5e2fd2015c8a5056e0df416f800117221eb489987bf090e0464015863b17ea229415b837d05be2e443d687bf023244cc69b827f0f4e22fc1288f6106c6050401f80590af24a4407488711176017454d83a900d9017645282b706fa0b7c5c887ad0f7e046445f913304a20d8c01f8f61028201642bc80e910de044469b827f058e38d402e84fd0f5a1edc52184f509e243b47a88a331e8228ea02ec31f1409016645282b706fa1eb445f802b1a6e0c641638059063e38d4502805d146101663d3805914a101b6060832e80b304445c891330dba33d4015c8a5056e0df416f8b910f5a1efc08c9133090e34dc3d3891700560cac02c8a851e7242ea015c7ad056e245c5c89133114a0df416f87bf0232121c0888d37000209fc3d388bf058e00ac5428a8917ea4c6c1288f611c6a43b41b18a81007e18dc31a881f104221cc42e889b13924074036402b97221eb41be87bf023244cc24388bf056e21dc3ae8823108621cc42e889b116e2d442bc802a8223000451e405d9f5a06c4471929c80031e9c45f88a517221eb41be82b722661efc7e786dd090e1b7c00084fd022215fc02e8d3705be208c421885d113622dc1958327150a3f744f1405d82222e441be827f0e9a1eb47e787bf2266121c2bf8843110a0adc48b818300ba290a088c00109fa2e443d6837d04fe1efc89984871f9e2294163817d0222) (ReplayFast.packedGroup 6 0x1edc08f8583143603c44cc8993133a2d7c46a89330fb61f7c7f08a390aa6155c51d84ad028218bc55f88d710de011c073801d0216361c30740f180aa28dc215806102c613f40498a350f6e047c80e80f10e9a290c51c8a3b03de36044f640f189fa01840498a35146e290c80e83770f6e047c02a81cd0b8238ac73889ed0fbe399c1d18a6d06de09040269062810b019c8434055839a28dc215806102c61b043a68a4309fa024c51a85c10f6e047c2c180f10ef627b402a8e7121a61f6c3ef87150746244c04280e11aea385c12382ac80ab13f43608a43012628d42e0893d00aa2be45194055a1a61f7c73383a312262fec1fd82e300aa0dba078c1630d8213f40498bdf01e1073651b842b00c2058c36084fd01260734109918301e1084e50287b7039a10ac51b806102c61d343bd8a4309fa024c51a85c1023e084c50d8dfd135a28ec15e89a7136e274c4598320842717042c1834d042626945c88d2d203a269c6918e0f0a0212148f742139cce498a0e6ca3900c228ec51b842b00c2084c52184fd012628d42e087b7023e160c317825b058e28144db89d3150a0734691837d0a063544032883e84b718bc51b84fd0f6e047c68089ec8427058c360874d148613f40498a350f6e047c8c18a3b147218bc4f681ef203a266465888d683df18bc1c18a0513a60ad418d904c82c7290c27e8093146a17043db811f0b0603b407589a123360ad40b180b7147a1d5c18d8a9b0e2e074c6668ccf0fb632b437386e5070a26ac1d783b11cc638647de41638f6e268415a85c10b0602fc8ba806718c2346c5b790e11ab623f45b5864304b60e145af892f02c62a0a030c6af085628dc52187b709fa047c2c1806101da17140f78a531466084c4618ba121c6242c51a87db1b2636b20f7c6af171a107c4938deb0d0a1d9466040618d5e1edc030841f18823892030c6af0cca10ac51b8a430f6e13f408f858314a6214c0f780eb174228cc51c8a3d146a3e8c36f899922d627b46d390e1112e018472e4853948613f42c185c5146628e41098ba1146a21048638dac88572b3c2158f631c5510ae27e8acf156e1edc08f8cb90856269c51d8a05147218bc429442b997228dc52184fd08562e8451a85c1159e2adc3db93b50f6e13f408f8a39147618bc9008d018b0626dc8dc8a0499731edc7978e2488572b3c51b8a430f6e13f408f8a1b115e2694215935518db17045b3c4f1146910ae51b8acf148640544cc8d2309fa22bc4d2892f12160b1c363858314a637ec3b7842b14112b3e55b87b709fa047c5218a371ec62b3c0498ba1143613c45298b670b8a27b25b3c58318da2d9c4d98e0313820af432089a498db297c5048a5b1bf61b7c97d4b678b062d9c5098d01141d2d9e6c58dfa959f27b451b8a43146a17047b186c70f6e13f408f858316ce14c44db8a05159e28ca55bccb918da1d343bd8a3714861edc27e811f0b0626dc50289ed0b8a024c79b8a53156e28ca3bdc63b146e290c27e85831c5613c451a85c11ada23f469188d513321dea715c2c7183328dc2c18c1898db32e43db8a370b06203c5c688ad1833294c78841639fc2058a5e4c80f1afd0406018810085230a440fb49038c5e1b7c47e89031a462204581899917660b3c3e14235846a32ca5d4c25d17e920162e08bc91bf5049e0938176819b2904402854322061b1c5d48c1901992ea652085431c562ea488186c7019b03346364e2b900a150c3d091030d8e0c1c1a24e25901e3c32413c62f104d387e5d085bf01d64daa420c90b180e2dac4d385010a060fbc4204af9934e2be44d54e0f934a24544d38d230af6140c08685569be3078c8fe4d879776361a6f4d0171d450fce1f9864e9bc7020c7654b578a7a2d5a6efc54921e932ce018873d0d0219fc20e84191d96068e14881a288ab11545b49097196536f60188ddf18f20bbc6de812d0776451c44981f700a233826efd2c31ba621ac3f386db0daa123c8884dd3831a07da6dec03118f20bbc09692a3277a0e7c852874304c6452436c4daf8776386a210c00d084249f267fd38d0f1d0f861f0865a92771a8c39e8d891e463a6467f8dcd01ba1b4c49d86db243e470c92081f49b53111c2884da58246014256ac0750cb9031612183bb17a2031444948db80c201a456a47eda36a4cea2cdc7f10fda0efc39c8bd2812b31dc4c38933130a2c444ab93a907e6025446d423d8b56357c2cd8ae5237608f2589c329162536865318a5b14be2a8c7d190e896eb107426e845696271a740d28b7487f3052c0a980d680e7005c19b8b13005212e41fc826703c63b2403942678462099c1194b138802135c22c41519c3e2c4c2fe815101ad36762b68cf69b230904831489d834a0ad418d82d9126a2294375889c9b030d046084d178e3a2afa57ccd23180e2be2680c6df1f9234b25cdc3af1735336e6ce883c99af1af411a805d95760172661c9392319322e0428c708c93322c14784e901d9056e1dd8eef0c92056c0ab8ef8965b33ac2b38c9e825f04bc99942fd909622240ed40d18f062cb460282fc813f05b404f80d086430c8457f4cbf8042238265ac53910122efa56ecadd18bd01de03b917b236932a62028c1e991309247d6413f827e3a325b8cb7108c1317e9a383ca974714f45d18c0e96af10144ae86bb183e14442778b56989b4d9c28847498e92)))) (q (q (ReplayFast.packedGroup 6 0x155c306907b02c604e446b86131d0201820b1c51715e639d4190410d9f4604320a0ca0913e236844c88e90826f02fc51e93f7005502b618d80ac821b1eac2c1810d16d62e4448a85690a023f3c2ef855307a632fc1fa410d8f56160c485892f021a140c69189991a3a3f3c325410d8b0624bc48580690c960e0c0ad410b817e015401581019ec60402062ca6914b502fe0238c18815b0ad4650862f1fca069448b887f0f0e22049ee840f111e242c4a68b03105e23f41f8819b19c63e540cc405580561abc11a8047808e3e74023802b00aa02b427e802b008e01540628f7b0062042c92080be82171d1c21191a924c9031608591a90e8e0312085c3351ef6224c43581711bd903168a2926280ab011c0158031146a1eac51b858300aa40743dd83770dba042c46e8c79018a41a48af410b946e160c015804700aa042c0188a350f561eec36e901d06ee28f40b192931f460ce44558a3912723f12085c031146a1eac3dd86dd0e65015651b8583133a24cc5298a330c1613340158999008e348c28083eb180e145c20586af116a4732023c2f5005600c451a87ab146e160c0868a5303de01543fe8047021626644cd8993133a348c60388d51266140c2ab860d146628f4267803f026e3f3428c88651386270436f89568217011c02a802b0ffa00c451a87ab146e160c9cc4047808e01543cc81ef021a00ac0188a3509fa042c8a98141203a0ddc1768df7216245ec3f641418c76015401587fd021a294c0188a35146e26646918a3d0282056a085c04700aa1e643ca802b021a07bc0188a35146e160c0b1810b1331059e861850082c700c480e929306ee0eec1068bd080ab00ac0b383350672040419c8335063200ac0f784fd00621edc0b180550ea9059e0158167078204340f784fd216a1e7c35d86c102c645046e983c30551059e0f784fd216a1e7c35d86c102ce058a0f7c549008d056e3d58583203a26644c9899d1a46235449985010aa6133c9d483d311d5011e023802b021a056c5298031146a1eac51b858306ee07bc109937914722f4406d855711aa28f44c98fa284270ddc0188a35042631e20f7c3770056294c0188a350f5628dc2c1814111fa23542ab80db17a2096c9bc414186ee00ac0188a35146e160c0a08ea722b226da023c02b021a294c0188a350f5628dc2c1901d1332264c4ce8d23180e2354499855703de10ac440804707b6096c11343db8c76294c0158031146a28dc75382b907b640d483d93a91cdd10ae0f7863b005604340188a35203a26744998a3714a6160c4cc8c071a46096c1138ea706420f6e8ac89ba8643145c7219184844f27c435d822684b70cd449e41ef805600c451a8a3702b607bc4f683350b0640744cc8d230a06015c1778213832a06d20f7c02b006228d43d5810d14a628dc2c1815b203a264c46a85570aa626744998999180e348c1638a3d04b6184c50d83bb03de084a12dc9910a2e46147ab8e751c85084e18880890f56160c80e8cc51332264c4ce89431a46301c4a788d5126614045798f95206e154c2ab84cf27520f4c4c88a5d14b6312409b8ba7272d07be19c816282b700ac02a802b0ffa2efc01884fd0f6e395473d92a8821b00ac018815b0a62043472a87fd00aa2efc05f410d805614c408687b71afa058c19a8bbf1b7a4eac93141b5947a28e46f28a3a82c700ac0188a35146e28f451c8a3b13da274c0d28de4817f4a7c05f415b80562ef419d8c130a6a02a47b18a231aaa035421d85f90fca14a2086c02b12120cd419c81008217348c2808075218502fe27e87b70ea901563fe815b130500ae015805509fa02fc51a80931742171450d85bf1f6102fe015874d146e290c3db84fd023e160c2a685c1017e0d340858b5f11aa1f7c3ed8fe11b66154c2ab84ad01ca0d5c55f888107b6462c31b88188217015451b87b709fa047c2c188fd13261efc9498377021902fe51b8a430b82015417a87b709fa047c2c180bf11fa264c3df8377021605064f6810d866a2c22085ca370b0613f447e802b00aa35b419d8c10817f2d7c46a87df017e1f6a078c5c116be23543ef8fe1226e155c0a08c00817f3f842a98557028212b4600402b946e1edc27e811f0b0603c4529802b017e024c51a810d02c606d44d2810b172224540e6c7bf16c2155a0dac0f114a602fc27e8a430f6e047c6b9416389fa290c3db811f23362a8c6b984fd0126290c3db811f0b0626945c88a3d036a2132086ca4301e202fc27e80930056294c51b87b7023e160c1d1921d134a2e4451e81b5021a466c4268aa2821b1edc27e8055179203b2085c4fd005628dc3db811f0b06286c7d886bd21c502fe27e8a370b06290c02a80f114a602fc3db811f01da387c51a8a3d09ea26644c9899d1a462d7c46a89331592155c30684cf1466043409b8fcd1fc2339205fc7b70672203c5db402b89fa1edc05f802b09fa042a05fc7b709fa03ac02a8335017e1af48eb40bf81e2294c51b85830f6e2a8c7b180bf1f9628dc3db8aa309fa024c51a8a5300aa290c08f8583243a34c41d1889301123c9c4208c5482171edc07540f181e2042c3db8e248217290c3db84fd01da4cd2078cf7b00a9018601f810d01cd015651b8a4309fa01840498a350b82073402a80f11c5a28cc51d8c43147103c602a8a37085601840b1874d148613f40498a350b82) (q (ReplayFast.packedGroup 6 0x2b947c481bb1e3d03c640f926281db261c499897d16be04f2075c02b146239b40158a310f6e0174062922525da0c6451d8a430f521b0429e874d146e144c45c80eb01da38e419d922d13a626dc6548a390c5e1a440d280f1134e26944d58943114e253c5c889331e7e018c9dc8863251e1352078c2f5117228ec5f38fe10fbe30042758a35148e339c078892c81db01740158a310a7a03149128a43146e22e40758a1b0f52281415a80ed01f7399c7d640ed8a2600ac518922514861ea451d89a5172225c451c8b5719ea15b469740eb94861ea43db82c7069a3ec43d38e39134a37f2062ca3b00ba28dc51e80c5148600c451a80ed01d628e40da862f0dbe06944e98a350f561edc51b8a471afa2cfc50240ed805614f451840eb805604fc51840c58f6e00ac518805d0fae13e499a405d858e1edc0058a43017e14e402e8215266a2f0c062405d8016290c51d80bf0f52281402e89d3063603ac3a6890d147218bc44e838320a503ae502805d13a60c6c51d81d3056a002c52180bf0f520b1c3db93351d3e08246568a1b074613ac55d8fad01bb09246c28773085d017605f85390016290c3db9057266a1af402e40c58412286c2758c8a817f00ac51840b3807a0c02023c16d014a035a015c7b709fa00ac005811f1486150c023893d0d6a03b46be80b3017e28d40498ba109e2286c0628439134a22bc4f640c58e2a39dc1e4821b01f502fe3db802b0a86002c02386b509fa02cc0768d7d14863d8c35d854d0af202fc062802b00161edc27e80470d76150c35a80ed016615e47b189ed127a0c644cc8d23114e037415a89b711ea019c4f540dd8056002c2a180470d6a13f40768d7d140903169bf8d2d0dba037205fc9ed136e15e45198c991409011e01582150f6e13f4015800b0a8602cc4f687b709fa00ac00585430166011c9bc8a1b017e3d244db8a3d056e019c015800b14861edc27e811f266a28e497086df111a3fe205fca1b0412290a023c4fd0056002c2a18047042a2e8451a8579148602fc51e84f51332301c7a4802b0016290c3db840925c24cd205fc02b0016290c27e8047042a2e8451a8a3d146628e42e8816b13a502ce5c480ea808f00ac8ea87b70056002c52180471d5e4cd202ac1f903f64afc14c8e1a808f1edc27e802b008e0154357841f25fe2da45e58685068a1cfc6ca916480ab28f451d802b00164cc2023c54300162e248ea80ea8057040451e8a37016602fc02a8047005600c451a8a3b140a031451c86bb0aee2b5209bc04d22f10376886926281a3116c85640c58c5e0342059ca33018a28dc0158031146a1eac0238055020202cc51e8a1b01ba050451c81371c220af48c089c2828302fc19f8a37005600c451a810114a628f431d82df06ee056a06ec0c5146e00ac0188a35008e015408080b3147a286c06e86bb00ea381c56a40c5946e00ac0188a350f5602fc0808a530b060d042a48f59273228cc4cc899d1a46301c49980c481bb1eac09b80dd138638445404137941e38444d940dd857a46044e089dd0bfe29a2062d0370a061834044805702c2034a059c0b3020202fc015804714a600c451a8a370b0613f427d8171026e050406285030a02015c1f582ed20c60bc484b8027048209bc36b84b701ba4f9c2f940c58202011c0158031146a28dc47e8d23180a26640628fa3147905c627e802b006202fc27d80b30f6e011c02a8a530b5e28d451b8bdf0d7601d46e6814101c21b4c01483e12292013c007803504c902ce05f802b008e01545298031146a28dc27e84fb0e8a1d0c01c83bf01662f7c35d80750282196c1b783e3010d02ce01587450e8600e41df84fd006202fc27d804714a628d451b8137028237241b680b31b2105063d5858306ee1efc5f589988167049c026815f01664cea09bc4fd005600c405f84fb0202152451e83411e9225cc02b80bf00560d3452982c7006228d43d58a370b0613f42818d231332347486f901d0bbe47ba085c60b146613346488516820302fc01587fd18ce350c085859b020205745d8410b80561ff46a18047181a1cb43fe897508621872080c7fd1a8e166c360861d243213743be40bf93da042c05f8047005600c427e87b7020234cc591853514e1043618d89d28203042c05f8055008e00ac0188a350f5628dc2c18909063204041a281ff140a0ad408689991b761eec4db8d1b16de28f43728882821b28dc2c191e68217015451d8a37005600c451a804700aa02fc085810d14721eac2c184fd0c5e04dc363853102820ad415d8a111426379448190cd032a1dbc4488343002e04240fe911f1dd105060158031146a1eac51b8583272a45fa09bc047005600c451a8a370b0628f431787ab0dbe3794583917e821b00ac05f8a370b061ff40188a350f56303439685bb1c461c6c41087ef05264de436e86db0f86116c78d410b817e0154023802b006228d451b89e913f243444fb80d11a9227ea068c7ab0b063e8c36f868d1bca26644cd917f219a05fc4a7896912ae0b041f783f1000e206460588f3157e170c230916a817f0154023802b006228d43d58a370b061edc52980bf016e042c09b874d028204344f489f921a227dc7d186df23021a344cc899b132645ac6038d5112ae0344254819b109504363d58583021a26644c9899d1a46301c46a89330a0640d457990370aa6) (ReplayFast.packedGroup 6 0x311420c808700a60dbc0af839302ed0e9e39e84c487072e840e2822f146a0e8c1dc83bb1642290c39f867f08163024519422f8d5e08ba19dcdcb074d0ac61f3867b00a60c5a117c28f045e03fc5d081c50f6e03340388a3509f60e0c858833b0f2e0a7c22283a30776290c3d7921d134e348c39b82b11479111618b900f03ee2b1c123907687072e840e284fb051e1edc066805307ce0f8c1c181c106761e6c9168797236a114414f80351e690e0e5d081c509f6014c1dc83831c5e46d20e0c0ff17420704187824703ed0e0e5d08a350fee290c3d781c50f6e0334044828f045e0e8c90e89a7147a301c1588382872315bc51b4383a5de29da158ca31147228cc0c28a36845f07143db80cd00e203fc5d084fb04d63c7437d87970d46403c189805307d20f8c78a41c580e203fc5d081c50d763c720e2c53109ce1edc0668071051e03fc5d081c5051e0f249318249224e4c74505818109aa1d2a0e2c70315ce071c93184f3049247f46c2931d11560c3420d85290706272207fc339171613d43db80cd0f4a2e8414f8d7d0f2a08bc07f84fb0892360c02940ff89ea3d8c117904f01121edc06687a516fe2e8426a829f1afa1e545188071051e03fc19c8a3509ae0e8c8908dc306de0ac40e28ae515ce11142258391208200e423380aa89af290c3d7921d1682269c4d58a5f14b2297449984f0845f13d47b187b7019a1e945bf84d5174238a414f8d7d0f2a28d45188a430f5e01c414780ff0672323418881c907460ee490e822f02ea269c4d28d23129e245439b84f907222b1c57384d70a06155c02b80db0265135e51a856f187a2f5453c43918faa0e445729071038a135c2328445208113e63db844923f2196a27ac0bf148113c6521856f0b820ce47b186c716d218345198fcd030a2702085c56f20ea269c4d58d23180e24cc28083eb0215139e35792fe89ab1fdc14f44c3a13e1b6436a83cd0986311a268c313222e42c2059cf1912c1010602080b289930ccc5e3923d0ae912d60f8926287fb41e48d480a90bee0ff2256c64520b5014619983bb247a2f440288310895319d43938bd8893701f496641fd8e5a1fe40fe87ee88770aec40e44319f2a192a215ce191ec9109639f84251bce19fc0e4868b15a1108e24686d2881f19cc33b863508210f6e1418c0084fb134413e4387875e4392036c25d118a23dc03683868793498c1248ffe878722ac92082471c4508f62d6823c877b2b1c3e4920a87373614670815702462e021c1c4c9268e18021bac38f24c607c41248de7188d0db60ca81b91596357436e8bec8243048480f434587da151a1a1d0a9080e2d1219fd0e71f590c0640089a885fb0ccc5d5804d203d0b7e9b18ca685b70ad47a74251848e09043b4803908ca11ac12842bf8c622c12157cf2509410a662c18d0912f10a563c5897f17222dac61286d106ee06549e9426f8c5e1c84679411f8a7e1b1408f42139a46235c1668502840b4844409417b82f60afc17f41c186da0dd41c9805083030a5414c8d8f06da369418b413f92fa30144c28969096612946ac8a208277026418081490239032e282935100d5030e3c7897d0f522ebc67e8ada817b0ad43d4878f12fa2b345af8f4f12fe22945c88917127e43dc1818301017a26ec67e8fef0c72047205ec78f130e21a44bf88a5056a019c8d988ff017a08140c0407b880a3204352865f17c213bc13784eb038224e4895871500f6030c4bb85110b42126c2da873d0195030e06184ef080a3204352865f04de0704895868517c21bec29e8a150a6e1c542058cb309d213ac4e68f2d14861f6c4d38c071052145c3c78a6081971b742b685a1212a04947968fb106e628bc6668a2c818713bc2028c810d4a197c13781c122561cac16d807b0d4a13bc13780c30032032c29e834a8197101464086a50a2216847db40c380f613bc2028c810d4a197c13781c122561c546f7893917c214fc4bb85110ada168484a873d188e4b747968a4326f2333a03dc6a517c204fc3528be109de1014640865f04de0704895850900f6030c16d80571bde24e47d6801901023e2c22c812d06e639e406588370695032e18c86dd236e2902064c0891fdd01ee20287090ece01ec69f40c38a1213bc20286a50cbe09bc49c819517c2030c0a0870f042600647c58eb3142a0b7c1ba813b230e27b402b92c505ba2c3c76140c38d4a09bc2778be1055e25741a280cb0192030c52b8e52855f101464084ef0d4a197c13781c122560abc02b8def1f5a2f8436e8a1505be0bf4729829d162e46dc96e42fd8d4a32ca16fc5090a1a13bc2028c810d4a197c13781c1225637bc5f0856716420b7c22c813f00310b7e0a7815502b224e4629876709ce0e6c3138373032e0f1a16dc6a51f5e3fd2160c30d22d109be2028fad036e197a12dc6d90daa4d1c2619164846b261c49980ed1f0d089e41480ed12d5086e3178bd70cea0bf20f7c57d03dd08563fb912e84270d144b7420d97222454878896683fb0efc1de80390e721bd458a84c10dae0d9c3e841f98632475c46041ef8f5624644cc8f02830316342c588a516d6141416e82db1e7a06041c19013107d06d6000831f16f10666088872b103505c63a28e2282d71fdc135415b856a12d20a0c2d700f625da09fc07b1ca504f635b84050a6e13942778d3e823f01cc9e280388203))) (q (ReplayFast.packedGroup 6 0x2e8451a8a430f5e021c50280ef056a02b4092808301a20d345188a33146e28ec33790550296242c4d28dad0872102c38a80dc82971ebc5b589170a023e541f583d5138e28e44208e4681df01c44f640ad824a01d45d0808300e2021c4f6828f140a0ad407787f70fa20ddc056412580ea2e842dd8e291a6a1fdc13d40ad851e281415a80ef0fee02b451840ef8cca28d452181550f5e459c4d28d72815b0a3c1358a3d1472281415a8f11016e28cc51b89d3015a074c18d8935120a353498f86e3039e24bc7304083810e281403a828f00e203bc14f80d115ce2b1c93186fb0f4a04940a58ba1067647641b986cd010644bc51d83a30dba28e44f6876313a5020e5d08087074628d45028a431c521ebc04187df030226940c280dd13da0ad451d916702a906168c484268297068c93c837081df1fdc573808701de1b3469040ef81a22b9c56392630fee1bec038828f00ea2e8404380ef006e020c0c08d3c81df1f1c56386fb15ce034403a814b048e00e4077818506de013c59c41858fee01c41478ba1010e498c0c0c3cf148628d4502818102aa0ad459289ef13e227d44fc818513f5060620c80dc82ab38a451a8a430f5e28144778d73111a269c69188b3180e1cdc51982230a323d04586414b80ea2e8476583e90db503fe04b8f2a81bb3fdc33f40d180ea2e84043800d049203445738ac71b0a45e409280ef053e1fdc07f8de281a301d45d08249146a282c3e787f71486470403a8ba1146a092450587cf0fee290c3d790ad08b63ffc89384fb051e399c4d289150ab6036c67091b1163605643a5853111a501d603a81550e2a13a42758a351f5a3614670812301b6052c0688181158e290c79690ad0f5e0f1422d8e691349034603a8fad09d603740a584e91482294c2758a350f5601d47d68ce11b0a036c1bb839b02aa1c540fd87f1148634444d28b91122a0884068855a83f701d47d68d852152052c2758ce1088a048c0aa808703f6371c24c880f0e7a14f428882e923fa2e2402a41fb8a7a01d47d68ce109d642b46c28123170200d4839844500660554043851105ca0ba43d191fd0cf22e240fd414b80ea3eb467084eb1b0a048c5c0814b088a0e6c29c88450c4a03748548495091242b206ecce11b0a048c06e422386064ac4519415580ea3882086d151146d01d67d6810d06d613ac2768d13004a329c0aa808701fe3b2c4e48083181a060403a410d8746021c50284eb146a0e0c7d6824922f213a4222844b085e42b489391b11ffe009c24584890e2a2c6c01c928d029e1dcc521823d051e1ebc714902b0e961f8c4e389a71166088c19c81c913da0ad408682fe84472c740f286b1126e47f429e822288973eb48bc8ae70dba0ddc2748249001a0e0c27583a31e9a112c6df928d0e8627246068075a51201d466b893a88973eb48bc8ae707063d342758249001a021c00580831d9603fc398934700f64a22222c249212a282a1fbca4107cf03ac4f6438389d628d40388a410f5613b41d180871f5a13a4644917906ee42a41c68cdf0e2a2c6c14d80ff006a053c1df8a430fba26945c889150442282c856834308b6122c244823d14a6154c2b989971b461b7c53c876b084e14f4971844e847b14e431242219a4a290207fcadf2015021e04384eb01fd06063fb8e4481ff021c7d6818101fe0eec0058087047a36141248b26830303fc1dd84d5030236bc6c28ce104922b7c0919287112603767a680dc83033eb404340ff810e3eb407f8a41051e021c110807b0492148c0c08be88443021c9158221010e03fc520823d00e20ce68fe902911f6071a110c0ff14820a3c0668a3514861ebc04381f10322078c7968221045e399c12d89a515ce24546c29179061a0c2406d855b08b61b6c38a8a3b14ce28e2117ca41051e1a6c5398a810d2a2772110c0ff148207c4147808715763eb4124825a81ff021c11087b718e2021c07f8a43146a1ebc36e81c113262d7c27480871486294c07d422181fe1edc043833525d908068548220838b269c6039037146507066c68a3681ff03fc0e08a3900f6021a0e0c0870a721edc0e08bc31916021c29c86b5010e2aec6448fad04b62baa0e0c0ff147106060c0874a81ff021c5218a3501fe202451e894909d2021c29c92e10dbe290c51985d11f5a07c40e089ed166a21ac386906a838307c431d8087058e426480191fc81ff18ec04385390f6e290c3d08bbf0f3a0c6419c89ed0d16274c02e81a51e1628f436f894b06ee3eb484c8d8522f24a24689408789ea2e840e287b7019a0a3c07f8a35045e021c0e08ddf070608045218e29003228dc5188e9f02150e0e07f807100321edc0668ba1051e28d41d183bb148638a43d787df134e348c39b8e9d146228dc085c10b146507065d081c103030edc0c041c181fe08bc6ef8019038a1edc0668715174213ec0438071146a07dc0e083a307720eec6b18039148638a425e87e108a6269c1f58d231dca2d0c51841c1862e2e840c080ff045e377c00c8087038a0a3c8278ce106de070457280530a4a0f8c1fb8c1f268e1e644c14087845e2e840e287b7019a28d427d8383074e290c2fd87af1f3a021c38a83e701123ab451943e78f6e03341178ba1038a13ec1c183a70bf63e74043873f01fe00641478311062e19f42488799053e0cec5728493092e4732043d1910cfe) (q (ReplayFast.packedGroup 6 0x28d42e08a3b0e2e18bc8c7405d8082002c0388a1b00ee14c46be8fb101a200ac02e8a4081a328c4274807680bb017403bc07701ba38bc7b180d880ef01dc0058071143603740498a350f66034415b8059002203ac5218e2914624dc451d856f134e235c3178e13146503ae03b80dd01d603d40858d7e81eb01c450d807701ba024c51a87b301a20adc0058a3b136e28c40418a390c5e346a075c0711436024c51a87b3008203ac51d8a390c5e1dfa075ca31005629043fb8093001609aa06ec077017e290406e87f7148601c450d86af00b201048be936881bb01dc35790b500e2286c0208059017e29049b4818481a301044f64077a45601dc0688e8301b301040058071143627b407580f51481034603b804100e2286c00c929f20c228ec4f689d3056e03ac52080b50fee037451c862f034a1e1c767882f192d01de03b80b580e2286c00580411f6101de02c804100e2286c7ce8e4d00f64a7c3fb8a41147a28e494d89ec80b3016435480770ffa2cb203bc071143601040058fb1051e29040158a312456290c1478a4109d2010400580711436294c4f681251c590166147804b94820f9c020c077146203e403b8093146a02d406c804b09ea016402088ad012613d43db822f146a010414780711436281415e87b301a2052c2dd8c8f1476055651c882713a5052e51d80e3802215bc0388a1b140a0af43d98fa9123224c42a985570c1628f4267847501c628e4317887f27ba25441f7810516e103460388a1b140a0af451a87b30022290c4d685c10fbe28ec7d489a6808300442b780711436281415e87b30fee290c4d685c111b220143ef8ab3134e26ac69188b31266140c2808c211d46010c267804101720f5456189c2816b03e403b809301b2012c27a8059140a28d4008800b00e2286c18c8a31087a15bc5c588ad0fee290c71488d9147221043178ee680970cd40388a1b01f201dc0498a350f660364008800b09ea0a3c0258059016a42d43fb8a431c5222a40e2808916e6224c0f38c3118be41f40dc8ed504b61c048a486da816b024c27d82a880b301c471f404b81b201dc07c833509ea01c45c5890900b2134405782e1009501de06c80f900e2472429e801909d2037405a8335177e2fbc03b86c113b606340c881ed05de31e403f8ae315ba224c05893470fee36f205ac0f901b2472400c84e901ba034406c91c9087a13a407c800b00e2286c1478bdd0fee290c4d687b1016a4872068c01100e2286c52087ad029600c451a92250ae628cc06889992731034650280d10021052e0058a5300e2286c3d68a4300e226b421e814a816b32ac05a414ba42a02d2077c19715bd03661a080ef02963dd43fb807d0a820d049a9800b01b201c42238cfb05de4744288414b81de303c085c7f709e903be5ef8f63068203e4038814b02aa31d40778ba3021613ec563900f22f64bd443540ef948203bc05f415586820554608800b101e303a0aac071135a281407c814b1436290c3d8800b068200441478ba3147a487404989a7135628d47148d23126623640c089910ade2d04281860d0112015c0b0854901a5052e0388a1b14861ec4005834101f2004465d8be50296203c50289ad147a2e8c15e8093146a17046fe89a5117e24540858ac7030215bc2a9845b02aa1b620c0d10f1499055611b92c315ea0d72085c079266503e60058f8d0d5e03e40aa845481f328cc0c084f500e203e435180e881f3060451886af0a263e3403880f9146a004445c856f1472042c84b80190f3e1fdc521835b10821022085c0f9146a1abc0858185874e290a085c0110ade1abc45c85131082042c6c9851681f33e3401881851486004445c8071143603e471689a7180e144c00888b926310616521801100e2286c18c8341066a28149588de8830313ac0aa807b0302281451a80711f1a004450d818517ba1fdc5218c2301a2269a0c2c181140a01c450d8a350f663e340088a410ae64e644cc80d1980e03420c0cf8d0a262cd20aac28f0ed629020a5c00b051e14c4769407792e601dc85841258002269207ac7f71f6103be5998541001601c406c807d26be090c8e88da8819b002c0388d4e80bb1fdc69d4059866a1fdc7684011946e002e066802b146201c450d800b148614e402c8f0b10121b0c3ce87a10632017465a8341135a475405a88b3134e38b42dd801117e502d60388a1b140a0af483f8ea31de628ca02ec059019a3c2c07740599cda03343db800b148614e405a80591582426c99a4059816a14e40058a43019a01c450d805900ba48ac8028277140a26b48c3831909d603d202cc0b50a72002c52180cd00e2286c5e19131140a26b48c3888d00b203d651a903b134e26944598203160226c202cc05901e902d606687b70016290c09280b50632052a05ac125019a1edc0058a43016a052e4b79334816b02d40388a1b019a1eb40058a43066a0d0450284e9146626dc5f188b3134e3d547c2405d819a1edc005805d2335049629c80cd1a5201ec077c05d13d902d603880b481bb14f435d8ca881a33ff44db407599362962038c07100ea0332056c6dd08b636aa038c071148201d60158075146101c603880d124c5021e3248a3880e301d45d08a3500e2020e1c88a3080e3049403a8071010e020c5188f631e21020e0418075174202b406e87f714763ad407940dd80ea) (ReplayFast.packedGroup 6 0x28e4092834d01761cb451a816b14763cbc52980ad1f5a28c40ba86dd0dd203cc22d85531232246c691899d11c61efa0baca3314824934485904b08163812056cb1f015a449a0b5c031146a02ec1a68a41148e05ac34789ed0302332c18c829502e906060188a3501760d345208a4702d61a3c37486eb172a31dc7ea897f022e2dac80d817589d228c20b5c68f14a62e5463b897f1052493468e8dfe82bb1ba480c415580ee28da092c0e3017601dc0188a371472290450d8a4702aa1e2c092897f12fa28c45b5851d19f20a64281837d0c820fbc1bf86f882ab1d34071807702aa28ec0188a37148e290405d872d146a1a2c33f840b1e5e294c519904b041a242a092c74d01c601dc0aa8a3b0f1629040188077146e291c05d8a3512fe2e4448a8d8d0dba03cc22d812482af245428e8559122e18c406f4125806228d4274812482ab00c451b8a47148228e405d81550d1e18bc50d8a37006228d43eb815d1462055c3c68b97199625fc4c2897d07020dfc3748915122e254428e883b058a0d544ad88150ab20f5c22f84a882af1a3c0ab415d8d1e18bc3c58cf9053209d44bf83f107de0d4c1aa834f117e0d820abc319140a055c4db832b065a2e544f689d306ee4d6c17681af0bc5055e5ca837719f64de20aaca390d1e18bc50d80bb057a09d203bc00b01c61cb41808801065e02ec03b83270fe62e6451d8a3f143628e450282bd0c5e245c4bf84e51a8a4e349f44077864e01dc40083010e5a0e940958a3a829718c43198514825700c4675815d24222f141499163217e0f947654077801628fc8a7928d14361cb4071830110020e8c8a788032576139405d8665140a0af451c862f122e22c44bf80770a8a047c9c68a6a823f1b149d9410b8d8a005c2a290b881f3002c9138a3e81c703e4400872d0de61b4c071803104be137c839812b27f200e41df91e081f3042c08f80b703fa02ec071872d0de6449c07580f90da6116c0188a350e9a04ac1dd8367154a3eb4613878f12fe24542a985510dda3922095cebd0e5a1bcc369803120e61304929412594a6154a08fc6f319ea1cb437986d3021607f4071912704a2091c01885af023e1fd41df8367007205d42358465009e04cc16f411f821607f40188c27017603ac39686f30da6116c51a85bb0982154c839891918663e9a085c72d0de61b4c01880e30d6e1bcc32e85611f4d03e6379872d01f2449c93140f98e5a03e43fa93f90de6038c8348f7281f31bcc39686d3006217dc8398ebc81eb15cc51b40eb801628fa071c6f3262503761f1866081b3087c112914681af00341df84f30c2a0f8c33081bd201e451c1718c1481a31e043398671119e076460140cd8daa094436940c580161fbc10287f4817f002c64f82051b1102ee4b180311bf2290205ac247076e4e3a049c7af0ab5021e00b86c5066e00c427285452422011c315862308b204ac24b811f0b6d01de0058a7b147d01c60058a431d3e28ec51f8a411b32269c4148aaa8023002c3458a3f0d2e274c9e2801707461514299853f0072004450d83bb148613745298a3314621a2c03b840b0cd2114c3f083eb134e348c963870500e101de5218c09259e28d2038c68b081619a422987e107d6100c4d38ae51a461f54025c56d0a010046005900913da1a2c9e28545146e14fc5188a3f069a0f2c008804b1f4a290202ec5331466151451b8a530d160cdc0158a3b201227b401a805d074646a41dc8a4314361ec469c86690cce395a02ec3370621016600b802b01e24f1402c807103c6017443e80d7006a05a485c84e303390176052805c80e3005c1188315240606c402ec0391af63b2202cd3c5002e4df401c887d09ba12e4186845707be08c40d88ec8808314fc654402b83d63fd2008c00b146e38d49648319006228d40208a3b0d1e28e407880171466294c015869312fe25f451e8c050096412c5208a470cce1eac00882c9122d00ae0058319259238d40208a3b0d1e28e40188a37155228f40258a41148e00aa025c7f91799010634581eb113100ae00592c9006228d43458a371c6a0c64554868f147a28e40788017278a28cc529801106ee4de41dd8bd112a635040ab83110bfa483425d86031d9100463d583190f7e33144cc8161180e412c81b86670112084c06b853f1461002e0388a1b00160044020805d140a00ac02581ff13da28cc5298059111a26dc048807714622e1418e8a43006228d43fb9037148200044854077812216cc57e80670b020de41bd8363017501667b1804b816a012c03b807b00ee01c450d8059008200ac02e8a3d140a27b44e98a390636262c10a8a4080ef28ec020866507ee0174502866500e2286c0188a350f660104015800b230e1edc3fb807712ea08bc5e9873b0e2a0552025c087009628ea043c0bf148202d4015805d0429012e05a8031146a00ac02e8059002219940258077146628c445c80e280ef00c4005816a805713a40438071143601dc0188a350f6614c402e8a05008227b451889d3005629043fb8b291e1a2e34066868b147628e436e862f1835021e02c80770fae30e40208a411d5e03144f6407789d20174038800b0082286c7d8917101a2024c03b808714e1034602e8041001601c450d8a0514863ec48b8888d0f6226b48c3906e80ef01640388041147a01745218a1b0f6226b48c380110126))))) (q (q (q (ReplayFast.packedGroup 6 0x11441a884e109b608ac5728c46800f054451d8693001638d400889ed065626dc20580f10f1625fc5b58941146628c420685450632005c02382bb056e0ae416582cd000e286c281905b11c20fac24183f508a22ecc27084db14822b9401c8247188d05a6008800b1c6a054451d89ed065626dc51e8545081603c4519840d0d2600340b48a390c5e0a64518878b12fe25045b58ba706c209d43ae82bb1d52207491d883f0af608921b0c00d017632f452187af04490a660068fac803f16f414c401b8036007a0ccc6a103310d662e38358818f1304063415d81760572066d12701990b0618582c084ef1d1c13b435d80464aaa1adc54d0c090d4e2a685b080131534004434f8a9a2e02083c54d020d040e2a681028697153427d43498a9a11c21a3d31514690d062ae8a348677167c51a43358ac628d207bc0f7146903f607e8a34865f159451a43278abe28d2190c59d14690c762f28a348637178451a43018b3228d2177c59714690b862ca8a3485bf11b451a42db88de28d2167c46914690b263db80bb1b750aa63db80bb0f7d0a6e3db80bb19a9052e3c2814a853315bc190402d8af200b214ac7ab2031073e0e7890481c71e0c0714293863e0b6a0ccc6f303310a3e2bc84aa818f1514063428d81324d0a039c53f00e505d614d8adc82bb194c0ae4051a62205d2018c03100a109ee34793d484ef00dc210426b890a152a133c3d10a3d097e199861884a327cc22742438d562dd211ec6b3170d08de29f85a484671cd487542318a6e2d92070c6ff01c108be3fd90ce844701dc5214221a11e057210ad2f302e907368f88174833b2a9c0ae41979c6a065a0b9c7cd017505a61fd8350815b002c71a89ed0022079c18c80ac8093002c71a89ed065626dc51e80f11466079c00b815114761a4c18c924514863a7c18783a3051a346411980490d7e28d45378a3882a327b419589b7002238d4005831900bb005c2a2804700b902b68a38a1b0f1625fc0008cbd148101760f5801702d1004671a800b063227b419589b7002228ec02e806f802e1acc110405d801638d400880ac806b15ac51a40118cca27b419589b71c6a002c18c80f1002e28cc52980110d16012436286bf146a28f451c878b12fe25f44c3894116d630144998ba70a32022401a853f02e500d651b8a31010610c2008ce35001627b419589b701e206740e481e703c6004404480a500723b2420b8a531466005c51b803509ba114c11183fb00b324447758a38806b28f4554898512fa2544602806f206e40fa008c19d039227b471a800b065626dc0788a531466005c51b831900b200d443e853f1462004451e8aa9130a25440378a43006228d40418878802301644f68e35001606740f184dd065626dc0788a33002e0c6401a8a5300ba005c43e8c770f1628e4008831080bb0c6401a887d0a7e08ba02cc19d1c6a002c0f3803913da0cac4db80f114a6199418c8059147a2aa44be8b5f00ba0c42037ca3d0d26199474f815080bb002c1d191a90772085452140599c6a002c0ce81e313da0cac4db80f114a628dc18c806f148201644bf80011302073202ccc770f1628e402e8058839b290405d8b91122a000450d8aed146a291c0e6422f946225fc4be8b6b180a145c205845307d61404041822595da28d20cec9ed065626dc18c800b1c6a0c4c0ce93c5002e08c40788089014a00e426e82231222261c231801703623b2420b86028447294c28c8a32833b005c133823301e2294c5198a3d24aa40ac554861b12fa022441841698d66088490b8df282a32174664406f9c6a002c03780ada1da28ea037c0ad0cca002c19589b7014a28dc0198e350632290c08f853f146201bc51c862f18ee424c4bf8a35196e088c50d406f8d723e9c20186b91e3e06c47d380a5033a05a41fd806f1b2d047e36293c5002e089451b80f100b228cc0a88a53147231dc4be8987180a24cc08f84cd09ba184401c8161014a4df41fc815e823f005c362811f08ae00d42058cdd10f9089636293c5002e011c2728de1100e00e4263905e84471bd49d3803907720c42110c1eb121e099c8158d6e810f1b149e28801010d087e3498672842b4dc496f87e084271ec43ef400b80164b02106c00b086d081600593a4830f002c0c3404980160122101c00b1ed507f6005834683f7002c76e41ed80160d220ecc00b06950716005880a832f002c4f14185801620420c0c00b101905d60058a9882d7002c409415d801629420aac00b13f9050e00586c8824b002c54f40e38aa615640a19196816b388c3f48d9a80ef002c0568077147d02b637a8c7f0ff22ffc05681fd0e5a04c49a08398815b1bd43fc872d0fa2422c2118bc680ef038c0188a35017604940aa8a391482291c0b582c700ee28ec317868f015a02d4519827518ee2e54167815d27a902d639692410786388c1bb80b51c6a2e5a056c00b0d1e18bc50292c9056a2ae203bc00b02d601dc092872d015a16ec52992411b12281496483a3251a0ad421240ad8e5a04940ba803102aa291c52080bb146a02b47d6417582d600c40aa8a4700ee29040718a39017628d4518818114763cbc5298174830318bc3478275172a0b446e241759e5e0554518803102d6291c52080e3147202ec3968a3502ea1b7437580f308b6154c48c8d23112e3aa20b5c03102aa291c03b8a4101c6) (q (ReplayFast.packedGroup 6 0x18a42f685ef23524594997408b877a17241c780eb07aa06442748f851472290c4db8a37143641845198a530f1e474c1d683ab12fe25f428e8baf122a301455f904b206e022c0478f2b07ae2204049c3570125064621083bd178e16ac27484010a6e3eb428884ed25061c04172823103e2064412d443d952e40ec52f442181d60f542109039087a13a410cca05146e1e3c64e8218887b30fc210c3bd178e0e3c07583d517ba10f40c284e90e160b3c4d684210f1d10f61de838f135a172407583d51db23e147368a432076269c51c8829155a28f21dec749077a01f417881950936172429f80eb07aa1f5428886dd0dea0fac21e43bd8e920ef2204c01315be3ae21f2c68f14750ef607587d51eee3e2436e870100fe0ef41f282f105da13b40ca8331258644742048a3b04f628e2204d0390e7a10221f3c3490db50f967bb807f07cd0ef67bb807f0faa1bd436e8f8917ba03ac1ea81850a6e14447d683bd07ca0fac6168195087b387421cca39086f2d64328443195c22f6a1f3c3e71f5910be83a87db0b822962212c68f15110f967d683e52415108e3d784170ba23fa2210c97d16be290c20bcb83207629621fbc07d07ed1046293800888131b6c570834880132d2c00443e785e20f9617681af03d90f5618c83d501d60f941f343f994a628e45198a3b1dea14621f2c3d506320f8c1f243f788022caa1f2c3d507ca172418c935f004e440496180251f0a39b4189830f01120e8c5a08a4323522b1c7ff43e787c623021f2c0eb07aa0c645e3906b05da0bac03f8029037223021f1c4e91f5a05f41efc1e313b50f5607c817d079f4e3407543c583e2276a1e1c7af0b82343a1e0c00d1c162c7c0128348874f1ae44d1439b859e1b621a3c0f705b6382c1a342db85b61b4a1ccc001233d0e468b38ca2870716142c088c6848f091c3a286d486f72e6c98441b1836207960f291fc86e30b7c1b5d0ad04490d8e01785dc86c31c7c68b4351973636d43ed871d19c9074639f81d086470c8c369432b8da62a4c191c2cf00510c7e38f82a485fb1e2c2b78c5a844f25f45af85c10ae6089a170c69304e9074616f86d28197145c28c8ae910960c7c04b885b11ce074406542d58f5e41d47f09011214212cc59e42cda6ee097441f41658b7a0592020c6bf00f6005c02042cb8d7e352c93142b18bd614843124299866625b214bc2e1060200a212bc2ef17d909162018bc6843b0bb417881bd03d907de1998f8f04bd05de90287d106422b92077c6a524c6249c20f8894809b0e3c8598bab009a0bb417883312585033e25a9142815f0ccc4bf897d16d63014281851900ae022497b8313019e08746e9400989d232f469d9039048a1d0c56f87e7208a185405783110662374c0fb82fd001a064436c8349004a05dc00480ee848b388c3fa924123523ffc93186d320d208fc232802926062342118c9db00a60c4a0e5c6dd13da1cf436a81cb23220f047c082450561072e36e873d00ee08c40118cd9077603345d5816a80471cf436a80f300ee40e4725816b0a4e0fa401191a903960d242c7932e80471cf436a80f30982494c2328ae1238623447d68023244508c636e873d0daa03cc03b812b24ea484405f8039248212fc57091c320d21a24131830905d508ae84480be82571cf43fd926d0256327a0fac1a303ea1b5436d800d0e0213041a4409b8946104c47288e911da219c04d8f571d0e15520eac41111ca23a440c81d5104904f609e82370e1233d210fd26307924a346c241e78af243ca0a8c1510f1506b632d86610d7e24e20a8c5791579047e0e4821e815b3dbc30f408781320c8a039c6ab1fe901660f88ff480931d6c240875e808f450c14b9078800f27b40058e35065626dc0568011001638d40a88a3b13da0cac4db8007008e0c6428986c5002e3bfc2a284e508b242e426384171c02047c99f83eb010e290c0248059035a01cc2d08b7c835b28c468f8b4c80b3151400b845901aa00a428b840300b101264db8eff097e131c2728545002e1b1422c85d101aa00a40248403276d03560b783010c4901264db8545008e1e2c4be8c050a360224296816f1c11011e2058efe800f27b419589b71c6a002c0a880110632001c0248047015b03c451940478a8a005c0238039147628f434981ad07d602b42028a311fda1f0482d40ad81aa02b452140d5a4221d0c06a41ad8a26136c2288459098e105c70086bf01ab28ec51c862f147a02b45219241045e286c52081690dbe264c89940ad947628e451e869316b624a2003c00b002227b419589b70a8a0c6471a8017008e054451d8a3d0d26102c003823101aa11441a884db0072079c056822b14864cd42d18fad0a2206b491840d5800e101451c83eb13da0cac4db8e35002e0044205823101aa28f20b4d061278503560a88a3b0c5e1a4c00889ed1622435436e86df0596290413a85a320c21f545728a1a800f054451d800b1c6a00444f6832b136e102c0788a33081a151400b8a3d0d2628c43c5897f130a2dac4b480070c5e19ac31b8a390d7e0d4422b83eb099a140482d875904ae121c46d4007947a002c00889ed065626dc2a283191c6a005c003815114761a4c205878b130a25444bf8941146205a413a80bb20c2286c65e8a431d3e19cc0e4829907d6416c02b82d501aa193c7648a39036237c214cc545002e) (ReplayFast.packedGroup 6 0x2a418584cb049e0e741024093883e3214931408f8d16049441c8e1c802b0054521405f8372357201ac38f06da4d6a00ac01501d500ae359802a802b017c9e08093147a28e45198a1b0d321e2c4c2897d12a22d7c6028baf0a3a41d43ed87dd25f23c9480885bb0746211c00a8a3b0c5e2f6460182c504e9005641982ef008a28c451e86990f16261c434808f006a001c00a9368806b1d0439f80390c2a08946b4904f006a1b2c1a3401583fe01bc92e8db1002a26dc1ef89ec812728e438a805f278228f45198a1b1d3e1c5c38e871f0d321e2c4be8b5f180a14748088361108e2094474809305de023c5028339000e4e3407c8ddb0519023e51e86990f1625fc4a08a331f3e023c9b440938f1625f46028b5f12fe245451985d1207636b448e841304ea0f5c049408f8d32011451882ef051a04241cb82250dc248f464289b708163fb415f808e86731e2c4be8acd14660af475180ff81fe09d2146cac7046e009c468405f80be03aa024c049067107d655f884715b21b841f88d2a80bf0d3430380450f6e28c451e8a3914661a643c5897f130a25f44a08b6b114a25445af8c0507ba41d414681f51476001c4f6862f174e2d3c43183ff1f22017c6fa819f0b223aa21ffc7dd20221d4c1ed43dd947a1a643c5897d180a2d7c1a68e9f0e3a1c7c14687af0ba240ec80882fb18010b4e5b58941122e054c1f783dd0c9e153c1694257859e12720fac38f05de095c0fa8f770d9a03dc1b941f584ae1c0c0fa43df80ce21521eaca330a1e28ea1d5c38f17da3b842614375a4c61f546ae85a903663252191c38f06ea09c493182491a410a361778323051a0c7418d8eb9046e00e41c980f723b10d1e16788d0851b1d0439f828d063a00e219cce410ebd0c8e177828d1d7207d2146c7410e7e00e407e8035059e1b2c90342678132287c84187b11fe502662ed8099023908de563832283eb07d41678ae50052089407b917883eb2c7c11241798df6037c1b582cf15c904ee09d8db70e49037e17787d481b7175474d808b8af6349a040d0790099011607580db0102022c0088045207227b451b840500f607d451d8a3d15621a4c4bf8985114a24544a886fb07fe2cbc7188fdd035a116c4e986d50e2a2b7c3a287e71f82374c11b8a0509d205e45198a531436232c83080de846f01ec51d8e5f1cd907d663e8ce90e0a357c1368b36832312fc93e4179a50e0c5a0a0ccf1227d0116045808114860504022416596ee10ba0a9c2b90875036e0758a3902a6022c06d89ed143628ec83082b71f69054e51c81650e7a022c040801101b627b481c815309d21e3c4bf897d114a24546028a1b146628dc5299061056e412c3ae8917081618c460b92eb08b6274c06fc55b0aa63a4c2b880de82a7022c06d8165010200443c7897d180a28dc276873d20723eb4736904b0816305c8b18c651c1a068c0fa91cb1b1200941d2834881b703ac7d684e902ca022c04080111cda1e3c4bf897d128224545668c0501b6054c0bc8a3882a7092400691ff01160eec6d788ab19c22b7c3a18ae515ce054c2138401215a0c5c18884b703c607640a18e9682f305940408e6d011600443c7897d180a40e40bc904b146d05e60458fad0102059473684e900221e3c4bf8941122a25f45668c0501b647fc4c2895102f228f451d83f90322281206dc08b0022092481c84fd0cca1cf48e58daf1c36449c58f839307464a3436e845b097e45e424f83a10d12036c34581c9146e16f482585550ab615c43c0878304ce0bfc9694191820a0a320b2ca430282022c04080eb008b3e143d78f2d1f5a004473680450f1e3ec44be8b5f180a1f7c6fe85190746078c824414194860204796834d011603ac022cf850f5e3eb40bc80111cda1e3c4bf897d122a2d7c6028baf1fc21f7c3ed90111b5a146455f884b000620644738045082619ac48b400380060f5c71d40c7868e03f48fa408182ca32f476c84e902ca168c04585371f5a0644202851115ae020411b81410eda00a428584e1031a4dcc9b380c72639020629b85a3032210142888fad011645cc040419181d6022c7d68f8502ca168c73681910672290c29b93c10ba20eac09288a9134e20a422243ab8ba207c4210806f1c6a1e4c687897d0e2a2d7c3448681207610b41ea4339832239b40458fad1f0a05941ef878f12fa2d7c60283aa832306445218e6d01163eb47c281650b461ebc2e88e67134e20a419c8125088b001c3c64339811607c419c806f866e01ba210c68b1c3a0cdc02c41919cda3eb47c281650116290c0c883df86320f7c71a43d5874631321dec5d10f5e03ea1d5ca4327820d5c6d685d10e2a102c64288a886af41d451942e58772057a12dc43d20761ebc5b18a5c82cb3b6407585a302ca3b1c04590d92072002c09586fb15ce08f609291870f1a25fc51d8a390c5e245c118c7b3143505960758a430116002c11889ad02c908c6045800b1f0a3eb473681918f5e17445bb8e6682cb3e148e98e6c812b1ebc7368fad0ba2399a045c3bd178e16ac1fb84e9077a1084045819118ae40e45e385c908e60e3c07583d509fa28e44db8a37143641845198a53147a1e3c34c898512fa261c28e8951180a24cc82590370ba61c040118a3b0c5e2cec20681650dc60252117ce1d047a04920c8cbc70b560e5c3fd8f21045e125427488bd0c2e))) (q (ReplayFast.packedGroup 6 0x25f46028b5f12fe22944a08a5314661f6c3f08f270f623e441d18089034a36c44e940cb812e0bd40608015008a28c451e8a390d321e2c4be8b5f030a290c38a871d0e3e032c0aa801102e6286c0a987af0ade08d45c1417393da28c43c5897d16be25fc45287b11b66083c15b8ef10eba03c478081a711e905560658a3d002a290c38e80c1008a28c451c86990f1625f45af897f122a06148458173064604ec2b68a1b0b822e0c2ab855319f23d4428e80e507a62062065ca3d002a290c38f871d0e2a025c17a80c1008a28c451c86990f16261c499897d180a2d7c4c2882b12fe22945b589410cca06143db8a531466145c842840b0d1207240f589d3019600449b489ed1f2a06947c8821120220a8c56d40cb8f16261c499897d180a2d7c8458173027615b480882fd0ffe2ba204bc0c1002a01145188a3d14721a643c5897d16be061452187b7140a025c6638d6b027600444f68b670d321e2c4c289691dbe261c499897d16be25fc4528b6b1282294c51987db218a3c146ee8f951f22069c2154097940a030400a8a3d14721a643c58987126625f45af897f16d606145218715012e032c4f68c6d008a28c46fd8a1b02a61ebc2b780a31d4e0d4430641539d7208dc19d829e819700540c28a4302e609c409d85c11bf9025e51e801514861c7c38e80c1008a28c451c86990f16261c499897d180a2d7c4bf8915114a2dac4a08665030a1edc5298a331bf6377464d8f27210a286c17d8847012e054c06589ed1f2a3e44448900682a7422c09d838f0ada108a09dd08b06760c848df40c1802a28da012d20502ee0cec16b401581d6290c00a8025250603048488a391476286c4f680070c5e4fa465b897e804b1bd4403802505de1f3a080c153107d037e52d868f14b9028e2bd8f46804b4a0c37a880721222d1c3e780a31aae00946ae40c1802a1bd439586d50147201c5ff80c11f6500d68d589f6804b09b47ff86d912b20d2200ed187001625f45af8acd25f22ed4519813b1409006e18c800b23ae0f3a00ac0eb003a00543db801b004a00d4224936d00be028c9318375048a43f2051c4c904be1c3c20190fc806b007400a86fb0595009600d801d002a26b401a80df230e00949b280a314322a4498689e68147002c9e089ed16c64ada012c0df0016006c8c38015003a00d437d852b008a1afc6a580251e3e2e7432d83771aae1f2c96a819507f64d2c09480a304060404502815515621a4c4be8d6116be3b5c5004155949a27e410389c28203293c4fd82071389028e00b80a281bf005400e801b006a26b407486bf079e290c51e93c116c628ea01ac6fb124e1a94343873f1e3e13cc5b384030692240200dc01d002a1bec00d83ab006a4d1c06f91b107921d2a06fc10102f2037c6c2926281bf2b941c984030fa60d3c670405f8d4a4bfa012c7d50376197200ec0eb002a00740aa805f000e037c37d8319031e230426480250b4e138420190fd093a403c2338ec9062a05d4495418f8d7e1bc40de91a1025a373c16b866282ab017c00a86fb02020eac0cb8e3503f6055202fc0eb00be290a06fc0df031d040637d86bf1aee040206dcf7d1c81017e00a80db2782017c06f878f12fa2d7c58c88a881bf1bec35289231e3e100c1fd890107420d2202fc0db002a1bec17780df00be0ddc5e3878f12fe22944f68a1b26d234dc35f8f32831f0bbc37d805f01be1a944918f1f269624040948225065e4b646414143808a28c206dc0150df605e41d580350e2a1e3c4be8b5f06ad02063ba8a5e803b005400e800b01f240241e7401d803a03aa02fc4e10806095a00eca4316ee00749e083c7135a005437d92f91bfa1c542dd86d30daa017c12d86a51e3e37341f09069006e0d2202fc6fb0daa1b4c06f82cf05be098c5e38029044a06b409481232672063c0af8f1f15ee10fc22180d4803b007452140358df63ae436a8d5d035a0da47c4401d803600540bc87af07aa28f200dc0150df60eac35289231e3e100c57281011272130a00ac0eb002a023c2898045147a006c18c8a31148628e4003801d02862d9c51d8e9f0c5e00d450d862f0f5e1e2c6648b5d04ea25fc4c284af0bae0b1454e895107de075200ec0070632281407c938d1bb621c45638a3b1d3e2d9c00e862f0f5e286c74592f8806b050c5b387af0a5602040dc83a31ac60edc3ee85e7134e14a44a1830d006900761c78bed00be0baa00dca3d002a023c29585130c0e01143c6897f130a25f44a0896912a22d7c5188a431472093c17a814314763a7c317892917aa006c205828d14364f0479293710fba1c842dd83ad0a5221440fa80a9003a036c4db428d8f1a25f45af834d16ce1ebc42787dd0fb605241ed424f9472290c00a808f0f1a25f45af898512a225fc51e8a05051a2b1450d8b670f5e213c5cd87dd0fb6052455f884b049e28ec317902117a9093e4738a4316ce1ebc0228a31114a144c3328871064610544e989ed034a093c169428d940a28e4521804514620054047878d12fa2b345af897f114a28f438a8e9f10e2107c10289d31856068c50d86d516ce0c8c36e87af13da3f0c0d28f3b06c2093e6718f2a8287024c0a187410bcd081620f86888287024c9348e84806b14ac04080350372450c1db814300321d2c26d8456837302040dc83b70bcd06e604083b9076e00e461784db0836) (q (ReplayFast.packedGroup 6 0x140428185bd209640dc8c287ff20f6026a01dc3310d4d004e00a800920721bec0a18013015a03a4345803b0ade0bf467c805707d60134931403b802a00241ca8a368027005481c814300121bec1ca863b002603a4345878b12fe25f44c38915180a24cc51b856f05fa33e41f58e2708b628cc8259037230a16f461483d1027200f423e85530aaa044c1fa87b301ce21d44704013802a40e40a180090df601841ca82c7069a0e3c5f682470812004c552828b0ada2b7c01c878f036e06f447f86d3019a11ac232897f12fa261c01d805708b62eac0148915159a24cc10e83a3021202dc035885710da038c51b80af0c1a3fec2aa40af8b7a2b4c52e8aff13ad02b61c7821e80c31cf433686d5034644aa026d0e724c243f2004c0ad009a018400a8077207202e40a1802512fe2dac2818057015e34ec29380090f921f1c3818ac705da0bc491e833122024474822810704c902be0658143002a40e405c8077015a0184012897f16d6140c4c3893312fa301448a804d05ea17c405a80af0f66294c51983f90c1a155c3ff885e815f25fc5b58503130e24cc4be8c05143e16f461487ff02c202bc4da40cb80c228da05ac04d002a392c00a85f1009a40e4022873d00460d2c3e48703158e092c36d83e900a6486c91a8c36815b28e405a8061002a01dc81c8045017228c451b8a3d140a286c34c87b3057a1e2c67c82fd04ea25fc4c2897d07e218bc32289151056301451d873d015a49ec20f82050d66305c0e483cf13a6116c10882a302ad02b652980ad146502d651c8015071e018403b9039028628dc51e869905fa015c80f8195019602d451d827b0dba087a065c38f0286018451b801500ee40e451e869905fa015c176831901721e2c4c38933099e407c4be8c05130a2544502821914a628cc06580b70c1a066c51d8113020a3392065c38f002a004c81c8045137a10241a581c2817300540309039008a020a05ac38f00262b7c38d80b5238a00e405c8ac7043d02e61c78de724c606340909178809b0054022838f077600c40264061802a1fec1834025845e1e2a00ac0eb002a290a00ec56f017100560228015004a007403080110f1e1d3451b8a31010602e2030c0eb1486018400e80250dea1d3400a8045146228dc04180b90f161e3c34580cb147203a432d81f917da125c14c40cba12640cc51d90ed13a502e62e087af12fe25f44c380ed16d624545af918b126604ec28085531fc2082c1e98b7080c303ac52180b900160074012874d002a01143d78a31146e020c50289ed0b823bec3c782b5211a25fc4be80ed122e01848c586370c6a39fa05cc0eb148602e400e8015008a04bc51b80831436032c1c7897f1fae25f2097c01d0f5e02e400a834d274203a434591c1186902e600e8025002a011409780b901d64e8452187b3146228dc51c8a050b8204c461a863d11b104be0758a4300161d348e080c18f5e1e3c4be8a31147228dc849856f01da462a05cc0eb1436290c01286f517da007400a804501720c640978353091a2e3c06040b9804a1bd45f6856d071e007400a804501720c8c060ca31147228dc8498a3a81731e3c5bb897f14662454211401d804a007405c80c10dea005450d8fb10d72352c11240c18d6e03a200ec01d01d502e601286f5024e009437a80c70181007600e8a39004a054c50d8a43002a28dc0228155147631dc4be8b5f0c5e26144a8868f0f621c844c3893312fe28c417a874d02e6057c05c8e3c82e7005401281531436055451d868f14861ec461a815f96ce294a0aac6f50e5643b43698fb1059e0c9c46841538dea031c0608127859e0daa060cae522f2089200eca43002a049c008878f12fa00740608a3913da286c51d862f02d1030600e8045002a049c008878f12fe22945b58941004a1d343db834d146228dc51c8a0513da28ec34782b523d23ed47c88df51f2a067c76685f523c60e0c22e401d802a049c008878f12fa30145668b5f004a1d343328153135a03045b3801c81831d3451b87b1140603047978a1e82a7009437a872b224e0892093c025024e054c51c8a05143628ec347862f057a1ec413a41538dea031c1c78bed06e60cec1909362824f009437a80150e56074475b82db0daa0b3c5e388d106760d0419a8237065608fc130823b078e0bc401c8c632676049c0af413b8b023da2030cb6b00c104c65c1856f1949032e0128705002a1e3c982831900220f3c91b896d092e0e9a060c5c7179e02643f08aef0f0612cc6db835f0e49018648a850300c2155a05ccb5f1fc230145b590111e4e145c48b8e51157e300416282c310ca40b46c380b90c21025e02c8224804b03ac00a81851486025c0c58b9d00221a2c0608715146e27b41e18025143613fc10740c18df61f3c5a381310daa1b4c1318d66812f025c00a8185148601143db8125146228dc51e8a391d3e28ec3c5909312fe26144be813b12822dac452896912a22d7c00889ed17aa2e9c0608d0f26e21f847c882831f2a31740cf81a5110e227c15281db0ebe0ec470c40c18f1625fc4a08ba7130a25445ea897d16be25a44528b6b0c5e172c2e680c10f623e447ca819f03ea17d413c9358818317342e587dd05c20be414182b71801025e00a8185012e1a945ce4097802a290c0608a3d14721a640658cc70f6e025c0c2813b002227b45b386990f16) (ReplayFast.packedGroup 6 0x1d414d86df155a25fc5c887bd02361a64427857d01a201d414d857d155a25f45af8f43159a26144b4897f122a1b7c34c825904aa321c3ad87850c623fcc063884b11da3cac44484610f8a0bfc18187d91cb5034603a878d12fa2b345af897f12822b647ea8887057a0ea48ab8f4f02f60772066c07505361b7c556897f17221ef408d8699109e3ca47d1857d1faa2ab44c2896912fe250434c82a312ca1d82065c4e50d56206a01ac03501d5031e03a8abf06c22eec676404986ee012205ec075019502d6141840e810b02144bf4035946200d451c40678012248201ac03513da020403386991479019e0038066809308946c2824908624c72017c075005e427402440a380ea09ba04cc0750f1e26144b4897f16d625f45d780db1cb202b2036c0750f1a25f45af8f4312fe2e446d1898512d202645d780ad108e095447b8fa0806b00d407540678f1e25fc5b588a517224144051878500d900d60338011146228e403a80670f1e25fc4528b9116d600d40409051016a01b48f540b580ea00243c7897f16d62e4487b905105720aec74a92c6814701d4051878e80db18cc318837d016900d6004807713fe27d4500913d0f1e01d400489ff0b0601dc5008987126625f45af8f0712fe2e443df898512a227dc37580ed0e9a0d644f88f2f006a27e405d8cf3108e3f4c036406780ce03aa034c075070a16340348d5a817701d4391925e80cf019c51840b980ea0e145cb81190311018e03a868f0f1626144a8897d16be444c390897f172221dc60288a504ea1d7480882b50576300c679851b043621940d2832900c502be07b8dc7018d019e51c89ed000e019c04083e5015d028e4bf875d014502be03a878d12fe1d7451d862f014701d43c5897f172221dc7f5827505763a549df90d4812302443c5406781d601dc51880670106028a056c0750f1e25f46028b5f2022030a051c08113da019c0518a3900ea001c3c7897f12fa2e4443b90f7148628cc055c075180a2b345af8cfd175e404456c8abf05262812051c0b70e9a43b404e80911d8502763558b5303e2089204dc78f0123421c4bf40839b2a1aac9338af080cf01dc79780eb146200244f680830016019c54380911511019e111807513da020c00580810f1e25fc4be8b91114a2b3460290f710ee026c0338a05056a46cc05791ea813701d44dd89b319fa02640a587528123270452d8a0f012202f2041c0eb13da001c3c7897f21da020400081d90e561aac7028b53232210640f884790156260418840818012290203ac0090175012e3d7842e808b011c6e991428087174c600403d941a01d44df402394be174404091d315de047414384b1028a1c9200fc78f12fa2d7c7928699159a3fcc1d48ac51d46400407f8360802b122c1a4400981d6005403b8023001200544f68007007a40e4022804b0c0e1e3c4bf898512fa2dac452891512d225445188083147628f445d8efb0a021a4c1f5801f140a1bec718865b032a010c16c83770146286c71387b302d20de422d91670c6e236c63988191f72170c0504043807a1bec00a800913da40e40228785056e286c1dd824701b2026c1a58cc2803f0114004801513da001c02586070f1e25fc5b590391462020c28083eb130e24cc51e84cf1df63a9c0118a3b12fa301456688a5007a18ec15a86fb1c62065416c8043015a286c3d9816922ce007c31b8819013902b63c7897f20720d341bb8b6b130e24cc4be8c05159a26144a8863b015a087c51940ad856a1a4c825801f23d6103467783b501a1028e1dd80d92295012e0118009002a27b4003803d207201145188a37147628f43fd8c1d0e221a4c1188a1b06ee1e4415b897f122e2dac452804b11e1026e93183c91b5e00e438a811f2089012e0ca86fb1c623b1c1f5804a8047011400a90390012001c011878f12fe2dac0a180830135010e2e180430c1902764308abf013a056a04dc50107d600f400480150df61cf40a08e30812717e40b88528807b03ac004809b002200544f69039008a1edc01e878f12fe25f44a08b6b114a050c0518a37010628e451d8e5115e61404049862f0d1e477c44883ef147a05a43f581011f2d024e03b8014807b050c0228015015a002404d866505ea004481c878f12fe25f44c38b6b122a3014499873d146e020c0498a531466183401e9036815b002404d8015008a1edc03b801113da40e405680b91471032e8b3902f122d02e63c7897f16d628c40518125114a25f47358a370106281451d88bb0a020ad431791df0c1205a47cb40ad802201dc3c7897f114a2dac4a089ed207228c405180ad0f6628dc2b78efb0a0228e451e88910d323e42056c0110f1e25fc5b580a3130a20ac0568a370106281451c8a3d1d4e22ec77d8501056a39ac3ae869907de073c46d881510e2095410b89d2815b1e3c4c3893312fa30144bf891516d602b451b808314a628cc0b18552816b236c16e80af8c7e12b2056c78f12fe32c448b409b81d6005465e802300120054003903900ee3c3c11e402382560052009c3a524f200341a4400981d6005481c804500120e5400986fb031610441a585f100460134807809b01d202b432b8403178e0a2a056ce27261e0fa412580530daa1f9c18b409b871e00c460a404d8de206f406e804e8047104439e802301e649041c784c11b9217f201ec1390ade)))) (q (q (ReplayFast.packedGroup 6 0x97e0b281ad032e2b6212dc149119a24941b183b284af1a4c38b8143030a175c127c02f076508b64bd8ab113bd084e34987171e8608b20ebc5db075a084a0d5c843107e22140d58989103902360eb88cf0606023405042458f1e25f45af898512d21a4c38b8143016a09f41d7822c847b086c81b8e7d185102d63c7897d16be05d44c2895112d21a4c38b81b904fa375c2e68ad91802239405a423b86ba00a2118c5791df602f2116cad9107a08c43af401d803a03aa031c063070215fc159401d800e00720f1c1e3045904f65c88fd31b66028a00ec0770039042e2b98a48813702dc3a6809a81cf0ee482c408596f60aa200ec0eb01ce007411d89ed010204f43a680851461026e04d8a3081cf03ac085801d01ce08ec11286f3036203420f4c1e92379042e08580ea83433384112410b948627b451d801d047609145b3823d01021bcc1b88a31015e1adc085878f049e1e3c12b897f1722065c4be8a3313a6281405586970341095e6c78039063a05b405282e482171adc379837102161e3c127c97f16d626dc4838c6882171394085424581d6039e3c789ed01ce020211ec01d027a08ea0e1c3591465055e39580da810b15e43c7808511fd03b62b98987126625f45af85c10282070c07681570e4900760758a43146e08f451880810f1e0d64519874d003a2d9a11fc97f17220a546c6423d9d8a08ee00280ea84731b7496b42378bae084a03ad16f0e364a340b881a6803f01d400f423580ea0e42118c07506f508ae03a8b9a844f01d417d421f80ea089a10dc07517ed086603a8db883cf01d40f3415180ea054210bc07504e9031603a8c348013002406240bf801202fa038c00900e103b603a80ec842b01d45d6421180124a22107c0751509083603a8b0a840700246d041fb80ea332a0fac0751e2d077e03a895483bb01d47a741db80ea3f0a0ecc0752021075600491d083a301d45ca41cf80ea2eba0e6c0092669072603a9166838f01d47ad41c580ea2e5a0e1c0751fc106ee0048d1e837301d466441ad80ea177a0aec00902b9069e004820c834b00243b9419f8012205a0cdc0752731065e03a90f6831f00247b8418b80124ed20c4c0090b71061603a8d0e8303002463d417b80124a8a0bcc07523f505de03a8ff082eb01d47b6417380ea34320b5c075213905a603a8ff282cb01d47e7416380ea2ae20b0c0752085057e03a899482b701d45da415780ea3c1a0aac0751101054e03a8916829701d46b24147801231420a2c0751775050e03a8b62828301d43ed413b8012071209cc0750aa504c603a8558825f00240c0412b801205aa090c0091529047e0048a8e823b00241cf411980121c4a089c0750f75041e03a87bc806b00244f24005947200144f68a3b0d1e00d40408107147900d603b8034820f01d43c6897f0dbe3eaa07fc0750dd61ef412c864c81bb01d4347878d12fa2d7c4c2895112fe018c1c0862080c701d45c891ad0d1e18bc390932319e63a6c8234035948602044f68005006a28ec2748a330c5e018a021c0432075001651c8075000a27b481c803501fe1a64556897f1722020436f829b020a00047e78fa31b721ef42b68377146e20ec556897d159a26144b4897f114a250434c87d70cca286c274810713a6044c06e8a04822707ac8a383371829042600486b3137a0efc1154107834a3cec76d87851e720fac589898900ae3efc4db40ff800a03ee03b8a3c800b001452140dd856a037466d875a81bb210c4af8db7107a129c394400581ba01d40028665006a03fc07d810714ea13a452d81650e3e1c743c78b7712fe25f47948915180a000a083c0f5053503ee00480ff000a1d3401a8a87042a29f455683c3109e25fc4be87150e3e24545af8c0501f600243328f9f1b3e285c5318c23000503ee004807514fa17043a680fb25b5000e03a8b830b82000c825410580ea1b942be8cca81ff181c00289ed006a13f40408a390d3203fa080c5d1193503fe03a878d12fe2e447e78db9130a25a44a0884f0dbe0a6c2be884315b220fc45088f911be134c6b88ced0ec2069418f40e983a24af2002c00501b9039e4bf8001143503767c2803481b71b540a3877705120ab206cc6dd01a31cac065c0cb0da900160028223152d00163c7800512fa21c4332803f807e28ca028ca5f007f01d46028b5f0ba241d45d790111fc21c92001c00305a9001651c8a4313da00d4068805101b2199427e89d300ea332c2bf878d12fe25042be8b9110ee20fc46f88431142222c41d8ad912fa2b345af89851056245445281a51e76001477e8f391f862fc455f803f0baa0f646874051801203444f68a95039a279499080510f1a10dc3c286330c6225fc5898915123e039c00481cd0f1a25f45af897f117e279406e80da81cf01d4004848308ee154c2e88f2f14c5037600481cd0f1a261441589e5006a09341bc912d038e28b40e491fd1f59036e03a8117108620ec44d88c9102a0e2401f878906ca1f74140823881a327b401a84fd0102034406cc69d13a5034633280750dd61ba43c6897f172236e441f88df10862284445897d159a2d7c4c2882b1282274c002829300ea1bac3c6897f172236e43748843114220fc46f888b15b225f45668b5f130a20ac4a081a5000a35847e187b9157e17548c54005834a3bf4153821103be001431983f2818f) (q (ReplayFast.packedGroup 6 0x20b20c2c001005a40e405384050f1e25fc5c88d8d0dba2d12053c169005a40e40928d0301e9024e04081690256065c0c2802d207206d451d8ab512fe25f44c38b91122a301449986ef0dba28dc51e857316aa1a4c08280931466294c10d823f059a3d5c8184093800214cc4108adf24c6029c0db90fd012610b432e41b58002101403e853f0a223eb45a2909521cd06960488a4e832f06140b4802d20724f244bf8b9101eb03d40cd4191889a29e20c2c00102d200b481c817d201205de09281758f1a05ae4bf8b911a2a066a0b4c0770059058e1fe800082872fe400040f3a5020002038c1bb03f500b60408a43005a01c40798a2715163ca43c740f3805a01c450d8a3d1e522ac2016ca43005a28ea072cc2f178900b6000874d00e200b431d8bfd01e6286c4e981bb0d2e07140fd878d06fe0e044bf897d10522fd45af81ef041607d45dc80e506aa02f442540719486058c0a189ad00e1050e51d8163005a2d9c7c281650f1a25fc4be8b9116be28c40a18a1a82cb000434586970d262d444f04143815628f45198143035a3f4410a8e9a82c700b40a4c0010d6e1bcc0a0c65d036e089209ecbfd0001036e35b80da81e73b1401640dd8002101c37e8b448193267c4f040b99e52284a05ac717049d00b60408a43147228ec016862f0d1e1e344bf898512fa25045c8895116be03fc05a8a1b1466075c05180ab146102d650d80dd1f0902ae2c683810551023652c8263149101a615e8162805f0ea415e8b5f159a37ec0ee815b005d0106002901d2692406a017c16910a100b60408a39148628ec50d80dd16cd00763758a1b027a28da008c4251521002e000804526bd001e51d8a391436290c51b868f18ee25fc4c2897d172225445af91ad02790016163800181d627b40408007000a002c00e8a3d00021a7c4e9807b146200b45028011036a1e3c50d81410212290a008c02d003a00440038005001628f403d8a3100d240e45218b6714661e3c4bf897d17220594055402d800e0014005801d147a000403d8a310d3e274c0088655155e094c037840b146626dc7f7820701124de46b18db08003007451e800b000e00143c6897f1722000450d802f005a281402081bb03b6044c52186dd01e6091c39e80bf224e0644946402d8022001c00e80b9147a1e344bf8b9102ca00bc51881ad104621cc01088f30002286c48a8b6b008206ec80e811306ee1b740468a330a0633dc0168176811b002c29384c30492498a020c007003a1e344bf800114362e4451e802f1462097c0b2897d180a2d7c4c28969002202e4005903914862d9c51981d9015a0d840b58d990eb60e8c36e80e901fa0682017c007000a01ec0054011803a28f40058007000a0adc15a8a1b140a004434f89d30caa07ac55782531ac60c5c20580c91465004615a8a05056e286c15d82b9003a28f4003878d12fe2dac5c8891502ca004451881ad032e20fc411881d10e600bc0dd901d01c60b441e98506805f0074003878d12fe2e4415b8a1b056a28140088a31032e28f40b2825f12fa30145af898512d240e45218b671466473c0ec80ad06c200ba008c78d12fa2d7c00280b51f0a0254521400b81d60524005801113da40e400e8081147628f4502869315620ad4082897f01722e440b2883f008208c4518404189d200444f68081003a28f40a4800b14762ac44bf8b9102ca25f4566898512a222943498a05056a02e481c81c9020a001431d8a33010e274c0468041136d0526075801113da001c0029039003a020451d8a3d0d262ac4082897f172200040b28219143620fc05a8a310376407441682d1046102d61dd903909da3eb46d78d8519c21d0c0d28123069208ea008c0eb1486052400580110c0e00744f68081016a08dc51d8a051d3e28c40ba8ab1056a397c67e8069038d05d6005801d1476281474f8a310d260e6413081848293290c040800713da08dc0a48ab11475052611b80b5002228ec17a860702861a4c4bf8b9102ca25f45af898512d20004518819704be06aa05ac08113da007405a8209000e00443038a3b147a05247c240b5800e13bc002401181d628dc521801113da020405a81ff04fe08dc1228a3a816b00745218011016a27b451e822d12fe25f45c88b5f02ca062c51b82c90b9a05d47a18a04848b1e3c4bf8b9102ca0b2412240b5810227b4008878f12fa2d7c17a8a4304fe09bc6cc8a3700221e3c4bf8b91059208dc0b280b5147509be00e8e9e846f007451e41278dfa049a0fac3ad046d00b60fa84610b9e00b2132ca5f138a0404509426383be02b20edc2b50f1a02e44bf897d17222d7c56681650456076c0a9414192fe25f45c88b5f159a097c8d7822b03b61d3c55f85d5028109863c6884f12fe25f45c88b5f159a097c11581db157d096e6ca8f99124d074e6c681130af229220bac175157e161c56c4153909e041456d408783a625fc4be8e5f02a62b3438c80870605095e2e881b8849f1b9c3ad8255020d084e0f3897e82932ac44bf8b9104321a4c082816512fa2d7c4c289690e2e050c427814102922b644668abf1e86095a0d5c71702820524466824e811b0ad456c8693011a06aa0e3cab112fe2e440b2897d16be26144b48212830b050c3498717030a0524558897f172205944be8b5f130a25444b481ad032e096c1d788510426074c0e3425b84b6) (ReplayFast.packedGroup 6 0x4df4294807902f610d40a382b080c70204000809d00c628ec52180a30d1e02c2051c0010f1625fc4c2897d12a22d7c5fe8b6b1722286c51c8a33146246b40eb81df0145018e009831901e628ec9db8a4314762d9c3c5897f130a25f45c8895116be286c0318a38813b004c18c83e300010076040809d148604bc005800720da00743c5897f12fa2e445af86ef03021b7438a80da81c70244518401d946647cc3c58a3706b228c2003c0131182050c003400b8002004c4608319001601145b3801f003a07dc175868b06ee074200ed1f30039027604e8080803b1e2c4bf898512fa2e444a88b5f147601c4521801d1471035634786690d9d02f69db8a3a81632ff451c409d827a001a04cc9dd065a2702049c6b71b05020e26e872f0ef1004e009808080db01b400040718376044a036c07d067d0186030800080cb099454b40378dba059a016cb77082d007e2bc810a802700b4009801f005f000481c86a50e7a03846e6912b0cfe3b5420e841907cd007e016801300f6007c3c7897f172206ec08986dd12460fac01b401f805a004c03d806516ce007c01786dd147a274c521869f013100be000802d00261a940a0401f800200b4009801f135a01ec032866d0dba1e3c4bf897d140a2e445af86ef147a290c303815b14363d0c01781d7094228c200fc0010d4a08940f881b7225637645754013803e40e4032801302d61e3a009c0010026007c016873d00ca02f470e8a390f1a25fc5c88fad272a041c1bb81fd258606cc36a86db091e0462009c005000200b4032801f00261cf481c81cb045e1e344bf8b91020e03d41bb927500e2000439e8fad20d63214058841d27e1004e39e9039083e149c4a28d9f040a305c09581a30bd21b546c4848f0025007e032809d0f1e25fc5c8819b0376038c04e809300ca1e3c4bf8b9101061bbc3038a0500da0af451e8a39003e290a049c09d005a020c032841f16ce024c3c7409d8002020c4d680651f0a13a404e817d1c3a1e344be8b5f1cda40ec521409d810626b4032930512fa2d7c21e809d1485020e06a808300ca00b40158e1d02e903560418065005a2d9c0158e1d01c6035452180998f1e25fc5c881fb020e046c377860714360dfc4e98a33013228c2071d2e501ab019451e40cb8dbe0622041c001005a01940158e1d0f1a25fc5c8819b0ada3e1407a8fad03e214dc4be898512d204ec33284e90106041c1bb906b00a2032c3408689085a10cc832851081971c547cc8759029a3162041c02d1f0a13a4032802b1c3a1e344be8665010601460288a9680570004198802a817b1acc39e80bc817338740fd409d92fa3014794809c812702e45448a970126295205cc97d159a2d7c4bf8b91005a032c61580b8819728748bb91ae813b26d45018101143d01b6032878f12fe2e445b58a2f145228748bb8a03143e289467e81df0d3201b2011c023152d020e8bb86df1e522a22032c077005a01943c7897d159a027450289ad0d563cbc776830480cb05c401680e30196027403284e50106151436e89ad01aa06ec0b1811281ab00046e3807902de1bcc36e83c7005a0354180831d063618b43b8829d223a334c0af4171805a038c068806482db2f0400040378f1e25fc5b58a2a806700dc019835a82c7264c5218b5f09ed038e0008163013a26b4032874d005a199479782231b8e376c5bb878f25f225f45028acd060a0a141338178813f000427286ab0a8a0cf400b8eff2326090c20c80e318c6027a0b1c06509ca00b43558d0705561cac36a8ed516a5032e032802d0196058a0b4c0010b420fdc01441639f0a034439584e50d5614dc8a686f716a608cc1a4922e8197032c01640e3a4ce48fc01c40cb8d561cac05ecd051f59027601680650f1e25fc5c8806921da1cac04e81bb02261b7406540a790f601640b680a501a6318c20c8c4080cb01dc03240a18f1e021e5c981d280cb021c0328a430f1e25f45af8a5321a5021e097802d010e1e3c4bf8b910dde1b74355872b21da46443bb898d0559021e01680698d563ebc5a940659e5e00b202dc00106620f8a016c08102d202840169039010e28f43c7897f16d62e4448a80690af223fc280901d035a26dc51d811300ca016c1f586dd04ba208c41f8e2710e602f422d923306aa038a034c0691461021e0008169014201a40169039016e4024053878f12fe2dac5c880ab02c628cc50d8a3b13a6281415e808682c7000481c8333146240741bb88b68157421c52740a78002028480481690c7601a4016903902c628f4116897f16d62e4450d8fd1146215e40d6901d015628ec502837700420af42c988e100ae08d2050c06902d200b40bb9038812715e414d4069800201a404984050a6e02842888b4916890286000930f0b4101a60b48125014228e450d8a3b140a18bc03440a1812605a4092878d12fe2e440cd856d005a40e42bf857d0c0e029c51e8a1b1fa22b644db8a3b0f1a25f4602898512d239b447c85d3167602842698ced1471029e0008fad001a4d7c0be83f715f60ccc961818d02323ffc4ec40938102029c51b81850f1e25fc5c886ef0dba071c0b4802d207228dc04981850f1e25fc5c886ef0dba25f4566898512a228ec095906d13a628f40cb8d3b1042281438a8171195e0e8c0d341c7974a00020cbc5730f1e26dc4c3893312fa30145198a310ffe))) (q (q (ReplayFast.packedGroup 6 0x25b4000414da4260002070c0e10001051e8358000828b0b9c0004141973e000209dd35f000104c66318000825b2d440004129a0fa000208ec66d000104661008000822b00140d4410d8c2a0002085d337000103d661d800081e700147ea40f1a5d20002072c1fd0001038e8a9800081bf450c00040d9800a47ba06ad0a90001034e855800081a32db4000407f80fe000203ec07d000101e603c8000819f0bac00040c185da0002035c00500d502c61c58000815f0e3400040a985c6000204fc1bf000102760db8000813706f40004097835e000204ac33100010226199800080e70cf4000400380060202038c00100aa30ec7d6402d80020ccc04b401180021bcc7a580e124ad000e0008007000600948048011271a06d404d401180021c1c14c40038102000c008802f005a01c4521938d00e606ec06c8b7b022501ce9c691f3279206ec4bf897d105208345af8a39271a071448a8b6b0dd2001412e8007069a28c451d8a051faa0e1c105820f022e043c2eb8507026209ac55f4071802200b4017807300e2290a039c00100fa00440168003000e1aac03985a123b60342039c00100fa0fdc85492e92586313a038d38d279225f45af8095000d00b6017800300221d34003802d00e201ca043c0010666450c75d80a901ce0392038c00126be41ac136838d02d1011e4ea869d149500b602380008007290c09780110e9a00bc038938d000601cc35580a10dba055a001c071271a001c1a680870cca13a4016878f12fe25f44c3891516be3014499804b021a0a1c0a28a37000628ca043d38d016e4f2410f8a3680e300043a6800700e201cc023c6ab008d01ce05b91f301c501c60008333000e01f49af906b12e60ddc854818d07ee01cc2b691f303a1011e43d83b90c2901060e18a3680230204008802f0082027405e4041800205f43a68017816e038a008c02f0022290c000817d0e9a010400b8a3907ca21c451b874d0e56170406081e71216269451982f71409010605b8091002d0046000802f02fa1d3405b82f5008203c45188091210e037c48589a50022105c02585d103b212cc14380d515d1009601282248083000419e86ad1ade0b0491a4025800202bc012402f8002001c0578225004b09248bc90a90dee0e6a00bc00102fa28c2009cb6b17220102003c00100260c6401288c101f2001c0de86f12342063c096811d04d2078c0264007810228e400b802f147a1a6436f8006805f004c01280f900b62302003c00700be40e2012c00700260094043938d002e28f4023802f013d011e000801301120c64003802520720204518857903a201c41bb81bf036e011c08a40898002004c043938d17f20092043c00120120092038c001000e40e42bc8013063207443c5837712fe0bcc5b587b4804b00040039039002601c49c68081002e021c5188579033626644148024810f000403880171c3a004c9c68081000e0c6403e935f20d625cc0d9910103aa047492289d927a2021c29d92112655021e00390391a1203d2038c081000e40e400b80db147a28e436f803300bf3424038405982ca027c54540479146263a022c0870f15005e03b800680170ddc00e40079436002c0098047271a01640038a31002e28f40408a4300be28cc022869f13a501163c5897f12fa2e445af8c05039e0764157400b8026011c9c68059000e28c400b8a3d0102290c51d809f001628cc3c581b912fe25f42ed85d917222d7c1578a1a8017004c0238081271a230418c8045001501660008013008e4e3452188c1002e07340678013002e011c52181cd1c3a001c040938d063228cc3c5897f12fa2e44602819b037608940f8830f062630c40ac808918de3212003c013008e23040da80010026011c460807d063225cc0008013008e4e34460906b26be09b408e812903aa01f4040801702760c6429f8cd10a221104223862d00b2001a023c0010026011c07c81830026011c07c80170056019a023c001201200cc06980170162011c06dca3d018b1a6451c40478102290c4d68017147a28e43c580c50dbe25fc4c2897d172225a45af84a5143628cc0238a30816321c405840d3802e01bc058c0012012005c03340a78d264962052c9d5065a26e2051c4d90d4a10742018250813f059492c404783ae0aba00ec78b1726041a00bc013008e007400b938d01f202760008ddb1b8e027a00bc047148600740008013271a1ab404080f9063221c40be801714a607a48c9937521a6092c4d28b910dde1b744d740478026007487680471182000418c86ab0a8a029a023c01d0026011c8768a43025e027400083190d42429c0b6808111821c1c039823310f604540f9847f014a053c1bb82e9055a0e8c0698a5304720a8204ec001008e004c18c801d21da02045198a431182018c03e897303e201ca031c9d3146e28e451883592065011e000801d002643b406788c0803b0004009801d271a2ff450d8a3b14722814347862f057a085a019c17d000100760098319003a018c4608a43008a28cc01980811476419c00988c1008e02dc3a68a3101220522023ca3b23e61e2c4bf897d16be05845c88b6b143628e451891ad1772075c99181df15b500ce000807d20d64d7c29d8bf912e605ec13681d5031a00a47c2816f09ca0c3c31280331aa501160008045008e41e4054852f25ee0bac2f383cb029e) (ReplayFast.packedGroup 6 0x100c04f80d5052e01c40144041800e007c0188063271a01040fd856d1f0a33fc4bf8b91020e0ddc0388085146206b408d8059069a03cc1268127005101c607b807902de04ca020d03914863e140318031271a33fc0428a310dce25fc5b5897d16be2e4402081df011a02b202cd039010a4b9402c4063800e005c050903901be01665218849010a00c4020878b12fa30145af81d912fe2e440d6801d16d63de40e7898512d2007c3038007069a274c07982a31d56151c38f83ec8063005c039815b0062012e0628084806300c481c8063010a212452180410f1625f46028b5f03b225fc5c881ad003a2dac7bc81cf003e181c003834d140a03cc7a18255068901060058a328063005c039805d003d005e0478a310062010400b8150806340e45218003011e00c40258cff010a274c9c6898512d201040438e9f1d5500c60038071011e012c02080170006001c06380cd00b202241dd8311021a2b7c6d780091d92363c01881230205023e0258041002e007c003807d0a76023c0a1938d03f615b40368511080e0352047c01f0a7601f40258041002e01d405c938d0ada4f24288897f07d62e44083837702d601be0ca84388097010400b803300be04e2020c0030096049200bc06300de01049c68cff12fe2454047801703761b9437381c5004201bc518408f80de018c0208cff271a40e404286e713a6290c043c00b12fe2dac4be8b5f1722000c0c580871466077c2ed80c3011b08ac5024087940e29145268f7f1cbd010603780630dba002c00380890082021c8a3834b201d021e5218017001628cc12b8a3a8083001c0208071824e05c2037c0630082001c0a1807080c70594020c00325cd002e00f804104b60104001800b00970594035400b800e007c043804b09d2002c9c681fb1a2a2d9a005c04b0082002c0b4404b80960234020404b8006012c031806b814e0322031c0b7000e000c00f808716ce13a40d286e500964e343c6897f122a06ec0e2825d00d5012e0b2804189d22d9c020806300b221c4025406396ce13a4001808f008901660dd80b88097012c001812516ce13a402f404b89d22d9c0018125008b000c05b92e50349010600f8087000d007e0258063008201bc0228063008201bc00f804b00b2000c05b86dd023a4e340588cfe808b01140e9868b1332006c6ea408d8dba03ba037c00301b6000c0318041003e02dc0d28173147101060258059008201bc0468113133220a467f807302b5023602c804116ce40e4521806300961b7408e813a810b000c51e406f8082000c031818900de1a2c34f810b13a501be03780630082012c81c8a43003a0ddc552811680df018c003805900822d9c546804b2722000c0c4903914861b7424386e7023a4e3467f80e912fe25f409a8b6b17222d7c7a18215108e02342c4883a8083000c020806f0226266441480848173000c9c680b880df000c81c8a4300c6012c94c818927222d9c5468d0b12fa294c5af814b044d010600190391486018c0378b6700c6000c0ae8041010b036c3c5406f81964a62031c1b51f0a012c019938d000638743c6897f17220704003800300b2012c0198e1d1f0a1b740c890550ae607441bb816b2586457c1e6404b800601bc4e98fdb019e018c00380590142000c0958085021e290c044878b12fa2d7c20b804b07461c548929208819f01d402c806f010a018c00f8003000e04ac0878a431c3a1e2c02281d112fa06441bb8fe280c70164044800700c6089404e81f1019e064c1b3830e80c7001c02c80a100de01d404280030256043c5218e1d0f1625fc5c880df1a5a018c5464117946e44f451840df8dba03a2050c3b90219021625a80de80df0164001806e80eb050c00380330006051c06a83771c3a07442b6817a80b3000c05b808500b2060400f8075271a33fc05080b192fe2e4448a80ab05521b94373806b9462008605b88ff022e008441f88f310b60a3c035407582ca02140c08075000604943c5804512fe25f44c381911722245460289330161060602c808500ea40e45218139027733fc0208a30827340e40b280cc80b3021403a8003025602dc003810f148603340b280590f1625f44c38b5f126628dc09d8139034a012c3a891508273001c001812b00ea043c066816500b2290c042813902771e2c4bf8b91027504e60018075000e04ac08780cd02e2100c09c413ba21628c209cc0750006001c095810f019a1b740bc8224821f0eec4c18cd9021a4862042c1b500ea0214019938d0f1e25f47c28987126630144bf8915172228dc058c003000e0d342b982031b1a086c11e82a90b7a043c439825d027211ec4114085800e022409d814706ee02c40198f85036a44048a3808482fb1b7400e4085800604940cf857303a101d603a8181271a05f45b3801f000e0d343c780a1146202144bf825d16d6140c2808117090a03ca0c0c075000e0224511407582ca01d20bec1b500e903360018b30818f000c81c8b3080eb000c095800700ea2cc2001c0770005001600280cc809b00140634001809a000201dc03b000105ee1fb800082f343f40004177a34200020bac21d000105c614c800082db00140e540d781ae00020b5d123000105a641a8000806300c40004167868600020b2d0090001058e853800082c307e4000415f867e00020adc6a70001056600288e2829f)) (q (ReplayFast.packedGroup 6 0x2dac0008007004a15e48438501203a46bc04584850c8e2ea2002c0bd000300440058005000e000481c800300260d2c00483bb251a018413b86fd009e03540ba40098e7a01dc62580be80030204008800b20720014001800118d625fc5b5800902ea015c80d8a308013002c001800118d625fc5c8801120720ddc80e8a30800300440059039000a000c003800d0696000437e80d502ee305414888aa80030eec03b82470002403c004831715be035c02940118016001400180070022012c0ba807f01ba05047298029013e090400a827304520162008c0dd01a9002e04080110016001400188c10632026c094401180160c640028003000e230407c809b02ee034c1bb840702fa1982005ca43000a002c0098665000e007400f802700460444350813d0e5600840d18fa7002210a434140278f1a25fc5c88b6b000e0d340828a31203a05648d7402180761a8439581991f4e10a433f401f800a1e34005801d002625f4602801b0059007600180071f0a007400f81ed01c6089200fc1b10449007611281f101e9004e003800324c613a400681b103da038a005ca430026002c3c6897d16be0014003801d002e2c640c54017844a03d4124805503c2005c06a83cc803b004c0058b6727ca28f43c6897d16be062c2eb898512d225fc5c8800314623a7c50289b7049e08ac0458152802f1bf41cd40139486004c00b82f5001628ec3c6897f16d625f45af898512d22e44003834d1d3e28cc51e8d991bae077c67e80b515b206aa00bca431462004c005878d12fa2d7c51d8a33147a471c7c24013800a0036001800709d2003437e926301aa038c07a83091b09002e009874d000a002c0a44015804e027c069400d96ce498c1e4800d02f200548564013800a1bcc67a8a3080171e344bf8b9116d6001c1a68579203a02440fd85011af2121406c40058102002c002801f2071002e00380050016004c81c80310e7a3eb41088e1b19be0efc1a7401380ee001602080170006001400e8013014a29545258021149d00760208003000a001c02281ed009200741bb8225026e0302024c00b000e037c07e86dd06d6089416780d522f10116003800b008a012400e4045800e002c06f80fd07720682020c00b0f160104015897d180a00b4003800b0087089404b81e48083010400180f903fe005c00580050cca2d9c0098a551496293c0268a068083002c003809503d642f40738de70071001627e8017001619940018007069a13a47c280410086006c70a80050f1a07ec4f389cb14ca2a5c4bf898512fa15fc2be8b9112d220ac602801d027e174c07982590166093a00dc00709d2000c7d6824903e20f1421891fd0152311a002c017001619940018e150f1a25f46028065000a006c4e0400580063854002804d139d010e00b800b0cca000c003834d252e1e2c4be8b5f180a014436f80991382296c427810120ea1c7c02140419f0a13a4001805b007b4c144be8c05005b000c52189b7140a04045194017805a001c00580031f0a005c00c803d007f1cac29b8fad04860f0201ec12f000e000c355806902ae07b401e40179f0a002c274874d0cca000c876822318d600fc4be400b801640e400b80030f1625fc4a08b911182010410681070afa15fc51c8007069a011202cc0e500970eec6c28fac808b274c51d8f3f01e5010651c939500ee002e033800b008200bc0018007069a1e2c009898512fa26e452a8a4b15422934522895116be301443180bb0202010a020c00b003e2d9a01ec6f7023100ce001803d14b2174453f4017806640e40098017146100ce0338017005b00bc00fca3100271e2c4bf8b910af2044c2bc8007069a1e2c0e88cf912fe09742428012802f002c00b81ff00b628e4001930512fe250407c897d1722324c81c81fb0afe15f432680ff022a05fc0aa401b94b604045074017a5ca03ec005cf8509d21e2c4c2897d12a22d7c6028003148626dc51981010006001c1a68a43136e28e45198a3b041602ec02140038102000c05b802d00161a2c019801b002e012c0858cff12fe2e4405581130d3e216200bc00b0d16005c00f8003000e0224020804502c6053c050803b092a1964128924b0146358c23f401b8066002c345802d003e000c05b80070dba0114025810b0036196c32e8cff07d6100c1fd809f013a25fc06a8131005202ac0b7800f0d3e04cc6ce89d48097012c005404580161a2c00b801f0006001c0208d7702e10106044805d1c3900ce0058003006606d470e400b805a002c02f80410016007c03e80330a764e343c681fb12fe15b45c88511020e0fac1bb816b00da01ba020c02d00ea002c02f4021800a2752005c017000e1b7404280590016010408e938d0f1a25fc5c88915008a01849c6802d0dce1b9452a81bb00424072022c07d02ce057a020c02d000e000c00b800b0dba4a5c01880448017010402c802d0016001c019938d0f1a25f45af83bd1465016636e80170006001c0b680a100b2018c94b4059800e005c05086dd00b2018e0b890551f32370401c4059800e005c0508075010a1b7c016800b0006274452d8f990f1617441094041810a1b94016800b000e0d340dd8a33146207442e890f902b100c639e91271f5900b600b801f0006001c01880410d1638740168cff12fe2e4402c86dd0226041c2b6837700e2394a02cc65b0cba) (ReplayFast.packedGroup 4 0x1d60204000868b00060034003800911821e3c4bf8b6b172200142bc803702250016002801d000d00260058009001a251c000400b800e003400740098026001e00680011c3a01dc00680011486061c70e8003000e011c4608008800f00340008e1d000a3cbc521818700060064003801b1f0a385401f800a801b004400680050212001a008c011000a03441fd80070136001408e80d1093203c40ad80010d1606c40a2401380f60012008c00d00020014001802b00220884192897f16d62e445218013235e15e428086471471004e0028043000d0046002800d000200ac00184e91f0a4c144be8c05018a0192006c077005e00148768f2f000600f2005c0050cca1e3c076897d180a00ca002c001000a047c349800d024100160088001000a01dc0354005802240e400280010136003400580130339004600280010022047c3498697024204f401a4011800a0004005800d00d6067404d8011002715e4000868b0006001c6e88161219203c2008c00d000201ac00280010d16001c0968016801b0014006800f80021a2c001800701c21bcc38380931e96197415680d500520274041800f029a00e41b783b903d9003609e800480170014000868b0006001c0a080af00fe05d40968ec500d500263c7897f1722)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471392 : (runProg 6 (evenMask 217) (s2471392,get4 s2471392 0) p2471392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h96 h100 h105 h113 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2471392 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3298,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z4062,Z952,Z952⟩,(R u100 Z1730 100),Z2432⟩,⟨⟨(R Z468 u66 66),Z3486,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1126 7),Z4147,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1921 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3710,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1345 u59 59),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u117 Z2787 117)⟩,⟨⟨(R u1 Z802 1),Z3860,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2340,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3325,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z986,Z4081,Z986,Z986⟩,Z1784,Z2481⟩,⟨⟨Z503,Z3550,Z503,Z503⟩,Z1170,(R u7 Z1962 7),Z2674⟩,⟨⟨(R u70 Z664 70),Z3749,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u105 Z2198 105),Z2823⟩,⟨⟨Z856,Z3880,Z856,Z856⟩,(R Z1533 u96 96),Z2366,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3376,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u117 Z1039 117),(R (R Z4100 u32 32) u96 96),(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u100 Z1838 100),Z2547⟩,⟨⟨Z555,Z3593,Z555,Z555⟩,(R u57 Z1232 57),(R u71 Z1999 71),(R u100 Z2690 100)⟩,⟨⟨(R u7 Z700 7),Z3776,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,Z2265,(R u117 Z2845 117)⟩,⟨⟨(R Z892 u66 66),Z4025,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1578,Z2385,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z431,Z3424,Z431,Z431⟩,⟨(R u70 Z1089 70),Z4129,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z592,Z3641,Z592,Z592⟩,(R Z1295 u58 58),(R u100 Z2048 100),Z2765⟩,⟨⟨Z739,Z3825,Z739,Z739⟩,Z1452,(R u105 Z2309 105),(R Z2885 u64 64)⟩,⟨⟨Z925,Z4044,Z925,Z925⟩,(R u65 Z1673 65),Z2410,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3307,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z4067,Z964,Z964⟩,(R Z1744 u66 66),Z2437⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1935 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z633,Z3716,Z633,Z633⟩,Z1353,(R u105 Z2147 105),Z2792⟩,⟨⟨(R u1 Z811 1),Z3864,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1505 u32 32),Z2345,Z3052⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3333,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z995,Z4086,Z995,Z995⟩,(R u100 Z1826 100),Z2485⟩,⟨⟨Z510,Z3568,Z510,Z510⟩,Z1196,(R u7 Z1971 7),Z2678⟩,⟨⟨(R u70 Z673 70),Z3756,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R Z2221 u123 123),(R Z2832 u53 53)⟩,⟨⟨(R Z866 u2 2),Z3884,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1547,Z2371,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3384,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u117 Z1048 117),Z4115,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u100 Z1842 100),Z2557⟩,⟨⟨Z565,Z3603,Z565,Z565⟩,Z1270,(R u71 Z2004 71),Z2695⟩,⟨⟨(R u7 Z706 7),Z3783,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1426 u96 96),(R u100 Z2269 100),Z2850⟩,⟨⟨Z898,Z4030,Z898,Z898⟩,(R Z1583 u96 96),Z2389,Z3199⟩⟩,⟨⟨⟨Z440,Z3437,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4133,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u117 Z1886 117),Z2600⟩,⟨⟨(R Z602 u5 5),Z3651,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R u121 (R u105 Z2093 105) 121),Z2770⟩,⟨⟨Z766,Z3829,Z766,Z766⟩,Z1457,(R u105 Z2320 105),Z2890⟩,⟨⟨Z931,Z4048,Z931,Z931⟩,(R u105 (R u65 Z1684 65) 105),Z2414,Z3247⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3315 u96 96),Z141,Z141⟩,⟨Z973,Z4071,Z973,Z973⟩,(R (R Z1768 u3 3) u36 36),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z484,Z3510,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1944 70),Z2651⟩,⟨⟨(R u6 Z642 6),Z3722,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1371 u89 89) u123 123),(R Z2169 u122 122),Z2797⟩,⟨⟨(R u65 Z830 65),Z3872,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2353,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3341,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1001,(R (R Z4091 u32 32) u96 96),Z1001,Z1001⟩,(R u100 Z1830 100),(R u57 Z2496 57)⟩,⟨⟨(R Z522 u67 67),Z3574,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1213 u72 72) u96 96),(R u7 Z1977 7),Z2682⟩,⟨⟨(R u70 Z679 70),Z3760,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,(R u100 Z2257 100),(R u117 Z2836 117)⟩,⟨⟨Z875,Z4016,Z875,Z875⟩,Z1553,Z2377,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4120,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1847 100),(R Z2567 u58 58)⟩,⟨⟨Z575,Z3611,Z575,Z575⟩,Z1275,Z2025,(R u117 Z2742 117)⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,Z2280,Z2862⟩,⟨⟨Z905,Z4034,Z905,Z905⟩,(R u1 Z1644 1),Z2394,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z450,Z3445,Z450,Z450⟩,⟨(R u70 Z1103 70),Z4138,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1900 u69 69),(R Z2615 u59 59)⟩,⟨⟨Z610,Z3666,Z610,Z610⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2102 105) 121),(R Z2778 u53 53)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3835,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1478 u125 125),Z2331,Z2900⟩,⟨⟨Z939,Z4053,Z939,Z939⟩,Z1710,Z2420,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3319,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z978,Z4076,Z978,Z978⟩,(R u100 Z1775 100),Z2469⟩,⟨⟨Z493,Z3521,Z493,Z493⟩,⟨(R u71 Z1155 71),Z4165,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1950 70),Z2658⟩,⟨⟨(R u6 Z651 6),Z3737,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2812⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,(R Z1528 u96 96),Z2359,Z3097⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3359,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z4095 u32 32) u96 96),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1834 100),(R Z2511 u53 53)⟩,⟨⟨Z528,Z3579,Z528,Z528⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2686⟩,⟨⟨(R u7 Z691 7),Z3767,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,Z2261,Z2840⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,Z1572,Z2381,Z3178⟩⟩,⟨⟨⟨Z424,Z3413,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4124,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1851 100),Z2586⟩,⟨⟨Z579,Z3629,Z579,Z579⟩,(R Z1291 u58 58),Z2039,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3817,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1443,(R Z2301 u41 41),(R Z2880 u64 64)⟩,⟨⟨Z916,Z4039,Z916,Z916⟩,(R u1 Z1656 1),Z2399,Z3231⟩⟩,⟨⟨⟨Z459,Z3469,Z459,Z459⟩,⟨(R u7 Z1116 7),Z4143,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1914 6),Z2627⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,Z1333,(R u121 (R u105 Z2109 105) 121),(R u117 Z2783 117)⟩,⟨⟨Z792,Z3841,Z792,Z792⟩,Z1486,Z2335,Z2908⟩,⟨⟨(R Z948 u67 67),Z4057,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u100 Z1721 100),Z2427,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3301,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z953,Z4063,Z953,Z953⟩,(R u100 Z1731 100),Z2433⟩,⟨⟨(R Z469 u66 66),Z3491,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1127 7),Z4149,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1923 6),(R Z2643 u113 113)⟩,⟨⟨(R Z628 u69 69),Z3712,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1346 u59 59),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u117 Z2788 117)⟩,⟨⟨(R u1 Z804 1),Z3861,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,Z2341,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z991,Z4082,Z991,Z991⟩,Z1786,Z2482⟩,⟨⟨Z504,Z3563,Z504,Z504⟩,Z1176,(R u7 Z1965 7),Z2675⟩,⟨⟨(R u70 Z667 70),Z3750,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u105 Z2200 105),Z2824⟩,⟨⟨Z858,Z3881,Z858,Z858⟩,Z1534,Z2367,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,(R (R Z4101 u32 32) u96 96),Z1041,Z1041⟩,(R u100 Z1839 100),Z2548⟩,⟨⟨Z556,Z3596,Z556,Z556⟩,(R u57 Z1234 57),(R u71 Z2000 71),Z2691⟩,⟨⟨(R u7 Z701 7),Z3778,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R u100 Z2266 100),(R u117 Z2846 117)⟩,⟨⟨(R Z894 u66 66),Z4026,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1579,Z2386,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z433,Z3425,Z433,Z433⟩,⟨(R u70 Z1091 70),Z4130,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1876 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨Z596,Z3642,Z596,Z596⟩,Z1306,(R u100 Z2049 100),Z2766⟩,⟨⟨Z746,Z3826,Z746,Z746⟩,Z1453,Z2311,Z2886⟩,⟨⟨Z926,Z4045,Z926,Z926⟩,(R u105 (R u65 Z1675 65) 105),Z2411,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3312 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z4068,Z966,Z966⟩,Z1746,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z478,Z3505,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4154,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1938 70),Z2647⟩,⟨⟨(R u6 Z635 6),Z3718,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1354,(R u105 Z2148 105),Z2793⟩,⟨⟨Z814,Z3866,Z814,Z814⟩,Z1512,Z2346,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3335,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4087,Z998,Z998⟩,(R u100 Z1827 100),Z2486⟩,⟨⟨Z512,Z3569,Z512,Z512⟩,Z1202,(R u7 Z1973 7),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z674 70),Z3757,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u100 Z2254 100),(R u117 Z2833 117)⟩,⟨⟨(R Z868 u2 2),Z3885,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1549,Z2372,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4116,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1843 100),(R Z2562 u58 58)⟩,⟨⟨Z567,Z3606,Z567,Z567⟩,Z1271,Z2005,(R u117 Z2729 117)⟩,⟨⟨(R u71 Z714 71),Z3784,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1427 u96 96),Z2272,Z2857⟩,⟨⟨Z900,Z4031,Z900,Z900⟩,(R Z1584 u96 96),Z2390,Z3200⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3439,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1099 70),Z4134,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u117 Z1890 117),Z2606⟩,⟨⟨(R Z604 u5 5),Z3661,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),Z2771⟩,⟨⟨Z769,Z3830,Z769,Z769⟩,Z1468,(R Z2326 u125 125),Z2893⟩,⟨⟨Z933,Z4049,Z933,Z933⟩,Z1693,Z2415,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R Z3316 u96 96),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z975,Z4073,Z975,Z975⟩,(R (R Z1769 u3 3) u36 36),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z486,Z3512,Z486,Z486⟩,⟨(R u71 Z1150 71),Z4162,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1946 70),Z2652⟩,⟨⟨(R u6 Z644 6),Z3724,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1372 u89 89) u123 123),Z2170,Z2805⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3873,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,Z2356,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3351,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,(R (R Z4092 u32 32) u96 96),Z1002,Z1002⟩,(R u100 Z1831 100),(R u57 Z2497 57)⟩,⟨⟨(R Z524 u67 67),Z3575,(R Z524 u67 67),(R Z524 u67 67)⟩,(R (R Z1214 u72 72) u96 96),(R u7 Z1978 7),(R u100 Z2683 100)⟩,⟨⟨Z682,Z3762,Z682,Z682⟩,Z1404,(R u100 Z2258 100),Z2837⟩,⟨⟨Z876,Z4017,Z876,Z876⟩,(R Z1555 u32 32),Z2378,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3403,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u6 Z1069 6),Z4121,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1848 100),Z2579⟩,⟨⟨Z576,Z3613,Z576,Z576⟩,Z1277,(R (R Z2033 u8 8) u36 36),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R Z2297 u41 41),Z2863⟩,⟨⟨Z907,(R (R Z4035 u32 32) u96 96),Z907,Z907⟩,(R u1 Z1647 1),Z2395,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z451,Z3446,Z451,Z451⟩,⟨Z1105,Z4139,Z1105,Z1105⟩,Z1905,(R Z2616 u59 59)⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,(R Z1321 u122 122),(R u121 (R u105 Z2104 105) 121),(R u117 Z2780 117)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3837,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R (R Z1479 u89 89) u125 125),Z2332,Z2902⟩,⟨⟨Z942,Z4054,Z942,Z942⟩,(R (R Z1715 u2 2) u36 36),Z2422,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3320,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,(R (R Z4077 u32 32) u96 96),Z979,Z979⟩,(R u100 Z1777 100),Z2471⟩,⟨⟨(R Z495 u3 3),Z3524,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1156 71),Z4166,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1951 70),Z2660⟩,⟨⟨(R u6 Z653 6),Z3739,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1377,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2813⟩,⟨⟨Z850,Z3877,Z850,Z850⟩,(R Z1529 u96 96),Z2361,Z3098⟩⟩,⟨⟨⟨Z368,Z3372,Z368,Z368⟩,⟨(R u117 Z1034 117),(R (R Z4096 u32 32) u96 96),(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u100 Z1835 100),Z2541⟩,⟨⟨Z529,Z3583,Z529,Z529⟩,(R u57 Z1226 57),(R u71 Z1993 71),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z694 7),Z3769,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2262,Z2841⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,Z1573,Z2382,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z425,Z3415,Z425,Z425⟩,⟨(R u6 Z1076 6),Z4125,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1852,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,(R Z1292 u58 58),(R u100 Z2042 100),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3818,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1449,(R Z2302 u41 41),(R Z2881 u64 64)⟩,⟨⟨(R Z919 u3 3),Z4040,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u1 Z1659 1),Z2401,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z460,Z3470,Z460,Z460⟩,⟨(R u7 Z1118 7),Z4144,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1915 6),Z2630⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,Z1334,(R u105 Z2112 105),(R u117 Z2784 117)⟩,⟨⟨(R u1 Z795 1),Z3854,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2336,Z2909⟩,⟨⟨(R Z949 u67 67),Z4059,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u100 Z1722 100),Z2429,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3302,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,(R (R Z4064 u32 32) u96 96),Z954,Z954⟩,(R u100 Z1733 100),Z2434⟩,⟨⟨(R Z471 u66 66),Z3495,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1924 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z631 u69 69),Z3713,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1347 u59 59),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2790⟩,⟨⟨(R u1 Z806 1),Z3862,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,Z2342,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z4083,Z992,Z992⟩,Z1789,Z2483⟩,⟨⟨Z506,Z3564,Z506,Z506⟩,(R (R Z1184 u8 8) u32 32),(R u7 Z1967 7),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z668 70),Z3752,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R u105 Z2209 105),(R Z2829 u53 53)⟩,⟨⟨Z860,Z3882,Z860,Z860⟩,Z1545,Z2368,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3380,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1043 117),Z4113,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u100 Z1840 100),Z2551⟩,⟨⟨Z559,Z3598,Z559,Z559⟩,(R u57 Z1235 57),(R u71 Z2002 71),(R u100 Z2692 100)⟩,⟨⟨(R u7 Z703 7),Z3780,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u96 96),(R u100 Z2267 100),(R u117 Z2847 117)⟩,⟨⟨(R Z896 u66 66),Z4028,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1581 u96 96),Z2387,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z434,Z3427,Z434,Z434⟩,⟨(R u70 Z1093 70),Z4131,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u117 Z1881 117),Z2594⟩,⟨⟨Z599,Z3644,Z599,Z599⟩,Z1307,(R u100 Z2054 100),Z2767⟩,⟨⟨Z752,Z3827,Z752,Z752⟩,Z1454,(R u105 Z2313 105),Z2887⟩,⟨⟨Z928,Z4046,Z928,Z928⟩,(R u65 Z1679 65),Z2412,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3313 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z4069,Z969,Z969⟩,Z1760,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z480,Z3508,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4155,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1940 70),Z2648⟩,⟨⟨(R u6 Z638 6),Z3719,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,(R u105 Z2150 105),Z2794⟩,⟨⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2348,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3337,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4088,Z999,Z999⟩,(R u100 Z1828 100),Z2487⟩,⟨⟨Z516,Z3570,Z516,Z516⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1974 7),Z2680⟩,⟨⟨(R u70 Z676 70),Z3758,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,Z2255,(R u117 Z2834 117)⟩,⟨⟨Z872,Z3886,Z872,Z872⟩,Z1550,Z2374,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4117,Z1057,Z1057⟩,(R u100 Z1844 100),(R Z2563 u58 58)⟩,⟨⟨Z570,Z3608,Z570,Z570⟩,Z1272,Z2011,(R u117 Z2730 117)⟩,⟨⟨(R u71 Z717 71),Z3786,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,Z2276,Z2859⟩,⟨⟨Z902,Z4032,Z902,Z902⟩,(R Z1585 u96 96),Z2392,Z3204⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3441,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1100 70),Z4136,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u117 Z1892 117),Z2610⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2098 105) 121),(R Z2776 u53 53)⟩,⟨⟨Z772,Z3831,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),Z2329,Z2896⟩,⟨⟨Z935,(R (R Z4050 u32 32) u96 96),Z935,Z935⟩,Z1698,Z2416,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3317,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z976,Z4074,Z976,Z976⟩,(R (R Z1771 u3 3) u36 36),Z2464⟩,⟨⟨Z487,Z3517,Z487,Z487⟩,⟨(R u71 Z1152 71),Z4163,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1947 70),Z2654⟩,⟨⟨(R u6 Z647 6),Z3733,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),Z2188,Z2806⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,Z1525,Z2357,Z3095⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,(R (R Z4093 u32 32) u96 96),Z1003,Z1003⟩,(R u100 Z1832 100),(R u57 Z2502 57)⟩,⟨⟨(R Z526 u67 67),Z3577,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1220 57),Z1979,Z2684⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,Z1405,Z2259,Z2838⟩,⟨⟨Z878,Z4018,Z878,Z878⟩,(R Z1558 u32 32),Z2379,(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3410,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u6 Z1071 6),Z4122,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1849 100),Z2580⟩,⟨⟨Z577,Z3620,Z577,Z577⟩,Z1283,(R (R Z2034 u8 8) u36 36),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3810,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1434,(R Z2298 u41 41),Z2871⟩,⟨⟨Z911,Z4037,Z911,Z911⟩,(R u1 Z1650 1),Z2396,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z453,Z3449,Z453,Z453⟩,⟨Z1110,Z4140,Z1110,Z1110⟩,(R u6 Z1909 6),(R Z2618 u59 59)⟩,⟨⟨Z613,Z3684,Z613,Z613⟩,Z1322,(R u121 (R u105 Z2106 105) 121),(R u117 Z2781 117)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3839,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R (R Z1480 u89 89) u125 125),Z2333,Z2906⟩,⟨⟨(R Z945 u67 67),Z4055,(R Z945 u67 67),(R Z945 u67 67)⟩,(R (R Z1716 u2 2) u36 36),Z2424,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3321,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z4079,Z980,Z980⟩,(R u100 Z1778 100),Z2472⟩,⟨⟨(R Z496 u3 3),Z3545,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1158,Z4167,Z1158,Z1158⟩,Z1952,Z2662⟩,⟨⟨Z656,Z3741,Z656,Z656⟩,Z1378,(R (R Z2195 u44 44) u59 59),Z2814⟩,⟨⟨Z852,Z3878,Z852,Z852⟩,(R Z1530 u96 96),Z2363,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3373,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,(R (R Z4098 u32 32) u96 96),Z1035,Z1035⟩,(R u100 Z1836 100),Z2544⟩,⟨⟨(R Z551 u44 44),Z3589,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1229 57),(R u71 Z1994 71),Z2688⟩,⟨⟨(R u7 Z695 7),Z3773,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u100 Z2263 100),(R u117 Z2843 117)⟩,⟨⟨Z886,Z4023,Z886,Z886⟩,Z1575,Z2383,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z427,Z3417,Z427,Z427⟩,⟨(R u6 Z1077 6),Z4126,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1857,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z586,Z3633,Z586,Z586⟩,(R Z1293 u58 58),(R u100 Z2043 100),Z2753⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1450,Z2304,(R Z2883 u64 64)⟩,⟨⟨(R Z921 u3 3),Z4041,(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1661 u41 41),Z2404,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z463,Z3472,Z463,Z463⟩,⟨(R u7 Z1120 7),Z4145,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1918 6),Z2639⟩,⟨⟨Z622,Z3707,Z622,Z622⟩,Z1336,Z2117,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z798 1),Z3858,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2337,Z2910⟩,⟨⟨(R Z950 u67 67),Z4060,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1725,Z2430,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3304,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z962,Z4066,Z962,Z962⟩,Z1736,Z2435⟩,⟨⟨(R Z472 u66 66),Z3500,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1925 6),(R Z2645 u123 123)⟩,⟨⟨(R Z632 u69 69),Z3715,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1348 u59 59),(R (R Z2142 u41 41) u58 58),Z2791⟩,⟨⟨(R u1 Z808 1),Z3863,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1502 u32 32),Z2343,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3331,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z4084,Z994,Z994⟩,(R Z1798 u67 67),Z2484⟩,⟨⟨Z507,Z3566,Z507,Z507⟩,(R (R Z1187 u8 8) u32 32),(R u7 Z1968 7),Z2677⟩,⟨⟨(R u70 Z670 70),Z3754,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z2214,(R Z2830 u53 53)⟩,⟨⟨Z863,Z3883,Z863,Z863⟩,Z1546,Z2369,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3382,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1045 117),Z4114,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u100 Z1841 100),Z2553⟩,⟨⟨Z564,Z3602,Z564,Z564⟩,Z1269,(R u71 Z2003 71),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z704 7),Z3782,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1423 u96 96),Z2268,Z2849⟩,⟨⟨(R Z897 u66 66),Z4029,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1582 u96 96),Z2388,Z3198⟩⟩,⟨⟨⟨Z437,Z3430,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4132,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u117 Z1884 117),Z2597⟩,⟨⟨(R Z601 u5 5),Z3645,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1309,(R Z2061 u72 72),Z2768⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3828,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1456,(R u105 Z2315 105),Z2888⟩,⟨⟨Z929,Z4047,Z929,Z929⟩,(R u105 (R u65 Z1681 65) 105),Z2413,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3314 u96 96),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z972,Z4070,Z972,Z972⟩,Z1763,(R Z2459 u64 64)⟩,⟨⟨Z481,Z3509,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1941 70),Z2649⟩,⟨⟨(R u6 Z641 6),Z3721,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1370 u89 89) u123 123),Z2161,Z2796⟩,⟨⟨(R u65 Z824 65),Z3871,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2351,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3339,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4089,Z1000,Z1000⟩,(R u100 Z1829 100),(R u57 Z2490 57)⟩,⟨⟨Z519,Z3572,Z519,Z519⟩,(R Z1212 u72 72),(R u7 Z1976 7),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z677 70),Z3759,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1400 u32 32),Z2256,(R u117 Z2835 117)⟩,⟨⟨Z873,Z4015,Z873,Z873⟩,Z1552,Z2376,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3388,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u6 Z1063 6),Z4119,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1846 100),(R Z2565 u58 58)⟩,⟨⟨Z574,Z3610,Z574,Z574⟩,Z1274,Z2019,(R u117 Z2736 117)⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1429,Z2278,Z2860⟩,⟨⟨Z903,Z4033,Z903,Z903⟩,Z1640,Z2393,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z448,Z3443,Z448,Z448⟩,⟨(R u70 Z1102 70),Z4137,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u117 Z1895 117),Z2613⟩,⟨⟨Z609,Z3665,Z609,Z609⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2100 105) 121),(R Z2777 u53 53)⟩,⟨⟨Z778,Z3833,Z778,Z778⟩,(R (R Z1477 u89 89) u125 125),Z2330,Z2897⟩,⟨⟨Z937,Z4052,Z937,Z937⟩,Z1701,Z2418,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3318,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z977,Z4075,Z977,Z977⟩,(R u100 Z1773 100),Z2468⟩,⟨⟨Z490,Z3519,Z490,Z490⟩,⟨(R u71 Z1153 71),Z4164,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1949 70),Z2656⟩,⟨⟨(R u6 Z650 6),Z3735,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2811⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,Z1526,Z2358,Z3096⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3353,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,(R (R Z4094 u32 32) u96 96),Z1004,Z1004⟩,(R u100 Z1833 100),(R u57 Z2503 57)⟩,⟨⟨Z527,Z3578,Z527,Z527⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R u100 Z2685 100)⟩,⟨⟨(R u7 Z688 7),Z3765,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R u100 Z2260 100),Z2839⟩,⟨⟨Z880,(R (R Z4019 u32 32) u96 96),Z880,Z880⟩,Z1571,Z2380,Z3158⟩⟩,⟨⟨⟨Z421,Z3412,Z421,Z421⟩,⟨(R u6 Z1073 6),Z4123,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1850 100),Z2583⟩,⟨⟨Z578,Z3623,Z578,Z578⟩,Z1286,(R u100 Z2038 100),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3816,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R Z2299 u41 41),Z2875⟩,⟨⟨Z913,Z4038,Z913,Z913⟩,(R u1 Z1653 1),Z2398,Z3211⟩⟩,⟨⟨⟨Z457,Z3456,Z457,Z457⟩,⟨(R u7 Z1113 7),Z4141,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,Z1328,(R u121 (R u105 Z2107 105) 121),(R u117 Z2782 117)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3840,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1481,Z2334,Z2907⟩,⟨⟨(R Z947 u67 67),Z4056,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u100 Z1720 100),Z2425,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3323,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z4080,Z981,Z981⟩,(R u100 Z1780 100),Z2475⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,Z1163,Z1958,Z2665⟩,⟨⟨(R u70 Z661 70),Z3746,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R (R Z2196 u41 41) u59 59),Z2815⟩,⟨⟨Z854,Z3879,Z854,Z854⟩,(R Z1531 u96 96),Z2365,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3375,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1037 117),(R (R Z4099 u32 32) u96 96),(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u100 Z1837 100),Z2545⟩,⟨⟨Z554,Z3591,Z554,Z554⟩,(R u57 Z1231 57),(R u71 Z1997 71),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z697 7),Z3775,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u100 Z2264 100),(R u117 Z2844 117)⟩,⟨⟨Z889,Z4024,Z889,Z889⟩,Z1576,Z2384,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z428,Z3422,Z428,Z428⟩,⟨(R u70 Z1086 70),Z4128,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1863,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z590,Z3635,Z590,Z590⟩,(R Z1294 u58 58),Z2045,Z2764⟩,⟨⟨Z735,Z3824,Z735,Z735⟩,Z1451,(R u105 Z2307 105),(R Z2884 u64 64)⟩,⟨⟨(R Z924 u3 3),Z4042,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u65 Z1670 65),Z2406,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z466,Z3479,Z466,Z466⟩,⟨(R u7 Z1124 7),Z4146,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1920 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z625,Z3708,Z625,Z625⟩,(R Z1344 u59 59),Z2135,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z800 1),Z3859,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1490,Z2339,Z2911⟩,⟨⟨Z951,Z4061,Z951,Z951⟩,Z1727,Z2431,Z3296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471392 ok2471392)
